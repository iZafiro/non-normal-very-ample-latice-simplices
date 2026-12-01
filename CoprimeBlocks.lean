import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The weighted simplex from three coprime blocks

This file uses exponent coordinates. A degree-t simplex has lattice points
of weight t. The chart at i consists of nonnegative exponent vectors with
coordinate i set to zero and weight divisible by a i. ChartGenerated
asks for generation by projections of actual degree-t lattice points.

The main result is CoprimeBlocks.counterexample, for the explicit corollary
of the manuscript. P is very ample, P fails IDP, and P has the integral
normal fan presentation of a genuine weighted projective space. The proof
uses the congruences for the three tetrahedra, the decomposition argument
for tetrahedra with first weight one, and parity of the block heights.
The manuscript gives the passage from the fan to the toric variety and line bundle.
-/

/-!
Checked locally with Lean 4.24.0 and mathlib commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7,
and with Lean 4.36.0 and mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
-/

namespace CoprimeBlocks

variable {ι : Type*} [Fintype ι]

def weight (a x : ι → ℕ) : ℕ := ∑ i, a i * x i

theorem weight_zero (a : ι → ℕ) : weight a 0 = 0 := by
  simp [weight]

theorem weight_add (a x y : ι → ℕ) :
    weight a (x + y) = weight a x + weight a y := by
  simp [weight, mul_add, Finset.sum_add_distrib]

theorem weight_sum (a : ι → ℕ) (xs : List (ι → ℕ)) :
    weight a xs.sum = (xs.map (weight a)).sum := by
  induction xs with
  | nil => simp [weight_zero]
  | cons x xs ih => simp [weight_add, ih]

theorem weight_le (a : ι → ℕ) {x y : ι → ℕ} (h : ∀ i, x i ≤ y i) :
    weight a x ≤ weight a y :=
  Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (h i))

theorem weight_zero_iff (a : ι → ℕ) (ha : ∀ i, 0 < a i) (x : ι → ℕ) :
    weight a x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hi : a i * x i = 0 :=
      (Finset.sum_eq_zero_iff.mp h) i (by simp)
    exact (Nat.mul_eq_zero.mp hi).resolve_left (Nat.ne_of_gt (ha i))
  · rintro rfl
    exact weight_zero a

def IDP (a : ι → ℕ) (t : ℕ) : Prop :=
  ∀ (n : ℕ) (x : ι → ℕ), weight a x = n * t →
    ∃ xs : List (ι → ℕ), xs.length = n ∧ xs.sum = x ∧
      ∀ y ∈ xs, weight a y = t

def DegreeTwoHole (a : ι → ℕ) (t : ℕ) (h : ι → ℕ) : Prop :=
  weight a h = 2 * t ∧ ∀ z, (∀ i, z i ≤ h i) → weight a z ≠ t

theorem not_idp_of_hole {a : ι → ℕ} {t : ℕ} {h : ι → ℕ}
    (hh : DegreeTwoHole a t h) : ¬ IDP a t := by
  intro hidp
  obtain ⟨xs, hn, hs, hw⟩ := hidp 2 h hh.1
  cases xs with
  | nil => simp at hn
  | cons y ys =>
    apply hh.2 y
    · intro i
      rw [← hs, List.sum_cons, Pi.add_apply]
      exact Nat.le_add_right _ _
    · exact hw y (by simp)

section Charts

variable [DecidableEq ι]

/-- Use a zero coordinate in place of deleting an index from the type. -/
def erase (i : ι) (x : ι → ℕ) : ι → ℕ := fun j => if j = i then 0 else x j

def single (i : ι) (n : ℕ) : ι → ℕ := fun j => if j = i then n else 0

theorem weight_single (a : ι → ℕ) (i : ι) (n : ℕ) :
    weight a (single i n) = a i * n := by
  simp [weight, single, mul_ite]

omit [Fintype ι] in
theorem erase_add (i : ι) (x y : ι → ℕ) :
    erase i (x + y) = erase i x + erase i y := by
  funext j
  by_cases hj : j = i <;> simp [erase, hj]

omit [Fintype ι] in
theorem erase_sum (i : ι) (xs : List (ι → ℕ)) :
    erase i xs.sum = (xs.map (erase i)).sum := by
  induction xs with
  | nil => funext j; simp [erase]
  | cons x xs ih => simp [erase_add, ih]

omit [Fintype ι] in
theorem erase_self (i : ι) (x : ι → ℕ) (hx : x i = 0) :
    erase i x = x := by
  funext j
  by_cases hj : j = i <;> simp [erase, hj, hx]

omit [Fintype ι] in
theorem erase_single_add (i : ι) (x : ι → ℕ) (n : ℕ) :
    erase i (x + single i n) = erase i x := by
  funext j
  by_cases hj : j = i <;> simp [erase, single, hj]

theorem weight_erase_add (a : ι → ℕ) (i : ι) (x : ι → ℕ) :
    weight a (erase i x) + a i * x i = weight a x := by
  rw [← weight_single a i (x i), ← weight_add]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [erase, single, hj]

def ChartGenerated (a : ι → ℕ) (t : ℕ) : Prop :=
  ∀ (i : ι) (u : ι → ℕ), u i = 0 → a i ∣ weight a u →
    ∃ xs : List (ι → ℕ), (∀ x ∈ xs, weight a x = t) ∧ (xs.map (erase i)).sum = u

def LowGenerators (a : ι → ℕ) (D k : ℕ) : Prop :=
  ∀ x : ι → ℕ, D ∣ weight a x →
    ∃ xs : List (ι → ℕ), xs.sum = x ∧
      ∀ y ∈ xs, D ∣ weight a y ∧ weight a y ≤ k * D

private def pad (a : ι → ℕ) (t : ℕ) (i : ι) (x : ι → ℕ) : ι → ℕ :=
  erase i x + single i ((t - weight a (erase i x)) / a i)

private theorem erase_pad (a : ι → ℕ) (t : ℕ) (i : ι) (x : ι → ℕ) :
    erase i (pad a t i x) = erase i x := by
  rw [pad, erase_single_add]
  exact erase_self i _ (by simp [erase])

private theorem weight_pad (a : ι → ℕ) (t : ℕ) (i : ι) (x : ι → ℕ)
    (hti : a i ∣ t) (hxi : a i ∣ weight a x) (hxt : weight a x ≤ t) :
    weight a (pad a t i x) = t := by
  have he := weight_erase_add a i x
  have heq : weight a (erase i x) = weight a x - a i * x i := by omega
  have hei : a i ∣ weight a (erase i x) := by
    rw [heq]
    exact Nat.dvd_sub hxi (dvd_mul_right _ _)
  have hdiff := Nat.dvd_sub hti hei
  rw [pad, weight_add, weight_single, Nat.mul_div_cancel' hdiff]
  omega

/-- The projection and padding argument of the manuscript. -/
theorem chartGenerated_of_low {a : ι → ℕ} {D k : ℕ} (hD : 0 < D)
    (hdiv : ∀ i, a i ∣ D) (hlow : LowGenerators a D k) :
    ChartGenerated a (k * D) := by
  intro i u hui hu
  obtain ⟨q, hq⟩ := hdiv i
  obtain ⟨r, hr⟩ := hu
  have hqpos : 0 < q := by
    by_contra! hn
    have : q = 0 := by omega
    simp [this] at hq
    omega
  let c := (q - 1) * r + q
  have hc : r + c = q * (r + 1) := by
    have hh : (q - 1) + 1 = q := by omega
    dsimp [c]
    calc
      r + ((q - 1) * r + q) = ((q - 1) + 1) * r + q := by ring
      _ = q * (r + 1) := by rw [hh]; ring
  have hLift : D ∣ weight a (u + single i c) := by
    refine ⟨r + 1, ?_⟩
    rw [weight_add, weight_single, hr, ← mul_add, hc, hq, mul_assoc]
  obtain ⟨xs, hxs, hsmall⟩ := hlow _ hLift
  have hti : a i ∣ k * D := dvd_mul_of_dvd_right (hdiv i) k
  refine ⟨xs.map (pad a (k * D) i), ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact weight_pad a _ i y hti (dvd_trans (hdiv i) (hsmall y hy).1) (hsmall y hy).2
  · rw [List.map_map]
    have hf : (erase i ∘ pad a (k * D) i) = erase i := by
      funext x
      exact erase_pad a _ i x
    rw [hf, ← erase_sum, hxs, erase_single_add, erase_self i u hui]

/-- Well-formedness for weighted projective space, expressed over the weights. -/
def WellFormed (a : ι → ℕ) : Prop :=
  ∀ i, (Finset.univ.erase i).gcd a = 1

end Charts

omit [Fintype ι] in
theorem add_sub_eq {x y : ι → ℕ} (h : ∀ i, y i ≤ x i) :
    x - y + y = x := by
  funext i
  exact Nat.sub_add_cancel (h i)

theorem weight_sub {a x y : ι → ℕ} (h : ∀ i, y i ≤ x i) :
    weight a (x - y) + weight a y = weight a x := by
  rw [← weight_add, add_sub_eq h]

section FourWeights

private theorem four_no_unit {b : Fin 4 → ℕ} {d : ℕ}
    (hb : ∀ i, 0 < b i) (hdiv : ∀ i, b i ∣ d) (hb0 : b 0 = 1)
    (x : Fin 4 → ℕ) (hx : d ∣ weight b x)
    (hno : ¬ ∃ y : Fin 4 → ℕ, (∀ i, y i ≤ x i) ∧ weight b y = d) :
    weight b x = 0 ∨ weight b x = 2 * d := by
  have hcap (i : Fin 4) : b i * x i < d := by
    have hlt : x i < d / b i := by
      by_contra! hge
      apply hno
      refine ⟨single i (d / b i), ?_, ?_⟩
      · intro j
        by_cases hj : j = i <;> simp [single, hj, hge]
      · rw [weight_single, Nat.mul_div_cancel' (hdiv i)]
    calc
      b i * x i < b i * (d / b i) := Nat.mul_lt_mul_of_pos_left hlt (hb i)
      _ = d := Nat.mul_div_cancel' (hdiv i)
  have h0 := hcap 0
  have h1 := hcap 1
  have h2 := hcap 2
  have h3 := hcap 3
  have hsum : weight b x = b 0 * x 0 + b 1 * x 1 + b 2 * x 2 + b 3 * x 3 :=
    Fin.sum_univ_four _
  have htot : weight b x < 4 * d := by omega
  obtain ⟨n, hn⟩ := hx
  have hlt : n < 4 := by
    by_contra! hge
    have hh := Nat.mul_le_mul_left d hge
    rw [← hn, mul_comm d 4] at hh
    omega
  interval_cases n
  · exact Or.inl (by simpa using hn)
  · exact False.elim (hno ⟨x, fun _ => le_rfl, by simpa using hn⟩)
  · exact Or.inr (by simpa [mul_comm] using hn)
  · exfalso
    apply hno
    let y := single (0 : Fin 4) (d - b 1 * x 1) + single (1 : Fin 4) (x 1)
    refine ⟨y, ?_, ?_⟩
    · have hfill : d - b 1 * x 1 ≤ x 0 := by
        rw [hb0, one_mul] at hsum
        omega
      intro i
      fin_cases i <;> simp [y, single, hfill]
    · rw [weight_add, weight_single, weight_single, hb0, one_mul]
      omega

/-- If a four-variable block contains a weight one, remove degree-one
    points greedily. The remaining point is zero or of degree two. -/
theorem four_decompose {b : Fin 4 → ℕ} {d : ℕ} (hd : 0 < d)
    (hb : ∀ i, 0 < b i) (hdiv : ∀ i, b i ∣ d) (hb0 : b 0 = 1)
    (x : Fin 4 → ℕ) (hx : d ∣ weight b x) :
    ∃ ones twos : List (Fin 4 → ℕ),
      ones.sum + twos.sum = x ∧ twos.length ≤ 1 ∧
      (∀ y ∈ ones, weight b y = d) ∧ (∀ y ∈ twos, weight b y = 2 * d) := by
  generalize hn : weight b x = n
  induction n using Nat.strong_induction_on generalizing x
  next n ih =>
    by_cases h : ∃ y : Fin 4 → ℕ, (∀ i, y i ≤ x i) ∧ weight b y = d
    · obtain ⟨y, hy, hwy⟩ := h
      let r := x - y
      have hwr : weight b r + d = n := by
        simpa [r, hwy, hn] using weight_sub (a := b) hy
      have hlt : weight b r < n := by omega
      have heq : weight b r = weight b x - d := by omega
      obtain ⟨ones, twos, he, hlen, hone, htwo⟩ :=
        ih (weight b r) hlt r (heq ▸ Nat.dvd_sub hx (dvd_refl d)) rfl
      refine ⟨y :: ones, twos, ?_, hlen, ?_, htwo⟩
      · rw [List.sum_cons, add_assoc, he, add_comm y r]
        exact add_sub_eq hy
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hwy
        · exact hone z hz
    · rcases four_no_unit hb hdiv hb0 x hx h with hz | htwo
      · have he := (weight_zero_iff b hb x).mp hz
        subst x
        exact ⟨[], [], by simp, by simp, by simp, by simp⟩
      · exact ⟨[], [x], by simp, by simp, by simp, by simpa using htwo⟩

end FourWeights

section FactoredWeights

def tetrahedronWeights (p q r : ℕ) : Fin 4 → ℕ :=
  ![1, q * r, p * r, p * q]

private theorem factored_weight (p q r : ℕ) (u : Fin 4 → ℕ) :
    weight (tetrahedronWeights p q r) u =
      u 0 + q * r * u 1 + p * r * u 2 + p * q * u 3 := by
  simp [weight, tetrahedronWeights, Fin.sum_univ_four,
    Matrix.cons_val_two, Matrix.cons_val_three]

private theorem block_congruences {p q r : ℕ} {u : Fin 4 → ℕ}
    (hu : p * q * r ∣ weight (tetrahedronWeights p q r) u) :
    (p ∣ u 0 + q * r * u 1) ∧
      (q ∣ u 0 + p * r * u 2) ∧ (r ∣ u 0 + p * q * u 3) := by
  rw [factored_weight] at hu
  have hp : p ∣ p * q * r := dvd_mul_of_dvd_left (dvd_mul_right p q) r
  have hq : q ∣ p * q * r := dvd_mul_of_dvd_left (dvd_mul_left q p) r
  have hr : r ∣ p * q * r := dvd_mul_left r (p * q)
  have hp₂ : p ∣ p * r * u 2 := dvd_mul_of_dvd_left (dvd_mul_right p r) _
  have hp₃ : p ∣ p * q * u 3 := dvd_mul_of_dvd_left (dvd_mul_right p q) _
  have hq₁ : q ∣ q * r * u 1 := dvd_mul_of_dvd_left (dvd_mul_right q r) _
  have hq₃ : q ∣ p * q * u 3 := dvd_mul_of_dvd_left (dvd_mul_left q p) _
  have hr₁ : r ∣ q * r * u 1 := dvd_mul_of_dvd_left (dvd_mul_left r q) _
  have hr₂ : r ∣ p * r * u 2 := dvd_mul_of_dvd_left (dvd_mul_left r p) _
  refine ⟨?_, ?_, ?_⟩
  · apply (Nat.dvd_add_iff_left (dvd_add hp₂ hp₃)).mpr
    simpa only [add_assoc] using dvd_trans hp hu
  · apply (Nat.dvd_add_iff_left (dvd_add hq₁ hq₃)).mpr
    simpa only [add_assoc, add_comm, add_left_comm] using dvd_trans hq hu
  · apply (Nat.dvd_add_iff_left (dvd_add hr₁ hr₂)).mpr
    simpa only [add_assoc, add_comm, add_left_comm] using dvd_trans hr hu

private theorem residue_eq_of_dvd {m c e u v : ℕ} (hc : m.Coprime c)
    (hu : u < m) (hv : v < m) (hdu : m ∣ e + c * u) (hdv : m ∣ e + c * v) :
    u = v := by
  have he : e + c * u ≡ e + c * v [MOD m] :=
    (Nat.modEq_zero_iff_dvd.mpr hdu).trans (Nat.modEq_zero_iff_dvd.mpr hdv).symm
  have hm : u ≡ v [MOD m] :=
    Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' e he)
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using hm

/-- The first coordinate fixes the other three by reduction modulo p, q and r. -/
theorem block_hole_of_factors {p q r : ℕ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) (hd : 0 < p * q * r)
    (h : Fin 4 → ℕ) (hh : weight (tetrahedronWeights p q r) h = 2 * (p * q * r))
    (hh₀ : h 0 = 1) (hh₁ : h 1 < p) (hh₂ : h 2 < q) (hh₃ : h 3 < r) :
    DegreeTwoHole (tetrahedronWeights p q r) (p * q * r) h := by
  refine ⟨hh, ?_⟩
  intro u hle hw
  have hdu : p * q * r ∣ weight (tetrahedronWeights p q r) u := hw ▸ dvd_rfl
  obtain ⟨hu₁, hu₂, hu₃⟩ := block_congruences hdu
  have same (v : Fin 4 → ℕ) (hv₀ : u 0 = v 0)
      (hv₁ : v 1 < p) (hv₂ : v 2 < q) (hv₃ : v 3 < r)
      (hdv : p * q * r ∣ weight (tetrahedronWeights p q r) v) : u = v := by
    obtain ⟨hdv₁, hdv₂, hdv₃⟩ := block_congruences hdv
    rw [← hv₀] at hdv₁ hdv₂ hdv₃
    have he₁ := residue_eq_of_dvd (hpq.mul_right hpr) (lt_of_le_of_lt (hle 1) hh₁)
      hv₁ hu₁ hdv₁
    have he₂ := residue_eq_of_dvd (hpq.symm.mul_right hqr) (lt_of_le_of_lt (hle 2) hh₂)
      hv₂ hu₂ hdv₂
    have he₃ := residue_eq_of_dvd (hpr.symm.mul_right hqr.symm) (lt_of_le_of_lt (hle 3) hh₃)
      hv₃ hu₃ hdv₃
    funext i
    fin_cases i
    · exact hv₀
    · exact he₁
    · exact he₂
    · exact he₃
  have hu₀ : u 0 = 0 ∨ u 0 = 1 := by
    have hb := hle 0
    omega
  rcases hu₀ with hzero | hone
  · have he := same 0 hzero (Nat.zero_lt_of_lt hh₁) (Nat.zero_lt_of_lt hh₂)
      (Nat.zero_lt_of_lt hh₃) (by simp [weight_zero])
    rw [he, weight_zero] at hw
    omega
  · have he := same h (hone.trans hh₀.symm) hh₁ hh₂ hh₃ (by rw [hh]; exact dvd_mul_left _ _)
    rw [he, hh] at hw
    omega

end FactoredWeights

section Blocks

variable {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β]

def scaled (b : β → γ → ℕ) (c : β → ℕ) (i : β × γ) : ℕ :=
  c i.1 * b i.1 i.2

def part (x : β × γ → ℕ) (j : β) : γ → ℕ := fun i => x (j, i)

def embedBlock (j : β) (x : γ → ℕ) : β × γ → ℕ :=
  fun i => if i.1 = j then x i.2 else 0

omit [DecidableEq β] in
theorem weight_scaled (b : β → γ → ℕ) (c : β → ℕ) (x : β × γ → ℕ) :
    weight (scaled b c) x = ∑ j, c j * weight (b j) (part x j) := by
  simp [weight, Fintype.sum_prod_type, scaled, part, Finset.mul_sum, mul_assoc]

theorem weight_embedBlock (b : β → γ → ℕ) (c : β → ℕ) (j : β) (x : γ → ℕ) :
    weight (scaled b c) (embedBlock j x) = c j * weight (b j) x := by
  rw [weight_scaled, Finset.sum_eq_single j]
  · have he : part (embedBlock j x) j = x := by
      funext i
      simp [part, embedBlock]
    rw [he]
  · intro l _ hl
    simp [part, embedBlock, hl, weight]
  · simp

/-- Reducing the scaled weight modulo a single block modulus. -/
theorem dvd_part {b : β → γ → ℕ} {c d : β → ℕ} {D : ℕ}
    (hD : ∀ j, d j ∣ D) (hcop : ∀ j, (d j).Coprime (c j))
    (hcross : ∀ j l, l ≠ j → d j ∣ c l)
    {x : β × γ → ℕ} (hx : D ∣ weight (scaled b c) x) (j : β) :
    d j ∣ weight (b j) (part x j) := by
  have hwhole := dvd_trans (hD j) hx
  rw [weight_scaled, ← Finset.sum_erase_add
    (Finset.univ : Finset β) (fun l => c l * weight (b l) (part x l))
    (Finset.mem_univ j)] at hwhole
  have hrest : d j ∣ ∑ l ∈ Finset.univ.erase j, c l * weight (b l) (part x l) :=
    Finset.dvd_sum (fun l hl => dvd_mul_of_dvd_left
      (hcross j l (Finset.mem_erase.mp hl).1) _)
  exact (hcop j).dvd_mul_left.mp ((Nat.dvd_add_iff_right hrest).mpr hwhole)

omit [DecidableEq β] in
/-- Explicit CRT converse, including additivity of the block degrees. -/
theorem degree_scaled {b : β → γ → ℕ} {c d : β → ℕ} {D : ℕ}
    (hc : ∀ j, c j * d j = D) (x : β × γ → ℕ) (deg : β → ℕ)
    (hx : ∀ j, weight (b j) (part x j) = d j * deg j) :
    weight (scaled b c) x = D * ∑ j, deg j := by
  rw [weight_scaled, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hx, ← mul_assoc, hc]

omit [Fintype β] [Fintype γ] in
private theorem sum_embedBlock (j : β) (xs : List (γ → ℕ)) :
    (xs.map (embedBlock j)).sum = embedBlock j xs.sum := by
  induction xs with
  | nil => funext i; simp [embedBlock]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    funext i
    by_cases hi : i.1 = j <;> simp [embedBlock, hi]

omit [Fintype γ] in
private theorem sum_embed_part (x : β × γ → ℕ) :
    (∑ j, embedBlock j (part x j)) = x := by
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i.1]
  · simp [part, embedBlock]
  · intro j _ hj
    simp [embedBlock, Ne.symm hj]
  · simp

omit [Fintype β] [Fintype γ] in
private theorem collect_lists {α : Type*} [AddCommMonoid α] (ls : β → List α)
    (s : Finset β) :
    ∃ xs : List α, xs.sum = ∑ j ∈ s, (ls j).sum ∧
      xs.length = ∑ j ∈ s, (ls j).length ∧
      ∀ x ∈ xs, ∃ j ∈ s, x ∈ ls j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨xs, hsum, hlen, hmem⟩ := ih
    refine ⟨ls j ++ xs, by simp [hsum, hj], by simp [hlen, hj], ?_⟩
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact ⟨j, Finset.mem_insert_self _ _, hy⟩
    · obtain ⟨l, hl, hy⟩ := hmem y hy
      exact ⟨l, Finset.mem_insert_of_mem hl, hy⟩

private theorem degree_scaled_eq_zero_off {b : β → γ → ℕ} {c d : β → ℕ} {D : ℕ}
    (hc : ∀ j, c j * d j = D) (x : β × γ → ℕ) (s : Finset β)
    (hx : ∀ j, weight (b j) (part x j) = d j * (if j ∈ s then 2 else 0)) :
    weight (scaled b c) x = 2 * (s.card * D) := by
  have hsum : (∑ j : β, if j ∈ s then 2 else 0) = s.card * 2 := by
    calc
      (∑ j : β, if j ∈ s then 2 else 0) = ∑ j ∈ s, (if j ∈ s then 2 else 0) := by
        apply Eq.symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        simp [hj]
      _ = ∑ _j ∈ s, (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact if_pos hj
      _ = s.card * 2 := by simp
  rw [degree_scaled hc x _ hx, hsum]
  ring

theorem hole_of_blocks {b : β → γ → ℕ} {c d : β → ℕ} {D : ℕ}
    (hd : ∀ j, 0 < d j) (hD : 0 < D) (hDdiv : ∀ j, d j ∣ D)
    (hcop : ∀ j, (d j).Coprime (c j)) (hcross : ∀ j l, l ≠ j → d j ∣ c l)
    (hc : ∀ j, c j * d j = D) (h : β → γ → ℕ)
    (hbub : ∀ j, DegreeTwoHole (b j) (d j) (h j))
    (s : Finset β) (hodd : s.card % 2 = 1) :
    DegreeTwoHole (scaled b c) (s.card * D)
      (fun i => if i.1 ∈ s then h i.1 i.2 else 0) := by
  let H : β × γ → ℕ := fun i => if i.1 ∈ s then h i.1 i.2 else 0
  change DegreeTwoHole (scaled b c) (s.card * D) H
  constructor
  · apply degree_scaled_eq_zero_off hc H s
    intro j
    by_cases hj : j ∈ s
    · have hp : part H j = h j := by funext l; simp [part, H, hj]
      rw [hp, (hbub j).1, if_pos hj, mul_comm]
    · have hp : part H j = 0 := by funext l; simp [part, H, hj]
      rw [hp, weight_zero, if_neg hj, mul_zero]
  · intro z hle hw
    have hglobal : D ∣ weight (scaled b c) z := by rw [hw]; exact dvd_mul_left _ _
    have hver (j : β) := dvd_part hDdiv hcop hcross hglobal j
    choose deg hdeg using hver
    have heven (j : β) : 2 ∣ deg j := by
      by_cases hj : j ∈ s
      · have hz : ∀ l, part z j l ≤ h j l := by
          intro l
          simpa [part, H, hj] using hle (j, l)
        have hbound := weight_le (b j) hz
        rw [hdeg j, (hbub j).1, mul_comm 2 (d j)] at hbound
        have hle2 := Nat.le_of_mul_le_mul_left hbound (hd j)
        have hne1 : deg j ≠ 1 := by
          intro hj1
          apply (hbub j).2 (part z j) hz
          simp [hdeg j, hj1]
        have hcases : deg j = 0 ∨ deg j = 2 := by omega
        rcases hcases with h0 | h2
        · simp [h0]
        · simp [h2]
      · have hz : part z j = 0 := by
          funext l
          have hl := hle (j, l)
          simpa [part, H, hj] using hl
        have hzero : d j * deg j = 0 := by rw [← hdeg j, hz, weight_zero]
        have hj0 := (Nat.mul_eq_zero.mp hzero).resolve_left (Nat.ne_of_gt (hd j))
        simp [hj0]
    have htotal : (∑ j, deg j) = s.card := by
      apply Nat.mul_left_cancel hD
      rw [← degree_scaled hc z deg hdeg, hw, mul_comm]
    have hev : 2 ∣ s.card := htotal ▸ Finset.dvd_sum (fun j _ => heven j)
    omega

end Blocks

section FourBlocks

variable {β : Type*} [Fintype β] [DecidableEq β]

theorem decompose_scaled {b : β → Fin 4 → ℕ} {c d : β → ℕ} {D : ℕ}
    (hd : ∀ j, 0 < d j) (hDdiv : ∀ j, d j ∣ D)
    (hcop : ∀ j, (d j).Coprime (c j)) (hcross : ∀ j l, l ≠ j → d j ∣ c l)
    (hc : ∀ j, c j * d j = D)
    (hb : ∀ j l, 0 < b j l) (hbdiv : ∀ j l, b j l ∣ d j) (hb0 : ∀ j, b j 0 = 1)
    (x : β × Fin 4 → ℕ) (hx : D ∣ weight (scaled b c) x) :
    ∃ ones twos : List (β × Fin 4 → ℕ),
      ones.sum + twos.sum = x ∧ twos.length ≤ Fintype.card β ∧
      (∀ y ∈ ones, weight (scaled b c) y = D) ∧
      (∀ y ∈ twos, weight (scaled b c) y = 2 * D) := by
  have hparts (j : β) := four_decompose (hd j) (hb j) (hbdiv j) (hb0 j) (part x j)
    (dvd_part hDdiv hcop hcross hx j)
  choose ones twos hsum hlen hone htwo using hparts
  obtain ⟨v₁, hv₁, _, hm₁⟩ :=
    collect_lists (fun j => (ones j).map (embedBlock j)) Finset.univ
  obtain ⟨v₂, hv₂, hl₂, hm₂⟩ :=
    collect_lists (fun j => (twos j).map (embedBlock j)) Finset.univ
  refine ⟨v₁, v₂, ?_, ?_, ?_, ?_⟩
  · simp only [hv₁, hv₂, sum_embedBlock, ← Finset.sum_add_distrib]
    rw [← sum_embed_part x]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hsum j]
    funext i
    by_cases hi : i.1 = j <;> simp [embedBlock, hi]
  · rw [hl₂]
    simp only [List.length_map]
    calc
      (∑ j, (twos j).length) ≤ ∑ _ : β, 1 := Finset.sum_le_sum (fun j _ => hlen j)
      _ = Fintype.card β := by simp
  · intro y hy
    obtain ⟨j, _, hmem⟩ := hm₁ y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hmem
    rw [weight_embedBlock, hone j z hz, hc j]
  · intro y hy
    obtain ⟨j, _, hmem⟩ := hm₂ y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hmem
    rw [weight_embedBlock, htwo j z hz, mul_left_comm, hc j]

end FourBlocks

theorem low_of_decomposition {a : ι → ℕ} {D k : ℕ} (hk : 2 ≤ k)
    (h : ∀ x : ι → ℕ, D ∣ weight a x →
      ∃ ones twos : List (ι → ℕ), ones.sum + twos.sum = x ∧
        (∀ y ∈ ones, weight a y = D) ∧ (∀ y ∈ twos, weight a y = 2 * D)) :
    LowGenerators a D k := by
  intro x hx
  obtain ⟨ones, twos, he, hone, htwo⟩ := h x hx
  refine ⟨ones ++ twos, by rwa [List.sum_append], ?_⟩
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · rw [hone y hy]
    exact ⟨dvd_refl D, by
      simpa using Nat.mul_le_mul_right D (show 1 ≤ k by omega)⟩
  · rw [htwo y hy]
    exact ⟨dvd_mul_left _ _, Nat.mul_le_mul_right D hk⟩

section FanLattice

variable [DecidableEq ι]

def intDot (a x : ι → ℤ) : ℤ := ∑ i, a i * x i

def intWeights (a : ι → ℕ) : ι → ℤ := fun i => a i

omit [Fintype ι] in
private def basisAt (i : ι) (n : ℤ) : ι → ℤ :=
  fun j => if j = i then n else 0

private theorem intDot_basis (a : ι → ℤ) (i : ι) (n : ℤ) :
    intDot a (basisAt i n) = a i * n := by
  simp [intDot, basisAt, mul_ite]

omit [DecidableEq ι] in
private theorem intDot_smul (a x : ι → ℤ) (n : ℤ) :
    intDot a (fun i => n * x i) = n * intDot a x := by
  rw [intDot, intDot, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [DecidableEq ι] in
private theorem intDot_smul_left (a x : ι → ℤ) (n : ℤ) :
    intDot (fun i => n * a i) x = n * intDot a x := by
  rw [intDot, intDot, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [DecidableEq ι] in
private theorem intDot_submul (a x v : ι → ℤ) (n : ℤ) :
    intDot a (fun i => x i - n * v i) = intDot a x - n * intDot a v := by
  rw [← intDot_smul a v n]
  simp [intDot, mul_sub, Finset.sum_sub_distrib]

omit [DecidableEq ι] in
private theorem intDot_add (a x y : ι → ℤ) :
    intDot a (x + y) = intDot a x + intDot a y := by
  simp [intDot, mul_add, Finset.sum_add_distrib]

private theorem gcd_bezout (a : ι → ℕ) (s : Finset ι) :
    ∃ z : ι → ℤ, (∀ i, i ∉ s → z i = 0) ∧
      intDot (intWeights a) z = ((s.gcd a : ℕ) : ℤ) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp [intDot]⟩
  | @insert i s hi ih =>
    obtain ⟨z, hsupport, hz⟩ := ih
    let u := Nat.gcdA (a i) (s.gcd a)
    let v := Nat.gcdB (a i) (s.gcd a)
    refine ⟨basisAt i u + (fun j => v * z j), ?_, ?_⟩
    · intro j hj
      have hji : j ≠ i := fun e => hj (e ▸ Finset.mem_insert_self i s)
      have hjs : j ∉ s := fun hj' => hj (Finset.mem_insert_of_mem hj')
      simp [basisAt, hji, hsupport j hjs]
    · rw [intDot_add, intDot_basis, intDot_smul, hz, Finset.gcd_insert]
      show (a i : ℤ) * u + v * ((s.gcd a : ℕ) : ℤ) = (Nat.gcd (a i) (s.gcd a) : ℤ)
      rw [mul_comm v]
      exact (Nat.gcd_eq_gcd_ab (a i) (s.gcd a)).symm

omit [DecidableEq ι] in
private def dotHom (a : ι → ℤ) : (ι → ℤ) →+ ℤ where
  toFun := intDot a
  map_zero' := by simp [intDot]
  map_add' := intDot_add a

/-- The difference lattice of the height slice. -/
def CharacterLattice (a : ι → ℕ) : AddSubgroup (ι → ℤ) :=
  (dotHom (intWeights a)).ker

/-- The integer dual of the difference lattice. -/
abbrev NormalLattice (a : ι → ℕ) := CharacterLattice a →+ ℤ

/-- Coefficients of an integral combination of the coordinate facet normals. -/
def normalCombination (a : ι → ℕ) (coeff : ι → ℤ) : NormalLattice a :=
  (dotHom coeff).comp (CharacterLattice a).subtype

omit [DecidableEq ι] in
private theorem lattice_weight_zero (a : ι → ℕ) (x : CharacterLattice a) :
    intDot (intWeights a) x.1 = 0 :=
  x.2

omit [DecidableEq ι] in
private def latticeProjection (a : ι → ℕ) (v : ι → ℤ)
    (hv : intDot (intWeights a) v = 1) : (ι → ℤ) →+ CharacterLattice a where
  toFun x := ⟨fun i => x i - intDot (intWeights a) x * v i, by
    change intDot (intWeights a) (fun i => x i - intDot (intWeights a) x * v i) = 0
    rw [intDot_submul, hv, mul_one, sub_self]⟩
  map_zero' := by
    apply Subtype.ext
    funext i
    change 0 - intDot (intWeights a) 0 * v i = 0
    simp [intDot]
  map_add' x y := by
    apply Subtype.ext
    funext i
    change (x + y) i - intDot (intWeights a) (x + y) * v i =
      (x i - intDot (intWeights a) x * v i) + (y i - intDot (intWeights a) y * v i)
    rw [intDot_add]
    simp only [Pi.add_apply]
    ring

private theorem hom_eq_intDot (f : (ι → ℤ) →+ ℤ) (x : ι → ℤ) :
    f x = intDot (fun i => f (basisAt i 1)) x := by
  have hsum : (∑ i, x i • basisAt i 1) = x := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [basisAt, Pi.smul_apply]
    · intro i _ hji
      simp [basisAt, Pi.smul_apply, Ne.symm hji]
    · simp
  calc
    f x = f (∑ i, x i • basisAt i 1) := by rw [hsum]
    _ = intDot (fun i => f (basisAt i 1)) x := by
      rw [map_sum, intDot]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul, zsmul_eq_mul, mul_comm]
      simp

/-- The integral normal fan presentation of a genuine weighted projective space.
    Coordinate facet normals are primitive, generate the full normal lattice,
    and have exactly the relations generated by the weight vector. The
    maximal cones of the simplex omit one facet normal apiece. -/
structure WPSFanPresentation (a : ι → ℕ) : Prop where
  primitive : ∀ i, ∃ x : CharacterLattice a, x.1 i = 1
  generates : ∀ f : NormalLattice a, ∃ coeff, normalCombination a coeff = f
  relations : ∀ coeff, normalCombination a coeff = 0 ↔
    ∃ n : ℤ, coeff = fun i => n * (a i : ℤ)

theorem wpsFan_of_wellFormed [Nonempty ι] {a : ι → ℕ} (h : WellFormed a) :
    WPSFanPresentation a := by
  have haux (i : ι) : ∃ v : ι → ℤ, v i = 0 ∧ intDot (intWeights a) v = 1 := by
    obtain ⟨v, hsupport, he⟩ := gcd_bezout a (Finset.univ.erase i)
    exact ⟨v, hsupport i (by simp), by simpa [h i] using he⟩
  let i : ι := Classical.choice ‹Nonempty ι›
  obtain ⟨v, _, hv⟩ := haux i
  refine ⟨?_, ?_, ?_⟩
  · intro j
    obtain ⟨u, huj, hu⟩ := haux j
    let x := latticeProjection a u hu (basisAt j 1)
    refine ⟨x, ?_⟩
    change basisAt j 1 j - intDot (intWeights a) (basisAt j 1) * u j = 1
    simp [basisAt, huj]
  · intro f
    let projection := latticeProjection a v hv
    let extended := f.comp projection
    refine ⟨fun j => extended (basisAt j 1), ?_⟩
    ext x
    have hx : projection x.1 = x := by
      apply Subtype.ext
      funext j
      change x.1 j - intDot (intWeights a) x.1 * v j = x.1 j
      rw [lattice_weight_zero a x, zero_mul, sub_zero]
    change intDot (fun j => extended (basisAt j 1)) x.1 = f x
    rw [← hom_eq_intDot extended x.1]
    change f (projection x.1) = f x
    rw [hx]
  · intro coeff
    constructor
    · intro hzero
      refine ⟨intDot coeff v, ?_⟩
      funext j
      let x := latticeProjection a v hv (basisAt j 1)
      have he := congrArg (fun f : NormalLattice a => f x) hzero
      change intDot coeff (fun l => basisAt j 1 l -
        intDot (intWeights a) (basisAt j 1) * v l) = 0 at he
      rw [intDot_submul, intDot_basis, intDot_basis, mul_one, mul_one] at he
      simpa only [intWeights, mul_comm] using (sub_eq_zero.mp he)
    · rintro ⟨n, rfl⟩
      ext x
      change intDot (fun j => n * (a j : ℤ)) x.1 = 0
      rw [intDot_smul_left]
      change n * intDot (intWeights a) x.1 = 0
      rw [lattice_weight_zero a x, mul_zero]

/-- The primitive coordinate facet normal in the integer dual lattice. -/
def facetNormal (a : ι → ℕ) (i : ι) : NormalLattice a :=
  normalCombination a (basisAt i 1)

theorem facetNormal_apply (a : ι → ℕ) (i : ι) (x : CharacterLattice a) :
    facetNormal a i x = x.1 i := by
  change intDot (basisAt i 1) x.1 = x.1 i
  simp [intDot, basisAt, ite_mul]

theorem omitted_normal_not_generated {a : ι → ℕ}
    (fan : WPSFanPresentation a) (i : ι) (hi : 1 < a i) :
    ¬ ∃ coeff : ι → ℤ, coeff i = 0 ∧ normalCombination a coeff = facetNormal a i := by
  rintro ⟨coeff, hcoeff, he⟩
  have hrel : normalCombination a (basisAt i 1 - coeff) = 0 := by
    ext x
    have hx := congrArg (fun f : NormalLattice a => f x) he
    change intDot coeff x.1 = intDot (basisAt i 1) x.1 at hx
    change intDot (basisAt i 1 - coeff) x.1 = 0
    simpa [intDot, sub_mul, Finset.sum_sub_distrib] using (sub_eq_zero.mpr hx.symm)
  obtain ⟨n, hn⟩ := (fan.relations _).mp hrel
  have hi' := congrFun hn i
  change basisAt i 1 i - coeff i = n * (a i : ℤ) at hi'
  simp [basisAt, hcoeff] at hi'
  have habs := congrArg Int.natAbs hi'
  have hd : a i ∣ 1 :=
    ⟨n.natAbs, by simpa [Int.natAbs_mul, mul_comm] using habs⟩
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd Nat.zero_lt_one hd)) hi

end FanLattice

/-- A coordinate-intercept simplex in its ambient integral height slice.
    The intercept in coordinate i is height / weights i. -/
structure WeightedSimplex (ι : Type*) where
  weights : ι → ℕ
  height : ℕ
  positiveWeights : ∀ i, 0 < weights i
  positiveHeight : 0 < height
  integralVertices : ∀ i, weights i ∣ height

namespace WeightedSimplex

variable [DecidableEq ι]

def VeryAmple (P : WeightedSimplex ι) : Prop :=
  ChartGenerated P.weights P.height

def IDP (P : WeightedSimplex ι) : Prop :=
  CoprimeBlocks.IDP P.weights P.height

/-- Correspondence at the level of the integral normal fan. The passage
    from a fan to its toric scheme is the standard toric dictionary. -/
def CorrespondsToWPS (P : WeightedSimplex ι) : Prop :=
  WPSFanPresentation P.weights

end WeightedSimplex

section Example

abbrev Index := Fin 3 × Fin 4

def p : Fin 3 → ℕ := ![2, 7, 13]

def q : Fin 3 → ℕ := ![3, 11, 17]

def r : Fin 3 → ℕ := ![5, 19, 23]

def d (j : Fin 3) : ℕ := p j * q j * r j

def b (j : Fin 3) : Fin 4 → ℕ := tetrahedronWeights (p j) (q j) (r j)

def h : Fin 3 → Fin 4 → ℕ :=
  ![![1, 1, 2, 4], ![1, 1, 10, 18], ![1, 12, 5, 18]]

def D : ℕ := d 0 * d 1 * d 2

def c (j : Fin 3) : ℕ := D / d j

def a : Index → ℕ := scaled b c

theorem d_pos : ∀ j, 0 < d j := by decide
theorem D_pos : 0 < D := by decide
theorem d_dvd_D : ∀ j, d j ∣ D := by decide
theorem d_coprime : ∀ j, (d j).Coprime (c j) := by decide
theorem d_cross : ∀ j l, l ≠ j → d j ∣ c l := by decide
theorem c_mul_d : ∀ j, c j * d j = D := by decide
theorem b_pos : ∀ j l, 0 < b j l := by decide
theorem b_dvd_d : ∀ j l, b j l ∣ d j := by decide
theorem b_first : ∀ j, b j 0 = 1 := by decide

theorem a_gt_one : ∀ i, 1 < a i := by
  have hgt : ∀ j l, 1 < a (j, l) := by decide
  rintro ⟨j, l⟩
  exact hgt j l

theorem a_dvd_D : ∀ i, a i ∣ D := by
  rintro ⟨j, l⟩
  change c j * b j l ∣ D
  rw [← c_mul_d j]
  exact Nat.mul_dvd_mul_left _ (b_dvd_d j l)

theorem a_wellFormed : WellFormed a := by
  have hg : ∀ (j : Fin 3) (l : Fin 4), (Finset.univ.erase (j, l)).gcd a = 1 := by decide
  rintro ⟨j, l⟩
  exact hg j l

theorem a_lcm : Finset.univ.lcm a = D := by decide

theorem block_hole (j : Fin 3) : DegreeTwoHole (b j) (d j) (h j) := by
  have hpq : ∀ j, (p j).Coprime (q j) := by decide
  have hpr : ∀ j, (p j).Coprime (r j) := by decide
  have hqr : ∀ j, (q j).Coprime (r j) := by decide
  have hw : ∀ j, weight (b j) (h j) = 2 * d j := by decide
  have hh₀ : ∀ j, h j 0 = 1 := by decide
  have hh₁ : ∀ j, h j 1 < p j := by decide
  have hh₂ : ∀ j, h j 2 < q j := by decide
  have hh₃ : ∀ j, h j 3 < r j := by decide
  exact block_hole_of_factors (hpq j) (hpr j) (hqr j) (d_pos j)
    (h j) (hw j) (hh₀ j) (hh₁ j) (hh₂ j) (hh₃ j)

theorem example_decomposition (x : Index → ℕ) (hx : D ∣ weight a x) :
    ∃ ones twos : List (Index → ℕ),
      ones.sum + twos.sum = x ∧ twos.length ≤ 3 ∧
      (∀ y ∈ ones, weight a y = D) ∧ (∀ y ∈ twos, weight a y = 2 * D) :=
  decompose_scaled d_pos d_dvd_D d_coprime d_cross c_mul_d
    b_pos b_dvd_d b_first x hx

theorem example_charts (k : ℕ) (hk : 2 ≤ k) : ChartGenerated a (k * D) := by
  apply chartGenerated_of_low D_pos a_dvd_D
  apply low_of_decomposition hk
  intro x hx
  obtain ⟨ones, twos, hsum, _, h₁, h₂⟩ := example_decomposition x hx
  exact ⟨ones, twos, hsum, h₁, h₂⟩

theorem explicit_hole : DegreeTwoHole a (3 * D) (fun i => h i.1 i.2) := by
  simpa [a] using
    hole_of_blocks d_pos D_pos d_dvd_D d_coprime d_cross c_mul_d h block_hole
      (Finset.univ : Finset (Fin 3)) (by decide)

theorem arithmetic_certificate :
    WellFormed a ∧ Finset.univ.lcm a = D ∧ (∀ i, 1 < a i) ∧
      (∀ i, a i ∣ 669278610) ∧ ChartGenerated a 669278610 ∧ ¬ IDP a 669278610 := by
  change WellFormed a ∧ Finset.univ.lcm a = D ∧ (∀ i, 1 < a i) ∧
      (∀ i, a i ∣ 3 * D) ∧ ChartGenerated a (3 * D) ∧ ¬ IDP a (3 * D)
  exact ⟨a_wellFormed, a_lcm, a_gt_one,
    fun i => dvd_mul_of_dvd_right (a_dvd_D i) 3,
    example_charts 3 (by decide), not_idp_of_hole explicit_hole⟩

/-- The simplex in the paper, with its positive integral coordinate intercepts. -/
def P : WeightedSimplex Index where
  weights := a
  height := 3 * D
  positiveWeights := fun i => lt_trans Nat.zero_lt_one (a_gt_one i)
  positiveHeight := by decide
  integralVertices := fun i => dvd_mul_of_dvd_right (a_dvd_D i) 3

theorem example_vertices (j : Fin 3) (i : Fin 4) :
    P.height / P.weights (j, i) =
      (![![90, 6, 9, 15], ![4389, 21, 33, 57], ![15249, 39, 51, 69]] :
        Fin 3 → Fin 4 → ℕ) j i := by
  have hv : ∀ (j : Fin 3) (i : Fin 4), P.height / P.weights (j, i) =
      (![![90, 6, 9, 15], ![4389, 21, 33, 57], ![15249, 39, 51, 69]] :
        Fin 3 → Fin 4 → ℕ) j i := by decide
  exact hv j i

theorem P_veryAmple : P.VeryAmple :=
  example_charts 3 (by decide)

theorem P_not_IDP : ¬ P.IDP :=
  not_idp_of_hole explicit_hole

theorem P_correspondsToWPS : P.CorrespondsToWPS :=
  wpsFan_of_wellFormed a_wellFormed

/-- At every vertex, the normals incident to that vertex fail to generate
    the whole dual lattice. This is the obstruction to rectangularity. -/
theorem P_no_unimodular_vertex (i : Index) :
    ¬ ∃ coeff : Index → ℤ, coeff i = 0 ∧
      normalCombination P.weights coeff = facetNormal P.weights i :=
  omitted_normal_not_generated P_correspondsToWPS i (a_gt_one i)

/-- The three main assertions of the explicit corollary. -/
theorem counterexample : P.VeryAmple ∧ ¬ P.IDP ∧ P.CorrespondsToWPS := by
  exact ⟨P_veryAmple, P_not_IDP, P_correspondsToWPS⟩

end Example

#print axioms block_hole_of_factors
#print axioms counterexample
#print axioms P_no_unimodular_vertex

end CoprimeBlocks
