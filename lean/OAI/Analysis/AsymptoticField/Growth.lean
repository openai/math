module

public import OAI.Analysis.AsymptoticField.Sequence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics


namespace OAI.Analysis

@[expose] public section

namespace AsymptoticField

open Filter

/-! ## Large parameter and powers -/

theorem Scale.tendsto [Scale] : Tendsto Scale.n ultra atTop :=
  tendsto_atTop.mpr Scale.huge

/-- Extract a result at all sufficiently large integer parameters.
Inside the hypothesis one can use `letI := Scale.ofNat n two huge`. -/
theorem eventually_of_nat_scales {P : ℕ → Prop}
    (h : ∀ n : RepresentativeSequence ℕ, (∀ i, 2 ≤ n i) → (∀ m, Ev i, m ≤ n i) → Ev i, P (n i)) :
    ∀ᶠ n in atTop, P n := by
  by_contra h'
  have hf : ∃ᶠ n in atTop, ¬P n := not_eventually.mp h'
  choose n hn hbad using fun i => frequently_atTop.mp hf (max 2 i)
  obtain ⟨i, hi⟩ := (h n (fun i => le_trans (le_max_left ..) (hn i)) (fun m =>
    Nat.hyperfilter_le_atTop <| (eventually_ge_atTop m).mono fun i hi =>
      le_trans (hi.trans (le_max_right ..)) (hn i))).exists
  exact hbad i hi

section

variable [Scale] {a b : ℝ}

theorem Scale.one_lt (i : ℕ) : 1 < Scale.n i :=
  lt_of_lt_of_le one_lt_two (Scale.two i)

theorem Scale.pos (i : ℕ) : 0 < Scale.n i :=
  zero_lt_one.trans (Scale.one_lt i)

theorem scalePower_pos (a : ℝ) (i : ℕ) : 0 < scalePower a i :=
  Real.rpow_pos_of_pos (Scale.pos i) a

@[simp]
theorem abs_scalePower (a : ℝ) (i : ℕ) : |scalePower a i| = scalePower a i :=
  abs_of_pos (scalePower_pos ..)

@[simp]
theorem scalePower_zero : scalePower 0 = 1 :=
  funext fun _ => Real.rpow_zero _

theorem scalePower_one (i : ℕ) : scalePower 1 i = Scale.n i :=
  Real.rpow_one _

theorem scalePower_add (a b : ℝ) : scalePower (a + b) = scalePower a * scalePower b :=
  funext fun _ => Real.rpow_add (Scale.pos _) _ _

theorem scalePower_add_apply (a b : ℝ) (i : ℕ) :
    scalePower (a + b) i = scalePower a i * scalePower b i :=
  Real.rpow_add (Scale.pos _) _ _

theorem scalePower_neg (a : ℝ) : scalePower (-a) = (scalePower a)⁻¹ :=
  funext fun _ => Real.rpow_neg (Scale.pos _).le _

theorem scalePower_sub (a b : ℝ) : scalePower (a - b) = scalePower a / scalePower b :=
  funext fun _ => Real.rpow_sub (Scale.pos _) _ _

theorem scalePower_mul_natCast (a : ℝ) (k : ℕ) : scalePower (a * k) = scalePower a ^ k :=
  funext fun _ => Real.rpow_mul_natCast (Scale.pos _).le _ _

theorem scalePower_mono (h : a ≤ b) (i : ℕ) : scalePower a i ≤ scalePower b i :=
  Real.rpow_le_rpow_of_exponent_le (Scale.one_lt i).le h

theorem scalePower_lt (h : a < b) (i : ℕ) : scalePower a i < scalePower b i :=
  Real.rpow_lt_rpow_of_exponent_lt (Scale.one_lt i) h

theorem one_le_scalePower (h : 0 ≤ a) (i : ℕ) : 1 ≤ scalePower a i := by
  simpa using scalePower_mono h i

theorem scalePower_tendsto (h : 0 < a) : Tendsto (scalePower a) ultra atTop :=
  (tendsto_rpow_atTop h).comp Scale.tendsto

theorem holds_le_scalePower (h : 0 < a) (C : ℝ) : Ev i, C ≤ scalePower a i :=
  tendsto_atTop.mp (scalePower_tendsto h) C

theorem holds_mul_scalePower_le (h : a < b) (C : ℝ) : Ev i, C * scalePower a i ≤ scalePower b i := by
  have h₁ := holds_le_scalePower (sub_pos.mpr h) C
  internal i
  rw [scalePower_sub] at h₁
  exact (le_div_iff₀ (scalePower_pos ..)).mp h₁

/-- The 10^100-th power of the scale parameter, a natural number. -/
@[no_expose]
noncomputable def Scale.grain (i : ℕ) : ℕ := (Scale.integral i).choose

theorem Scale.cast_grain (i : ℕ) : (Scale.grain i : ℝ) = scalePower 1e100 i :=
  (Scale.integral i).choose_spec

theorem Scale.cast_grain_pow (i k : ℕ) :
    ((Scale.grain i ^ k : ℕ) : ℝ) = scalePower (1e100 * k) i := by
  rw [Nat.cast_pow, Scale.cast_grain]
  exact (Real.rpow_mul_natCast (Scale.pos i).le _ _).symm

theorem Scale.grain_huge (m : ℕ) : Ev i, m ≤ Scale.grain i :=
  (holds_le_scalePower (show (0 : ℝ) < 1e100 by norm_num) m).mono fun i h =>
    Nat.cast_le.mp (h.trans_eq (Scale.cast_grain i).symm)

end

section

/-! ## Comparison up to constants -/

variable {E : ℕ → Type*} {F : ℕ → Type*} {G : ℕ → Type*} [∀ i, SeminormedAddCommGroup (E i)]
  [∀ i, SeminormedAddCommGroup (F i)] [∀ i, SeminormedAddCommGroup (G i)]
variable {x x' : ∀ i, E i} {y : ∀ i, F i} {z : ∀ i, G i}
variable {R S : RepresentativeSequence ℝ} {a b : ℝ}

@[simp]
theorem mag_apply (x : ∀ i, E i) (i : ℕ) : mag x i = ‖x i‖ := rfl

theorem BoundedBy.of_le (h : Ev i, ‖x i‖ ≤ |R i|) : x ≲ R := by
  refine ⟨1, one_pos, ?_⟩
  internal i
  simpa only [one_mul] using h

theorem BoundedBy.of_le' {y : RepresentativeSequence ℝ} (h : Ev i, ‖x i‖ ≤ y i) : x ≲ y :=
  .of_le (h.mono fun _ hi => hi.trans (le_abs_self _))

theorem BoundedBy.refl (R : RepresentativeSequence ℝ) : R ≲ R :=
  BoundedBy.of_le (holds_of_all fun _ => le_rfl)

theorem BoundedBy.trans (hx : x ≲ R) (h : R ≲ S) : x ≲ S := by
  obtain ⟨C, hc, hC⟩ := hx
  obtain ⟨D, hd, hD⟩ := h
  refine ⟨C * D, mul_pos hc hd, ?_⟩
  internal i
  rw [mul_assoc]
  exact hC.trans (mul_le_mul_of_nonneg_left hD hc.le)

instance : Trans (BoundedBy (E := E)) BoundedBy BoundedBy :=
  ⟨BoundedBy.trans⟩

theorem BoundedBy.const {α : Type*} [SeminormedAddCommGroup α] (x : α) :
    (fun _ => x) ≲ 1 := by
  refine ⟨‖x‖ + 1, by positivity, ?_⟩
  internal i
  simp

variable [Scale]

theorem BoundedBy.growth (h : x ≲ R) : x ≼ R := by
  obtain ⟨C, _, hC⟩ := h
  intro ε hε
  have hN := holds_le_scalePower hε C
  internal i
  exact hC.trans (mul_le_mul_of_nonneg_right hN (abs_nonneg _))

/-! ## Comparison up to sub-power loss -/

theorem Growth.of_le (h : Ev i, ‖x i‖ ≤ |R i|) : x ≼ R :=
  (BoundedBy.of_le h).growth

theorem Growth.of_le' {y : RepresentativeSequence ℝ} (h : Ev i, ‖x i‖ ≤ y i) : x ≼ y :=
  (BoundedBy.of_le' h).growth

theorem Growth.refl (R : RepresentativeSequence ℝ) : R ≼ R := (BoundedBy.refl _).growth

theorem Growth.trans (hx : x ≼ R) (h : R ≼ S) : x ≼ S := by
  intro ε hε
  have h1 := hx _ (half_pos hε)
  have h2 := h _ (half_pos hε)
  internal i
  rw [← add_halves ε]
  rw [scalePower_add_apply, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (scalePower_pos ..).le)

instance : Trans (Growth (E := E)) Growth Growth := ⟨Growth.trans⟩

theorem growth_mag : mag x ≼ R ↔ x ≼ R := by
  simp only [Growth, mag_apply, norm_norm]

theorem Growth.mag (h : x ≼ R) : mag x ≼ R := growth_mag.mpr h

theorem Growth.self_mag (x : ∀ i, E i) : x ≼ AsymptoticField.mag x :=
  growth_mag.mp (Growth.refl _)

theorem Growth.mono' {y : RepresentativeSequence ℝ} (h : y ≼ R) (hxy : Ev i, ‖x i‖ ≤ y i) : x ≼ R :=
  (Growth.of_le' hxy).trans h

theorem Growth.mono (h : y ≼ R) (hxy : Ev i, ‖x i‖ ≤ ‖y i‖) : x ≼ R :=
  h.mag.mono' hxy

theorem Growth.congr (h : x ≼ R) (hxx : Ev i, x i = x' i) : x' ≼ R := by
  apply h.mono
  internal i
  rw [hxx]

theorem Growth.congr_right (h : x ≼ R) (hrs : Ev i, R i = S i) : x ≼ S := by
  apply h.trans
  apply Growth.of_le
  internal i
  rw [hrs, Real.norm_eq_abs]

theorem Growth.const {α : Type*} [SeminormedAddCommGroup α] (x : α) :
    (fun _ => x) ≼ 1 :=
  (BoundedBy.const x).growth

theorem Growth.of_le_const (C : ℝ) (h : Ev i, ‖x i‖ ≤ C) : x ≼ 1 :=
  (Growth.const C).mono' h

theorem Growth.zero : (0 : ∀ i, E i) ≼ R := by
  apply Growth.of_le
  internal i
  simp

theorem Growth.total (R S : RepresentativeSequence ℝ) : R ≼ S ∨ S ≼ R := by
  have h : Ev i, |R i| ≤ |S i| ∨ |S i| ≤ |R i| :=
    holds_of_all fun _ => le_total _ _
  exact (holds_or.mp h).imp Growth.of_le Growth.of_le

theorem Growth.add_bound (hx : x ≼ R) (hy : y ≼ R)
    (h : Ev i, ‖z i‖ ≤ ‖x i‖ + ‖y i‖) : z ≼ R := by
  intro ε hε
  have h1 := hx _ (half_pos hε)
  have h2 := hy _ (half_pos hε)
  have h3 := holds_mul_scalePower_le (half_lt_self hε) 2
  internal i
  apply (h.trans (add_le_add h1 h2)).trans
  rw [← two_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)

theorem Growth.add (hx : x ≼ R) (hx' : x' ≼ R) : x + x' ≼ R :=
  hx.add_bound hx' (holds_of_all fun _ => norm_add_le ..)

theorem Growth.neg (h : x ≼ R) : -x ≼ R :=
  h.mono (holds_of_all fun _ => (norm_neg _).le)

theorem Growth.sub (hx : x ≼ R) (hx' : x' ≼ R) : x - x' ≼ R := by
  rw [sub_eq_add_neg]
  exact hx.add hx'.neg

theorem Growth.sum {ι : Type*} {s : Finset ι} {f : ι → ∀ i, E i}
    (h : ∀ a ∈ s, f a ≼ R) : (∑ a ∈ s, f a) ≼ R :=
  Finset.sum_induction f (fun x => x ≼ R) (fun _ _ => Growth.add) Growth.zero h

theorem Growth.mul_bound (hx : x ≼ R) (hy : y ≼ S)
    (h : Ev i, ‖z i‖ ≤ ‖x i‖ * ‖y i‖) : z ≼ R * S := by
  intro ε hε
  have h1 := hx _ (half_pos hε)
  have h2 := hy _ (half_pos hε)
  internal i
  rw [Pi.mul_apply, abs_mul, ← add_halves ε, scalePower_add_apply,
      mul_mul_mul_comm _ _ |R i|]
  exact h.trans (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))

theorem Growth.smul [∀ i, SMulZeroClass (E i) (F i)]
    [∀ i, IsBoundedSMul (E i) (F i)]
    (hx : x ≼ R) (hy : y ≼ S) :
    (fun i => x i • y i) ≼ R * S :=
  hx.mul_bound hy (holds_of_all fun _ => norm_smul_le ..)

theorem Growth.mul {A : ℕ → Type*} [∀ i, NonUnitalSeminormedRing (A i)]
    {x y : ∀ i, A i} (hx : x ≼ R) (hy : y ≼ S) : x * y ≼ R * S :=
  hx.mul_bound hy (holds_of_all fun _ => norm_mul_le ..)

variable {A : ℕ → Type*}

theorem Growth.one [∀ i, SeminormedRing (A i)] [∀ i, NormOneClass (A i)] :
    (1 : ∀ i, A i) ≼ 1 := by
  apply Growth.of_le
  internal i
  simp

theorem Growth.pow [∀ i, SeminormedRing (A i)] [∀ i, NormOneClass (A i)]
    {x : ∀ i, A i} (h : x ≼ R) (k : ℕ) : x ^ k ≼ R ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Growth.one
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

/-! ## Strict comparison -/

theorem smaller_iff_not_growth : R ≺ S ↔ ¬ S ≼ R := by
  have iff (a : ℝ) (i : ℕ) :
      |R i| < scalePower (-a) i * |S i| ↔ ¬ |S i| ≤ scalePower a i * |R i| := by
    rw [not_le, scalePower_neg, Pi.inv_apply, lt_inv_mul_iff₀ (scalePower_pos ..)]
  simp only [Smaller, Real.norm_eq_abs, iff, holds_not, Growth, not_forall, exists_prop]

theorem smaller_mag : mag x ≺ R ↔ x ≺ R := by
  simp only [Smaller, mag_apply, norm_norm]

theorem Smaller.mag (h : x ≺ R) : mag x ≺ R := smaller_mag.mpr h

theorem Smaller.lt (h : x ≺ R) : Ev i, ‖x i‖ < |R i| := by
  obtain ⟨ε, hε, h⟩ := h
  internal i
  apply h.trans_le
  apply mul_le_of_le_one_left (abs_nonneg _)
  simpa using scalePower_mono (neg_nonpos.mpr hε.le) i

theorem Smaller.boundedBy (h : x ≺ R) : x ≲ R :=
  BoundedBy.of_le (h.lt.mono (fun _ h => h.le))

theorem Smaller.growth (h : x ≺ R) : x ≼ R := h.boundedBy.growth

theorem Smaller.not_growth (h : R ≺ S) : ¬ S ≼ R := smaller_iff_not_growth.mp h

theorem Growth.trans_smaller (hx : x ≼ R) (h : R ≺ S) : x ≺ S :=
  smaller_mag.mp (smaller_iff_not_growth.mpr fun h' => h.not_growth (h'.trans hx.mag))

theorem Smaller.trans_growth (hx : x ≺ R) (h : R ≼ S) : x ≺ S :=
  smaller_mag.mp (smaller_iff_not_growth.mpr fun h' => hx.mag.not_growth (h.trans h'))

theorem Smaller.trans (hx : x ≺ R) (h : R ≺ S) : x ≺ S :=
  hx.trans_growth h.growth

instance : Trans (Growth (E := E)) Smaller Smaller := ⟨Growth.trans_smaller⟩
instance : Trans (Smaller (E := E)) Growth Smaller := ⟨Smaller.trans_growth⟩
instance : Trans (Smaller (E := E)) Smaller Smaller := ⟨Smaller.trans⟩

/-! ## Powers -/

theorem growth_scalePower : a ≤ b → scalePower a ≼ scalePower b := by
  intro h
  apply Growth.of_le
  internal i
  simpa [Real.norm_eq_abs] using scalePower_mono h i

theorem smaller_scalePower : a < b → scalePower a ≺ scalePower b := by
  intro h
  refine ⟨(b - a) / 2, half_pos (sub_pos.mpr h), ?_⟩
  internal i
  rw [Real.norm_eq_abs, abs_scalePower, abs_scalePower, ← scalePower_add_apply]
  exact scalePower_lt (by linarith) _

theorem growth_scalePower_iff : scalePower a ≼ scalePower b ↔ a ≤ b :=
  ⟨fun h => le_of_not_gt (fun h' => (smaller_scalePower h').not_growth h), growth_scalePower⟩

theorem smaller_scalePower_iff : scalePower a ≺ scalePower b ↔ a < b := by
  rw [smaller_iff_not_growth, growth_scalePower_iff, not_le]

theorem Growth.of_le_scalePower (h : Ev i, ‖x i‖ ≤ scalePower a i) :
    x ≼ scalePower a := Growth.of_le' h

theorem Growth.mono_scalePower (h : x ≼ scalePower a) (hab : a ≤ b) : x ≼ scalePower b :=
  h.trans (growth_scalePower hab)

theorem Growth.lt_scalePower (h : x ≼ scalePower a) (hab : a < b) : Ev i, ‖x i‖ < scalePower b i := by
  simpa only [abs_scalePower] using (h.trans_smaller (smaller_scalePower hab)).lt

theorem growth_iff_le_scalePower :
    x ≼ scalePower a ↔ ∀ b, a < b → Ev i, ‖x i‖ ≤ scalePower b i := by
  constructor
  · exact fun h _ hab => (h.lt_scalePower hab).mono fun _ h => h.le
  · intro h ε hε
    have h' := h (ε + a) (lt_add_of_pos_left _ hε)
    internal i
    rwa [abs_scalePower, ← scalePower_add_apply]

theorem Growth.mul_bound_scalePower (hx : x ≼ scalePower a) (hy : y ≼ scalePower b)
    (h : Ev i, ‖z i‖ ≤ ‖x i‖ * ‖y i‖) : z ≼ scalePower (a + b) := by
  rw [scalePower_add]
  exact hx.mul_bound hy h

theorem Growth.smul_scalePower [∀ i, SMulZeroClass (E i) (F i)]
    [∀ i, IsBoundedSMul (E i) (F i)]
    (hx : x ≼ scalePower a) (hy : y ≼ scalePower b) :
    (fun i => x i • y i) ≼ scalePower (a + b) := by
  rw [scalePower_add]
  exact hx.smul hy

theorem Growth.mul_scalePower [∀ i, NonUnitalSeminormedRing (A i)]
    {x y : ∀ i, A i} (hx : x ≼ scalePower a)
      (hy : y ≼ scalePower b) : x * y ≼ scalePower (a + b) := by
  rw [scalePower_add]
  exact hx.mul hy

theorem Growth.pow_scalePower [∀ i, SeminormedRing (A i)] [∀ i, NormOneClass (A i)]
    {x : ∀ i, A i} (h : x ≼ scalePower a) (k : ℕ) : x ^ k ≼ scalePower (a * k) := by
  rw [scalePower_mul_natCast]
  exact h.pow k

/-! ## Polynomial growth and rapid errors -/

theorem PolyGrowth.mono (h : PolyGrowth y) (hxy : Ev i, ‖x i‖ ≤ ‖y i‖) :
    PolyGrowth x := by
  obtain ⟨a, h⟩ := h
  exact ⟨a, h.mono hxy⟩

theorem Rapid.mono (h : Rapid y) (hxy : Ev i, ‖x i‖ ≤ ‖y i‖) : Rapid x :=
  fun a => (h a).mono hxy

theorem PolyGrowth.mono' {y : RepresentativeSequence ℝ}
    (h : PolyGrowth y) (hxy : Ev i, ‖x i‖ ≤ y i) : PolyGrowth x := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, ha.mono' hxy⟩

theorem Rapid.mono' {y : RepresentativeSequence ℝ}
    (h : Rapid y) (hxy : Ev i, ‖x i‖ ≤ y i) : Rapid x :=
  fun a => (h a).mono' hxy

theorem PolyGrowth.congr (h : PolyGrowth x) (he : Ev i, x i = x' i) :
    PolyGrowth x' := by
  obtain ⟨a, h⟩ := h
  exact ⟨a, h.congr he⟩

theorem Rapid.congr (h : Rapid x) (he : Ev i, x i = x' i) : Rapid x' :=
  fun a => (h a).congr he

theorem Growth.trans_polyGrowth (h : x ≼ R) (hR : PolyGrowth R) : PolyGrowth x := by
  obtain ⟨a, hR⟩ := hR
  exact ⟨a, h.trans hR⟩

theorem Growth.trans_rapid (h : x ≼ R) (hR : Rapid R) : Rapid x :=
  fun a => h.trans (hR a)

theorem Growth.polyGrowth (h : x ≼ scalePower a) : PolyGrowth x := ⟨a, h⟩

theorem Rapid.polyGrowth (h : Rapid x) : PolyGrowth x := ⟨0, h 0⟩

theorem Rapid.zero : Rapid (0 : ∀ i, E i) := fun _ => Growth.zero

theorem Rapid.of_zero (h : Ev i, x i = 0) : Rapid x :=
  Rapid.zero.congr (h.mono fun _ h => h.symm)

theorem PolyGrowth.zero : PolyGrowth (0 : ∀ i, E i) := Rapid.zero.polyGrowth

theorem polyGrowth_scalePower (a : ℝ) : PolyGrowth (scalePower a) := ⟨a, Growth.refl _⟩

theorem PolyGrowth.const {α : Type*} [SeminormedAddCommGroup α] (x : α) :
    PolyGrowth (fun _ => x) :=
  (Growth.const x).trans_polyGrowth (by simpa using polyGrowth_scalePower 0)

theorem PolyGrowth.of_le_const (C : ℝ) (h : Ev i, ‖x i‖ ≤ C) : PolyGrowth x :=
  (PolyGrowth.const C).mono' h

theorem PolyGrowth.one [∀ i, SeminormedRing (A i)] [∀ i, NormOneClass (A i)] :
    PolyGrowth (1 : ∀ i, A i) :=
  Growth.one.trans_polyGrowth (PolyGrowth.const (1 : ℝ))

theorem PolyGrowth.add (hx : PolyGrowth x) (hx' : PolyGrowth x') : PolyGrowth (x + x') := by
  obtain ⟨a, h⟩ := hx
  obtain ⟨b, h'⟩ := hx'
  exact ⟨max a b, (h.mono_scalePower (le_max_left ..)).add (h'.mono_scalePower (le_max_right ..))⟩

theorem Rapid.add (hx : Rapid x) (hx' : Rapid x') : Rapid (x + x') :=
  fun a => (hx a).add (hx' a)

theorem PolyGrowth.neg (h : PolyGrowth x) : PolyGrowth (-x) := by
  obtain ⟨a, h⟩ := h
  exact ⟨a, h.neg⟩

theorem Rapid.neg (h : Rapid x) : Rapid (-x) := fun a => (h a).neg

theorem PolyGrowth.sub (hx : PolyGrowth x) (hx' : PolyGrowth x') : PolyGrowth (x - x') := by
  rw [sub_eq_add_neg]
  exact hx.add hx'.neg

theorem Rapid.sub (hx : Rapid x) (hx' : Rapid x') : Rapid (x - x') :=
  fun a => (hx a).sub (hx' a)

theorem polyGrowth_mag : PolyGrowth (mag x) ↔ PolyGrowth x := by
  simp only [PolyGrowth, growth_mag]

theorem rapid_mag : Rapid (mag x) ↔ Rapid x := by
  simp only [Rapid, growth_mag]

theorem PolyGrowth.mag (h : PolyGrowth x) : PolyGrowth (mag x) := polyGrowth_mag.mpr h

theorem Rapid.mag (h : Rapid x) : Rapid (mag x) := rapid_mag.mpr h

theorem PolyGrowth.mul_bound (hx : PolyGrowth x) (hy : PolyGrowth y)
    (h : Ev i, ‖z i‖ ≤ ‖x i‖ * ‖y i‖) : PolyGrowth z := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨_, ha.mul_bound_scalePower hb h⟩

theorem Rapid.mul_bound (hx : Rapid x) (hy : PolyGrowth y)
    (h : Ev i, ‖z i‖ ≤ ‖x i‖ * ‖y i‖) : Rapid z := by
  intro c
  obtain ⟨b, hb⟩ := hy
  simpa only [sub_add_cancel] using (hx (c - b)).mul_bound_scalePower hb h

theorem PolyGrowth.mul_bound_rapid (hx : PolyGrowth x) (hy : Rapid y)
    (h : Ev i, ‖z i‖ ≤ ‖x i‖ * ‖y i‖) : Rapid z := by
  apply hy.mul_bound hx
  internal i
  rwa [mul_comm]

section

variable [∀ i, NonUnitalSeminormedRing (A i)] {x y : ∀ i, A i}

theorem PolyGrowth.mul (hx : PolyGrowth x) (hy : PolyGrowth y) : PolyGrowth (x * y) :=
  hx.mul_bound hy (holds_of_all fun _ => norm_mul_le ..)

theorem Rapid.mul (hx : Rapid x) (hy : PolyGrowth y) : Rapid (x * y) :=
  hx.mul_bound hy (holds_of_all fun _ => norm_mul_le ..)

theorem PolyGrowth.mul_rapid (hx : PolyGrowth x) (hy : Rapid y) : Rapid (x * y) :=
  hx.mul_bound_rapid hy (holds_of_all fun _ => norm_mul_le ..)

end

section

variable [∀ i, SMulZeroClass (E i) (F i)] [∀ i, IsBoundedSMul (E i) (F i)]

theorem PolyGrowth.smul (hx : PolyGrowth x) (hy : PolyGrowth y) :
    PolyGrowth (fun i => x i • y i) :=
  hx.mul_bound hy (holds_of_all fun _ => norm_smul_le ..)

theorem Rapid.smul (hx : Rapid x) (hy : PolyGrowth y) : Rapid (fun i => x i • y i) :=
  hx.mul_bound hy (holds_of_all fun _ => norm_smul_le ..)

theorem PolyGrowth.smul_rapid (hx : PolyGrowth x) (hy : Rapid y) :
    Rapid (fun i => x i • y i) :=
  hx.mul_bound_rapid hy (holds_of_all fun _ => norm_smul_le ..)

end

theorem rapid_iff_le_scalePower : Rapid x ↔ ∀ a, Ev i, ‖x i‖ ≤ scalePower a i := by
  constructor
  · exact fun h a => growth_iff_le_scalePower.mp (h (a - 1)) a (sub_one_lt _)
  · exact fun h a => Growth.of_le_scalePower (h a)

theorem polyGrowth_iff_le_scalePower : PolyGrowth x ↔ ∃ a, Ev i, ‖x i‖ ≤ scalePower a i := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨_, growth_iff_le_scalePower.mp h _ (lt_add_one a)⟩
  · rintro ⟨a, h⟩
    exact ⟨a, Growth.of_le_scalePower h⟩

theorem growth_log_n :
    (fun i => Real.log (Scale.n i)) ≼ scalePower 0 := by
  refine growth_iff_le_scalePower.mpr fun e he => ?_
  have h : Ev i, ‖Real.log (Scale.n i)‖ ≤ 1 * ‖scalePower e i‖ :=
    Scale.tendsto.eventually ((isLittleO_log_rpow_atTop he).def zero_lt_one)
  simpa only [one_mul, Real.norm_eq_abs, abs_scalePower] using h

theorem PolyGrowth.log {z : RepresentativeSequence ℝ} (hz : PolyGrowth z) (h : Ev i, 1 ≤ z i) :
    (fun i => Real.log (z i)) ≼ scalePower 0 := by
  obtain ⟨a, ha⟩ := polyGrowth_iff_le_scalePower.mp hz
  have hc : (fun _ : ℕ => a) ≼ scalePower 0 := scalePower_zero.symm ▸ Growth.const a
  have hg := hc.mul_scalePower growth_log_n
  rw [add_zero] at hg
  refine hg.mono ?_
  internal i
  have := Real.log_le_log (zero_lt_one.trans_le h) ((le_abs_self _).trans ha)
  rw [scalePower, Real.log_rpow (Scale.pos i)] at this
  exact le_trans ((Real.norm_of_nonneg (Real.log_nonneg h)).trans_le this) (le_abs_self _)

/-- Geometric tails at least polynomial lengths from the start are rapid
(for scalar-calibration menus and programming banks). -/
theorem rapid_geom {K : ℕ → ℕ} {r s : ℝ} (hr : |r| < 1)
    (hs : 0 < s) (hK : Ev i, scalePower s i ≤ (K i : ℝ)) :
    Rapid fun i => r ^ K i := by
  have h : Tendsto K ultra atTop :=
    tendsto_atTop.mpr fun k => by
      filter_upwards [hK, holds_le_scalePower hs k] with i hi hi'
      exact Nat.cast_le.mp (hi'.trans hi)
  refine rapid_iff_le_scalePower.mpr fun a => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (-a / s)
  have z := (tendsto_pow_const_mul_const_pow_of_lt_one n (abs_nonneg _) hr).comp h
  filter_upwards [hK, z.eventually (ge_mem_nhds zero_lt_one)] with i hi h'
  refine le_trans ?_ (scalePower_mono (neg_le.mpr ((div_lt_iff₀' hs).mp hn).le) i)
  rw [Real.norm_eq_abs, abs_pow, scalePower_neg, Pi.inv_apply,
    ← mul_one ((scalePower _ _)⁻¹), le_inv_mul_iff₀ (scalePower_pos ..),
    scalePower_mul_natCast, Pi.pow_apply]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (scalePower_pos ..).le hi _)
    (by positivity)).trans h'

end

/-! ## A positive rapid sequence -/

section

variable [Scale]

/-- A standard rapid step for approximate selection or secant slopes. -/
noncomputable def microstep (i : ℕ) := scalePower (-Scale.n i) i

theorem microstep_pos (i) : 0 < microstep i := scalePower_pos _ _

theorem microstep_ne (i) : microstep i ≠ 0 := (microstep_pos i).ne'

theorem abs_microstep_lt (i) : |microstep i| < 1 := by
  rw [microstep, abs_scalePower, ← Pi.one_apply (M := fun _ : ℕ => ℝ) i, ← scalePower_zero]
  exact scalePower_lt (neg_lt_zero.mpr (Scale.pos i)) _

theorem rapid_microstep : Rapid microstep := by
  refine rapid_iff_le_scalePower.mpr fun a => (Scale.huge (-a)).mono fun i h => ?_
  rw [Real.norm_of_nonneg (microstep_pos i).le]
  exact scalePower_mono (neg_le.mp h) _

theorem exists_pos_rapid : ∃ d : RepresentativeSequence ℝ, (∀ i, 0 < d i) ∧ Rapid d :=
  ⟨microstep, microstep_pos, rapid_microstep⟩

end

/-! ## Polynomial extraction -/

/-- Extract a polynomial threshold by proving an asymptotic statement
in which `K` is inexpensive, `M` is the large scale.
For example, use to prove the existence of `C` such that
a bound `f ≤ M^a` holds whenever `M ≥ K^C` by showing
`f ≼ M^b` with `b < a` in the asymptotic case. -/
theorem polynomial {α : Type*} (K M : α → ℝ) {P Q : α → Prop}
    (two : ∀ x, P x → 2 ≤ K x)
    (h : ∀ [Scale] (x : RepresentativeSequence α), (∀ i, P (x i)) → (fun i => K (x i)) ≼ 1 →
      (∀ i, 2 ≤ M (x i) ∧ Scale.n i = ⌈M (x i)⌉₊) → Ev i, Q (x i)) :
    ∃ C : ℕ, ∀ x, K x ^ C ≤ M x → P x → Q x := by
  by_contra! hn
  choose x hk hp hq using fun i => hn (i + 1)
  have hi (i) : ((i + 2 : ℕ) : ℝ) ≤ M (x i) := calc
    _ ≤ 2 ^ (i + 1) := by exact_mod_cast Nat.lt_two_pow_self (n := i + 1)
    _ ≤ K (x i) ^ (i + 1) := pow_le_pow_left₀ zero_le_two (two _ (hp i)) _
    _ ≤ _ := hk i
  have hm (i) : 2 ≤ M (x i) := le_trans (by push_cast; simp) (hi i)
  have hceil (i) : i + 2 ≤ ⌈M (x i)⌉₊ :=
    Nat.cast_le.mp ((hi i).trans (Nat.le_ceil _))
  let : Scale :=
    Scale.ofNat (fun i => ⌈M (x i)⌉₊)
      (fun i => (Nat.le_add_left ..).trans (hceil i)) (by
        intro m
        apply Nat.hyperfilter_le_atTop
        filter_upwards [eventually_ge_atTop m] with i him
        exact (him.trans (Nat.le_add_right ..)).trans (hceil i))
  have he : (fun i => K (x i)) ≼ 1 := by
    intro ε hε
    obtain ⟨m, hmε⟩ := exists_nat_one_div_lt hε
    have h1 : 1 ≤ ε * ↑(m + 1) := by
      simpa using ((div_lt_iff₀ (by positivity)).mp hmε).le
    apply Nat.hyperfilter_le_atTop
    filter_upwards [eventually_ge_atTop m] with i him
    have hk1 := one_le_two.trans (two _ (hp i))
    rw [Real.norm_of_nonneg (zero_le_one.trans hk1), Pi.one_apply, abs_one, mul_one]
    apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero m) (scalePower_pos _ _).le
    refine (pow_le_pow_right₀ hk1 (Nat.succ_le_succ him)).trans ((hk i).trans ?_)
    have hle := scalePower_mono h1 i
    rw [scalePower_one, scalePower_mul_natCast] at hle
    exact (Nat.le_ceil _).trans hle
  obtain ⟨i, hgood⟩ := (h x hp he (fun i => ⟨hm i, rfl⟩)).exists
  exact hq i hgood

/-- Often instead of the exact formula for `Scale.n`, use the following
cheap-to-feed comparisons. -/
lemma ceil_growth [Scale] {M : RepresentativeSequence ℝ} (h : ∀ i, 2 ≤ M i ∧ Scale.n i = ⌈M i⌉₊) :
    M ≼ scalePower 1 ∧ scalePower 1 ≼ M := by
  have hm (i) := zero_le_two.trans (h i).1
  refine ⟨Growth.of_le_scalePower (holds_of_all fun i => ?_), BoundedBy.growth ?_⟩
  · rw [Real.norm_of_nonneg (hm i), scalePower_one, (h i).2]
    exact Nat.le_ceil _
  · refine ⟨2, zero_lt_two, holds_of_all fun i => ?_⟩
    rw [Real.norm_eq_abs, abs_scalePower, scalePower_one, (h i).2, abs_of_nonneg (hm i)]
    linarith [(h i).1, Nat.ceil_lt_add_one (hm i)]

end AsymptoticField

end

end OAI.Analysis
