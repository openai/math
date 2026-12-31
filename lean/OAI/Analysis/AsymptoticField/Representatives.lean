module

public import OAI.Analysis.AsymptoticField.Ultrametric
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import OAI.Analysis.AsymptoticField.Growth

/-!
# Representative lemmas and scalar inequalities
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Set

section

variable [Scale]

section

variable {𝕜 : Type} [RCLike 𝕜] {x y : RepresentativeSequence 𝕜} {a b : Col 𝕜}

theorem Represents.div (hx : Represents x a) (hy : Represents y b)
    (hb : b ≠ 0) : Represents (fun i => x i / y i) (a / b) := by
  simp only [div_eq_mul_inv]
  exact hx.mul (hy.inv hb)

theorem Represents.pow (hx : Represents x a) (n : ℕ) : Represents (fun i => x i ^ n) (a ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact one
  | succ n ih => simp only [pow_succ]; exact ih.mul hx

end

section

variable {x y : RepresentativeSequence ℝ} {a b : 𝓡}

theorem Represents.max (hx : Represents x a) (hy : Represents y b) :
    Represents (fun i => max (x i) (y i)) (max a b) := by
  rcases holds_or.mp (holds_of_all fun i => le_total (x i) (y i)) with h | h
  · rw [max_eq_right (hx.le hy h)]
    exact hy.congr (h.mono fun _ hi => (max_eq_right hi).symm)
  · rw [max_eq_left (hy.le hx h)]
    exact hx.congr (h.mono fun _ hi => (max_eq_left hi).symm)

theorem Represents.min (hx : Represents x a) (hy : Represents y b) :
    Represents (fun i => min (x i) (y i)) (min a b) := by
  simpa only [max_neg_neg, neg_neg] using (hx.neg.max hy.neg).neg

theorem Represents.abs (hx : Represents x a) : Represents (fun i => |x i|) |a| :=
  hx.max hx.neg

end

theorem norm_le_of_abs_le {x y : 𝓡} (h : |x| ≤ y) : ‖x‖ ≤ ‖y‖ :=
  norm_le_norm_of_abs_le_abs (h.trans (le_abs_self _))

theorem col_between_max {a b c : 𝓡} (h : c ∈ Set.uIcc a b) : ‖c‖ ≤ max ‖a‖ ‖b‖ :=
  um_pass ((col_step h).trans (um_sub (le_max_right ..) (le_max_left ..))) (le_max_left ..)

/-! ### Scale powers -/

theorem represents_cpowN (a : ℝ) : Represents (scalePower a) (cpowN a) :=
  DCol.represents_lift (polyGrowth_scalePower a)

@[simp] theorem norm_cpowN (a : ℝ) : ‖cpowN a‖ = Real.exp a := by
  have e : mag (scalePower a) = scalePower a := funext fun _ => abs_scalePower ..
  rw [(represents_cpowN a).dc_norm_eq, e]
  exact ⟨Growth.refl _, Growth.refl _⟩

theorem norm_cpowN_log {r : ℝ} (hr : 0 < r) : ‖cpowN (Real.log r)‖ = r := by
  rw [norm_cpowN, Real.exp_log hr]

theorem exists_norm_col_eq {r : ℝ} (hr : 0 < r) : ∃ c : 𝓡, ‖c‖ = r :=
  ⟨_, norm_cpowN_log hr⟩

theorem cpowN_pos (a : ℝ) : 0 < cpowN a := by
  have h := Represents.zero.le (represents_cpowN a) (holds_of_all fun _ => (scalePower_pos ..).le)
  rw [h.lt_iff_ne', ← norm_pos_iff, norm_cpowN]
  exact Real.exp_pos _

theorem cpowN_add (a b : ℝ) : cpowN (a + b) = cpowN a * cpowN b := by
  apply (represents_cpowN _).eq
  rw [scalePower_add]
  exact (represents_cpowN _).mul (represents_cpowN _)

@[simp] theorem cpowN_zero : cpowN 0 = 1 := by
  apply (represents_cpowN _).eq
  rw [scalePower_zero]
  exact Represents.one

theorem cpowN_neg (a : ℝ) : cpowN (-a) = (cpowN a)⁻¹ := by
  apply (represents_cpowN _).eq
  rw [scalePower_neg]
  exact (represents_cpowN _).inv (cpowN_pos a).ne'

@[simp] theorem cpowN_le {a b : ℝ} : cpowN a ≤ cpowN b ↔ a ≤ b := by
  constructor
  · intro h
    simpa using norm_mono (cpowN_pos a).le h
  · intro h
    exact (represents_cpowN _).le (represents_cpowN _) (holds_of_all (scalePower_mono h))

theorem exists_col_pos {A : ℝ} (h : 0 < A) : ∃ x : 𝓡, 0 < x ∧ ‖x‖ = A :=
  ⟨_, cpowN_pos _, norm_cpowN_log h⟩

theorem exists_col_pos_gt (r : ℝ) : ∃ x : 𝓡, 0 < x ∧ r < ‖x‖ :=
  ⟨cpowN r, cpowN_pos _, by rw [norm_cpowN]; exact (lt_add_one r).trans_le (Real.add_one_le_exp r)⟩

theorem exists_col_nonneg {A : ℝ} (ha : 0 ≤ A) :
    ∃ x : 𝓡, 0 ≤ x ∧ ‖x‖ = A := by
  rcases ha.eq_or_lt with h | h
  · exact ⟨0, le_rfl, norm_zero.trans h⟩
  exact ⟨_, (cpowN_pos _).le, norm_cpowN_log h⟩

/-! ### Fixed sequences and scalars -/

section

variable {F : Type} [SeminormedAddCommGroup F]
variable {𝕜 : Type} [RCLike 𝕜]

theorem norm_fixed_le (x : F) : ‖fixed x‖ ≤ 1 := by
  rw [← Real.exp_zero, (represents_fixed x).dc_norm, scalePower_zero]
  exact Growth.const _

theorem norm_fixed {x : 𝕜} (h : x ≠ 0) : ‖fixed x‖ = 1 :=
  (represents_fixed x).dc_norm_const (norm_pos_iff.mpr h)

theorem norm_natCast_col {n : ℕ} (h : n ≠ 0) : ‖(n : Col 𝕜)‖ = 1 :=
  (Represents.natCast n).dc_norm_const (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr h))

@[simp high] theorem norm_ofNat_col (n : ℕ) [n.AtLeastTwo] : ‖(ofNat(n) : Col 𝕜)‖ = 1 :=
  norm_natCast_col (NeZero.ne n)

@[simp] theorem fixed_zero : fixed (0 : F) = 0 :=
  (represents_fixed _).eq Represents.dc_zero

theorem fixed_add (x y : F) : fixed (x + y) = fixed x + fixed y :=
  (represents_fixed _).eq ((represents_fixed x).dc_add (represents_fixed y))

theorem fixed_neg (x : F) : fixed (-x) = -fixed x :=
  (represents_fixed _).eq (represents_fixed x).dc_neg

theorem fixed_sub (x y : F) : fixed (x - y) = fixed x - fixed y :=
  (represents_fixed _).eq ((represents_fixed x).dc_sub (represents_fixed y))

theorem fixed_mul (x y : 𝕜) : fixed (x * y) = fixed x * fixed y :=
  (represents_fixed _).eq ((represents_fixed x).mul (represents_fixed y))

theorem fixed_smul [NormedSpace 𝕜 F] (a : 𝕜) (x : F) :
    fixed (a • x) = fixed a • fixed x :=
  (represents_fixed _).eq ((represents_fixed a).dc_smul (represents_fixed x))

@[simp] theorem fixed_one : fixed (1 : 𝕜) = 1 :=
  (represents_fixed _).eq Represents.one

@[simp] theorem fixed_natCast (n : ℕ) : fixed (n : 𝕜) = n :=
  (represents_fixed _).eq (Represents.natCast n)

def fixedHom : 𝕜 →+* Col 𝕜 where
  toFun := fixed
  map_zero' := fixed_zero
  map_one' := fixed_one
  map_add' := fixed_add
  map_mul' := fixed_mul

theorem fixed_inv (x : 𝕜) : fixed x⁻¹ = (fixed x)⁻¹ :=
  map_inv₀ fixedHom x

theorem fixed_div (x y : 𝕜) : fixed (x / y) = fixed x / fixed y :=
  map_div₀ fixedHom x y

theorem fixed_intCast (n : ℤ) : fixed (n : 𝕜) = n :=
  map_intCast fixedHom n

theorem fixed_ratCast (q : ℚ) : fixed (q : 𝕜) = q :=
  map_ratCast fixedHom q

theorem fixed_ofNat (n : ℕ) [n.AtLeastTwo] : fixed (ofNat(n) : 𝕜) = ofNat(n) :=
  fixed_natCast _

open OfScientific

theorem fixed_ofScientific (m : ℕ) (s : Bool) (e : ℕ) :
    fixed (ofScientific m s e : 𝕜) = ofScientific m s e := by
  simpa only [Rat.cast_ofScientific] using fixed_ratCast (𝕜 := 𝕜) (ofScientific m s e)

theorem Represents.intCast (n : ℤ) : Represents (fun _ => ↑n) (n : Col 𝕜) := by
  simpa only [fixed_intCast] using represents_fixed (n : 𝕜)

theorem Represents.ofScientific (m : ℕ) (s : Bool) (e : ℕ) :
    Represents (fun _ => ofScientific m s e) (ofScientific m s e : Col 𝕜) := by
  simpa only [fixed_ofScientific] using represents_fixed (OfScientific.ofScientific m s e : 𝕜)

theorem norm_intCast_col {n : ℤ} (h : n ≠ 0) : ‖(n : Col 𝕜)‖ = 1 := by
  rw [← fixed_intCast]
  exact norm_fixed (Int.cast_ne_zero.mpr h)

theorem norm_ratCast_col {q : ℚ} (h : q ≠ 0) : ‖(q : Col 𝕜)‖ = 1 := by
  rw [← fixed_ratCast]
  exact norm_fixed (Rat.cast_ne_zero.mpr h)

theorem norm_ratCast_col_le (q : ℚ) : ‖(q : Col 𝕜)‖ ≤ 1 := by
  rw [← fixed_ratCast]
  exact norm_fixed_le _

theorem col_norm_half (x : Col 𝕜) : ‖x / 2‖ = ‖x‖ := by
  rw [norm_div, norm_ofNat_col, div_one]

theorem col_half_norm : ‖(1 / 2 : Col 𝕜)‖ = 1 :=
  (col_norm_half _).trans norm_one

end

theorem fixed_injective {F : Type} [NormedAddCommGroup F] :
    Function.Injective (fixed (F := F)) := by
  intro x y h
  by_contra hn
  have hz := (represents_fixed (x - y)).dc_norm_const (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
  simp [fixed_sub, h] at hz

private theorem fixed_strict : StrictMono (fixed (F := ℝ)) :=
  (show Monotone fixed from fun _ _ h =>
    (represents_fixed _).le (represents_fixed _) (holds_of_all fun _ => h)).strictMono_of_injective
      fixed_injective

@[simp] theorem fixed_le {x y : ℝ} : fixed x ≤ fixed y ↔ x ≤ y :=
  fixed_strict.le_iff_le

@[simp] theorem fixed_lt {x y : ℝ} : fixed x < fixed y ↔ x < y :=
  fixed_strict.lt_iff_lt

theorem fixed_abs (x : ℝ) : fixed |x| = |fixed x| :=
  (represents_fixed _).eq (represents_fixed x).abs

theorem fixed_pos_iff {x : ℝ} : 0 < fixed x ↔ 0 < x :=
  fixed_zero (F := ℝ) ▸ fixed_lt

theorem fixed_nonneg_iff {x : ℝ} : 0 ≤ fixed x ↔ 0 ≤ x :=
  fixed_zero (F := ℝ) ▸ fixed_le

theorem Represents.ofNat {𝕜 : Type} [RCLike 𝕜] (n : ℕ) [n.AtLeastTwo] :
    Represents (fun _ => ofNat(n)) (ofNat(n) : Col 𝕜) :=
  Represents.natCast n

/-!
### Real elementary functions on Colombeau points

See also `ElemBasic` for arithmetic and inequalities,
`ElemReg` for regularity and derivatives.
-/

/-- Colombeau square root. Nearly internal globally; regular on positives. -/
def csqrt (x : 𝓡) : 𝓡 :=
  DCol.lift (fun i => Real.sqrt (reprSeq x i))

open Classical in
/-- Colombeau log-absolute-value. Nearly internal and regular off 0. -/
def clog (x : 𝓡) : 𝓡 :=
  if x = 0 then 0 else DCol.lift (fun i => Real.log (reprSeq x i))

/-- Upper growth bound ensuring moderate exponential. -/
def ExpOK (x : 𝓡) : Prop :=
  ∃ a : ℝ, x ≤ clog (cpowN a)

/-- Colombeau real exponential, nearly internal and regular at asymptotically
upper-logarithmically bounded inputs `ExpOK x`; can vanish. -/
def cexp (x : 𝓡) : 𝓡 :=
  DCol.lift (fun i => Real.exp (reprSeq x i))

open Classical in
/-- Real power of Colombeau absolute value. -/
def crpow (x : 𝓡) (a : ℝ) : 𝓡 :=
  if x = 0 ∧ a ≠ 0 then 0 else cexp (clog x * fixed a)

/-! ### Test sequences in closed intervals -/

theorem Represents.capture_Icc {A B x : RepresentativeSequence ℝ} {a b : 𝓡}
    (ha : Represents A a) (hb : Represents B b)
    (hx : Ev i, x i ∈ Icc (A i) (B i)) :
    ∃ z ∈ Icc a b, Represents x z := by
  have hp : PolyGrowth x := (hb.max ha.neg).poly.mono (hx.mono fun _ hi =>
    (max_le_max hi.2 (neg_le_neg hi.1)).trans (le_abs_self _))
  have hz := DCol.represents_lift hp
  exact ⟨_, ⟨ha.le hz (hx.mono fun _ hi => hi.1), hz.le hb (hx.mono fun _ hi => hi.2)⟩, hz⟩

theorem Represents.hit_Icc {A B : RepresentativeSequence ℝ} {a b x : 𝓡}
    (ha : Represents A a) (hb : Represents B b) (hab : Ev i, A i ≤ B i) (hx : x ∈ Icc a b) :
    ∃ X : RepresentativeSequence ℝ, (Ev i, X i ∈ Icc (A i) (B i)) ∧ Represents X x := by
  have h := ha.max ((represents_reprSeq x).min hb)
  rw [min_eq_left hx.2, max_eq_right hx.1] at h
  exact ⟨_, hab.mono fun i hi => ⟨le_max_left .., max_le hi (min_le_right ..)⟩, h⟩

/-- Test on sequences in a closed interval with polynomial endpoints.
A helpful way to pass from estimates on representatives to estimates
on real intervals, including the boundary points. -/
theorem test_Icc {A B : RepresentativeSequence ℝ}
    {a b : 𝓡} (ha : Represents A a) (hb : Represents B b)
    {P : ℕ → ℝ → Prop}
    (h : ∀ x z, Represents x z → z ∈ Icc a b →
      (Ev i, x i ∈ Icc (A i) (B i)) → Ev i, P i (x i)) :
    Ev i, ∀ x ∈ Icc (A i) (B i), P i x := by
  refine holds_all.mpr fun x => holds_imp.mpr fun hx => ?_
  obtain ⟨z, hz, hz'⟩ := ha.capture_Icc hb hx
  exact h _ _ hz' hz hx

end

/-! ### Interpolation room in intervals -/

section

theorem affine_uIcc {K : Type*} [Ring K] [LinearOrder K] [IsOrderedRing K]
    {a b c d : K} :
    MapsTo (fun t => c + t * d) (uIcc a b) (uIcc (c + a * d) (c + b * d)) := by
  rcases le_total 0 d with h | h
  · exact Monotone.mapsTo_uIcc (fun _ _ l =>
      add_le_add_right (mul_le_mul_of_nonneg_right l h) _)
  · exact Antitone.mapsTo_uIcc (fun _ _ l =>
      add_le_add_right (mul_le_mul_of_nonpos_right l h) _)

theorem lerp_uIcc {K : Type*} [Ring K] [LinearOrder K] [IsOrderedRing K]
    {a : K} (ha : a ∈ Icc 0 1) (x y : K) :
    x + a * (y - x) ∈ uIcc x y := by
  simpa only [zero_mul, add_zero, one_mul, add_sub_cancel] using
    affine_uIcc (c := x) (d := y - x) (Icc_subset_uIcc ha)

variable [Scale] {s : Set 𝓡} {x y t : 𝓡} {r : ℝ}

theorem inward_uIcc (hr : 0 < r) (hle : r ≤ ‖y - x‖) :
    ∃ z ∈ uIcc x y, ‖z - x‖ = r := by
  let a := cpowN (Real.log (r / ‖y - x‖))
  have hp := hr.trans_le hle
  have h : a ≤ 1 := by
    rw [← cpowN_zero]
    exact cpowN_le.mpr (Real.log_nonpos (div_pos hr hp).le (div_le_one_of_le₀ hle hp.le))
  exact ⟨_, lerp_uIcc ⟨(cpowN_pos _).le, h⟩ x y, by
    rw [add_sub_cancel_left, norm_mul, norm_cpowN_log (div_pos hr hp), div_mul_cancel₀ _ hp.ne']⟩

theorem inward_room (hx : x ∈ s) (hy : y ∈ s) (hle : r ≤ ‖y - x‖) (t : 𝓡) :
    ∃ z ∈ s, r ≤ ‖z - t‖ := by
  rcases le_max_iff.mp (hle.trans (um_triangle y t x)) with h | h
  · exact ⟨_, hy, h⟩
  · exact ⟨_, hx, h.trans_eq (norm_sub_rev ..)⟩

theorem col_inward (ord : s.OrdConnected) (hx : x ∈ s) (hy : y ∈ s)
    (hr : 0 < r) (hle : r ≤ ‖y - x‖) (ht : t ∈ s) :
    ∃ d : 𝓡, ‖d‖ = r ∧ ∀ a ∈ Icc (0 : 𝓡) 1, t + a * d ∈ s := by
  obtain ⟨v, hv, h⟩ := inward_room hx hy hle t
  obtain ⟨z, hz, he⟩ := inward_uIcc hr h
  exact ⟨_, he, fun _ ha => ord.uIcc_subset ht (ord.uIcc_subset ht hv hz) (lerp_uIcc ha t z)⟩

end

/-! ### Segments stay in balls -/

section

open Metric

section

variable {X : Type*} [SeminormedAddCommGroup X] {r : ℝ}

theorem um_box_eq : {x : X | ‖x‖ ≤ r} = closedBall 0 r :=
  ext fun _ => mem_closedBall_zero_iff.symm

theorem um_box_mem_nhds (hr : 0 < r) : {x : X | ‖x‖ ≤ r} ∈ nhds 0 := by
  rw [um_box_eq]
  exact closedBall_mem_nhds _ hr

theorem um_box_isOpen [IsUltrametricDist X] (hr : 0 < r) : IsOpen {x : X | ‖x‖ ≤ r} := by
  rw [um_box_eq]
  exact IsUltrametricDist.isOpen_closedBall (0 : X) hr.ne'

end

variable [Scale] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {x y z v : X} {r : ℝ} {t : 𝓡}

theorem step_ball (hv : ‖v‖ < r) (ht : ‖t‖ ≤ 1) : x + t • v ∈ ball x r := by
  rw [mem_ball_iff_norm, add_sub_cancel_left]
  exact (um_smul_left ht le_rfl).trans_lt hv

theorem step_closedBall (hv : ‖v‖ ≤ r) (ht : ‖t‖ ≤ 1) : x + t • v ∈ closedBall x r := by
  rw [mem_closedBall_iff_norm, add_sub_cancel_left]
  exact um_smul_left ht hv

theorem step_ball_small (hr : 0 < r) (hv : ‖v‖ ≤ r) (ht : ‖t‖ < 1) : x + t • v ∈ ball x r := by
  rw [mem_ball_iff_norm, add_sub_cancel_left]
  exact (norm_smul_le_of_le le_rfl hv).trans_lt (mul_lt_of_lt_one_left hr ht)

theorem seg_ball (hy : y ∈ ball x r) (ht : t ∈ Icc 0 1) :
    x + t • (y - x) ∈ ball x r :=
  step_ball (mem_ball_iff_norm.mp hy) (col_unit_le ht)

theorem seg_closedBall (hy : y ∈ closedBall x r) (ht : t ∈ Icc 0 1) :
    x + t • (y - x) ∈ closedBall x r :=
  step_closedBall (mem_closedBall_iff_norm.mp hy) (col_unit_le ht)

variable [IsUltrametricDist X]

theorem seg_ball' (hx : x ∈ ball z r) (hy : y ∈ ball z r) (ht : t ∈ Icc 0 1) :
    x + t • (y - x) ∈ ball z r := by
  rw [IsUltrametricDist.ball_eq_of_mem hx] at hy ⊢
  exact seg_ball hy ht

theorem seg_closedBall' (hx : x ∈ closedBall z r) (hy : y ∈ closedBall z r)
    (ht : t ∈ Icc 0 1) : x + t • (y - x) ∈ closedBall z r := by
  rw [IsUltrametricDist.closedBall_eq_of_mem hx] at hy ⊢
  exact seg_closedBall hy ht

theorem step_closedBall' (hx : x ∈ closedBall z r) (hv : ‖v‖ ≤ r) (ht : ‖t‖ ≤ 1) :
    x + t • v ∈ closedBall z r := by
  rw [IsUltrametricDist.closedBall_eq_of_mem hx]
  exact step_closedBall hv ht

theorem step_ball_small' (hx : x ∈ ball z r) (hv : ‖v‖ ≤ r) (ht : ‖t‖ < 1) :
    x + t • v ∈ ball z r := by
  rw [IsUltrametricDist.ball_eq_of_mem hx]
  exact step_ball_small (dist_nonneg.trans_lt hx) hv ht

theorem step_box (hx : ‖x‖ ≤ r) (hv : ‖v‖ ≤ r) (ht : ‖t‖ ≤ 1) :
    ‖x + t • v‖ ≤ r :=
  um_add hx (um_smul_left ht hv)

theorem seg_box (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (ht : t ∈ Icc 0 1) :
    ‖x + t • (y - x)‖ ≤ r :=
  step_box hx (um_sub hy hx) (col_unit_le ht)

end

/-!
### Approximate representatives

`ValNear` expresses that a sequence represents some value, with
error controlled **in the asymptotic norm**.
-/

variable {X : Type} {Y : ℕ → Type} [Model X Y]
  [NormedAddCommGroup X] {x y : ∀ i, Y i} {a b : X} {r s : ℝ}

/-- `x` has a value; it is within `r` of `a`. -/
def ValNear (x : ∀ i, Y i) (a : X) (r : ℝ) : Prop :=
  ∃ z, Represents x z ∧ ‖z - a‖ ≤ r

theorem Represents.valNear (hx : Represents x a) (hr : 0 ≤ r) : ValNear x a r :=
  ⟨a, hx, by rwa [sub_self, norm_zero]⟩

namespace ValNear

theorem zero (hx : ValNear x a 0) : Represents x a :=
  let ⟨_, h, d⟩ := hx
  sub_eq_zero.mp (norm_le_zero_iff.mp d) ▸ h

theorem mono (hx : ValNear x a r) (hrs : r ≤ s) : ValNear x a s :=
  let ⟨_, h, d⟩ := hx
  ⟨_, h, d.trans hrs⟩

theorem shift [IsUltrametricDist X] (hx : ValNear x a r) (d : ‖a - b‖ ≤ r) :
    ValNear x b r :=
  let ⟨_, h, e⟩ := hx
  ⟨_, h, um_trans e d⟩

variable [Scale] [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  [NormedSpace 𝓡 X] [ModelNorm X Y]

theorem congr (hx : ValNear x a r) (e : Ev i, x i = y i) : ValNear y a r :=
  let ⟨_, h, d⟩ := hx
  ⟨_, h.congr e, d⟩

theorem exp_iff (hy : Represents y a) :
    ValNear x a (Real.exp r) ↔ x - y ≼ scalePower r := by
  refine ⟨fun ⟨_, hx, d⟩ => (hx.sub hy).norm_le_exp_iff.mp d, fun h => ?_⟩
  have hp : PolyGrowth x := by
    simpa using h.polyGrowth.add hy.poly
  obtain ⟨_, hx⟩ := (poly_iff_represents (X := X)).mp hp
  exact ⟨_, hx, (hx.sub hy).norm_le_exp_iff.mpr h⟩

variable [IsUltrametricDist X]

theorem add (hx : ValNear x a r) (hy : ValNear y b r) :
    ValNear (fun i => x i + y i) (a + b) r := by
  obtain ⟨u, hu, du⟩ := hx
  obtain ⟨v, hv, dv⟩ := hy
  refine ⟨_, hu.add hv, ?_⟩
  rw [add_sub_add_comm]
  exact um_add du dv

theorem sub (hx : ValNear x a r) (hy : ValNear y b r) :
    ValNear (fun i => x i - y i) (a - b) r := by
  obtain ⟨u, hu, du⟩ := hx
  obtain ⟨v, hv, dv⟩ := hy
  refine ⟨_, hu.sub hv, ?_⟩
  rw [sub_sub_sub_comm]
  exact um_sub du dv

theorem exit (hx : ValNear x a r) (d : r < Real.exp s) (da : ‖a‖ < Real.exp s) :
    Ev i, ‖x i‖ ≤ scalePower s i := by
  obtain ⟨z, hz, dz⟩ := hx
  exact (hz.eventually_lt (um_pass_lt (dz.trans_lt d) da)).mono fun _ hi => hi.le

end ValNear

end AsymptoticField

end

end OAI.Analysis
