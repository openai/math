module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWhitneyRound

-- end internal

/-!
# Finite order Whitney extension

The theorem `extension` below realizes a field of tapes (jets in our axes
coordinates) as the jets of a `C^n` function, assuming the usual matching
condition on a closed set. We also give a quantitative version, and prepare
methods based on short paths for the applications (Graph, Limit, Extend).

Main steps:
* Pointwise criterion for a putative extension field to be actual jets.
* Propagation of jet comparisons along arcs; in particular comparing
  model polynomials by propagation along segments.
* Blend estimate for local approximations (uniform over scales).
* The grid for blending on the complement.
* Construction, matching up to the boundary and global bounds.
* Further tools: matching by passage to limits.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Whitney

set_option autoImplicit false

open Set Filter
open scoped Topology Accelerate FastAdditive

variable {ι E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ}

@[expose] public section

/-- Tapes within error `B` (top order) on scale `r`. -/
def Close (r B : ℝ) (i j : Tape ι F n) : Prop :=
  ∀ w, dist (i w) (j w) ≤ B * r ^ (n-w.val.length)

variable [Axes E ι] [Fintype ι]

/-- Matching at `y` to the model at `x`, on scale their distance. -/
def Match (B : ℝ) (x : E) (i : Tape ι F n) (y : E) (j : Tape ι F n) : Prop :=
  Close (dist x y) B (tape n (i.evalAt x) y) j

/-- The Whitney little-o condition. For any positive error, the tapes
at `x y ∈ s` match to this accuracy as soon as both are close enough
to a given point `p ∈ s`. -/
structure Nice (s : Set E) (J : E → Tape ι F n) : Prop where
  symm : ∀ x ∈ s, (J x).Symm
  compat : ∀ p ∈ s, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ s, ∀ y ∈ s, dist x p < δ → dist y p < δ → Match ε x (J x) y (J y)

/-- Quantitative bound: size and matching at distances ≤ 1. -/
structure Tame (s : Set E) (J : E → Tape ι F n) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  bound : ∀ x ∈ s, ‖J x‖ ≤ B
  compat : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 1 → Match B x (J x) y (J y)

end

-- begin internal

/-! ## Bookkeeping for tapes -/

omit [NormedSpace ℝ F] in section

namespace Close

variable {i j k : Tape ι F n} {r r' B B' : ℝ}

theorem refl (i : Tape ι F n) (hr : 0 ≤ r) (hB : 0 ≤ B) : Close r B i i := by
  intro w
  rw [dist_self]
  exact mul_nonneg hB (pow_nonneg hr _)

theorem symm (h : Close r B i j) : Close r B j i := by
  intro w
  rw [dist_comm]
  exact h w

theorem trans (h : Close r B i j) (h' : Close r B' j k) : Close r (B+B') i k := by
  intro w
  rw [add_mul]
  exact (dist_triangle ..).trans (add_le_add (h w) (h' w))

theorem rad (h : Close r B i j) (hr : 0 ≤ r) (hB : 0 ≤ B) (hl : r ≤ r') :
    Close r' B i j :=
  fun w => (h w).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hl _) hB)

theorem mono (h : Close r B i j) (hr : 0 ≤ r) (hl : B ≤ B') :
    Close r B' i j :=
  fun w => (h w).trans (mul_le_mul_of_nonneg_right hl (pow_nonneg hr _))

theorem scale (h : Close r B i j) (hr : 0 ≤ r) (hB : 0 ≤ B)
    {L : ℝ} (hL : 1 ≤ L) (hl : r ≤ L * r') :
    Close r' (L^n * B) i j := by
  have hr' := nonneg_of_mul_nonneg_right (hr.trans hl) (zero_lt_one.trans_le hL)
  intro w
  refine (h.rad hr hB hl w).trans ?_
  rw [mul_pow, ← mul_assoc, mul_comm B]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hL (Nat.sub_le _ _)) hB) (pow_nonneg hr' _)

theorem unit [Fintype ι] (hB : 0 ≤ B) : Close 1 B i 0 ↔ ‖i‖ ≤ B := by
  simp only [Close, one_pow, mul_one, ← dist_pi_le_iff hB, dist_zero_right]

end Close

end

section

variable [Axes E ι] [Fintype ι]
  {i j : Tape ι F n} {x y : E}

theorem Match.mono {B B' : ℝ} (h : Match B x i y j) (hb : B ≤ B') : Match B' x i y j :=
  Close.mono h dist_nonneg hb

/-- Top-order coefficients of the model are constant. -/
theorem model_top (hi : i.Symm) {w : TapeIdx ι n} (hw : w.val.length = n) :
    tape n (i.evalAt x) y w = i w := by
  have hd (z : E) : DifferentiableAt ℝ (pds w.val (i.evalAt x)) z :=
    ((i.cAt_evalAt (k := ⊤) x z).pds w.val le_top).diff1
  have hd' (z : E) : fderiv ℝ (pds w.val (i.evalAt x)) z = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [fderiv_eq_sum]
    have hzero (a : ι) : pd a (pds w.val (i.evalAt x)) z = 0 :=
      Tape.pds_evalAt_higher hi (w := a :: w.val) (by rw [List.length_cons, hw]; omega) x z
    simp only [hzero, smul_zero, Finset.sum_const_zero, zero_apply]
  exact (is_const_of_fderiv_eq_zero hd hd' y x).trans (congrFun (Tape.tape_evalAt hi x) w)

end

/-! ## Local jet equations -/

section

variable [Axes E ι]

/-- Pointwise differential condition for a field of tapes, with partials given
by higher slots. -/
structure Actual (J : E → Tape ι F n) (x : E) : Prop where
  cts : ContinuousAt J x
  diff : ∀ w, w.val.length < n → DifferentiableAt ℝ (fun y => J y w) x
  next : ∀ w, ∀ hw : w.val.length < n, ∀ i,
    pd i (fun y => J y w) x = J x ⟨i :: w.val, hw⟩

variable {J K : E → Tape ι F n} {x : E}

theorem Actual.congr (h : Actual J x) (he : K =ᶠ[𝓝 x] J) : Actual K x :=
  have eq w := he.mono fun _ hy => congrFun hy w
  ⟨h.cts.congr_of_eventuallyEq he, fun w hw => (h.diff w hw).congr_of_eventuallyEq (eq w),
    fun w hw i => (pd_congr i (eq w)).trans ((h.next w hw i).trans (eq _).self_of_nhds.symm)⟩

theorem Actual.sub (hj : Actual J x) (hk : Actual K x) : Actual (J - K) x where
  cts := hj.cts.sub hk.cts
  diff w hw := (hj.diff w hw).sub (hk.diff w hw)
  next w hw i := (pd_sub i (hj.diff w hw) (hk.diff w hw)).trans
    (by rw [hj.next w hw i, hk.next w hw i]; rfl)

variable [Fintype ι]

theorem actual_tape {f : E → F} (hf : CAt n f x) : Actual (tape n f) x where
  cts := (hf.tape n (l := 0) (by rw [zero_add])).continuousAt
  diff w hw := (hf.pds w.val (l := 1) (by rw [add_comm]; exact_mod_cast hw)).diff1
  next _ _ _ := rfl

/-- Where locally Actual, the field is the tape of its value component. -/
theorem realize (h : ∀ᶠ y in 𝓝 x, Actual J y) :
    CAt n (fun y => (J y).value) x ∧ tape n (fun y => (J y).value) x = J x := by
  constructor
  · suffices ∀ k : ℕ, ∀ w, w.val.length + k = n →
        CAt k (fun y => J y w) x from this n ⟨[], by simp⟩ (zero_add n)
    intro k
    induction k with
    | zero =>
      intro w _
      exact contDiffAt_zero.mpr ⟨_, h, fun _ hy =>
        (continuousAt_pi.mp hy.cts w).continuousWithinAt⟩
    | succ k ih =>
      intro w hw
      have hw' : w.val.length < n := by omega
      rw [Nat.cast_succ]
      refine .succ_of_pd (h.mono fun _ hy => hy.diff w hw') fun i =>
        (ih ⟨i :: w.val, hw'⟩ ?_).congr (h.mono fun _ hy => hy.next w hw' i)
      change w.val.length+1 + k = n
      omega
  · suffices ∀ w, ∀ hw, pds w (fun y => (J y).value) =ᶠ[𝓝 x] fun y => J y ⟨w, hw⟩ from
      funext fun w => (this w.val w.property).self_of_nhds
    intro w
    induction w with
    | nil => exact fun _ => EventuallyEq.refl _ _
    | cons i w ih =>
      intro hw
      have hw' : w.length < n := hw
      filter_upwards [h, (ih hw'.le).eventuallyEq_nhds] with y hy he
      exact (pd_congr i he).trans (hy.next ⟨w, hw'.le⟩ hw' i)

/-- The boundary criterion. -/
theorem actual_of_match (hs : (J x).Symm)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, Match ε x (J x) y (J y)) :
    Actual J x := by
  let P := tape n ((J x).evalAt x)
  have ha : Actual P x := actual_tape ((J x).cAt_evalAt x x)
  have hp : P x = J x := Tape.tape_evalAt hs x
  have hd (w : TapeIdx ι n) (hw : w.val.length < n) :
      HasFDerivAt (fun y => J y w) (fderiv ℝ (fun y => P y w) x) x := by
    suffices hz : HasFDerivAt (fun y => J y w - P y w) (0 : E →L[ℝ] F) x by
      simpa only [zero_add, sub_add_cancel] using hz.fun_add (ha.diff w hw).hasFDerivAt
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [h ε hε, Metric.ball_mem_nhds x zero_lt_one] with y hy hm
    rw [hp, sub_self, sub_zero, zero_apply, sub_zero, ← dist_eq_norm]
    refine ((Close.symm hy) w).trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    rw [dist_comm, ← dist_eq_norm]
    exact (pow_le_pow_of_le_one dist_nonneg (Metric.mem_ball.mp hm).le
      (show 1 ≤ n-w.val.length by omega)).trans_eq (pow_one _)
  refine ⟨continuousAt_pi.mpr fun w => ?_, fun w hw => (hd w hw).differentiableAt,
    fun w hw i => (pd_of _ (hd w hw)).trans ((ha.next w hw i).trans (congrFun hp _))⟩
  rcases w.property.lt_or_eq with hw | hw
  · exact (hd w hw).continuousAt
  · rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h (ε/2) (half_pos hε)] with y hy
    have he := hy w
    rw [model_top hs hw, hw, Nat.sub_self, pow_zero, mul_one, dist_comm] at he
    exact he.trans_lt (half_lt_self hε)

end

/-! ## Estimates along short arcs

For a field satisfying the jet equations along a path, top-order bounds
there plus bounds on all slots at the start give bounds on all slots
throughout. Induct on the number of derivatives remaining; each step
uses the mean value theorem and brings a factor of the speed bound. We use
this for differences of fields, to compare to a reference polynomial. -/

section

variable {s : Set E} {L : ℝ} {x y : E}
variable {B r : ℝ}

theorem unit_bound {f f' : ℝ → F} (hf : ∀ t ∈ span01, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ span01, ‖f' t‖ ≤ B) {t : ℝ} (ht : t ∈ span01) :
    ‖f t - f 0‖ ≤ B := by
  refine ((convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hf t ht).hasDerivWithinAt) hb zero_in ht).trans ?_
  rw [sub_zero, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_right ((norm_nonneg _).trans (hb t ht)) ht.2

theorem Arc.range_bound (a : Arc s L x y) {t : ℝ} (ht : t ∈ span01) :
    dist (a.path t) x ≤ L * dist x y := by
  simpa only [a.start, dist_eq_norm] using unit_bound a.deriv a.speed ht

variable [Axes E ι] [Fintype ι]

variable (E) in
/-- Coordinate contraction constant. -/
def charge : ℝ :=
  ∑ i : ι, ‖Axes.coord i (E := E)‖

theorem charge_nonneg : 0 ≤ charge E :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

variable (E) in
/-- Fixed factor in comparison along paths. -/
def fee (n : ℕ) (L : ℝ) : ℝ := (1 + charge E * L)^n

theorem one_le_fee (hL : 0 ≤ L) : 1 ≤ fee E n L :=
  one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg charge_nonneg hL))

theorem fee_pos (hL : 0 ≤ L) : 0 < fee E n L := zero_lt_one.trans_le (one_le_fee hL)

variable {J K : E → Tape ι F n}

theorem Arc.variation (a : Arc s L x y) (hj : ∀ z ∈ s, Actual J z) (w : TapeIdx ι n)
    (hw : w.val.length < n) (hd : dist x y ≤ r) (hL : 0 ≤ L)
    (hb : ∀ i t, t ∈ span01 → ‖J (a.path t) ⟨i :: w.val, hw⟩‖ ≤ B)
    {t : ℝ} (ht : t ∈ span01) :
    ‖J (a.path t) w - J x w‖ ≤ charge E * (L*r) * B := by
  rw [← congrArg J a.start]
  refine unit_bound (fun t ht => ((hj _ (a.mem ht)).diff w hw).hasFDerivAt.comp_hasDerivAt
    t (a.deriv t ht)) (fun t ht => ?_) ht
  have hv := (a.speed t ht).trans (mul_le_mul_of_nonneg_left hd hL)
  have hr := (norm_nonneg _).trans hv
  rw [fderiv_eq_sum, charge, Finset.sum_mul, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => (norm_smul_le ..).trans ?_
  rw [(hj _ (a.mem ht)).next w hw]
  exact mul_le_mul ((Axes.coord i).le_opNorm_of_le hv)
    (hb i t ht) (norm_nonneg _) (mul_nonneg (norm_nonneg _) hr)

/-- Propagate closeness along an arc given top-order control. -/
theorem Arc.compare (a : Arc s L x y) (hj : ∀ z ∈ s, Actual J z) (hk : ∀ z ∈ s, Actual K z)
    (hL : 0 ≤ L) (hd : dist x y ≤ r) (hB : 0 ≤ B)
    (hx : Close r B (J x) (K x))
    (htop : ∀ w : TapeIdx ι n, w.val.length = n → ∀ t ∈ span01,
      dist (J (a.path t) w) (K (a.path t) w) ≤ B) :
    Close r (fee E n L * B) (J y) (K y) := by
  have hr := dist_nonneg.trans hd
  let D := J - K
  have hf z hz : Actual D z := (hj z hz).sub (hk z hz)
  simp only [Close, dist_eq_norm] at hx htop ⊢
  let c := 1 + charge E * L
  have hc : 1 ≤ c := le_add_of_nonneg_right (mul_nonneg charge_nonneg hL)
  have aux (m : ℕ) : ∀ w : TapeIdx ι n, w.val.length + m = n → ∀ t ∈ span01,
      ‖D (a.path t) w‖ ≤ c^m * B * r^m := by
    induction m with
    | zero =>
      simpa only [Nat.add_zero, pow_zero, one_mul, mul_one] using! htop
    | succ m ih =>
      intro w hw t ht
      have hm : 1 ≤ c^m := one_le_pow₀ hc
      have hvar := a.variation hf w (by omega) hd hL
        (fun i => ih _ (show w.val.length+1 + m = n by omega)) ht
      have hbase := hx w
      rw [show n - w.val.length = m+1 by omega] at hbase
      calc
        _ ≤ ‖D (a.path t) w - D x w‖ + ‖D x w‖ := norm_le_norm_sub_add ..
        _ ≤ charge E * (L*r) * (c^m * B * r^m) + c^m * B * r^(m+1) :=
          add_le_add hvar (hbase.trans (mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_left hB hm) (pow_nonneg hr _)))
        _ = _ := by
          rw [pow_succ, pow_succ]
          generalize c^m = p
          dsimp only [c]
          ring
  intro w
  rw [← a.finish]
  exact (aux _ w (Nat.add_sub_of_le w.property) 1 one_in).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hc (Nat.sub_le _ _)) hB) (pow_nonneg hr _))

/-- Match the endpoint tapes, with error controlled by top-order variation. -/
theorem Arc.endpoints (a : Arc s L x y) (hj : ∀ z ∈ s, Actual J z)
    (hs : (J x).Symm) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (htop : ∀ w : TapeIdx ι n, w.val.length = n → ∀ t ∈ span01,
      dist (J (a.path t) w) (J x w) ≤ B) :
    Match (fee E n L * B) x (J x) y (J y) := by
  refine a.compare (fun z _ => actual_tape ((J x).cAt_evalAt x z)) hj hL le_rfl hB ?_ ?_
  · rw [Tape.tape_evalAt hs]
    exact Close.refl _ dist_nonneg hB
  · intro w hw t ht
    rw [model_top hs hw, dist_comm]
    exact htop w hw t ht

end

/-! ## Model estimates for the extension -/

section

variable [Axes E ι] [Fintype ι] {r B : ℝ} {p q x : E} {i j : Tape ι F n}

variable (E) in
def factor (n : ℕ) : ℝ := 4^n * fee E n 1

theorem factor_ge : 1 ≤ factor E n :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_fee zero_le_one)

theorem factor_nn : 0 ≤ factor E n := zero_le_one.trans factor_ge

/-- Compare polynomial fields (constant top-order slots) by propagation on a segment
and rescaling. -/
theorem poly_close {J K : E → Tape ι F n}
    (hj : ∀ y, Actual J y) (hk : ∀ y, Actual K y)
    (htop : ∀ w : TapeIdx ι n, w.val.length = n → ∀ y, J y w = J q w ∧ K y w = K q w)
    (hB : 0 ≤ B) (h : Close (4*r) B (J q) (K q)) (hx : dist x q ≤ 4*r) :
    Close r (factor E n * B) (J x) (K x) := by
  rw [factor, mul_assoc]
  refine Close.scale ?_ (dist_nonneg.trans hx)
    (mul_nonneg (fee_pos zero_le_one).le hB) (by norm_num) le_rfl
  obtain ⟨a⟩ := seg_arc (x := q) (y := x) (subset_univ _)
  refine a.compare (fun y _ => hj y) (fun y _ => hk y)
    zero_le_one (dist_comm q x ▸ hx) hB h ?_
  intro w hw t _
  rw [(htop w hw _).1, (htop w hw _).2]
  simpa only [hw, Nat.sub_self, pow_zero, mul_one] using h w

theorem models_close (hi : i.Symm) (hj : j.Symm) (hB : 0 ≤ B)
    (hpq : dist p q ≤ 4*r) (hx : dist x q ≤ 4*r)
    (hm : Match B p i q j) :
    Close r (factor E n * B) (tape n (i.evalAt p) x) (tape n (j.evalAt q) x) := by
  refine poly_close (fun y => actual_tape (i.cAt_evalAt p y))
    (fun y => actual_tape (j.cAt_evalAt q y)) ?_ hB ?_ hx
  · intro w hw y
    simp only [model_top hi hw, model_top hj hw, and_self]
  · rw [Tape.tape_evalAt hj]
    exact Close.rad hm dist_nonneg hB hpq

theorem model_small (hi : i.Symm) (hB : 0 ≤ B)
    (hb : ‖i‖ ≤ B) (hx : dist x p ≤ 1) (hr : 1 ≤ 4*r) :
    Close r (factor E n * B) (tape n (i.evalAt p) x) 0 := by
  rw [← tape_zero (x := x)]
  refine poly_close (fun y => actual_tape (i.cAt_evalAt p y))
    (fun _ => actual_tape (.const _)) ?_ hB ?_ (hx.trans hr)
  · intro w hw y
    simp only [model_top hi hw, tape_zero, and_self]
  · rw [Tape.tape_evalAt hi, tape_zero]
    exact ((Close.unit hB).mpr hb).rad zero_le_one hB hr

end

/-! ## Finite blending

Take weights (rescaled bumps); divide by their sum to get blending coefficients.
Given lower bounds on the sum and the bump radii, if the inputs are close in jet to
a reference at a suitable scale, so is their blend, with a uniform constant. -/

section

def weight (b : E → ℝ) (R : E → ℝ) (c x : E) : ℝ :=
  b ((R c)⁻¹ • (x-c))

def den (b : E → ℝ) (R : E → ℝ) (s : Finset E) (x : E) : ℝ :=
  ∑ c ∈ s, weight b R c x

def blend (b : E → ℝ) (R : E → ℝ) (f : E → E → F) (s : Finset E) (x : E) : F :=
  (den b R s x)⁻¹ • ∑ c ∈ s, weight b R c x • f c x

/-- Conditions for a finite smooth blend at one point. -/
structure Blends (n k : ℕ) (b : E → ℝ) (R : E → ℝ) (f : E → E → F) (s : Finset E)
    (x : E) (r : ℝ) : Prop where
  bump : ContDiff ℝ n b
  reg (c : E) : c ∈ s → CAt n (f c) x
  card : s.card ≤ k
  pos : 0 < r
  localize (c : E) : c ∈ s → dist x c ≤ r ∧ r ≤ 2 * R c
  one : 1 ≤ den b R s x

variable {k : ℕ} {b : E → ℝ} {R : E → ℝ} {f : E → E → F} {s : Finset E}
  {x : E} {r : ℝ}

theorem Blends.weight_reg (h : Blends n k b R f s x r) (c : E) :
    CAt n (weight b R c) x :=
  (h.bump.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))).contDiffAt

theorem Blends.den_reg (h : Blends n k b R f s x r) :
    CAt n (den b R s) x :=
  ContDiffAt.sum fun c _ => h.weight_reg c

theorem Blends.smooth (h : Blends n k b R f s x r) :
    CAt n (blend b R f s) x :=
  (h.den_reg.inv (zero_lt_one.trans_le h.one).ne').smul
    (ContDiffAt.sum fun c hc => (h.weight_reg c).smul (h.reg c hc))

theorem Blends.sub (h : Blends n k b R f s x r) (g : E → F) :
    (fun y => blend b R f s y - g y) =ᶠ[𝓝 x]
    blend b R (fun c y => f c y - g y) s := by
  filter_upwards [h.den_reg.continuousAt.eventually_ne (zero_lt_one.trans_le h.one).ne'] with y hy
  simp only [blend, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [← den, inv_smul_smul₀ hy]

variable [Axes E ι]

variable (F) in
/-- Comparison estimate for blending any such data. -/
def BlendBound (n k : ℕ) (b : E → ℝ) (C : ℝ) : Prop :=
  ∀ {R} {f : E → E → F} {s x r}, Blends n k b R f s x r →
    ∀ {g : E → F}, CAt n g x → ∀ {B : ℝ}, 0 ≤ B →
      (∀ c ∈ s, Close r B (tape n (f c) x) (tape n g x)) →
      Close r (C*B) (tape n (blend b R f s) x) (tape n g x)

end

section
open Gauge

/-!
We use sequences and the symbol calculus to get the uniform constant
in BlendBound. Centered, rescaled bumps have unit symbol size,
and summing costs bounded cardinality.
-/

variable [Axes E ι]

section

theorem cost_eq {r : ℝ} (hr : 0 < r) (B : ℝ)
    {w : List ι} (hw : w.length ≤ n) :
    B * r^n * r⁻¹^w.length = B * r^(n-w.length) := by
  rw [inv_pow, mul_assoc, pow_sub₀ _ hr.ne' hw]

variable {x : ℋ E} {f g : ℋ (E → F)} {r B : ℋ ℝ}

theorem sym_sub
    (hr : Ev (0 < r)) (hf : Ev (CAt n f x)) (hg : Ev (CAt n g x))
    (hb : Ev (Close r B (tape n f x) (tape n g x))) :
    ordinary.Sym n (fun y => f y - g y) x (fun _ => r⁻¹) (B*r^n) := by
  refine Sym.of_iso_cost (UCAt.of_ev ?_) ?_
  · evt [hf, hg]
    exact hf.sub hg
  · intro w hw _
    apply Dom.of_le
    evt [hr, hf, hg, hb]
    have hwn : w.length ≤ n := by exact_mod_cast hw
    rw [cost_eq hr B hwn, pds_sub w (hf.lower hw) (hg.lower hw), ← dist_eq_norm]
    exact (hb ⟨w, hwn⟩).trans (le_abs_self _)

theorem of_sym_sub [Fintype ι]
    (hr : Ev (0 < r)) (hB : Ev (0 ≤ B)) (hf : Ev (CAt n f x)) (hg : Ev (CAt n g x))
    (hs : ordinary.Sym n (fun y => f y - g y) x (fun _ => r⁻¹) (B*r^n)) :
    Ev (Close r (Cur.n * B) (tape n f x) (tape n g x)) := by
  apply eventually_all.mpr
  rintro ⟨w, hw⟩
  change Ev (dist (pds w f x) (pds w g x) ≤ Cur.n * B * r ^ (n-w.length))
  have hw' : (w.length : ℕ∞) ≤ n := by exact_mod_cast hw
  obtain ⟨C, hC⟩ := hs.bound_iso w hw'
  obtain ⟨m, hm⟩ := exists_nat_gt C
  evt [hr, hB, hf, hg, hC, Ev.le_n m] with hr hB hf hg hC hn
  have hp := mul_nonneg hB (pow_nonneg hr.le (n-w.length))
  rw [cost_eq hr B hw, pds_sub _ (hf.lower hw') (hg.lower hw'), abs_of_nonneg hp] at hC
  rw [mul_assoc, dist_eq_norm]
  exact hC.trans (mul_le_mul_of_nonneg_right (hm.le.trans (Nat.cast_le.mpr hn)) hp)

end

variable [Fintype ι] {k : ℕ}

theorem sym_weight {b : E → ℝ} (hb : ContDiff ℝ n b)
    {x c : ℋ E} {r : ℋ ℝ} {R : ℋ (E → ℝ)}
    (hr : Ev (0 < r)) (hc : Ev (dist x c ≤ r ∧ r ≤ 2 * R c)) :
    ordinary.Sym n (weight b R c) x (fun _ => r⁻¹) 1 := by
  have hp : Ev (0 < R c) := by
    evt [hr, hc]
    exact pos_of_mul_pos_right (hr.trans_le hc.2) (by norm_num)
  have hz : ordinary.Drift n (fun y => (R c)⁻¹ • y) x (fun _ => r⁻¹) 1 := by
    apply Drift.of_linear ((R c)⁻¹ • ContinuousLinearMap.id ℝ E)
    intro i
    apply Dom.of_const (C := 2 * ‖axis E i‖)
    evt [hr, hc, hp]
    change ‖(R c)⁻¹ • axis E i‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_mul, abs_of_pos (by positivity),
      mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← div_eq_mul_inv, le_div_iff₀ hr, inv_mul_le_iff₀ hp, mul_comm]
    exact hc.2
  have hz' : ordinary.Drift n (fun y => (R c)⁻¹ • (y-c)) x (fun _ => r⁻¹) 1 := by
    simp only [smul_sub]
    exact hz.sub (.const _)
  have : FiniteDimensional ℝ E := Axes.finiteDimensional
  apply hz'.smooth (S := univ) (g := b) (fun _ _ => hb.contDiffAt)
  apply Safe.of_norm_le (.const (mem_univ 2))
  evt [hp, hc]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hp,
    ← dist_eq_norm, mul_comm]
  exact hc.1.trans hc.2

section
variable {b : E → ℝ} {x : ℋ E} {s : ℋ (Finset E)} {r B : ℋ ℝ}
  {R : ℋ (E → ℝ)} {f : ℋ (E → E → F)} {g : ℋ (E → F)}

theorem blend_sequence (h : Ev (Blends n k b R f s x r))
    (hg : Ev (CAt n g x)) (hB : Ev (0 ≤ B))
    (hb : Ev (∀ c ∈ s, Close r B (tape n (f c) x) (tape n g x))) :
    Ev (Close r (Cur.n*B) (tape n (blend b R f s) x) (tape n g x)) := by
  have hr : Ev (0 < r) := h.mono fun h => h.pos
  have hk : ordinary.Dom (s.card : ℋ ℝ) 1 := by
    apply Dom.of_const (C := k)
    evt [h]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), abs_one, mul_one]
    exact Nat.cast_le.mpr h.card
  have hd : ContDiff ℝ n b := Ev.const_iff.mp (h.mono fun h => h.bump)
  have hw (c : ℋ E) (hc : Ev (c ∈ s)) :
      ordinary.Sym n (weight b R c) x (fun _ => r⁻¹) 1 :=
    sym_weight hd hr (by evt [h, hc]; exact h.localize c hc)
  have hd : ordinary.Sym n (den b R s) x (fun _ => r⁻¹) 1 := Sym.hsum_one hk hw
  have hi := hd.inv (by
    apply Dom.of_le
    evt [h]
    rw [norm_one, abs_norm]
    exact h.one.trans (le_abs_self _))
    (h.mono fun h => (zero_lt_one.trans_le h.one).ne')
  have hs : ordinary.Sym n (fun y => ∑ c ∈ s, weight b R c y • (f c y - g y))
      x (fun _ => r⁻¹) (1 * (B*r^n)) := by
    apply Sym.hsum_one (f := fun c y => weight b R c y • (f c y - g y)) hk
    intro c hc
    exact (hw c hc).smul (sym_sub hr (by evt [h, hc]; exact h.reg c hc) hg
      (by evt [hb, hc]; exact hb c hc))
  apply of_sym_sub hr hB (h.mono fun h => h.smooth) hg
  have hp := hi.smul hs
  simp only [one_mul, inv_one] at hp
  exact hp.congr (h.mono fun h => h.sub g)

end

variable (F) in
theorem blend_bound (n k : ℕ) (b : E → ℝ) :
    ∃ C : ℝ, 0 < C ∧ BlendBound F n k b C := by
  have he : Ev (BlendBound F n k b Cur.n) := by
    unfold BlendBound
    simp only [Ev.forall_iff, Ev.imp_iff]
    exact fun R f s x r h g hg B hB hb => blend_sequence h hg hB
      (Ev.forall_iff.mpr fun c => Ev.imp_iff.mpr (hb c))
  exact Ev.const_iff.mp (by
    evt [he, Ev.le_n 1] with he hn
    exact ⟨_, Nat.cast_pos.mpr hn, he⟩)

end

/-! ## The grid and local blending

Given a Lipschitz radius field, build a net at that scale. Use only centers whose
bumps can matter locally at an evaluation point: these form a uniformly finite set.
The set need not be locally constant; changes contribute zero. -/

section
open Metric

structure Bell (n : ℕ) (b : E → ℝ) : Prop where
  smooth : ContDiff ℝ n b
  nonneg (x : E) : 0 ≤ b x
  one (x : E) : ‖x‖ ≤ 1/8 → b x = 1
  bound (x : E) : b x ≠ 0 → ‖x‖ ≤ 1/3

theorem bell_exists [FiniteDimensional ℝ E] (n : ℕ) : ∃ b : E → ℝ, Bell n b := by
  let b : ContDiffBump (0 : E) := ⟨1/8, 1/3, by norm_num, by norm_num⟩
  refine ⟨b, b.contDiff, fun _ => b.nonneg, ?_, ?_⟩
  · exact fun x h => b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr h)
  · intro x hx
    by_contra! h
    exact hx (b.zero_of_le_dist (by rw [dist_zero_right]; exact h.le))

/-- A net (we only care about the centers where radius is positive). -/
structure Net (r : E → ℝ) (N : Set E) : Prop where
  sep : N.Pairwise (fun x y => min (r x) (r y) ≤ 8 * dist x y)
  cover (x : E) : 0 < r x → ∃ c ∈ N, 8 * dist x c ≤ r c

omit [NormedSpace ℝ E] in
theorem net_exists (r : E → ℝ) : ∃ N, Net r N := by
  let R (x y : E) := min (r x) (r y) ≤ 8 * dist x y
  have : Std.Symm R := ⟨fun x y h => by dsimp [R]; rw [dist_comm, min_comm]; exact h⟩
  obtain ⟨N, hN, hm⟩ := zorn_subset {N : Set E | N.Pairwise R} fun c hs h =>
    ⟨⋃₀ c, (pairwise_sUnion h.directedOn).mpr (fun _ h => hs h), fun _ => subset_sUnion_of_mem⟩
  change N.Pairwise R at hN
  refine ⟨N, hN, fun x hx => ?_⟩
  by_contra! hc
  have h : (insert x N).Pairwise R :=
    hN.insert_of_symm (fun y hy _ => (min_le_right ..).trans (hc y hy).le)
  have bad := hc x (hm h (subset_insert ..) (mem_insert _ _))
  rw [dist_self, mul_zero] at bad
  exact lt_asymm hx bad

def Lips (r : E → ℝ) : Prop := ∀ x y, r x ≤ r y + dist x y

/-- Finite active-center sets at each point of positive radius. -/
structure Grid (k : ℕ) (r : E → ℝ) where
  N : Set E
  lip : Lips r
  net : Net r N
  act : E → Finset E
  mem (x : E) : 0 < r x → ∀ c, c ∈ act x ↔ c ∈ N ∧ 2 * dist x c ≤ r c
  card (x : E) : (act x).card ≤ k

variable {r : E → ℝ} {x y c : E}

omit [NormedSpace ℝ E] in
theorem Lips.compare (h : Lips r) (hc : 2 * dist x c ≤ r c) :
    dist x c ≤ r x ∧ r x ≤ 2 * r c ∧ r c ≤ 2 * r x := by
  have h' := h c x
  rw [dist_comm] at h'
  constructor
  · linarith only [hc, h']
  constructor
  · linarith only [hc, h x c, dist_nonneg (x := x) (y := c)]
  · linarith only [hc, h']

theorem grid_exists [FiniteDimensional ℝ E] :
    ∃ k, ∀ r : E → ℝ, Lips r → Nonempty (Grid k r) := by
  obtain ⟨t, _, ht, ht'⟩ := (isCompact_closedBall (0 : E) 1).finite_cover_balls
    (by norm_num : (0 : ℝ) < 1/32)
  refine ⟨t.ncard, fun r hr => ?_⟩
  obtain ⟨N, hN⟩ := net_exists r
  have aux (x : E) : ∃ s : Finset E, (0 < r x → ∀ c, c ∈ s ↔ c ∈ N ∧ 2 * dist x c ≤ r c) ∧
      s.card ≤ t.ncard := by
    by_cases hx : 0 < r x
    swap
    · exact ⟨∅, fun h => (hx h).elim, Nat.zero_le _⟩
    let s := {c | c ∈ N ∧ 2 * dist x c ≤ r c}
    let f (c : E) := (r x)⁻¹ • (c-x)
    have cover : ∀ c ∈ s, ∃ y ∈ t, dist (f c) y < 1/32 := by
      intro c hc
      have h := (hr.compare hc.2).1
      suffices h : f c ∈ closedBall 0 1 by
        obtain ⟨y, hy, h⟩ := mem_iUnion₂.mp (ht' h)
        exact ⟨y, hy, h⟩
      dsimp only [f]
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hx).le,
        inv_mul_le_iff₀ hx, mul_one, ← dist_eq_norm, dist_comm]
      exact h
    choose! g hg hg' using cover
    have inj : InjOn g s := by
      intro a ha b hb he
      by_contra ne
      have h : dist (f a) (f b) < 1/16 := by
        refine (dist_triangle_right _ _ (g a)).trans_lt ?_
        have h := hg' b hb
        rw [← he] at h
        linarith only [h, hg' a ha]
      rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hx).le, inv_mul_lt_iff₀ hx, ← dist_eq_norm] at h
      rcases min_le_iff.mp (hN.sep ha.1 hb.1 ne) with h' | h'
      · linarith only [h, h', (hr.compare ha.2).2.1]
      · linarith only [h, h', (hr.compare hb.2).2.1]
    have sub : g '' s ⊆ t := image_subset_iff.mpr (fun _ => hg _)
    have sf := (ht.subset sub).of_finite_image inj
    refine ⟨sf.toFinset, fun _ _ => sf.mem_toFinset, ?_⟩
    simpa only [ncard_eq_toFinset_card s sf] using ncard_le_ncard_of_injOn g hg inj ht
  choose act mem card using aux
  exact ⟨N, hr, hN, act, mem, card⟩

variable {k : ℕ} {b : E → ℝ}

namespace Grid
variable (g : Grid k r)

omit [NormedSpace ℝ E] in
theorem compare (hx : 0 < r x) (hc : c ∈ g.act x) :
    dist x c ≤ r x ∧ r x ≤ 2 * r c ∧ r c ≤ 2 * r x :=
  g.lip.compare ((g.mem x hx c).mp hc).2

omit [NormedSpace ℝ E] in
theorem pos (hx : 0 < r x) (hc : c ∈ g.act x) : 0 < r c :=
  pos_of_mul_pos_right (hx.trans_le (g.compare hx hc).2.1) (by norm_num)

theorem one (hb : Bell n b) (hx : 0 < r x) :
    1 ≤ den b r (g.act x) x := by
  obtain ⟨c, hc, hd⟩ := g.net.cover x hx
  have hm := (g.mem x hx c).mpr ⟨hc,
    (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 8) dist_nonneg).trans hd⟩
  have hp := g.pos hx hm
  have h : weight b r c x = 1 := by
    apply hb.one
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_le_iff₀ hp,
      ← dist_eq_norm]
    linarith only [hd]
  rw [← h, den]
  exact Finset.single_le_sum (f := fun c => weight b r c x) (fun _ _ => hb.nonneg _) hm

theorem vanish (hb : Bell n b) {p : E} (hp : 0 < r p) (hx : 0 < r x)
    (hy : dist x y < r x / 16) (c : E) (hc : c ∈ g.act p) (hn : c ∉ g.act x) :
    weight b r c y = 0 := by
  by_contra he
  have hp' := g.pos hp hc
  have h := hb.bound _ he
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp').le, inv_mul_le_iff₀ hp', ← dist_eq_norm] at h
  exact hn ((g.mem x hx c).mpr ⟨((g.mem p hp c).mp hc).1,
    by linarith only [hp', hy, h, dist_triangle x y c, g.lip x c]⟩)

theorem stable (hb : Bell n b) (f : E → E → F) (hx : 0 < r x) :
    (fun y => blend b r f (g.act y) y) =ᶠ[𝓝 x] blend b r f (g.act x) := by
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨r x / 16, by positivity, fun y hy => ?_⟩
  rw [dist_comm] at hy
  have hy' : 0 < r y := by linarith only [hx, hy, g.lip x y]
  have h := g.vanish hb hy' hx hy
  have h' := g.vanish hb hx hy' (y := y) (by rw [dist_self]; positivity)
  have hd : den b r (g.act y) y = den b r (g.act x) y :=
    Finset.sum_congr_of_eq_on_inter h h' (fun _ _ _ => rfl)
  simp only [blend, hd]
  congr 1
  exact Finset.sum_congr_of_eq_on_inter
    (fun c hc hn => by rw [h c hc hn, zero_smul])
    (fun c hc hn => by rw [h' c hc hn, zero_smul]) (fun _ _ _ => rfl)

end Grid

/-! ## Truncated distance to the closed set -/

structure Radius (s : Set E) (r : E → ℝ) (q : E → E) : Prop where
  lip : Lips r
  le (x y : E) : y ∈ s → r x ≤ dist x y
  pos (x : E) : x ∉ s → 0 < r x
  cap (x : E) : r x ≤ 1
  near (x : E) : r x ≤ 1/2 → q x ∈ s ∧ dist x (q x) ≤ r x

omit [NormedSpace ℝ E] in
theorem radius_exists [ProperSpace E] {s : Set E} (hs : IsClosed s) : ∃ r q, Radius s r q := by
  by_cases hn : s.Nonempty
  · choose q hq hqd using hs.exists_infDist_eq_dist hn
    refine ⟨fun x => min 1 (infDist x s), q, ?_, ?_, ?_, fun _ => min_le_left .., ?_⟩
    · intro x y
      simp only [← min_add_add_right]
      exact min_le_min (le_add_of_nonneg_right dist_nonneg) infDist_le_infDist_add_dist
    · exact fun x y hy => (min_le_right ..).trans (infDist_le_dist_of_mem hy)
    · exact fun _ hx => lt_min zero_lt_one ((hs.notMem_iff_infDist_pos hn).mp hx)
    · intro x hx
      have hx' := (min_le_iff.mp hx).resolve_left (by norm_num)
      rw [min_eq_right (hx'.trans (by norm_num))]
      exact ⟨hq x, (hqd x).symm.le⟩
  · exact ⟨fun _ => 1, id, fun _ _ => le_add_of_nonneg_right dist_nonneg,
      fun _ y hy => (hn ⟨y, hy⟩).elim, fun _ _ => zero_lt_one,
      fun _ => le_rfl, fun _ h => by norm_num at h⟩

/-! ## Construction off the closed set

Fix data, grid and blend bound together (`Work`). At small radius, compare
all active models to one reference model (at a nearest point); by the blend
bound we then control the mix jet by the same reference. For global bounds
at larger radius all active models are controlled even without matching.
In both cases the cost only depends on the fixed space, order and blending
constants. -/

variable [Axes E ι] [Fintype ι] {s : Set E} {J : E → Tape ι F n}

structure Work (s : Set E) (J : E → Tape ι F n) (C : ℝ) where
  closed : IsClosed s
  nice : Nice s J
  r : E → ℝ
  q : E → E
  rad : Radius s r q
  k : ℕ
  grid : Grid k r
  b : E → ℝ
  bell : Bell n b
  Cpos : 0 < C
  bound : BlendBound F n k b C

namespace Work

variable {C : ℝ} (w : Work s J C)

/-- Model assigned to a center. Cut off to zero away from the set. -/
def assign (c : E) : E → F :=
  if w.r c ≤ 1/2 then (J (w.q c)).evalAt (w.q c) else fun _ => 0

def mix (x : E) : F := blend w.b w.r w.assign (w.grid.act x) x

theorem blends (hx : x ∉ s) :
    Blends n w.k w.b w.r w.assign (w.grid.act x) x (w.r x) := by
  have hp := w.rad.pos x hx
  refine ⟨w.bell.smooth, ?_, w.grid.card x, hp, ?_, w.grid.one w.bell hp⟩
  · intro c _
    unfold assign
    split
    · exact Tape.cAt_evalAt _ _ _
    · exact .const _
  · intro c hc
    have h := w.grid.compare hp hc
    exact ⟨h.1, h.2.1⟩

theorem mix_eq (hx : x ∉ s) :
    w.mix =ᶠ[𝓝 x] blend w.b w.r w.assign (w.grid.act x) :=
  w.grid.stable w.bell w.assign (w.rad.pos x hx)

theorem smooth (hx : x ∉ s) : CAt n w.mix x :=
  (w.blends hx).smooth.congr (w.mix_eq hx)

variable {B : ℝ}

theorem mix_close (hx : x ∉ s) (hB : 0 ≤ B)
    {g : E → F} (hg : CAt n g x)
    (hh : ∀ c ∈ w.grid.act x, Close (w.r x) (factor E n * B) (tape n g x) (tape n (w.assign c) x)) :
    Close (w.r x) (C * (factor E n * B)) (tape n g x) (tape n w.mix x) := by
  rw [tape_congr (w.mix_eq hx)]
  exact (w.bound (w.blends hx) hg (mul_nonneg factor_nn hB)
    (fun c hc => (hh c hc).symm)).symm

/-- Small radius: if data match with bound B locally, mix jets
approximate the nearest-point model at scale r. -/
theorem near (hx : x ∉ s) (hr : w.r x ≤ 1/4) (hB : 0 ≤ B)
    (hm : ∀ y ∈ s, dist (w.q x) y ≤ 4 * w.r x →
      Match B (w.q x) (J (w.q x)) y (J y)) :
    Close (w.r x) (C * (factor E n * B))
      (tape n ((J (w.q x)).evalAt (w.q x)) x) (tape n w.mix x) := by
  apply w.mix_close hx hB (Tape.cAt_evalAt _ _ _)
  intro c hc
  have hp := w.rad.pos x hx
  obtain ⟨hd, _, hd'⟩ := w.grid.compare hp hc
  have hc' : w.r c ≤ 1/2 := by linarith only [hr, hd']
  obtain ⟨hq, hqd⟩ := w.rad.near x (hr.trans (by norm_num))
  obtain ⟨hq', hqd'⟩ := w.rad.near c hc'
  have h1 : dist x (w.q c) ≤ 3 * w.r x := by
    linarith only [hd, hd', hqd', dist_triangle x c (w.q c)]
  have h2 : dist (w.q x) (w.q c) ≤ 4 * w.r x := by
    linarith only [h1, hqd, dist_triangle_left (w.q x) (w.q c) x]
  rw [assign, ite_eq_left hc']
  exact models_close (w.nice.symm _ hq) (w.nice.symm _ hq') hB h2
    (by linarith only [h1, hp]) (hm _ hq' h2)

variable (E) in
def total (n : ℕ) (C : ℝ) : ℝ := (1+C) * factor E n

theorem one_le_total (hC : 0 < C) : 1 ≤ total E n C :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hC.le) factor_ge

theorem total_mul : total E n C * B = factor E n * B + C * (factor E n * B) := by
  rw [total, mul_assoc, add_mul, one_mul]

theorem global (ht : Tame s J B) (hx : x ∉ s) :
    Close 1 (total E n C * B) (tape n w.mix x) 0 := by
  have hB := ht.nonneg
  have hp := w.rad.pos x hx
  have hD : 0 ≤ factor E n * B := mul_nonneg factor_nn hB
  have hC := mul_nonneg w.Cpos.le hD
  rw [total_mul]
  apply Close.symm
  by_cases hr : w.r x ≤ 1/4
  · obtain ⟨hq, hd⟩ := w.rad.near x (hr.trans (by norm_num))
    have h := w.near hx hr hB (fun y hy h => ht.compat _ hq _ hy (by linarith only [h, hr]))
    exact (model_small (w.nice.symm _ hq) hB (ht.bound _ hq)
      (hd.trans (w.rad.cap x)) (by norm_num)).symm.trans
      (h.rad hp.le hC (w.rad.cap x))
  · have hh : Close (w.r x) (C * (factor E n * B)) 0 (tape n w.mix x) := by
      rw [← tape_zero (x := x)]
      apply w.mix_close hx hB (.const _)
      intro c hc
      rw [tape_zero]
      unfold assign
      split
      next h =>
        obtain ⟨hq, hd⟩ := w.rad.near c h
        have hxc := ((w.grid.mem x hp c).mp hc).2
        exact (model_small (w.nice.symm _ hq) hB (ht.bound _ hq)
          (by linarith only [dist_triangle x c (w.q c), hd, hxc, h]) (by linarith only [hr])).symm
      · rw [tape_zero]
        exact Close.refl _ hp.le hD
    exact (hh.rad hp.le hC (w.rad.cap x)).mono zero_le_one (le_add_of_nonneg_left hD)

/-! ## Matching up to the boundary

Read the final candidate field: given tapes on the set, mix jets off it.
For a point on the set compare its model against candidate jets nearby.
On the complement we go via the local reference model again (as above);
now at the larger scale of the distance between the points. This gives
exactly small matching errors for our pointwise criterion. -/

open Classical in
def allJets (x : E) : Tape ι F n :=
  if x ∈ s then J x else tape n w.mix x

theorem boundary (hx : x ∈ s) (hB : 0 < B) :
    ∀ᶠ y in 𝓝 x, Match (total E n C * B) x (J x) y (w.allJets y) := by
  obtain ⟨δ, hδ, hm⟩ := w.nice.compat x hx B hB
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨min (1/4) (δ/6), by positivity, fun y hy => ?_⟩
  obtain ⟨hy, hy'⟩ := lt_min_iff.mp hy
  unfold allJets
  split
  next h =>
    exact (hm x hx y h (by rwa [dist_self]) (by linarith only [hy', hδ])).mono
      (le_mul_of_one_le_left hB.le (one_le_total w.Cpos))
  next h =>
    have hp := w.rad.pos y h
    have hr := w.rad.le y x hx
    have hr' := hr.trans hy.le
    obtain ⟨hq, hd⟩ := w.rad.near y (hr'.trans (by norm_num))
    have hq' : dist (w.q y) x ≤ 2 * dist y x := by
      linarith only [dist_triangle (w.q y) y x, dist_comm y (w.q y), hd, hr]
    have hqδ : dist (w.q y) x < δ := by linarith only [hq', hy', hδ]
    have hm' := w.near h hr' hB.le (fun z hz hzd =>
      hm _ hq _ hz hqδ (by
        linarith only [dist_triangle z (w.q y) x, dist_comm z (w.q y), hq', hzd, hr, hy']))
    rw [total_mul]
    unfold Match
    rw [dist_comm x y]
    have hC := mul_nonneg w.Cpos.le (mul_nonneg (factor_nn (E := E) (n := n)) hB.le)
    refine Close.trans ?_ (hm'.rad hp.le hC hr)
    exact models_close (w.nice.symm _ hx) (w.nice.symm _ hq) hB.le
      (by linarith only [dist_comm (w.q y) x, hq', hr, hp]) (by linarith only [hd, hr, hp])
      (hm _ hx _ hq (by rwa [dist_self]) hqδ)

theorem actual (x : E) : Actual w.allJets x := by
  by_cases hx : x ∈ s
  · have he : w.allJets x = J x := ite_eq_left hx
    apply actual_of_match
    · rw [he]
      exact w.nice.symm x hx
    · intro ε hε
      rw [he]
      have hp : 0 < total E n C := zero_lt_one.trans_le (one_le_total w.Cpos)
      simpa only [mul_div_cancel₀ ε hp.ne'] using w.boundary hx (div_pos hε hp)
  · refine (actual_tape (w.smooth hx)).congr ?_
    filter_upwards [w.closed.isOpen_compl.mem_nhds hx] with y hy
    exact ite_eq_right hy

theorem bound_all (ht : Tame s J B) (x : E) : ‖w.allJets x‖ ≤ total E n C * B := by
  have hT := one_le_total (E := E) (n := n) w.Cpos
  unfold allJets
  split
  next hx => exact (ht.bound x hx).trans (le_mul_of_one_le_left ht.nonneg hT)
  next hx => exact (Close.unit (mul_nonneg (zero_le_one.trans hT) ht.nonneg)).mp (w.global ht hx)

end Work

end

-- end internal

/-! ## Extension theorem -/

variable (E F) [Axes E ι] [Fintype ι] in
/-- Finite order Whitney extension.

For a `Nice` field of tapes on a closed set, there is a global function of
class `C^n` realizing them. If also `Tame`, we get a uniform global bound
through order `n`, controlled linearly by the tame bound. -/
public theorem extension (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s : Set E) (J : E → Tape ι F n), IsClosed s → Nice s J →
        ∃ f : E → F, ContDiff ℝ n f ∧ EqOn (tape n f) J s ∧
          (∀ B, Tame s J B → ∀ x, ‖tape n f x‖ ≤ C * B) := /-impl-/ by
  have : FiniteDimensional ℝ E := Axes.finiteDimensional
  obtain ⟨b, hb⟩ := bell_exists (E := E) n
  obtain ⟨k, hk⟩ := grid_exists (E := E)
  obtain ⟨C, hC, h⟩ := blend_bound F n k b
  refine ⟨Work.total E n C, zero_lt_one.trans_le (Work.one_le_total hC), ?_⟩
  intro s J hs hJ
  obtain ⟨r, q, hr⟩ := radius_exists hs
  obtain ⟨g⟩ := hk r hr.lip
  let w : Work s J C := ⟨hs, hJ, r, q, hr, k, g, b, hb, hC, h⟩
  have h (x : E) := realize (x := x) (Eventually.of_forall w.actual)
  refine ⟨_, contDiff_iff_contDiffAt.mpr (fun x => (h x).1), ?_, ?_⟩
  · intro x hx
    exact (h x).2.trans (ite_eq_left hx)
  · intro B ht x
    rw [(h x).2]
    exact w.bound_all ht x

-- begin internal

/-! ## One extra derivative

Tools to apply the theorem in Graph and Limit. Uniform jet bounds through
one extra derivative give matching along short arcs with error proportional
to distance. These quantitative bounds pass to limits, allowing extension
even when we only have paths between a dense set of endpoint pairs. -/

section

variable [Axes E ι] [Fintype ι]
  {x y : E} {s : Set E} {J : E → Tape ι F n}

/-- A closed quantitative condition giving Lipschitz continuity and matching
with error proportional to distance. -/
structure PairBound (D : ℝ) (x : E) (i : Tape ι F n) (y : E) (j : Tape ι F n) : Prop where
  symm : i.Symm
  bound : ‖i‖ ≤ D
  lip : dist i j ≤ D * dist x y
  compat : Match (D * dist x y) x i y j

structure Uniform (s : Set E) (J : E → Tape ι F n) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  pair : ∀ x ∈ s, ∀ y ∈ s, PairBound D x (J x) y (J y)

variable {D : ℝ}

theorem PairBound.limit {A : Type} {l : Filter A} [l.NeBot]
    {X Y : A → E} {I J : A → Tape ι F n} {i j : Tape ι F n}
    (hp : ∀ᶠ a in l, PairBound D (X a) (I a) (Y a) (J a))
    (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y))
    (hi : Tendsto I l (𝓝 i)) (hj : Tendsto J l (𝓝 j)) :
    PairBound D x i y j := by
  have hd : Tendsto (fun a => D * dist (X a) (Y a)) l (𝓝 (D * dist x y)) :=
    tendsto_const_nhds.mul (hx.dist hy)
  refine ⟨?_, le_of_tendsto hi.norm (hp.mono fun _ h => h.bound),
    le_of_tendsto_of_tendsto (hi.dist hj) hd (hp.mono fun _ h => h.lip), ?_⟩
  · exact fun _ _ hw => tendsto_nhds_unique_of_eventuallyEq
      (tendsto_pi_nhds.mp hi _) (tendsto_pi_nhds.mp hi _) (hp.mono fun _ h => h.symm hw)
  · have ha : Tendsto (fun a => tape n ((I a).evalAt (X a)) (Y a))
        l (𝓝 (tape n (i.evalAt x) y)) := by
      classical
      simp only [Tape.tape_evalAt_eq]
      have hr := (Axes.repr E).continuous.continuousAt.tendsto.comp (hy.sub hx)
      have hs := Tape.cAt_eval_joint (k := ⊤) (i, Axes.repr E (y-x))
      have ht := (hs.tape_joint (h := Tape.eval) n (l := 0) le_top).continuousAt
      -- Block expected type: inferring the intermediate function from a
      -- composition unification problem here would be expensive.
      exact (ht.tendsto.comp (hi.prodMk_nhds hr) :)
    exact fun w => le_of_tendsto_of_tendsto
      ((tendsto_pi_nhds.mp ha w).dist (tendsto_pi_nhds.mp hj w))
      (hd.mul ((hx.dist hy).pow _)) (hp.mono fun _ h => h.compat w)

theorem Uniform.tame (h : Uniform s J D) : Tame s J D :=
  ⟨h.nonneg, fun x hx => (h.pair x hx x hx).bound,
    fun x hx y hy hd => (h.pair x hx y hy).compat.mono (mul_le_of_le_one_right h.nonneg hd)⟩

theorem nice_of_local (h : ∀ p ∈ s, ∃ r : ℝ, 0 < r ∧ ∃ D, Uniform (s ∩ Metric.ball p r) J D) :
    Nice s J := by
  constructor
  · intro p hp
    obtain ⟨r, hr, _, hu⟩ := h p hp
    exact (hu.pair p ⟨hp, Metric.mem_ball_self hr⟩ p ⟨hp, Metric.mem_ball_self hr⟩).symm
  · intro p hp ε hε
    obtain ⟨r, hr, D, hu⟩ := h p hp
    have hD := hu.nonneg
    let a := ε / (D+1)
    have ha : 0 < a := div_pos hε (by positivity)
    refine ⟨min r (a/2), by positivity, fun x hx y hy hx' hy' => ?_⟩
    obtain ⟨xr, xs⟩ := lt_min_iff.mp hx'
    obtain ⟨yr, ys⟩ := lt_min_iff.mp hy'
    have hd : dist x y ≤ a := by linarith only [dist_triangle_right x y p, xs, ys]
    refine (hu.pair x ⟨hx, xr⟩ y ⟨hy, yr⟩).compat.mono ?_
    calc
      _ ≤ D*a := mul_le_mul_of_nonneg_left hd hD
      _ ≤ (D+1)*a := by rw [add_mul, one_mul]; exact le_add_of_nonneg_right ha.le
      _ = _ := mul_div_cancel₀ ε (by positivity)

theorem Uniform.nice (h : Uniform s J D) : Nice s J :=
  nice_of_local fun _ _ => ⟨1, zero_lt_one, D, h.nonneg, fun _ hx _ hy => h.pair _ hx.1 _ hy.1⟩

theorem Uniform.extend [CompleteSpace F] (h : Uniform s J D) :
    ∃ J', Uniform (closure s) J' D ∧ EqOn J' J s := by
  let J' (x : E) := (map J (𝓝[s] x)).lim
  have he (x : E) (hx : x ∈ closure s) : Tendsto J (𝓝[s] x) (𝓝 (J' x)) := by
    have := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hl : LipschitzOnWith ⟨D, h.nonneg⟩ J s :=
      lipschitzOnWith_iff_dist_le_mul.mpr fun _ hy _ hz => (h.pair _ hy _ hz).lip
    exact ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le
      hl.uniformContinuousOn inf_le_right).le_nhds_lim
  refine ⟨J', ⟨h.nonneg, fun x hx y hy => ?_⟩, fun x hx => ?_⟩
  · have := mem_closure_iff_nhdsWithin_neBot.mp hx
    have := mem_closure_iff_nhdsWithin_neBot.mp hy
    exact PairBound.limit (l := 𝓝[s] x ×ˢ 𝓝[s] y) (I := fun z => J z.1) (J := fun z => J z.2)
      (by
        filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin]
          with z hz using h.pair _ hz.1 _ hz.2)
      (tendsto_fst.mono_right nhdsWithin_le_nhds)
      (tendsto_snd.mono_right nhdsWithin_le_nhds)
      ((he x hx).comp tendsto_fst) ((he y hy).comp tendsto_snd)
  · exact tendsto_nhds_unique ((he x (subset_closure hx)).mono_left (pure_le_nhdsWithin hx))
      (by rw [tendsto_pure_left]; exact pure_le_nhds _)

variable {f : E → F} {L B : ℝ}

theorem Arc.pair (a : Arc s L x y) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hf : COn (n+1) f s)
    (hb : ∀ z ∈ s, ∀ w, w.length ≤ n+1 → ‖pds w f z‖ ≤ B) :
    PairBound (fee E (n+1) L * B) x (tape n f x) y (tape n f y) := by
  have hx : x ∈ s := a.start ▸ a.mem zero_in
  have hf' : COn n f s := hf.lower le_self_add
  have hf'' : COn (↑(n+1)) f s := by rw [Nat.cast_add, Nat.cast_one]; exact hf
  let M := 1 + charge E * L
  have hq : charge E * L ≤ M := le_add_of_nonneg_left zero_le_one
  have hM := (mul_nonneg charge_nonneg hL).trans hq
  have hMb := mul_nonneg (mul_nonneg hM hB) (dist_nonneg (x := x) (y := y))
  have he : fee E (n+1) L * B * dist x y = fee E n L * (M * B * dist x y) := by
    simp only [fee, M, pow_succ, mul_assoc]
  have hv (w : TapeIdx ι n) (t : ℝ) (ht : t ∈ span01) :
      dist (tape n f (a.path t) w) (tape n f x w) ≤ M * B * dist x y := by
    rw [dist_eq_norm]
    have h := a.variation (fun z hz => actual_tape (hf'' z hz))
      ⟨w.val, Nat.le_succ_of_le w.property⟩ (Nat.lt_succ_of_le w.property) le_rfl hL
      (fun i _ ht => hb _ (a.mem ht) (i :: w.val) (Nat.succ_le_succ w.property)) ht
    calc
      _ ≤ _ := h
      _ = charge E * L * B * dist x y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hq hB) dist_nonneg
  have hs := tape_symm (hf' x hx)
  have hd : 0 ≤ fee E (n+1) L * B := mul_nonneg (fee_pos hL).le hB
  refine ⟨hs, (pi_norm_le_iff_of_nonneg hd).mpr fun w => ?_,
    (dist_pi_le_iff (mul_nonneg hd dist_nonneg)).mpr fun w => ?_, ?_⟩
  · exact (hb x hx w.val (Nat.le_succ_of_le w.property)).trans
      (le_mul_of_one_le_left hB (one_le_fee hL))
  · have h := hv w 1 one_in
    rw [a.finish, dist_comm] at h
    rw [he]
    exact h.trans (le_mul_of_one_le_left hMb (one_le_fee hL))
  · rw [he]
    exact a.endpoints (fun z hz => actual_tape (hf' z hz)) hs hL hMb (fun w _ => hv w)

theorem uniform_jets (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hf : COn (n+1) f s)
    (hb : ∀ z ∈ s, ∀ w, w.length ≤ n+1 → ‖pds w f z‖ ≤ B)
    (hd : ∀ x ∈ s, ∀ y ∈ s,
      (x, y) ∈ closure {z : E × E | Nonempty (Arc s L z.1 z.2)}) :
    Uniform s (tape n f) (fee E (n+1) L * B) := by
  refine ⟨mul_nonneg (fee_pos hL).le hB, fun x hx y hy => ?_⟩
  have := mem_closure_iff_nhdsWithin_neBot.mp (hd x hx y hy)
  let l := 𝓝[{z : E × E | Nonempty (Arc s L z.1 z.2)}] (x, y)
  have hl : Tendsto id l (𝓝 (x, y)) := tendsto_id.mono_right nhdsWithin_le_nhds
  have hc z hz := (actual_tape ((hf z hz).lower (l := n) le_self_add)).cts
  refine PairBound.limit (l := l) ?_ hl.fst_nhds hl.snd_nhds
    ((hc x hx).tendsto.comp hl.fst_nhds) ((hc y hy).tendsto.comp hl.snd_nhds)
  filter_upwards [self_mem_nhdsWithin]
  rintro z ⟨a⟩
  exact a.pair hL hB hf hb

end

-- end internal

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Whitney
