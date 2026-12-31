module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSlab
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDynamics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

-- internal

/-!
# Cylinder coordinate tools

For the conventions in `Coords` and `Slab`:

* regularity/thickness of domains;
* chart transition in the open annulus, including derivative inverse;
* using `Good` on either side of the overlap (in particular
  `SwitchTime`, causal orientations and radial gain);
* echoes, scales, periodicity.

See `Segment` for some immediate consequences for rays.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Set

variable {x : X 4} {s : Side} {R : ℝ} {I : Set ℝ} {k : ℕ∞}

/-! ## Domains -/

@[simp]
theorem Side.other_other (s : Side) : s.other.other = s := by cases s <;> rfl

@[simp]
theorem rad_cons (t : ℝ) (y : X 3) : rad (X.cons t y) = len y := rfl

@[fun_prop]
theorem continuous_rad : Continuous rad := /-impl-/
  continuous_len.comp X.continuous_tail

theorem rad_nonneg (x : X 4) : 0 ≤ rad x := /-impl-/
  len_nonneg _

theorem rad_pos : 0 < rad x ↔ X.tail x ≠ 0 := /-impl-/
  len_pos

theorem rad_cAt (hx : 0 < rad x) : CAt k rad x := /-impl-/
  (contDiffAt_len (rad_pos.mp hx)).comp _ X.contDiff_tail.contDiffAt

theorem fderiv_rad (hx : 0 < rad x) (v : X 4) :
    fderiv ℝ rad x v = ang (X.tail x) ⬝ᵥ X.tail v := /-impl-/ by
  unfold rad ang
  rw [fderiv_len_comp X.differentiable_tail.differentiableAt (rad_pos.mp hx),
    smul_dotProduct, (show fderiv ℝ X.tail x = X.tailL 3 from (X.tailL 3).fderiv),
    X.tailL_apply, smul_eq_mul, div_eq_inv_mul]

theorem r_cAt (hx : 0 < rad x) : CAt k (r s) x := /-impl-/ by
  cases s
  · exact rad_cAt hx
  · exact contDiffAt_const.sub (rad_cAt hx)

theorem fderiv_r (hx : 0 < rad x) (v : X 4) :
    fderiv ℝ (r s) x v = -s.sign * fderiv ℝ rad x v := /-impl-/ by
  cases s
  · rw [Side.sign, neg_neg, one_mul]; rfl
  · change fderiv ℝ (fun y => 1.5 - rad y) x v = _
    rw [Side.sign, neg_mul, one_mul,
      ((rad_cAt hx).diff1.hasFDerivAt.const_sub _).fderiv]; rfl

-- begin internal

private theorem ball_as (R : ℝ) :
    ball R = toEuclid.toHomeomorph ⁻¹' Metric.closedBall 0 R := by
  ext x
  change len x ≤ R ↔ dist (toEuclid x) 0 ≤ R
  rw [dist_zero_right, norm_toEuclid]

-- end internal

theorem ball_compact (R : ℝ) : IsCompact (ball R) := /-impl-/ by
  rw [ball_as, Homeomorph.isCompact_preimage]
  exact isCompact_closedBall _ _

theorem ball_convex (R : ℝ) : Convex ℝ (ball R) := /-impl-/ by
  rw [ball_as]
  exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).linear_preimage
    toEuclid.toLinearMap

theorem ball_interior (R : ℝ) : interior (ball R) = {x | len x < R} := /-impl-/ by
  rw [ball_as, ← Homeomorph.preimage_interior, interior_closedBall']
  ext x
  change dist (toEuclid x) 0 < R ↔ len x < R
  rw [dist_zero_right, norm_toEuclid]

theorem ball_lip (h : 0 < R) : LipDomain (ball R) := /-impl-/
  lipDomain_len_le h

theorem ball_uniqueDiffOn (h : 0 < R) : UniqueDiffOn ℝ (ball R) := /-impl-/
  (ball_lip h).uniqueDiffOn

theorem tube_mem : x ∈ tube R ↔ rad x ≤ R := Iff.rfl

@[simp]
theorem tube_mem_cons {t : ℝ} {y : X 3} : X.cons t y ∈ tube R ↔ y ∈ ball R := /-impl-/
  Iff.rfl

theorem tube_closed (R : ℝ) : IsClosed (tube R) := /-impl-/
  isClosed_le continuous_rad continuous_const

theorem tube_convex (R : ℝ) : Convex ℝ (tube R) := /-impl-/
  (ball_convex R).linear_preimage (X.tailL 3).toLinearMap

-- begin internal

private def splitTime : X 4 ≃L[ℝ] ℝ × X 3 :=
  (X.consEquiv 3).toContinuousLinearEquiv.symm

-- end internal

theorem tube_interior (R : ℝ) : interior (tube R) = {x | rad x < R} := /-impl-/ by
  have eq : tube R = splitTime.toHomeomorph ⁻¹' (univ ×ˢ ball R) := by
    ext x
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  rw [eq, ← Homeomorph.preimage_interior, interior_prod_eq,
    interior_univ, ball_interior]
  ext x
  exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

theorem tube_frontier (R : ℝ) : frontier (tube R) = {x | rad x = R} := /-impl-/ by
  rw [frontier, (tube_closed R).closure_eq, tube_interior]
  ext x
  change rad x ≤ R ∧ ¬ rad x < R ↔ _
  rw [not_lt, ← le_antisymm_iff]; rfl

theorem tube_lip (h : 0 < R) : LipDomain (tube R) := /-impl-/ by
  apply LipDomain.of_convex (tube_convex R)
  rw [tube_interior]
  refine ⟨X.cons 0 0, ?_⟩
  rwa [mem_ofPred_eq, rad_cons, len_zero]

theorem tube_thick (h : 0 < R) : tube R ⊆ closure (interior (tube R)) := /-impl-/ by
  rw [(tube_lip h).closure_interior]
  exact subset_closure

theorem tube_uniqueDiffOn (h : 0 < R) : UniqueDiffOn ℝ (tube R) := /-impl-/
  (tube_lip h).uniqueDiffOn

theorem over_closed : IsClosed over := /-impl-/
  (isClosed_le continuous_const continuous_rad).inter (tube_closed _)

theorem over_lip : LipDomain over := /-impl-/ by
  have eq : over = tube 1 \ interior (tube 0.5) := by
    rw [tube_interior]
    ext x
    change _ ↔ rad x ≤ 1 ∧ ¬ rad x < 0.5
    rw [not_lt, and_comm]
    exact Iff.rfl
  rw [eq]
  apply (tube_lip zero_lt_one).diff (tube_lip (by norm_num)).interior_domain
  rw [(tube_lip (by norm_num : (0 : ℝ) < 0.5)).closure_interior,
    (tube_closed _).closure_eq, tube_interior]
  intro x hx
  exact lt_of_le_of_lt (tube_mem.mp hx) (by norm_num)

theorem over_thick : over ⊆ closure (interior over) := /-impl-/ by
  rw [over_lip.closure_interior]
  exact subset_closure

theorem over_uniqueDiffOn : UniqueDiffOn ℝ over := /-impl-/
  over_lip.uniqueDiffOn

theorem over_mem : x ∈ over ↔ 0.5 ≤ rad x ∧ rad x ≤ 1 := Iff.rfl

theorem over_subset : over ⊆ tube 1 := fun _ h => h.2

-- begin internal

private theorem slab_as : slab I = splitTime ⁻¹' (I ×ˢ ball 1) := by
  ext x
  exact and_comm

-- end internal

theorem slab_compact (h : IsCompact I) : IsCompact (slab I) := /-impl-/ by
  rw [slab_as]
  exact splitTime.toHomeomorph.isCompact_preimage.mpr (h.prod (ball_compact 1))

theorem slab_closed (h : IsClosed I) : IsClosed (slab I) := /-impl-/
  (tube_closed _).inter (h.preimage (continuous_apply _))

theorem slab_convex (h : Convex ℝ I) : Convex ℝ (slab I) := /-impl-/ by
  rw [slab_as]
  exact (h.prod (ball_convex 1)).linear_preimage splitTime.toLinearMap

theorem slab_lip (h : LipDomain I) : LipDomain (slab I) := /-impl-/ by
  rw [slab_as]
  exact (h.prod (ball_lip zero_lt_one)).preimage_cle _

theorem slab_mem : x ∈ slab I ↔ x ∈ tube 1 ∧ x 0 ∈ I := Iff.rfl

theorem early_convex (s : Side) : Convex ℝ (early s) := /-impl-/ by
  cases s
  · exact convex_Ici _
  · exact convex_Iic _

theorem early_lip (s : Side) : LipDomain (early s) := /-impl-/ by
  apply LipDomain.of_convex (early_convex s)
  cases s
  · rw [early, interior_Ici]
    exact nonempty_Ioi
  · rw [early, interior_Iic]
    exact nonempty_Iio

theorem slab_early_thick (s : Side) :
    slab (early s) ⊆ closure (interior (slab (early s))) := /-impl-/ by
  rw [(slab_lip (early_lip s)).closure_interior]
  exact subset_closure

theorem slab_early_uniqueDiffOn (s : Side) : UniqueDiffOn ℝ (slab (early s)) := /-impl-/
  (slab_lip (early_lip s)).uniqueDiffOn

/-! ## Transition -/

theorem over_rad (hx : x ∈ over) : rad x ∈ Ioo (0 : ℝ) 1.5 := /-impl-/ by
  exact ⟨lt_of_lt_of_le (by norm_num) hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩

@[simp]
theorem cross_time (s : Side) (x : X 4) : cross s x 0 = r s x - x 0 := rfl

theorem rad_cross (hx : rad x ∈ Ioo (0 : ℝ) 1.5) :
    rad (cross s x) = 1.5 - rad x := /-impl-/ by
  rw [cross, rad_cons, len_smul, abs_of_pos (div_pos (sub_pos.mpr hx.2) hx.1)]
  exact div_mul_cancel₀ _ hx.1.ne'

theorem r_cross (hx : rad x ∈ Ioo (0 : ℝ) 1.5) :
    r s.other (cross s x) = r s x := /-impl-/ by
  cases s
  · rw [Side.other, r, r, rad_cross hx, sub_sub_cancel]
  · exact rad_cross hx

theorem ang_cross (hx : rad x ∈ Ioo (0 : ℝ) 1.5) :
    ang (X.tail (cross s x)) = ang (X.tail x) := /-impl-/ by
  change (rad (cross s x))⁻¹ • _ = (rad x)⁻¹ • _
  rw [rad_cross hx, cross, X.tail_cons, smul_smul, div_eq_mul_inv,
    inv_mul_cancel_left₀ (sub_pos.mpr hx.2).ne']

theorem cross_over (hx : x ∈ over) : cross s x ∈ over := /-impl-/ by
  rw [over_mem, rad_cross (over_rad hx), le_sub_comm, sub_le_comm]
  constructor
  · exact hx.2.trans (by norm_num)
  · exact le_trans (by norm_num) hx.1

theorem cross_cross (hx : rad x ∈ Ioo (0 : ℝ) 1.5) :
    cross s.other (cross s x) = x := /-impl-/ by
  apply X.ext_tail
  · rw [cross_time, r_cross hx, cross_time, sub_sub_cancel]
  · rw [cross, X.tail_cons, rad_cross hx, sub_sub_cancel, cross, X.tail_cons,
      smul_smul, ← inv_div (1.5 - rad x),
      inv_mul_cancel₀ (div_pos (sub_pos.mpr hx.2) hx.1).ne', one_smul]

-- begin internal

private theorem first_cAt (x : X 4) : CAt k (fun y : X 4 => y 0) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff.contDiffAt

-- end internal

theorem cross_cAt (hx : 0 < rad x) : CAt k (cross s) x := /-impl-/ by
  have hr := rad_cAt (k := k) hx
  have ht := (r_cAt (s := s) (k := k) hx).sub (first_cAt x)
  have h := ((contDiffAt_const (c := (1.5 : ℝ))).sub hr).div hr hx.ne'
  exact X.contDiff_cons.contDiffAt.comp _
    (ht.prodMk (h.smul X.contDiff_tail.contDiffAt))

theorem cross_mm (hx : rad x ∈ Ioo (0 : ℝ) 1.5) :
    (jac (cross s.other) (cross s x)).mm (jac (cross s) x) = Mat.one 4 := /-impl-/ by
  have h : 0 < rad (cross s x) := (rad_cross hx).symm ▸ sub_pos.mpr hx.2
  rw [← jac_comp (cross_cAt h).diff1 (cross_cAt hx.1).diff1, ← jac_id x]
  apply jac_congr
  exact (continuous_rad.continuousAt.eventually (isOpen_Ioo.mem_nhds hx)).mono
    fun y hy => cross_cross hy

theorem cross_inv (hx : rad x ∈ Ioo (0 : ℝ) 1.5) :
    (jac (cross s) x).inv = jac (cross s.other) (cross s x) := /-impl-/
  Mat.inv_eq_left_inv (cross_mm hx)

theorem cross_det (hx : rad x ∈ Ioo (0 : ℝ) 1.5) :
    (jac (cross s) x).det ≠ 0 := /-impl-/
  Mat.det_ne_of_left_inv (cross_mm hx)

theorem cross_pull (hx : rad x ∈ Ioo (0 : ℝ) 1.5) (g : GField) :
    pullMetric (cross s) (pullMetric (cross s.other) g) x = g x := /-impl-/ by
  unfold pullMetric
  rw [cross_cross hx, ← Mat.pull_mm, cross_mm hx, Mat.pull_one]

theorem cross_early (hx : x ∈ over) (ht : x 0 ≤ 0.49) :
    cross .outer x ∈ slab (early .inner) := /-impl-/ by
  refine ⟨over_subset (cross_over hx), ?_⟩
  rw [cross_time, r]
  rw [early, mem_Ici]
  rw [sub_nonneg, le_sub_iff_add_le]
  exact (add_le_add ht hx.2).trans (by norm_num)

/-! ## Switching clocks -/

/-- Along future curves at unit speed in the current clock,
`dr/dt > 1` since `r` is the sum of the clocks. -/
theorem SwitchTime.speed {g : GField} (sw : SwitchTime g s x)
    (hx : 0 < rad x) (good : Temporal (g x))
    {v : X 4} (hv : Future (g x) dtCov v) (hn : v ≠ 0) :
    v 0 < fderiv ℝ (r s) x v := /-impl-/ by
  have pos := good.isTime_iff.mp sw v hv hn
  change 0 < ((jac (cross s) x).mv v) 0 at pos
  rw [jac_mv] at pos
  let π : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have h₁ := π.hasFDerivAt.comp x (cross_cAt (s := s) hx).diff1.hasFDerivAt
  have h₂ := (r_cAt (s := s) hx).diff1.hasFDerivAt.sub π.hasFDerivAt
  rw [← sub_pos]
  change 0 < (fderiv ℝ (r s) x - π) v
  rw [h₂.unique h₁]
  exact pos

theorem SwitchTime.rad_speed {g : GField} (sw : SwitchTime g s x)
    (hx : 0 < rad x) (good : Temporal (g x))
    {v : X 4} (hv : Future (g x) dtCov v) (ht : v 0 = 1) :
    s.sign * fderiv ℝ rad x v < -1 := /-impl-/ by
  have hn : v ≠ 0 := by rintro rfl; exact zero_ne_one ht
  have h := sw.speed hx good hv hn
  rw [ht, fderiv_r hx, neg_mul] at h
  simpa only [neg_neg] using neg_lt_neg h

theorem SwitchTime.time_r {g : GField} (sw : SwitchTime g s x)
    (hx : 0 < rad x) (good : Temporal (g x)) :
    IsTime (g x) dtCov (fun i => pd i (r s) x) := /-impl-/ by
  rw [good.isTime_iff]
  intro v hv hn
  have hp := good.dot_pos hv hn
  rw [dtCov_dot] at hp
  have ht := hp.trans (sw.speed hx good hv hn)
  rw [fderiv_eq_sum] at ht
  rw [dotProduct_comm]
  exact ht

-- begin internal

private theorem row_time (A : Mat 4) : A.tp.mv dtCov = A 0 :=
  funext (A.tp.mv_axis_apply 0)

-- end internal

theorem SwitchTime.pull {g : GField} (sw : SwitchTime g s.other (cross s x))
    (hx : rad x ∈ Ioo (0 : ℝ) 1.5) (good : GoodAt k g (cross s x)) :
    GoodAt k (pullMetric (cross s) g) x ∧ SwitchTime (pullMetric (cross s) g) s x := /-impl-/ by
  have eq : (jac (cross s) x).tp.mv (jac (cross s.other) (cross s x) 0) = dtCov := by
    rw [← row_time (jac _ _), ← Mat.mm_mv, ← Mat.tp_mm, cross_mm hx,
      Mat.tp_one, Mat.one_mv]
  have det := cross_det (s := s) hx
  constructor
  · have hc := cross_cAt (k := k) (s := s) hx.1
    apply TemporalAt.of_symm
    · exact (good.smooth.chain hc).pull (jac_reg (cross_cAt hx.1))
    · have h := (good.temporal.oriented sw).pull det
      rw [eq] at h
      exact h
    · exact (hc.continuousAt.eventually good.eventually_temporal).mono
        fun _ hy => hy.lorentz.symm.pull _
  · have h := (isTime_pull det).mpr (good.temporal.isTime_symm sw)
    rw [eq, row_time] at h
    exact h

theorem SwitchTime.future {g h : GField} (sw : SwitchTime g s x)
    (good : Temporal (g x)) (agree : g x = pullMetric (cross s) h x)
    {v : X 4} (hv : Future (g x) dtCov v) :
    Future (h (cross s x)) dtCov ((jac (cross s) x).mv v) := /-impl-/ by
  rw [← future_pull, row_time]
  have h' := (good.future_iff sw).mp hv
  rw [agree] at h'
  exact h'

variable {g : Pair}

-- begin internal

private theorem reverse_agree {a b : GField} (hx : x ∈ over)
    (h : b (cross s x) = pullMetric (cross s.other) a (cross s x)) :
    a x = pullMetric (cross s) b x := by
  rw [pullMetric, h]
  exact (cross_pull (over_rad hx) a).symm

private theorem over_low (hx : x ∈ over) : 0.45 ≤ rad x :=
  le_trans (by norm_num) hx.1

-- end internal

theorem Good.agree_side (h : Good k g) (s : Side) (hx : x ∈ over) :
    g s x = pullMetric (cross s) (g s.other) x := /-impl-/ by
  cases s
  · exact h.agree x hx
  · exact reverse_agree hx (h.agree _ (cross_over hx))

theorem Good.switch (h : Good k g) (s : Side) (hx : x ∈ over) :
    SwitchTime (g s) s x := /-impl-/ by
  cases s
  · exact h.both _ (over_subset hx) (over_low hx)
  · rw [SwitchTime, h.agree_side .outer hx]
    have hy := cross_over (s := .outer) hx
    exact (SwitchTime.pull (s := .outer)
      (h.both _ (over_subset hy) (over_low hy))
      (over_rad hx) (h.good .inner _ (over_subset hy))).2

theorem Good.future (h : Good k g) (hx : x ∈ over)
    {v : X 4} (hv : Future (g s x) dtCov v) :
    Future (g s.other (cross s x)) dtCov ((jac (cross s) x).mv v) := /-impl-/
  (h.switch s hx).future (h.good _ _ (over_subset hx)).temporal (h.agree_side s hx) hv

theorem Good.timelike (h : Good k g) (hx : x ∈ over)
    {v : X 4} (hv : Timelike (g s x) dtCov v) :
    Timelike (g s.other (cross s x)) dtCov ((jac (cross s) x).mv v) := /-impl-/ by
  rw [← timelike_pull, row_time]
  have h' := ((h.good _ _ (over_subset hx)).temporal.timelike_iff (h.switch s hx)).mp hv
  rw [h.agree_side s hx] at h'
  exact h'

/-- Each cylinder has regularity and strict boundary inflow (past
for interior, future for exterior). -/
theorem Good.side (h : Good k g) (s : Side) : GoodSide k s (g s) := /-impl-/ by
  refine ⟨h.good s, fun x v hr hv ht => ?_⟩
  have hx : x ∈ over := by rw [over_mem, hr]; norm_num
  exact lt_trans ((h.switch s hx).rad_speed (over_rad hx).1
    (h.good _ _ (over_subset hx)).temporal hv ht) (neg_lt_zero.mpr zero_lt_one)

theorem GoodEarly.agree_inner (h : GoodEarly k g)
    (hx : x ∈ over) (ht : cross .inner x 0 ≤ 0.49) :
    g .inner x = pullMetric (cross .inner) (g .outer) x := /-impl-/
  reverse_agree hx (h.agree _ (cross_over hx) ht)

theorem Good.early (h : Good k g) : GoodEarly k g := /-impl-/
  ⟨fun s x hx => h.good s x hx.1, fun _ hx _ => h.agree_side .outer hx,
   fun x hx => h.both x hx.1⟩

theorem Good.of_le (h : Good k g) {j : ℕ∞} (hj : j ≤ k) : Good j g := /-impl-/
  ⟨fun s x hx => (h.good s x hx).of_le hj, h.agree, h.both⟩

theorem GoodEarly.of_le (h : GoodEarly k g) {j : ℕ∞} (hj : j ≤ k) : GoodEarly j g := /-impl-/
  ⟨fun s x hx => (h.good s x hx).of_le hj, h.agree, h.both⟩

theorem GoodSide.of_le {G : GField} (h : GoodSide k s G) {j : ℕ∞} (hj : j ≤ k) :
    GoodSide j s G := /-impl-/
  ⟨fun x hx => (h.good x hx).of_le hj, h.rim⟩

/-! ## Echoes, scales, periodicity -/

theorem echo_eq (s : Side) (L : ℝ) (x : X 4) :
    echo s L x = x + X.cons (-s.sign * L) 0 := /-impl-/ by
  cases s <;> simp only [echo, Side.sign, neg_neg, neg_mul, one_mul]

@[simp]
theorem echo_zero (s : Side) (x : X 4) : echo s 0 x = x := /-impl-/ by
  rw [echo_eq, mul_zero, X.cons_zero_zero, add_zero]

theorem echo_add (s : Side) (a b : ℝ) (x : X 4) :
    echo s (a+b) x = echo s a (echo s b x) := /-impl-/ by
  rw [echo_eq, echo_eq, echo_eq, add_assoc, ← X.cons_add, add_zero,
    add_comm a b, mul_add]

@[simp]
theorem echo_tail (s : Side) (L : ℝ) (x : X 4) :
    X.tail (echo s L x) = X.tail x := /-impl-/ by
  rw [echo_eq, X.tail_add, X.tail_cons, add_zero]

theorem echo_time (s : Side) (L : ℝ) (x : X 4) :
    echo s L x 0 = x 0 - s.sign * L := /-impl-/ by
  rw [echo_eq, Pi.add_apply, X.cons_zero, neg_mul, sub_eq_add_neg]

variable {L c : ℝ} {l : LogField}

@[simp]
theorem echo_tube : echo s L x ∈ tube R ↔ x ∈ tube R := /-impl-/ by
  rw [tube_mem, tube_mem, rad, echo_tail]; rfl

@[simp]
theorem echo_over : echo s L x ∈ over ↔ x ∈ over := /-impl-/ by
  rw [over_mem, over_mem, rad, echo_tail]; rfl

@[simp]
theorem rad_echo (s : Side) (L : ℝ) (x : X 4) :
    rad (echo s L x) = rad x := /-impl-/ by
  rw [rad, echo_tail]; rfl

-- begin internal

private theorem r_echo (s : Side) (L : ℝ) (x : X 4) :
    r s (echo s L x) = r s x := by
  cases s <;> simp only [r, rad_echo]

-- end internal

theorem cross_echo (s : Side) (L : ℝ) (x : X 4) :
    cross s (echo s L x) = echo s.other L (cross s x) := /-impl-/ by
  apply X.ext_tail
  · have hs : s.other.sign = -s.sign := by cases s <;> simp only [Side.other, Side.sign, neg_neg]
    rw [cross_time, echo_time, r_echo, echo_time, cross_time,
      hs, neg_mul, sub_neg_eq_add, sub_sub_eq_add_sub]
    exact (sub_add_eq_add_sub ..).symm
  · rw [echo_tail, cross, X.tail_cons, echo_tail, rad_echo]; rfl

theorem ell_cAt (s : Side) (x : X 4) : CAt k (ell s) x := /-impl-/ by
  cases s
  · exact (first_cAt x).neg
  rcases lt_or_ge 0 (rad x) with h | h
  · have hr := r_cAt (s := .outer) (k := k) h
    have hf : CAt k (fun y => (1.15 - r .outer y) * 10) x :=
      (contDiffAt_const.sub hr).mul contDiffAt_const
    exact (first_cAt x).sub
      ((Real.smoothTransition.contDiff.contDiffAt.comp _ hf).mul hr)
  · apply (first_cAt x).congr
    have h' : rad x < 0.35 := h.trans_lt (by norm_num)
    filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds h')] with y hy
    have he : 1.15 - r .outer y ≤ 0 := by
      rw [sub_nonpos, r, le_sub_iff_add_le]
      exact (add_le_add le_rfl (le_of_lt hy)).trans (by norm_num)
    rw [ell, Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg he (by norm_num)), zero_mul, sub_zero]

theorem ell_outer (hx : r .outer x ≤ 1.05) :
    ell .outer x = x 0 - r .outer x := /-impl-/ by
  rw [ell, Real.smoothTransition.one_of_one_le (by linarith only [hx]), one_mul]

theorem ell_cross (hx : rad x ∈ Ioo (0 : ℝ) 1.5) (hr : r s x ≤ 1.05) :
    ell s.other (cross s x) = ell s x := /-impl-/ by
  cases s
  · have he : r .outer (cross .inner x) = r .inner x := r_cross (s := .inner) hx
    rw [Side.other, ell_outer (he.trans_le hr), he, cross_time, ell,
      sub_right_comm, sub_self, zero_sub]
  · rw [ell_outer hr, Side.other, ell, cross_time, neg_sub]

theorem ell_good (k : ℕ∞) (L : ℝ) : GoodScale k L 1 ell := /-impl-/ by
  refine ⟨zero_lt_one, fun s x _ => ell_cAt s x, fun s x => ?_, fun x hx => ?_⟩
  · cases s
    · rw [ell, echo_time, ell, Side.sign, neg_mul, one_mul, sub_neg_eq_add,
        neg_add, sub_eq_add_neg]
    · rw [ell, echo_time, r_echo, ell, Side.sign, sub_right_comm]
  · exact (ell_cross (s := .inner) (over_rad hx) (hx.2.trans (by norm_num))).symm

theorem GoodScale.of_le (h : GoodScale k L c l) {j : ℕ∞} (hj : j ≤ k) :
    GoodScale j L c l := /-impl-/
  ⟨h.rate, fun s => (h.reg s).lower hj, h.shift, h.agree⟩

theorem GoodScale.agree_side (h : GoodScale k L c l) (s : Side) (hx : x ∈ over) :
    l s x = l s.other (cross s x) := /-impl-/ by
  cases s
  · exact h.agree _ hx
  · have h' := h.agree _ (cross_over (s := .outer) hx)
    have he : cross .inner (cross .outer x) = x :=
      cross_cross (s := .outer) (over_rad hx)
    rw [he] at h'
    exact h'.symm

theorem Good.phys (h : Good k g) (hl : GoodScale k L c l) :
    Good k (phys l g) := /-impl-/ by
  constructor
  · intro s x hx
    exact (h.good s x hx).smul
      (((contDiffAt_const (c := (2 : ℝ))).mul (hl.reg s x hx)).exp)
      (Real.exp_pos _)
  · intro x hx
    rw [pullMetric]
    unfold Cyl.phys
    rw [Mat.smul_pull, h.agree x hx, hl.agree x hx]; rfl
  · intro x hx hr
    exact (isTime_smul (Real.exp_pos _)).mpr (h.both x hx hr)

variable {E : Type*} {f : X 4 → E}

theorem Periodic.neg (h : Periodic f L) : Periodic f (-L) := /-impl-/ by
  have p := Function.Periodic.neg h
  rwa [← X.cons_neg, neg_zero] at p

theorem Periodic.echo (h : Periodic f L) (s : Side) (x : X 4) :
    f (echo s L x) = f x := /-impl-/ by
  cases s
  · exact h x
  · exact h.neg x

theorem Periodic.int_mul (h : Periodic f L) (n : ℤ) : Periodic f (n * L) := /-impl-/ by
  have p := Function.Periodic.zsmul h n
  rwa [← Int.cast_smul_eq_zsmul ℝ, ← X.cons_smul, smul_zero] at p

theorem Periodic.nat_mul (h : Periodic f L) (n : ℕ) : Periodic f (n * L) := /-impl-/ by
  simpa only [Int.cast_natCast] using h.int_mul n

theorem Periodic.cons (h : Periodic f L) (t : ℝ) (y : X 3) :
    f (X.cons (t+L) y) = f (X.cons t y) := /-impl-/ by
  simpa only [← X.cons_add, add_zero] using h (X.cons t y)

theorem GoodScale.int_mul (h : GoodScale k L c l) (n : ℤ) :
    GoodScale k (n * L) c l := /-impl-/ by
  refine ⟨h.rate, h.reg, fun s x => ?_, h.agree⟩
  have p : Function.Periodic (fun a => l s (echo s a x) + c*a) L := by
    intro a
    dsimp only
    rw [add_comm a L, echo_add, h.shift, mul_add, ← add_assoc, sub_add_cancel]
  rw [eq_sub_iff_add_eq]
  simpa only [zero_add, echo_zero, mul_zero, add_zero, zsmul_eq_mul] using p.zsmul n 0

theorem GoodScale.phys_echo (h : GoodScale k L c l)
    (p : Periodic (g s) L) (x : X 4) :
    phys l g s (echo s L x) = Real.exp (-2*c*L) • phys l g s x := /-impl-/ by
  rw [phys, phys, p.echo, h.shift, smul_smul, ← Real.exp_add, neg_mul, neg_mul,
    neg_add_eq_sub, mul_sub, mul_assoc]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
