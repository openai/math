module

public import OAI.Analysis.AsymptoticField.GaugeSpace.DualNumberCell
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DifferentialLayer.Structure
public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.StressTransfer
public import OAI.Analysis.AsymptoticField.GaugeSpace.LayerEstimates
public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.LayerNaturality
import OAI.Analysis.AsymptoticField.MatrixNorm

/-!
# Recognition of motion variations

Paper III RF.r. At any node of the hierarchy we can form the twin of a
motion `Y` from a solenoidal Piola velocity variation `a`. This is also a
volume-preserving motion, now over dual numbers; its momentum condition
has the linearized term `gram * a + beta * ∫ a`.

Still at a single cell, we recover an exact twin lift from a given child
velocity variation. This uses variation formulas for pull and push,
proved by viewing variation *within the duals* as an ordinary derivation.
Finally, we also extend the stack structure alongside the cell structure.

Here and later, these facts are used both in physical coordinates
(at a node) and in wavelength units (going between adjacent nodes).
-/

open OAI.Analysis.AsymptoticField GaugeSpace

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.DifferentialLayer

open Matrix FirstVariation

variable {A : Type}

namespace Cell

/-! ## Twin motion -/

section
variable [CommRing A] (c : DifferentialLayer.Cell A)

/-- Twin motion. The deformation converts label displacement to parcel displacement. -/
def twin (Y a : DifferentialLayer.Vec A) : DifferentialLayer.Vec (Tgt A) :=
  both Y (DifferentialLayer.jacobian c.d Y *ᵥ (c.prim ∘ a))

theorem base_curl (x) : base (DifferentialLayer.curl c.dual.d x) =
    DifferentialLayer.curl c.d (base x) := by
  ext; simp [DifferentialLayer.curl_apply]

theorem var_curl (x) : var (DifferentialLayer.curl c.dual.d x) =
    DifferentialLayer.curl c.d (var x) := by
  ext; simp [DifferentialLayer.curl_apply]

theorem base_velocity (Y) : base (c.dual.velocity Y) = c.velocity (base Y) := rfl

theorem var_velocity (Y) : var (c.dual.velocity Y) = c.velocity (var Y) := rfl

theorem base_twin (Y a) : base (Cell.twin c Y a) = Y := rfl

theorem var_twin (Y a) : var (Cell.twin c Y a) =
    DifferentialLayer.jacobian c.d Y *ᵥ (c.prim ∘ a) := rfl

namespace Laws

variable {c} (l : c.Laws)
include l

theorem var_velocity_twin (Y a) :
    var (c.dual.velocity (Cell.twin c Y a)) =
      DifferentialLayer.jacobian c.d (c.velocity Y) *ᵥ
        (c.prim ∘ a) + DifferentialLayer.jacobian c.d Y *ᵥ a := by
  rw [var_velocity, var_twin, DifferentialLayer.Cell.velocity,
    DifferentialLayer.der_mulVec, DifferentialLayer.jacobian_map c.d l.dt_d,
    show c.dt ∘ (c.prim ∘ a) = a from funext fun _ => l.dt_prim _]
  rfl

theorem div_prim (a : DifferentialLayer.Vec A) :
    DifferentialLayer.divergence c.d (c.prim ∘ a) = c.prim (DifferentialLayer.divergence c.d a) := by
  rw [DifferentialLayer.divergence, DifferentialLayer.divergence, map_sum]
  exact Finset.sum_congr rfl fun i _ => (l.prim_d i _).symm

theorem volume_twin {Y a} (hv : c.Volume Y) (ha : DifferentialLayer.divergence c.d a = 0) :
    c.dual.Volume (Cell.twin c Y a) := by
  unfold DifferentialLayer.Cell.Volume at *
  apply stereo_ext
  · rw [base_det, DifferentialLayer.Cell.base_jacobian_d, base_twin, hv, base_one]
  · rw [var_one, var_det, DifferentialLayer.Cell.base_jacobian_d,
      base_twin, DifferentialLayer.Cell.var_jacobian_d, var_twin,
      ← (DifferentialLayer.jacobian_rows l.dd Y).piola_trace, adj_mulVec_cancel hv]
    exact (Laws.div_prim l a).trans (by rw [ha, map_zero])

/-- Varying the covelocity, up to an exact differential. -/
theorem var_cov_twin (Y a) :
    var ((DifferentialLayer.jacobian c.dual.d (Cell.twin c Y a))ᵀ *ᵥ c.dual.velocity
      (Cell.twin c Y a)) =
      DifferentialLayer.grad c.d
        ((DifferentialLayer.jacobian c.d Y *ᵥ (c.prim ∘ a)) ⬝ᵥ c.velocity Y) +
      (DifferentialLayer.gram (c.deform Y) *ᵥ a +
        DifferentialLayer.beta (c.deform Y) *ᵥ (c.prim ∘ a)) := by
  rw [var_mulVec, base_transpose, DifferentialLayer.Cell.base_jacobian_d,
    var_transpose, DifferentialLayer.Cell.var_jacobian_d,
    Laws.var_velocity_twin l, base_velocity, var_twin, base_twin, DifferentialLayer.grad_dot]
  simp only [DifferentialLayer.gram, DifferentialLayer.beta,
    DifferentialLayer.Cell.deform, sub_mulVec, mulVec_add, mulVec_mulVec]
  abel

theorem curl_twin (Y a) :
    DifferentialLayer.curl c.d (var ((DifferentialLayer.jacobian c.dual.d
      (Cell.twin c Y a))ᵀ *ᵥ c.dual.velocity (Cell.twin c Y a))) =
      DifferentialLayer.curl c.d (DifferentialLayer.gram (c.deform Y) *ᵥ a +
        DifferentialLayer.beta (c.deform Y) *ᵥ (c.prim ∘ a)) := by
  rw [Laws.var_cov_twin l, DifferentialLayer.curl_add, DifferentialLayer.curl_grad l.dd, zero_add]

theorem momentum_twin_zero {Y a r}
    (hm : c.Momentum Y 0 (base r))
    (ha : DifferentialLayer.curl c.d
      (DifferentialLayer.gram (c.deform Y) *ᵥ a + DifferentialLayer.beta
        (c.deform Y) *ᵥ (c.prim ∘ a) - var r) = 0) :
    c.dual.Momentum (Cell.twin c Y a) 0 r := by
  rw [DifferentialLayer.Cell.Momentum, DifferentialLayer.Mom,
    DifferentialLayer.force_zero, DifferentialLayer.post_zero, add_zero] at *
  apply stereo_ext
  · rwa [base_zero, base_curl, base_sub, base_mulVec]
  · rwa [var_zero, var_curl, var_sub, DifferentialLayer.curl_sub,
      Laws.curl_twin l, ← DifferentialLayer.curl_sub]

theorem momentum_of_twin {Y a S r} (hm : c.dual.Momentum (Cell.twin c Y a) S r) :
    let f := c.dual.prim ∘ DifferentialLayer.force c.dual.d
      (DifferentialLayer.jacobian c.dual.d (Cell.twin c Y a)) S
    let m := var (r - f) - DifferentialLayer.beta (c.deform Y) *ᵥ (c.prim ∘ a)
    DifferentialLayer.curl c.d (DifferentialLayer.gram (c.deform Y) *ᵥ a - m) = 0 := by
  dsimp only
  rw [sub_sub_eq_add_sub, DifferentialLayer.curl_sub, ← (Laws.curl_twin
    l), ← DifferentialLayer.curl_sub, ← var_sub, ← var_curl,
    sub_sub_eq_add_sub]
  rw [DifferentialLayer.Cell.Momentum, DifferentialLayer.Mom] at hm
  rw [hm, var_zero]

end Laws

end

/-! ## Variation of push and pull

Here we don't discuss convergence hypotheses: we just take the Shift
API as input. Later we'll get convergence automatically on adding any
variation, by using a sufficiently loose variation gauge.

Reduction to nominal commutes
with both series. On pure variations, only the nominal displacement matters.
Hence the grading derivation on dual numbers gives the desired formulas for
the variation of the push or pull of a varied quantity, using the Shift
derivative formulas of RD.
-/

section
variable [NormedCommRing A]

theorem slow_dual (c : DifferentialLayer.Cell A) (x : Tgt A) :
    c.dual.slow x ↔ c.slow (base x) ∧ c.slow (var x) :=
  ⟨fun h => ⟨congrArg base h, congrArg var h⟩, fun h => stereo_ext h.1 h.2⟩

/-- A shift together with its first variation. -/
structure DualShift [Algebra ℚ A] (c : DifferentialLayer.Cell A)
    (v : DifferentialLayer.Vec A) (vv : DifferentialLayer.Vec (Tgt A)) : Prop where
  nom : base vv = v
  plain : c.Shift v
  dual : c.dual.Shift vv

namespace DualShift

private def eps : Tgt A := both 0 1

private theorem eps_mul (x : Tgt A) : eps * x = both 0 (base x) :=
  stereo_ext (by simp [eps]) (by simp [eps])

private theorem cont : Continuous (grading : Tgt A → Tgt A) :=
  continuous_const.prodMk continuous_var

variable {c : DifferentialLayer.Cell A}
  {v : DifferentialLayer.Vec A} {vv : DifferentialLayer.Vec (Tgt A)}

private theorem commute_d (i) : Function.Commute grading (c.dual.d i) :=
  fun _ => stereo_ext (map_zero (c.d i)).symm rfl

private theorem commute_avg : Function.Commute grading c.dual.avg :=
  fun _ => stereo_ext (map_zero c.avg).symm rfl

variable [Algebra ℚ A]
variable (h : (Cell.DualShift c) v vv)
include h

theorem base_pull {x} (hx : c.dual.slow x) :
    base (c.dual.pull (c.dual.h vv) x) = c.pull (c.h v) (base x) := by
  obtain ⟨rfl, l, d⟩ := h
  exact c.hom_base.pull _ x d.converges l.converges hx

theorem base_push (x) :
    base (c.dual.push (c.dual.h vv) x) = c.push (c.h v) (base x) := by
  obtain ⟨rfl, l, d⟩ := h
  exact c.hom_base.push _ x d.converges l.converges

private theorem slow_eps : c.dual.slow eps :=
  (Cell.slow_dual c _).mpr ⟨c.slow_zero, h.plain.slow_one⟩

omit h in
private theorem pull_eps (c : DifferentialLayer.Cell A) (vv) : c.dual.pull (c.dual.h vv) eps = eps :=
  c.dual.pull_constant (fun _ => by apply stereo_ext <;> simp [eps]) _

private theorem pull_pure {x} (hx : c.slow x) :
    c.dual.pull (c.dual.h vv) (both 0 x) = both 0 (c.pull (c.h v) x) := by
  have hx' : c.dual.slow (both x 0) := (Cell.slow_dual c _).mpr ⟨hx, c.slow_zero⟩
  rw [← show (eps : Tgt A) * both x 0 = both 0 x from eps_mul _,
    h.dual.pull_mul h.slow_eps hx', pull_eps c vv,
    eps_mul, h.base_pull hx', base_both]

theorem push_pure {x} (hx : base x = 0) :
    c.dual.push (c.dual.h vv) x = both 0 (c.push (c.h v) (var x)) := by
  have hx' : eps * both (var x) 0 = x := by rw [eps_mul, base_both, ← hx, both_self]
  conv => lhs; rw [← hx', ← pull_eps c vv]
  rw [h.dual.module_left h.slow_eps, eps_mul, h.base_push, base_both]

theorem var_push (x) :
    var (c.dual.push (c.dual.h vv) x) =
      c.push (c.h v) (var x) -
        DifferentialLayer.divergence c.d (c.push (c.h v) ∘ (base x • var (c.dual.h vv))) := by
  rw [← var_grading, h.dual.der_push _ commute_d commute_avg cont,
    h.push_pure (base_grading x), var_sub, var_sum,
      var_both, var_grading, DifferentialLayer.divergence]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DifferentialLayer.Cell.var_dual_d, h.push_pure (by simp)]
  simp [mul_comm]

theorem base_lift {Y} (hy : c.dual.Slow Y) :
    base (c.dual.lift Y vv) = c.lift (base Y) v :=
  funext fun i => h.base_pull (hy i)

theorem var_lift {Y} (hy : c.dual.Slow Y) :
    var (c.dual.lift Y vv) =
      c.lift (var Y) v +
        (DifferentialLayer.jacobian c.d (base Y)).map (c.pull (c.h v)) *ᵥ var (c.dual.h vv) := by
  funext i
  rw [var_apply, DifferentialLayer.Cell.lift, Function.comp_apply, ← var_grading,
    h.dual.der_pull _ commute_d commute_avg cont (hy i),
    show grading (Y i) = both 0 (var (Y i)) from rfl,
    h.pull_pure ((Cell.slow_dual c _).mp (hy i)).2,
    var_add, var_both, var_sum, Pi.add_apply]
  rw [DifferentialLayer.Cell.lift, Function.comp_apply, var_apply, add_right_inj, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [var_mul, var_grading, base_grading, zero_mul, add_zero,
    h.base_pull (h.dual.slow_d j (hy i)), mul_comm]
  rfl

end DualShift

end

/-!
## Recovering a layer

Paper III RF.r. Given child Piola velocity variation, recover the parent by
pushing `K a_child`. We show that the twin motions are related by an exact lift
for a twin layer velocity satisfying the gauge condition. Backward Transfer
can then be applied over dual numbers.
-/

section General

variable [CommRing A] [Algebra ℚ A] [TopologicalSpace A]
variable (c : DifferentialLayer.Cell A) (v : DifferentialLayer.Vec A)

/-- Returned velocity. -/
def returned (ac : DifferentialLayer.Vec A) : DifferentialLayer.Vec A :=
  c.push (c.h v) ∘ (c.km v *ᵥ ac)

/-- Gap between label displacements. -/
def mismatch (a ac : DifferentialLayer.Vec A) : DifferentialLayer.Vec A :=
  c.km v *ᵥ (c.prim ∘ ac) - c.lift (c.prim ∘ a) v

/-- Twin layer velocity: the label shift variation must be the mismatch. -/
def twinV (a ac : DifferentialLayer.Vec A) : DifferentialLayer.Vec (Tgt A) :=
  both v (c.dt ∘ (Cell.mismatch c) v a ac)

variable {c v}

namespace Shift

variable (h : c.Shift v)
include h

theorem slow_returned (ac : DifferentialLayer.Vec A) : c.Slow (Cell.returned c v ac) :=
  fun _ => h.slow_push _

theorem h_twinV {a} (ha : c.Slow a) (ac) :
    var (c.dual.h (Cell.twinV c v a ac)) = (Cell.mismatch c) v a ac := by
  ext i
  change c.prim (c.dt (Cell.mismatch c v a ac i)) = _
  rw [h.prim_dt, sub_eq_self]
  unfold mismatch
  rw [Pi.sub_apply, DifferentialLayer.Cell.lift, Function.comp_apply, Function.comp_apply,
    map_sub, h.init_pull (h.slow_prim (ha i))]
  simp [mulVec, dotProduct, h.init_prim]

/-- Pushing the derivative of a pull. -/
private theorem push_dt_pull
    (hv : c.push (c.h v) ∘ v = 0) {x} (hs : c.slow x) :
    c.push (c.h v) (c.dt (c.pull (c.h v) x)) = c.dt x := by
  rw [h.dt_pull hs, h.push_add, h.push_pull (h.push_one hv) (h.slow_dt hs), h.push_sum, add_eq_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : c.push (c.h v) (v i) = 0 := congrFun hv i
  rw [h.module_right _ (h.slow_d i hs), hi, zero_mul]

private theorem push_dt_mismatch
    (hv : c.push (c.h v) ∘ v = 0) {a ac} (hret : a = (Cell.returned c) v ac) (i) :
    c.push (c.h v) (c.dt (Cell.mismatch c v a ac i)) =
      c.push (c.h v) ((DifferentialLayer.jacobian c.d v *ᵥ (c.prim ∘ ac)) i) := by
  have ha : c.Slow a := hret ▸ (Shift.slow_returned h) _
  have dh : c.dt ∘ (c.km v *ᵥ (c.prim ∘ ac)) =
      DifferentialLayer.jacobian c.d v *ᵥ (c.prim ∘ ac) + c.km v *ᵥ ac := by
    rw [DifferentialLayer.der_mulVec, h.dt_km, show c.dt ∘
      (c.prim ∘ ac) = ac from funext fun _ => h.dt_prim _]
  rw [mismatch, Pi.sub_apply, map_sub, h.push_sub,
    DifferentialLayer.Cell.lift, Function.comp_apply, Function.comp_apply,
    Shift.push_dt_pull h hv (h.slow_prim (ha i)), h.dt_prim, ← Function.comp_apply (f := c.dt), dh,
    Pi.add_apply, h.push_add, hret, returned, Function.comp_apply, add_sub_cancel_right]

end Shift

omit [Algebra ℚ A] [TopologicalSpace A] in
private theorem advect {x : DifferentialLayer.Vec A}
    (h : DifferentialLayer.divergence c.d x = 0) (v : DifferentialLayer.Vec A) (i) :
    (DifferentialLayer.jacobian c.d v *ᵥ x) i = DifferentialLayer.divergence c.d (v i • x) := by
  calc
    _ = (DifferentialLayer.jacobian c.d v *ᵥ x) i + v i *
      DifferentialLayer.divergence c.d x := by rw [h, mul_zero, add_zero]
    _ = _ := by
      simp only [DifferentialLayer.divergence, DifferentialLayer.der_mul,
        Finset.sum_add_distrib, mulVec, dotProduct, DifferentialLayer.jacobian_apply,
        Finset.mul_sum, Pi.smul_apply, smul_eq_mul]

namespace Shift

variable (t : c.Shift v)
include t

theorem divergence_returned {ac} (hd : DifferentialLayer.divergence c.d ac = 0) :
    DifferentialLayer.divergence c.d (Cell.returned c v ac) = 0 := by
  rw [returned, ← t.push_divergence, hd, c.push_zero]

/-- The nominal gauge identity needed to preserve gauge in twin. -/
private theorem gauge
    (hv : c.push (c.h v) ∘ v = 0) {a ac} (hret : a = (Cell.returned c) v ac)
    (hd : DifferentialLayer.divergence c.d ac = 0) (i) :
    c.push (c.h v) (c.dt (Cell.mismatch c v a ac i)) =
      DifferentialLayer.divergence c.d (c.push (c.h v) ∘ (v i • (Cell.mismatch c) v a ac)) := by
  have hξ : DifferentialLayer.divergence c.d (c.prim ∘ ac) =
    0 := by rw [Laws.div_prim t.toLaws, hd, map_zero]
  rw [Shift.push_dt_mismatch t hv hret, advect hξ, t.push_divergence, mulVec_smul]
  -- For the remaining equality it suffices to compare inside
  -- divergence. The only difference is v times a pulled displacement,
  -- which vanishes upon pushing by the nominal gauge.
  congr 1
  have ha : c.Slow a := hret ▸ (Shift.slow_returned t) _
  funext j
  simp only [mismatch, DifferentialLayer.Cell.lift,
    Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Function.comp_apply,
    mul_sub, t.push_sub]
  have hi : c.push (c.h v) (v i) = 0 := congrFun hv i
  rw [t.module_right _ (t.slow_prim (ha j)), hi, zero_mul, sub_zero]

end Shift

end General

section
variable [NormedCommRing A] {c : DifferentialLayer.Cell A}

theorem Laws.slow_twin (l : c.Laws) {Y a} (hy : c.Slow Y) (ha : c.Slow a) :
    c.dual.Slow (Cell.twin c Y a) := by
  intro i
  rw [slow_dual, twin, both_apply, base_both, var_both]
  rw [mulVec, dotProduct]
  refine ⟨hy i, DifferentialLayer.Cell.slow_sum fun j _ => ?_⟩
  exact l.slow_mul (l.slow_d j (hy i)) (l.slow_prim (ha j))

namespace Shift

variable [Algebra ℚ A] {v a ac : DifferentialLayer.Vec A}
  (t : c.Shift v) (hd : c.dual.Shift (Cell.twinV c v a ac))
include t hd

/-- The two displacement variations are compatible by design:
lifting the twin gives the desired twin of the lift. -/
theorem lift_twin {Y} (hy : c.Slow Y) (ha : c.Slow a) :
    c.dual.lift (Cell.twin c Y a) (Cell.twinV c v a ac) = (Cell.twin c) (c.lift Y v) ac := by
  have h : (Cell.DualShift c) v (Cell.twinV c v a ac) := ⟨rfl, t, hd⟩
  have hy' := Laws.slow_twin t.toLaws hy ha
  refine stereo_ext (h.base_lift hy') ?_
  rw [h.var_lift hy', Shift.h_twinV t ha, base_twin, var_twin, var_twin, mismatch, t.jacobian_lift hy]
  have slow : c.Slow (c.prim ∘ a) := fun i => t.slow_prim (ha i)
  unfold DifferentialLayer.Cell.lift
  rw [t.pull_mulVec (t.slow_jacobian hy) slow, ← mulVec_add, add_sub_cancel, mulVec_mulVec]

/-- The twin layer velocity meets the mean-velocity gauge condition as well.
This uses that `a` was defined by velocity return. -/
theorem push_twin (hv : c.push (c.h v) ∘ v = 0)
    (hret : a = (Cell.returned c) v ac) (ha : DifferentialLayer.divergence c.d ac = 0) :
    c.dual.push (c.dual.h (Cell.twinV c v a ac)) ∘ (Cell.twinV c) v a ac = 0 := by
  have h : (Cell.DualShift c) v (Cell.twinV c v a ac) := ⟨rfl, t, hd⟩
  have hs : c.Slow a := hret ▸ (Shift.slow_returned t) _
  funext i
  rw [Function.comp_apply, Pi.zero_apply]
  apply stereo_ext
  · rw [h.base_push, base_zero]
    exact congrFun hv i
  · rw [h.var_push, var_zero, sub_eq_zero, Shift.h_twinV t hs]
    exact Shift.gauge t hv hret ha i

end Shift

private theorem pure_mulVec (M : DifferentialLayer.Mat3 (Tgt A)) (x : DifferentialLayer.Vec A) :
    M *ᵥ both 0 x = both 0 (base M *ᵥ x) :=
  stereo_ext (by simp) (by simp)

/-- The returned source. Nominal launch is static; only the defect
has dynamic return. Hence its recursion uses nominal coefficients. -/
theorem DualShift.source_eq [Algebra ℚ A] {v vv} (h : (Cell.DualShift c) v vv)
    {Y} (hy : c.dual.Slow Y) {r act}
    (hr : c.init ∘ r = r) (ha : c.init ∘ act = act) (haz : c.avg ∘ act = 0)
    (d : DifferentialLayer.Vec A) :
    c.dual.source Y vv (both r (act + d)) =
      both (c.avg ∘ r) (c.source (base Y) v d) := by
  have static {z : DifferentialLayer.Vec A} (hz : c.init ∘ z = z) : c.dt ∘ z = 0 := by
    rw [← hz]; exact funext fun i => h.plain.dt_init (z i)
  have dt : (c.dual.dt ∘ both r (act + d)) = both 0 (c.dt ∘ d) := by
    refine stereo_ext (static hr) ?_
    change c.dt ∘ (act + d) = c.dt ∘ d
    rw [DifferentialLayer.post_add, static ha, zero_add]
  have pu (x : DifferentialLayer.Vec A) :
      (c.dual.push (c.dual.h vv) ∘ both 0 x) = both 0 (c.push (c.h v) ∘ x) :=
    funext fun i => h.push_pure (base_both 0 (x i))
  rw [DifferentialLayer.Cell.source, dt, pure_mulVec, pu, pure_mulVec,
    base_transpose, base_transpose, base_adjugate, DifferentialLayer.Cell.base_jacobian_d,
      DifferentialLayer.Cell.base_jacobian_d, h.base_lift hy]
  apply stereo_ext
  · rw [base_add, base_both]
    change (c.avg ∘ c.init ∘ r) + (c.prim ∘ (0 : DifferentialLayer.Vec A)) = _
    rw [hr, DifferentialLayer.post_zero, add_zero]
  · rw [var_add, var_both, DifferentialLayer.Cell.source]
    change (c.avg ∘ c.init ∘ (act + d)) + _ = _
    rw [DifferentialLayer.post_add, ha, DifferentialLayer.post_add, haz, zero_add]
    rfl

theorem Shift.slow_source [Algebra ℚ A] {v} (h : c.Shift v)
    {Y} (hy : c.Slow Y) (r) :
    c.Slow (c.source Y v r) := by
  intro i
  rw [DifferentialLayer.Cell.source, Pi.add_apply,
    Function.comp_apply, Function.comp_apply, Function.comp_apply]
  refine (h.slow_avg _).add (h.slow_prim ?_)
  rw [mulVec, dotProduct]
  exact DifferentialLayer.Cell.slow_sum fun j _ => h.slow_mul (h.slow_d i (hy j)) (h.slow_push _)

end

/-! ## Recovery on the collar of one layer -/

namespace Shift

variable [CommRing A] [Algebra ℚ A] [TopologicalSpace A] {c : DifferentialLayer.Cell A}
  {v : DifferentialLayer.Vec A} (t : c.Shift v)
  {P : A → Prop} (l : c.Ideal P) (hv : DifferentialLayer.VPred P v)
include t l hv

theorem core_lift {y} (hy : c.Slow y) : DifferentialLayer.VPred P (c.lift y v - y) := by
  intro i
  rw [DifferentialLayer.Cell.lift, Pi.sub_apply,
    Function.comp_apply, t.pull_bridge (hy i), add_sub_cancel_left]
  exact l.dotProduct_left _ (l.h hv)

private theorem core_km_sub_lift {x y} (hy : c.Slow y) (hx : DifferentialLayer.VPred P (x - y)) :
    DifferentialLayer.VPred P (c.km v *ᵥ x - c.lift y v) := by
  rw [DifferentialLayer.Cell.km, add_mulVec, one_mulVec,
    add_sub_right_comm, ← sub_sub_sub_cancel_right x _ y]
  exact l.addV (l.subV hx (Shift.core_lift t l hv hy))
    (l.mulVec_right _ (l.jacobian (l.h hv)))

theorem core_mismatch {a ac} (ha : c.Slow a) (hx : DifferentialLayer.VPred P (ac - a)) :
    DifferentialLayer.VPred P (Cell.mismatch c v a ac) := by
  rw [mismatch]
  apply Shift.core_km_sub_lift t l hv (y := c.prim ∘ a) (fun i => t.slow_prim (ha i))
  rw [← DifferentialLayer.post_sub]
  exact l.h hx

theorem core_returned (hp : c.push (c.h v) 1 = 1) {x y}
    (hy : c.Slow y) (hx : DifferentialLayer.VPred P (x - y)) :
    DifferentialLayer.VPred P (Cell.returned c v x - y) := by
  intro i
  have h := l.push_core (c.h v) (Shift.core_km_sub_lift t l hv hy hx i)
  have pull : c.push (c.h v) ((c.lift y v) i) = y i := t.push_pull hp (hy i)
  rw [Pi.sub_apply, t.push_sub, pull] at h
  exact h

end Shift

/-! ## Extending a whole stack to duals -/

variable [NormedCommRing A] [Algebra ℚ A] {c : DifferentialLayer.Cell A} {P : A → Prop}

theorem Inv.dual (h : c.Inv P) : c.dual.Inv (fun x => P (base x) ∧ P (var x)) where
  zero := ⟨h.zero, h.zero⟩
  add _ _ hx hy := ⟨h.add hx.1 hy.1, h.add hx.2 hy.2⟩
  neg _ hx := ⟨h.neg hx.1, h.neg hx.2⟩
  mul _ _ hx hy := by
    rw [base_mul, var_mul]
    exact ⟨h.mul hx.1 hy.1, h.add (h.mul hx.2 hy.1) (h.mul hx.1 hy.2)⟩
  rat q _ hx := ⟨h.rat q hx.1, h.rat q hx.2⟩
  closed := (h.closed.preimage continuous_base).inter (h.closed.preimage continuous_var)
  d i _ hx := ⟨h.d i hx.1, h.d i hx.2⟩
  b i _ hx := ⟨h.b i hx.1, h.b i hx.2⟩
  dt _ hx := ⟨h.dt hx.1, h.dt hx.2⟩
  prim _ hx := ⟨h.prim hx.1, h.prim hx.2⟩
  init _ hx := ⟨h.init hx.1, h.init hx.2⟩
  avg _ hx := ⟨h.avg hx.1, h.avg hx.2⟩

theorem Inv1.dual (h : c.Inv1 P) : c.dual.Inv1 (fun x => P (base x) ∧ P (var x)) where
  toInv := Cell.Inv.dual h.toInv
  one := ⟨h.one, h.zero⟩

theorem Ideal.dual (h : c.Ideal P) : c.dual.Ideal (fun x => P (base x) ∧ P (var x)) where
  toInv := Cell.Inv.dual h.toInv
  mul_right _ y hx := by
    rw [base_mul, var_mul]
    exact ⟨h.mul_right _ hx.1, h.add (h.mul_right _ hx.2) (h.mul_right _ hx.1)⟩

end Cell

namespace Stack

variable {J : ℕ}

section
variable [CommRing A] (s : DifferentialLayer.Stack A J)

/-- Scalar extension, also extending prefix and support predicates componentwise. -/
def dual : DifferentialLayer.Stack (Tgt A) J where
  cell i := (s.cell i).dual
  ell i := both (s.ell i) 0
  ei i := both (s.ei i) 0
  dx i := DifferentialLayer.dualDer (s.dx i)
  dt := DifferentialLayer.dualDer s.dt
  init := DifferentialLayer.dualRing s.init
  prim := DifferentialLayer.dualAdd s.prim
  pref i x := s.pref i (base x) ∧ s.pref i (var x)
  core x := s.core (base x) ∧ s.core (var x)

@[simp] theorem dual_cell (i) : (Stack.dual s).cell i = (s.cell i).dual := rfl
@[simp] theorem dual_ell (i) : (Stack.dual s).ell i = both (s.ell i) 0 := rfl
@[simp] theorem dual_ei (i) : (Stack.dual s).ei i = both (s.ei i) 0 := rfl

end

section
variable [NormedCommRing A] [Algebra ℚ A] {s : DifferentialLayer.Stack A J}

private theorem const_dual (h : s.Structure) {x : A} (hx : s.Const x) :
    (Stack.dual s).Const (both x 0) where
  pref i := ⟨hx.pref i, (Structure.pref_inv h i).zero⟩
  dx i := stereo_ext (hx.dx i) (map_zero (s.dx i))
  dt := stereo_ext hx.dt (map_zero s.dt)

theorem Structure.dual (h : s.Structure) : (Stack.dual s).Structure where
  laws i := (h.laws i).dual
  dt i := congrArg DifferentialLayer.dualDer (h.dt i)
  init i := congrArg DifferentialLayer.dualRing (h.init i)
  prim i := congrArg DifferentialLayer.dualAdd (h.prim i)
  d i k x hx := by
    apply stereo_ext
    · exact h.d i k hx.1
    · rw [var_mul, dual_ell, var_both, zero_mul, zero_add]
      exact h.d i k hx.2
  shorter i x := by
    rw [dual_cell, Cell.slow_dual]
    simp only [Stack.dual]
    rw [h.shorter i, h.shorter i, and_and_and_comm]
  pref i := Cell.Inv1.dual (h.pref i)
  left i := Cell.Inv1.dual (h.left i)
  core i := Cell.Ideal.dual (h.core i)
  ell i := const_dual h (h.ell i)
  ei i := const_dual h (h.ei i)
  inv i := stereo_ext (h.inv i) (by simp)
  xx i j x := stereo_ext (h.xx i j (base x)) (h.xx i j (var x))
  tx i x := stereo_ext (h.tx i (base x)) (h.tx i (var x))
  px i x := stereo_ext (h.px i (base x)) (h.px i (var x))

end

/-! ## Twins in physical units -/

variable [CommRing A]

/-- Actual deformation perturbation (`F⁻¹ δY = ∫ a`). -/
def variation (s : DifferentialLayer.Stack A J) (F : DifferentialLayer.Defo A)
    (a : DifferentialLayer.Vec A) : DifferentialLayer.Defo A :=
  (DifferentialLayer.jacobian s.dx (F.1 *ᵥ (s.prim ∘ a)),
   DifferentialLayer.jacobian s.dx (F.2 *ᵥ (s.prim ∘ a) + F.1 *ᵥ a))

theorem scale_both (s : DifferentialLayer.Stack A J) (j) (x y : DifferentialLayer.Vec A) :
    (Stack.dual s).ei j • (both x y : DifferentialLayer.Vec (Tgt A)) =
      both (s.ei j • x) (s.ei j • y) := by
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, dual_ei, both_apply]
  apply stereo_ext <;> simp

def twin (s : DifferentialLayer.Stack A J) : DifferentialLayer.Vec A →
    DifferentialLayer.Vec A → DifferentialLayer.Vec (Tgt A) :=
  Cell.twin (Stack.physical s)

namespace Structure

variable [Algebra ℚ A] [TopologicalSpace A]
  {s : DifferentialLayer.Stack A J} (h : s.Structure)
include h

theorem volume_twin {Y a} (hv : (DifferentialLayer.jacobian s.dx Y).det = 1)
    (ha : DifferentialLayer.divergence s.dx a = 0) :
    (DifferentialLayer.jacobian (Stack.dual s).dx (Stack.twin s Y a)).det = 1 :=
  Cell.Laws.volume_twin (Structure.physical_laws h) hv ha

theorem var_deform_twin (Y a) :
    var ((Stack.dual s).deform (Stack.twin s Y a)) = (Stack.variation s) (s.deform Y) a :=
  Prod.ext rfl (congrArg (DifferentialLayer.jacobian s.dx)
    (Cell.Laws.var_velocity_twin (Structure.physical_laws h) Y a))

theorem cell_twin (i : Fin (J + 1)) {Y} (hy : DifferentialLayer.VPred (s.pref i.succ) Y) (a) :
    (Cell.twin (s.cell i)) (s.ei i.castSucc • Y) (s.ei i.castSucc • a) =
      (Stack.dual s).ei i.castSucc • (Stack.twin s) Y a := by
  rw [twin, Cell.twin, Cell.twin, Structure.cell_jac h i hy,
    Structure.cell_prim h, mulVec_smul, scale_both]
  rfl

/-- Cauchy invariants formulation with returned force. -/
theorem momentum_iff (Y S r) :
    s.Momentum Y S r ↔
      let b := r - s.prim ∘ DifferentialLayer.force s.dx (DifferentialLayer.jacobian s.dx Y) S
      DifferentialLayer.beta (s.deform Y) = DifferentialLayer.jacobian s.dx b -
        (DifferentialLayer.jacobian s.dx b)ᵀ := by
  dsimp only
  rw [DifferentialLayer.Stack.deform, DifferentialLayer.beta_eq_jacobian h.xx,
    sub_eq_sub_iff_sub_eq_sub, ← transpose_sub,
    ← DifferentialLayer.jacobian_sub, ← DifferentialLayer.curl_eq_zero_iff, sub_sub_eq_add_sub]
  rfl

end Structure
end Stack
end PressureFeedback.DifferentialLayer

end

end OAI.MathematicalPhysics.NavierStokes
