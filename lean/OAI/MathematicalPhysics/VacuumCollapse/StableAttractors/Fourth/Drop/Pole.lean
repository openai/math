module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Sound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Chart
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.GeoTensorNorm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW

/-!
# Angle under change of chart

Shared between `Path.Routing` (ray dynamics) and `Drop.Light` (detachment).
Pullback of momenta in a uniformly bi-regular time-preserving chart.
Compare angular gaps before and after pullback.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Pole

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Dominance EvRW Price VDom VPrice
open scoped Accelerate
open Mat Gauge Filter Topology Ray Cyl

/-- Pullback of a spatial covector in a time-preserving chart. -/
def pull (f : X 4 → X 4) (x : X 4) (p : X 3) := (jac f x).slice.tp.mv p

def unit (p : X 3) := (len p)⁻¹ • p
def south : X 3 := X.cons (-1) 0

/-- Time-preserving change of chart in both directions, with 2 derivatives. -/
structure Link (f g : X 4 → X 4) : Prop where
  smooth (x) : CAt 2 f x
  back (x) : CAt 2 g x
  time (x) : f x 0 = x 0
  left : Function.LeftInverse g f
  right : Function.RightInverse g f

namespace Link
variable {f g : X 4 → X 4} (h : Link f g)
include h

theorem flip : Link g f where
  smooth := h.back
  back := h.smooth
  time x := by rw [← h.time (g x), h.right x]
  left := h.right
  right := h.left

theorem mm (x) : (jac g (f x)).mm (jac f x) = Mat.one 4 :=
  jac_left_inv ((h.back _).diff (by decide)) ((h.smooth _).diff (by decide))
    (Eventually.of_forall h.left)

theorem chart (x) : ChartAt 1 f x :=
  ⟨h.smooth x, Eventually.of_forall h.time, det_ne_of_left_inv (h.mm x)⟩

theorem tail (x v) : X.tail ((jac f x).tp.mv v) = pull f x (X.tail v) := by
  have e : X.tail (dtCov : X 4) = 0 := by
    funext i; simp [X.tail, dtCov]
  rw [mv_tail_split, tp_tp, (h.chart x).jac_time, e, smul_zero, zero_add]
  rfl

theorem inverse (x v) : pull f x (pull g (f x) v) = v := by
  let w := X.cons 0 v
  rw [← show X.tail w = v by simp [w],
    ← h.flip.tail, ← h.tail, ← mm_mv, ← tp_mm, h.mm, tp_one, one_mv]

theorem undo (x v) : pull g (f x) (pull f x v) = v := by
  simpa only [h.left x] using h.flip.inverse (f x) v

theorem cot_pull (x v) :
    cot f (x 0) (X.tail x, pull f x v) = (X.tail (f x), v) := by
  rw [cot, lift, jac_slice ((h.smooth _).diff (by decide))]
  have d : (jac f x).slice.tp.det ≠ 0 := by
    rw [det_tp, (h.chart x).slice_det]; exact (h.chart x).det
  simp only [Ray.slice, X.cons_tail, tp_inv, pull, inv_mv_mv d]

theorem ray {G : X 4 → Mat 4} (x v) (t : Temporal (G (f x))) :
    (jac f x).tp.mv (cov (G (f x)) 0 v) = cov (pullMetric f G x) 0 (pull f x v) ∧
    (jac g (f x)).mv (vel (G (f x)) 0 v) = vel (pullMetric f G x) 0 (pull f x v) := by
  let z : Phase 3 := (X.tail x, pull f x v)
  have e : event (x 0) z = x := X.cons_tail x
  have d := h.chart (event (x 0) z)
  have u : Temporal (G (f (event (x 0) z))) := by rwa [e]
  have m := d.momentum_pull (z := z) u 0
  have w := d.velocity_pull (z := z) u 0
  have eq : cot f (x 0) z = _ := h.cot_pull x v
  have a : event (x 0) (X.tail (f x), v) = f x := by rw [← h.time x]; exact X.cons_tail _
  simp only [eq, Ray.momentum, e, a] at m
  simp only [eq, Ray.velocity, e, a] at w
  change (jac f x).mv _ = vel (G (f x)) 0 v at w
  refine ⟨m.symm, ?_⟩
  rw [← w, ← mm_mv, h.mm, one_mv]
  rfl

end Link

def axis (g : X 4 → X 4) (x : X 4) := unit (pull g x south)

theorem south_eq {g : X 4 → X 4} {x : X 4} (h : DifferentiableAt ℝ g x) :
    pull g x south = fun i => -pd i.succ (fun y => g y 1 - focus 0) x := by
  funext i
  have e : pd i.succ (fun y => g y 1 - focus 0) x = pd i.succ (fun y => g y 1) x := by
    rw [pd, pd, fderiv_sub_const (f := fun y => g y 1)]
  rw [e, pd_apply _ h, pull, mv, south, Fin.sum_univ_succ]
  simp only [X.cons_zero, X.cons_succ, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, mul_neg_one]
  rfl

/-- Momentum bounded above and below ordinarily. -/
structure Firm (p : ℋ (X 3)) : Prop where
  dom : ordinary.Dom p 1
  lo : ordinary.Dom (1 : ℋ ℝ) ‖p‖

variable {p q : ℋ (X 3)}

theorem lengths (p : ℋ (X 3)) : Ev (‖p‖ ≤ len p ∧ len p ≤ 2*‖p‖) :=
  Ev.all ⟨norm_le_len _, len_le_double _⟩

theorem firm (hp : Ev (len p = 1)) : Firm p := by
  constructor <;> vdom [hp, lengths p]

theorem Firm.len (hp : Firm p) : ordinary.Dom (1 : ℋ ℝ) (StableAttractors.len p) := by
  vdom [hp.lo, lengths p]

theorem Firm.ne (hp : Firm p) : Ev (p ≠ 0) := by vdom [hp.lo]

theorem unit_size (p) : ‖unit p‖ ≤ 1 ∧ len p • unit p = p := by
  by_cases h : p = 0
  · simp [unit, h]
  have a := len_pos.mpr h
  constructor
  · rw [unit, norm_smul, Real.norm_of_nonneg (by positivity)]
    price only [a, norm_le_len p]
  · rw [unit, smul_smul, mul_inv_cancel₀ a.ne', one_smul]

theorem unit_smul (p) {c : ℝ} (hc : 0 < c) : unit (c • p) = unit p := by
  rw [unit, len_smul, abs_of_pos hc, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne',
    mul_one, unit]

theorem unit_lip (hp : Firm p) (q : ℋ (X 3)) :
    ordinary.Dom (unit p - unit q) ‖p-q‖ := by
  have h : Ev (‖len p • (unit p - unit q)‖ ≤ ‖p-q‖ + len (p-q)) := by
    evt []
    calc
      _ ≤ ‖len p • unit p - len q • unit q‖ + |len p - len q| := by
        vprice only [(unit_size q).1]
      _ ≤ _ := by
        rw [(unit_size p).2, (unit_size q).2]
        exact add_le_add le_rfl (abs_len_sub_len_le ..)
  have d : ordinary.Dom (len p • (unit p - unit q)) ‖p-q‖ := by vdom [h, lengths (p-q)]
  dominance only [hp.len, d]

def matrix (f : X 4 → X 4) (x : X 4) := (jac f x).slice.tp

variable {f g : ℋ (X 4 → X 4)}

/-- Uniformly bi-regular time-preserving change of chart. -/
structure Lens (f g : ℋ (X 4 → X 4)) : Prop where
  link : Ev (Link f g)
  drift (x : ℋ (X 4)) : ordinary.Drift 2 f x 1 1
  back (x : ℋ (X 4)) : ordinary.Drift 2 g x 1 1

namespace Lens
variable (h : Lens f g)
include h

theorem flip : Lens g f := ⟨h.link.mono Link.flip, h.back, h.drift⟩

theorem sym (x : ℋ (X 4)) : ordinary.Sym 1 (matrix f) x (fun _ => 1) 1 := by
  refine Sym.pi fun i => Sym.pi fun j => ?_
  change ordinary.Sym 1 (fun y => pd i.succ f y j.succ) x _ _
  simpa only [Pi.one_apply, mul_one] using! ((h.drift x).pd (l := 1) i.succ (by decide)).apply j.succ

theorem matrix_lip (x y : ℋ (X 4)) : ordinary.Dom (matrix f x - matrix f y) ‖x-y‖ := by
  have d := drift_segment (x := y) (y := x) (r := ‖x-y‖) (fun z _ => (h.sym z).drift)
    (fun i => by change ordinary.Dom (1 * (x-y) i) _; vdom)
  simpa only [one_mul] using d

theorem carry (x : ℋ (X 4)) (p : ℋ (X 3)) : ordinary.Dom (pull f x p) ‖p‖ := by
  have e : Ev (‖pull f x p‖ ≤ (3:ℕ) * (‖matrix f x‖ * ‖p‖)) := Ev.all (norm_mv_le ..)
  dominance only [e, (h.sym x).val]

theorem firm (hp : Firm p) (x : ℋ (X 4)) : Firm (pull f x p) where
  dom := by vdom [hp.dom, h.carry x p]
  lo := by vdom [hp.lo, h.link.mono (fun z => z.undo x p), h.flip.carry (f x) (pull f x p)]

theorem gap (hp : Firm p) (x : ℋ (X 4)) (q : ℋ (X 3)) :
    ordinary.Dom (unit (pull f x p) - unit (pull f x q)) ‖p-q‖ := by
  have a : Ev (pull f x (p-q) = pull f x p - pull f x q) := Ev.all (mv_sub ..)
  vdom [a, h.carry x (p-q), unit_lip (h.firm hp x) (pull f x q)]

theorem turn (hp : Firm p) (x : ℋ (X 4)) (k : ℋ (X 4 → X 4)) (y : ℋ (X 4)) :
    ordinary.Dom (unit (pull f x p) - unit (pull k y p)) ‖matrix f x - matrix k y‖ := by
  have a : Ev (‖pull f x p - pull k y p‖ ≤ (3:ℕ) * (‖matrix f x - matrix k y‖ * ‖p‖)) := by
    evt []
    simpa only [sub_mv] using! norm_mv_le (matrix f x - matrix k y) p
  vdom [a, hp.dom, unit_lip (h.firm hp x) (pull k y p)]

end Lens

theorem south_len : len south = 1 := by
  have e : south = Pi.single 0 (-1 : ℝ) := by
    funext i; cases i using Fin.cases <;> simp [south]
  simp [e]

theorem south_firm : Firm south := firm (Ev.all south_len)

theorem unit_pull_unit (f : X 4 → X 4) (x p) :
    unit (pull f x (unit p)) = unit (pull f x p) := by
  by_cases h : p = 0
  · simp [h, unit]
  rw [pull, unit.eq_def p, mv_smul, unit_smul _ (inv_pos.mpr (len_pos.mpr h)), pull]

/-- Eulerian gap controlled by aligned gap. -/
theorem Lens.to_euler (h : Lens f g) (x : ℋ (X 4)) (p : ℋ (X 3)) :
    ordinary.Dom (axis g (f x) - unit p) (dist (unit (pull f x p)) south) := by
  have d := h.flip.gap south_firm (f x) (unit (pull f x p))
  simp only [unit_pull_unit] at d
  evrw [h.link.mono fun z => z.undo x p] at d
  simp only [dist_comm _ south, dist_eq_norm]
  exact d

theorem station_axis [Epoch] {x : ℋ (X 4)} (h : Ev (DifferentiableAt ℝ Ep.station.orbit.psi x)) :
    Ev (axisDir x = axis Ep.station.orbit.psi x) := by
  evt [h]
  rw [axis, south_eq h]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Pole
