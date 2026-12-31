module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.RayCharge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Breath
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.Harmonious
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSys

/-!
# Through prices between old ports on a single ray
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Analysis.Langlands Probability.Langlands

open _root_.MeasureTheory Arith

def rayHeat {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {A : Row C} (x : S A) (J : ℝ) : ℝ :=
  J * Real.log (A.dim * thermalZ (displacement 0 x) J)

section
variable {R : Arith} [HaveSys] {v : R.Place} {A : Row R.B}

private lemma breath_box (e : v.Eval) (x y : v.Lat A.bdl) : ∃ M, Boxed (breath e x y) M := by
  obtain ⟨a,b,lo,hi⟩ := y.near.symm.trans x.near
  exact ⟨max (-a) b, breath_boxed _ ((shift_mono_right y (neg_le.mpr (le_max_left ..))).trans lo)
    (le_trans hi (shift_mono_right y (le_max_right ..)))⟩

variable [Full R] [EvalRank] [BT.AptAPI.{0}]
variable (w : Specialization v) [w.Good]

omit [BT.AptAPI] in
lemma sampled_ray (e : v.Eval) (x : v.Lat A.bdl) (f : R.generic A) (hx : x.pt = w.app f) :
    e.pt x = w.evalSolar e f := by
  rw [← x.rep_pt e, hx, w.rep_app, Specialization.evalSolar_apply]


lemma thermal_ray (e : v.Eval)
    (x y : v.Lat A.bdl) (f : R.generic A) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hx : x.pt = w.app (dilate t f)) (hy : y.pt = w.app (dilate s f))
    {J} (hJ : 0 < J) :
    thermal (ENNReal.ofReal A.dim • breath e x y) ((t-s)*J) =
      ↑((t-s) * rayHeat f J) := by
  obtain ⟨_,b⟩ := breath_box e x y
  rw [b.thermal_smul A.dim_pos (mul_pos (sub_pos.mpr hst) hJ), breath,
    sampled_ray w _ _ _ hx, sampled_ray w _ _ _ hy, RayCharge.heat_pair _ _ hs hst,
    mul_assoc, rayHeat]

end

open Arith Measurements _root_.Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes} {N : Type}
variable [Full B.R] [HaveSys] [EvalRank] [BT.AptAPI.{0}]
variable [BFSingAPI (B.prime p).Tors]

lemma through_ray (X : PF.Roster B N) {n} (cal : X.Q.Calibration (scale n))
    (i : X.world p) {A : Row B.R.B}
    (w : Specialization (B.prime p)) [w.Good] (c d : Crate (B.prime p) A.bdl)
    (hc : c.Good) (hd : d.Good)
    (f : B.R.generic A) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hx : c.x.pt = w.app (dilate t f)) (hy : d.x.pt = w.app (dilate s f))
    {J} (hJ : 0 < J) :
    (X.localD p i).through ((t-s)*(scale n * J)) (c.g.hom ≫ₐ d.g.inv) =
      ↑((t-s) * (scale n * rayHeat f J)) := by
  rw [mul_left_comm, mul_left_comm (t-s) (scale n)]
  let g := c.g.hom ≫ₐ d.g.inv
  have ht := mul_nonneg (scale_pos n).le (mul_pos (sub_pos.mpr hst) hJ).le
  apply (congrArg wExtend ((cal.loc (PF.post B p) i hc hd 0 0 g).cost ht)).trans
  let e := (X.world p).eval i
  have law : (B.prime p).singLaw e g = ENNReal.ofReal A.dim • breath e c.x d.x :=
    e.displacement_chart _ _ d.g c.g d.act c.act
  erw [sub_zero, mul_div_cancel_left₀ _ (scale_pos n).ne', law,
    thermal_ray w _ _ _ f hs hst hx hy hJ, ← WithBot.coe_mul, wExtend_coe]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
