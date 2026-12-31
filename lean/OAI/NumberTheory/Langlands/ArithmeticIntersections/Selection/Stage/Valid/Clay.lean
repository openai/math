module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Lines
public import OAI.NumberTheory.Langlands.Silk
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Porcelain.Lamp.PorcelainSolar
import OAI.NumberTheory.Langlands.IsSolarOps
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder
import OAI.NumberTheory.Langlands.AggregatePolish

/-! # Local tile and Gaussian compatibility -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
open Arith EN
attribute [local instance] Stock.evalPure

variable [HaveSun] [Equipment] {K : LabelKit} {o : Loom K} {B : Base}
    [Full B.R] [Stock B.R] {S : Stage B o} (h : S.Valid)
open ProbabilityTheory _root_.MeasureTheory
variable {A : Lab o.proto.kit} {v : B.R.Place}

omit [Stock B.R] in
theorem displacement_eval (e : v.Eval) (x : B.R.generic (S.proto.row A)) :
    displacement 0 (e.canSun x) = displacement 0 x := by
  have w : IsSolar (0 : B.R.generic (S.proto.row A)) 0 (fun y => e.canSun y) :=
    ⟨fun y => by simpa [BTMetric.dist_eq_d₂] using e.canSun.dist_zero y,
      e.canSun.map_shift, e.canSun.monotone _⟩
  exact w.displacement_base x

omit [HaveSun] [Stock B.R] in
theorem gaussian_gen (A s) :
    IsGaussian (displacement 0 (h.rail.stamp (EN.anchor h.rail.geo A s))) := by
  rw [LMS.Rail.stamp_anchor, h.gaussian]
  infer_instance

def dye := h.rail.stamp.dye Stock.generic h.gaussian_gen

theorem gaussian_fiber (e : v.Eval) (A s) :
    IsGaussian (displacement 0 ((h.fiber e).stamp (EN.anchor (h.fiber e).geo A s))) := by
  rw [LMS.Rail.stamp_anchor, displacement_eval, h.gaussian]
  infer_instance

def color (e : v.Eval) :=
  (h.fiber e).stamp.dye (Stock.eval e) (h.gaussian_fiber e)

theorem clean_image_iff (x : State (h.loc v).geo A) (e : v.Eval)
    (eq : v.sections.rep ((h.loc v).stamp x) e =
      (h.fiber e).stamp ((h.guard v).image x e)) :
    (h.color e).clean ((h.guard v).image x e) ↔
      displacement 0 (v.sections.rep ((h.loc v).stamp x) e) =
        gaussianReal 0 (dist (v.sections.rep ((h.loc v).stamp x) e) 0 ^ 2).toNNReal := by
  rw [eq]
  constructor
  · intro hc
    rw [displacement_eq_gaussianReal hc]
    rw [Print.rk_image, (show rk (0 : e.system (S.proto.row A)) = 0 from by simp),
      sub_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, dist_comm]
  · intro he; show IsGaussian _
    rw [he]; infer_instance

theorem pixels_reg (x : State (h.loc v).geo A) :
    (h.guard v).pixels.Reg x ↔
      ∃ M, ∀ᵐ e ∂v.law, dist (v.sections.rep ((h.loc v).stamp x) e) 0 ≤ M := by
  apply exists_congr; intro M
  apply Filter.eventually_congr
  filter_upwards [(h.guard v).rel x] with e eq
  rw [eq, ← (h.fiber e).stamp.map_zero A]
  rfl

theorem polish (x : State (h.loc v).geo A)
    (hc : ∀ᵐ e ∂v.law, (h.color e).clean ((h.guard v).image x e))
    (hr : (h.guard v).pixels.Reg x) :
    (h.guard v).Smooth x ∧ ∀ e, (h.color e).clean ((h.guard v).image x e) := by
  let y := (h.loc v).stamp x
  have hg : ∀ᵐ e ∂v.law, displacement 0 (v.sections.rep y e) =
      gaussianReal 0 (dist (v.sections.rep y e) 0 ^ 2).toNNReal := by
    filter_upwards [hc,(h.guard v).rel x] with e hey he
    exact (h.clean_image_iff x e he).mp hey
  have g := v.sections.good_gaussian v.allBounded hg ((h.pixels_reg x).mp hr)
  refine ⟨g, fun e => (h.clean_image_iff x e ((h.guard v).stamp_image g e).symm).mpr ?_⟩
  simp_rw [← v.sections.rep_zero_exact]
  exact v.sections.gaussian_of_ae (v.sections.good_zero _) g
    ((show Continuous Real.toNNReal from by fun_prop).comp
      ((v.sections.continuous_dist g (v.sections.good_zero _)).pow 2))
    (by simpa only [Function.comp_apply, Pi.pow_apply, v.sections.rep_zero_exact]) e

def tile (v : B.R.Place) : Porcelain (h.loc v).geo v.law (fun e => (h.fiber e).geo) where
  toPixelAmbient := (h.guard v).pixels
  dye := h.color
  polish := h.polish _

theorem clean_ray (e : v.Eval) {x : State h.rail.geo A} (hx : h.dye.clean x) :
    (h.color e).clean (h.ray e x) := by
  show IsGaussian _
  rw [h.stamp_ray, displacement_eval]
  exact hx

def lamp (v : B.R.Place) : (h.tile v).Lamp h.dye where
  sun := h.sun v
  fiber := h.ray
  image x e := h.image_sun e x
  clean e := h.clean_ray e

theorem clean_iff (x : State (h.loc v).geo A) :
    (h.tile v).tint.clean x ↔
      ∀ᵐ e ∂v.law, displacement 0 (v.sections.rep ((h.loc v).stamp x) e) =
        gaussianReal 0 (dist (v.sections.rep ((h.loc v).stamp x) e) 0 ^ 2).toNNReal := by
  change (∀ᵐ e ∂v.law, (h.color e).clean ((h.guard v).image x e)) ↔ _
  apply Filter.eventually_congr
  filter_upwards [(h.guard v).rel x] with e he
  exact h.clean_image_iff x e he

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
