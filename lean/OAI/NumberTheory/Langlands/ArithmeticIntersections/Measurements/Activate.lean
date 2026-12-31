module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ActivateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.AlgebraAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ResidueTube.Advance
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Slab
import OAI.NumberTheory.Langlands.Ainf.Kernel
import OAI.ArithmeticGeometry.Langlands.OrderFree

/-!
# Residue activation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open MeasureTheory ResidueTube

theorem residueActivation [VerticalSystem] [SaveAPI] [DigitLaws] : Activation := by
  constructor
  intro p _ N L X C _ _ _ _ _ w s t x hx a v side hc M hM hcard u hu r hr y hsep h
  choose j hj using fun i => Ainf.theta_surjective p (Cp p) (y i)
  refine cheap_advance w hx hu hc hj hM.le hcard ?_ hr (by positivity) le_rfl ?_
    (ae_abs_inner_ne hu) h
  · have : IsLocalHom (Ainf.theta p (Cp p)) :=
      .of_surjective _ (Ainf.theta_surjective _ _)
    intro i k hs hne
    apply isUnit_of_map_unit (Ainf.theta p (Cp p))
    rw [unitBall.isUnit_iff, map_sub, hj, hj]
    exact hsep i k hs hne
  · intro b c hb
    have := isFiniteMeasure_slab hu hb (b := c)
    exact ((integrableOn_inner_slab hu hb v).integrable.pos_part.add
      (integrableOn_inner_slab hu hb _).integrable.pos_part).add (integrable_const _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
