module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Law

import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Product
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Presentation
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Diagonal
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Comparison
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Kernel
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Placement
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Wire

/-!
# Proof of the sector calculus
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

private theorem laws {K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v) :
    Laws p where
  prod := pressure_prod p
  finite := fun a h => pressure_finite p a h
  reindex := pressure_reindex p
  label := pressure_label p
  face := pressure_face p
  diagonal := pressure_diagonal p
  kernel := by
    intro L X I Y J _ _ _ _ _ a b R _ φ hv U hl hp hfin hcoeff η hscore
    exact pressure_kernel p a b φ hv U hl hp hfin hcoeff hscore
  kernel_copy := by
    intro L X I L' Y J _ _ _ _ _ _ a b R _ φ hv f B hf Q s g hl U hp hfin hcoeff η hscore
    exact Transform.pressure ⟨φ, hv, f, B, hf, s, g, hl, U, hp, hfin, hcoeff, hscore⟩ p
  convex := pressure_convex p
  translate := pressure_translate p
  wire := fun a x i h => pressure_wire p a x i h

public theorem law : Law := ⟨laws⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
