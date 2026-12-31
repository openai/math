module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomExtOp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomSymbols

/-!
# Retarded homotopy: cylinder properties

Contract `PrimitiveSpectral` for the cylinder operators arising from
`xlocal` retarded homotopies. Orders, symbols, symmetries, exact
identities.

For the flat system we also use a pole-stage ingredient `laOp`: this is
a smoothing correction of the gradient, inverting the primitive on closed
one-forms. It permits the empty gauge projection to work on the **full**
cylinder space without imposing wall parity. In particular the exact
factorization `ha₁_split` can be used when a form enters via
`1 - laOp ⊚ ha₁Op` and its covariant exterior derivative is controlled.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open CEFE Action Reflection
open Set Micro Ultra
open scoped ContDiff FastInstances FastInstances.Normed

variable {E F I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I] [Fintype J]

/-- Spectral properties of one of the retarded operators.
The order `m` is `-1` or `-2`. We give the principal symbol at order `-1`
(so we can give zero in case `m = -2`). -/
structure RetardedSpec
    (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ))
    (A : S3 → E → E) (B : S3 → F → F)
    (m : ℝ) (a : FSym I J)
    (T : PhysicalOp E F) (S : PerOp I J) : Prop where
  cf [Period] {f} (hp : Per f) (hf : PW univ f) :
    S (Pack.cf d f) = Pack.cf e (T f)
  cf_smooth [Period] {f} (hp : Per f) (hf : Cm ESU ∞ f) :
    S (Pack.cf d f) = Pack.cf e (T f)
  station : Station m S
  principal [HPeriod] : Principal .base 1 (-1) S a
  bar [Period] : barMat S = S
  reflect [Period] (r : Reflection) : S ⊚ turnOp d A r = turnOp e B r ⊚ S

class PrimitiveSpectral [Primitive] : Prop where
  spec_ha₁ :
    RetardedSpec (Pack.one Pack.alg) Pack.alg
      (turnOne turnAlg) turnAlg
      (-1) (fun p ξ => -Complex.I • icon₁ (primitiveSym p.2 ξ)) ha₁ ha₁Op
  spec_ha₂ :
    RetardedSpec (Pack.two Pack.alg) (Pack.one Pack.alg)
      (turnTwo turnAlg) (turnOne turnAlg)
      (-1) (fun p ξ => -Complex.I • icon₂ (primitiveSym p.2 ξ)) ha₂ ha₂Op
  spec_ha₃ :
    RetardedSpec (Pack.one Pack.alg) (Pack.two Pack.alg)
      (turnTri turnAlg) (turnTwo turnAlg)
      (-1) (fun p ξ => -Complex.I • icon₃ (primitiveSym p.2 ξ)) ha₃ ha₃Op
  spec_hc₁ :
    RetardedSpec (Pack.one Pack.lor) Pack.lor
      (turnOne turnLor) turnLor
      (-1) (fun p ξ => -Complex.I • icon₁ (primitiveSym p.2 ξ)) hc₁ hc₁Op
  spec_hc₂ :
    RetardedSpec (Pack.two Pack.lor) (Pack.one Pack.lor)
      (turnTwo turnLor) (turnOne turnLor)
      (-1) (fun p ξ => -Complex.I • icon₂ (primitiveSym p.2 ξ)) hc₂ hc₂Op
  spec_hc₃ :
    RetardedSpec (Pack.one Pack.lor) (Pack.two Pack.lor)
      (turnTri turnLor) (turnTwo turnLor)
      (-1) (fun p ξ => -Complex.I • icon₃ (primitiveSym p.2 ξ)) hc₃ hc₃Op
  spec_rc₁ :
    RetardedSpec (Pack.one Pack.lor) (Pack.one Pack.lor)
      (turnOne turnLor) (turnOne turnLor)
      (-2) 0 rc₁ rc₁Op
  spec_rc₂ :
    RetardedSpec (Pack.two Pack.lor) (Pack.two Pack.lor)
      (turnTwo turnLor) (turnTwo turnLor)
      (-2) 0 rc₂ rc₂Op
  spec_lrGrad :
    RetardedSpec (Pack.one (Pack.one Pack.alg)) (Pack.one Pack.alg)
      (turnOne (turnOne turnAlg)) (turnOne turnAlg)
      (-1) (fun p ξ => -Complex.I • icon₁ (primitiveSym p.2 ξ)) lrGrad lrGradOp
  spec_lrVal :
    RetardedSpec (Pack.one Pack.alg) (Pack.one Pack.alg)
      (turnOne turnAlg) (turnOne turnAlg)
      (-2) 0 lrVal lrValOp

  ha_exact₂_op [Period] : connDiffOp ⊚ ha₂Op + ha₃Op ⊚ connDiff₂Op = 1
  hc_exact₁_op [Period] : highDiff₀Op ⊚ hc₁Op + hc₂Op ⊚ highDiffOp = 1 + rc₁Op
  hc_exact₂_op [Period] : highDiffOp ⊚ hc₂Op + hc₃Op ⊚ highDiff₂Op = 1 + rc₂Op
  lr_exact_op [Period] : lrGradOp ⊚ connGradOp + lrValOp = 1

  ha₁_project₁ [Period] : ha₁Op ⊚ project₁Op = project₀Op ⊚ ha₁Op
  ha₂_project₂ [Period] : ha₂Op ⊚ project₂Op = project₁Op ⊚ ha₂Op

  station_la : Station 1 laOp
  station_la_sub (m : ℝ) : Station m (fun [Period] => laOp - connDiff₀Op)
  principal_la [HPeriod] :
    Principal .base 1 1 laOp (fun _ ξ => Complex.I • wedge₀ (Icon.cx ξ))
  bar_la [Period] : barMat laOp = laOp
  reflect_la [Period] (r : Reflection) :
    laOp ⊚ turnOp Pack.alg turnAlg r =
      turnOp (Pack.one Pack.alg) (turnOne turnAlg) r ⊚ laOp
  la_project₀ [Period] : laOp ⊚ project₀Op = project₁Op ⊚ laOp
  connDiff_la [Period] : connDiffOp ⊚ laOp = 0
  ha₁_la [Period] : ha₁Op ⊚ laOp = 1
  ha₁_split [Period] : (1 - laOp ⊚ ha₁Op) ⊚ ha₂Op ⊚ connDiffOp = 1 - laOp ⊚ ha₁Op

export PrimitiveSpectral
  (spec_ha₁ spec_ha₂ spec_ha₃ spec_hc₁ spec_hc₂ spec_hc₃
   spec_rc₁ spec_rc₂ spec_lrGrad spec_lrVal
   ha_exact₂_op hc_exact₁_op hc_exact₂_op lr_exact_op ha₁_project₁ ha₂_project₂
   station_la station_la_sub principal_la bar_la reflect_la la_project₀
   connDiff_la ha₁_la ha₁_split)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
