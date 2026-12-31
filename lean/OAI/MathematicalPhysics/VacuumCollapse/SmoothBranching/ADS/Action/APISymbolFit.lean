module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSym

/-!
# The symbolic congruence

Symbols fitting the NC formulas of the dressing, exactly and
homogeneously. Cf. ADS. In particular
`FitFiber.normalize` is the congruence normalizing the dispersion
on the narrow TT cone.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open RM Matrix Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

class KitFit where
  /-- The correction; `S = I + C`. -/
  fitC : ASym WaveIx WaveIx
  /-- `(I + E₀(K−K₀))⁻¹`. -/
  fitF : ASym Ix.State Ix.State
  /-- `S⁻¹`. -/
  fitT : ASym WaveIx WaveIx

export KitFit (fitC fitF fitT)

variable [KitSym] [KitFit]

structure FitFiber (q : S3) (e : Mat 4 4) (ζ : V 4) : Prop where
  c_herm : (fitC q e ζ)ᴴ = fitC q e ζ
  c_left : (ttMat (space ζ) * coneDiag 0.004 0.005 ζ) * fitC q e ζ = fitC q e ζ
  c_right : fitC q e ζ * (ttMat (space ζ) * coneDiag 0.004 0.005 ζ) = fitC q e ζ
  f_left : fitF q e ζ * (1 + symE q 1 ζ * (symK q e ζ - symK q 1 ζ)) = 1
  f_right : (1 + symE q 1 ζ * (symK q e ζ - symK q 1 ζ)) * fitF q e ζ = 1
  t_left : fitT q e ζ * (1 + fitC q e ζ) = 1
  t_right : (1 + fitC q e ζ) * fitT q e ζ = 1
  e_eq : symE q e ζ = fitF q e ζ * symE q 1 ζ
  u_eq : symU q e ζ = fitF q e ζ * symU q 1 ζ * fitT q e ζ
  v_eq : symV q e ζ = symV q 1 ζ * (1 + fitC q e ζ)ᴴ
  normalize :
    (symPi q 1 ζ +
      (symU q 1 ζ)ᴴ * (symK q e ζ - symK q 1 ζ) * (fitF q e ζ * symU q 1 ζ) -
      (1 + fitC q e ζ)ᴴ * symPi q e ζ * (1 + fitC q e ζ)) *
    (ttMat (space ζ) * coneDiag 0.001 0.002 ζ) = 0

class KitFitOK : Prop where
  c : CompactSym 0 fitC
  f : CompactSym 0 fitF
  t : CompactSym 0 fitT
  c_equiv : EquivariantSym viaWaveMat viaWaveMat fitC
  c_one (q) {ζ : V 4} (hne : ζ ≠ 0) : fitC q 1 ζ = 0
  f_one (q) {ζ : V 4} (hne : ζ ≠ 0) : fitF q 1 ζ = 1
  t_one (q) {ζ : V 4} (hne : ζ ≠ 0) : fitT q 1 ζ = 1
  fiber : ∀ᶠ e in 𝓝 (1 : Mat 4 4), ∀ q ζ, ζ ≠ 0 → FitFiber q e ζ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
