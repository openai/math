module

public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Pressure
public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Hess
public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Lip
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Template endpoint hypotheses
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Topology Filter Set
open scoped RealInnerProductSpace

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}

def Stage.mass (S : Stage s Ω a) (K T : S.Tpl) (Z : HMat D) : ℝ :=
  S.ρ Z T - S.ρ Z K

/-- Local conditions (at parameter Z). -/
structure EndAt (S : Stage s Ω a) (K T : S.Tpl) (Z M : HMat D) : Prop where
  rankT : S.ρ Z T = S.ρ 0 T
  hT (x) : S.h Z x T = 0
  hK (x) : S.h Z x K = - M.quad x
  sat (x) {t r} : 0 ≤ t → 0 ≤ r →
    S.F Z x K t r ≤ S.F Z x K t (s.a * ‖x‖ ^ 2)
  deriv {Y} : 0 ≤ Y → HasDerivWithinAt
    (fun t : ℝ => S.mass K T (Z + t • Y)) ⟪M, Y⟫ (Ici 0) 0

/-- Variational input hypotheses (stage level). -/
structure EndpointIn (S : Stage s Ω a) (K T : S.Tpl) (M : HMat D → HMat D) : Prop where
  le : K ≤ T
  near : ∀ᶠ Z in 𝓝 0, EndAt S K T Z (M Z)
  traceLip : LipAt (fun Z => (M Z).tr) 0

/-- The stage-level regularity conclusion. -/
structure EndpointOut (S : Stage s Ω a) (K T : S.Tpl) (M : HMat D → HMat D) : Prop where
  lip : LipAt M 0
  reg : Hess.Reg (S.mass K T)
  grad : ∀ᶠ Z in 𝓝 0, ∀ Y, fderiv ℝ (S.mass K T) Z Y = ⟪M Z, Y⟫

class Kit.EndpointLaw (s : Kit) : Prop where
  out {Ω : Samples} {D C : Type} [Finite D] [Finite C] {a : D → C}
    {S : Stage s Ω a} {K T : S.Tpl} {M} :
    EndpointIn S K T M → EndpointOut S K T M

end OAI.NumberTheory.BSD.RADCOM.C10
