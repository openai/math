module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Basic
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative

/-!
# Horizontal comparison for polarized coefficient systems
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace Coeff

open Groups

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n] {V : Coeff H n}

/-- Some of Good not requiring the grading. -/
structure Sound (V : Coeff H n) : Prop where
  P_eq (s t : H.Mark) (e : H.loc s = H.loc t) :
    V.P t = GeneralLinearGroup.map (algebraMap ℚ ℂ) (V.shift s t e) * V.P s
  pol (s) :
    (V.P s).valᵀ * V.B.Q * (V.P s).val = V.c.val • V.J.val.map (H.eval s)
  fits (g : Plot H) (i j : n) :
    HasDerivAt (fun z ↦ (V.P (g.pt z)).val i j)
      (((V.P (g.pt 0)).val * V.omega.map g.hit) i j) 0

namespace Sound

/-- An exists_legendre Panel (with dummy Hodge structure), to use the
arithmetic and comparison calculus directly. -/
def aux (h : V.Sound) : Panel 2 H n where
  toArithmeticSystem := V.toArithmeticSystem
  fiber _ := MHS.step n 0
  weight _ _ := rfl
  morph _ _ _ := isHom_of_equivariance _ (fun _ => by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, MHS.step_action, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one])
  P := V.P
  P_eq := h.P_eq

lemma aux_fits (h : V.Sound) : h.aux.Fits V.omega := h.fits

lemma hasDerivAt (h : V.Sound) (g : Plot H) :
    HasDerivAt (fun z => (V.P (g.pt z)).val) ((V.P (g.pt 0)).val * V.omega.map g.hit) 0 :=
  h.aux_fits.hasDerivAt g

lemma cont (h : V.Sound) : Continuous V.P := h.aux_fits.cont

end Sound

namespace Good

lemma sound (h : V.Good) : V.Sound := ⟨h.P_eq,h.pol,h.fits⟩

def aux (h : V.Good) : Panel 2 H n := h.sound.aux

lemma aux_fits (h : V.Good) : h.aux.Fits V.omega := h.fits

lemma hasDerivAt (h : V.Good) (g : Plot H) :
    HasDerivAt (fun z => (V.P (g.pt z)).val) ((V.P (g.pt 0)).val * V.omega.map g.hit) 0 :=
  h.sound.hasDerivAt g

lemma cont (h : V.Good) : Continuous V.P := h.sound.cont

end Good
end Coeff

end OAI.AlgebraicGeometry.ZilberPink.Coefficients
