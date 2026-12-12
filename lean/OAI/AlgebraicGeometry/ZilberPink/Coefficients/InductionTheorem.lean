module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.FiberProjection
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.InducedConnection
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.InducedGrowth
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.InducedMonodromy

/-!
# Existence of induced coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace EtaleBasis

variable {H J : Hall} {I : Type}
  [Algebra H.A J.A] [Algebra.Etale H.A J.A] [Module.Finite H.A J.A] [Module.Free H.A J.A]
  [DecidableEq I] [Fintype I] (g : EtaleBasis H J I)
variable {n : Type} [DecidableEq n] [Fintype n] (V : Coeff J n)

def coeff : Coeff H (I × n) where
  toArithmeticSystem := g.arithmeticSystem V.toArithmeticSystem
  w := V.w
  grade i := V.grade i.2
  P := g.P V
  B := BlockForm.form I V.B
  J := (g.traceForm_unit V).unit
  c := V.c
  omega := g.connection V

lemma good (h : V.Good) : (g.coeff V).Good where
  P_eq := g.P_eq V h
  anti s :=
    BlockForm.anti_times (P := fun i => V.P (g.sheetLift i s)) (fun i => h.anti _) (g.E s)
  sign := by
    change (OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun _ => V.B.Q))ᵀ = _
    rw [BlockForm.transpose, h.sign, BlockForm.smul]
    rfl
  pol := g.pol V h
  integral := g.integral V.toArithmeticSystem h.integral
  bettiIntegral := g.bettiIntegral V.toArithmeticSystem h.bettiIntegral
  fits a := g.fits V a h
  griff := g.griff V h
  moderate := g.moderate V h

def induced (h : V.Good) : Induced g.f g.b V (g.coeff V) where
  good := g.good V h
  w := rfl
  grade := rfl
  L := rfl
  c := rfl
  cover := g.cover
  sheetLift := g.sheetLift
  sheetLift_over := g.sheetLift_over
  sheetLift_inj := g.sheetLift_inj
  sheetLift_surj := g.sheetLift_surj
  P := g.P_apply V
  shift _ _ e _ _ d := g.shift V.toArithmeticSystem e d
  β := g.beta V
  β_surj := g.beta_surj V
  β_tr := g.beta_tr V
  β_P s x e := g.beta_P V s x e h
  β_const := g.beta_const V
  rich := g.rich V.toArithmeticSystem

end EtaleBasis

/-- Induction along finite étale with basis. -/
theorem inducing : EtaleInduction := by
  constructor
  intro H J n I _ _ _ _ f le et b hb V h
  let := f.ψ.toAlgebra
  obtain ⟨B,p⟩ := hb
  have : Algebra.Etale H.A J.A := et
  have := Module.Finite.of_basis B
  have := Module.Free.of_basis B
  let g : EtaleBasis H J I := ⟨f.le,le,f.comm,B⟩
  rw [funext p]
  exact ⟨_, ⟨g.induced V h⟩⟩

end OAI.AlgebraicGeometry.ZilberPink.Coefficients
