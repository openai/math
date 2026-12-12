module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Basic
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.FullMonodromy

/-!
# EtaleInduction along finite étale

Interface (`EtaleInduction` to be discharged).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open FlagGeneration.CurveDetection

variable {H J : Hall} {n I : Type} [DecidableEq n] [Fintype n] [DecidableEq I] [Fintype I]

/-- de Rham projection matrix from basis values. -/
def fiberProjection {R : Type} [Zero R] (n : Type) [DecidableEq n] (b : I → R) :
    Matrix n (I × n) R :=
  of fun u j => if u = j.2 then b j.1 else 0

/-- Data and properties of the induced coefficient `W`. -/
structure Induced (f : Hom J H) (b : I → J.A) (V : Coeff J n) (W : Coeff H (I × n)) where
  good : W.Good
  w : W.w = V.w
  grade : W.grade = fun u => V.grade u.2
  L : W.B.L = V.B.L
  c : W.c = V.c
  cover : IsCoveringMap f.pt
  /-- lifts indexed compatibly over the universal cover -/
  sheetLift : I → C(H.Mark, J.Mark)
  sheetLift_over (i s) : f.pt (J.loc (sheetLift i s)) = H.loc s
  sheetLift_inj (s) : Function.Injective (fun i => J.loc (sheetLift i s))
  sheetLift_surj (s y) (hy : f.pt y = H.loc s) : ∃ i, J.loc (sheetLift i s) = y
  P (s i j u v) :
    (W.P s).val (i,u) (j,v) = J.eval (sheetLift i s) (b j) * (V.P (sheetLift i s)).val u v
  shift (s t) (h : H.loc s = H.loc t) (i j) (e : J.loc (sheetLift i s) = J.loc (sheetLift j t)) (k u v) :
    (W.shift s t h).val (j,u) (k,v) =
      if k = i then (V.shift _ _ e).val u v else 0
  /-- rational projection -/
  β (s : H.Mark) (x : J.Mark) (e : f.pt (J.loc x) = H.loc s) : Matrix n (I × n) ℚ
  β_surj (s x e) : ∃ M : Matrix (I × n) n ℚ, β s x e * M = 1
  β_tr (s x e t y d r) :
    (β t y d).map (algebraMap ℚ ℚ_[2]) * (W.tr s t (f.send e d r)).val =
      (V.tr x y r).val * (β s x e).map (algebraMap ℚ ℚ_[2])
  β_P (s x e) :
    (β s x e).map (algebraMap ℚ ℂ) * (W.P s).val =
      (V.P x).val * fiberProjection n (fun i => J.eval x (b i))
  β_const {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (s : C(X,H.Mark)) (x : C(X,J.Mark)) (e : ∀ a, f.pt (J.loc (x a)) = H.loc (s a))
    (a b) : β _ _ (e a) = β _ _ (e b)
  rich : Rich V.toArithmeticSystem → ∀ (s t : H.Mark), H.loc s = H.loc t →
    ∀ (i₀ : I) (e : ∀ i, J.loc (sheetLift i s) = J.loc (sheetLift i t)),
      (∀ i, (V.shift _ _ (e i)).val = if i = i₀ then -1 else 1) → Rich W.toArithmeticSystem

/-- A basis relative to the displayed Hom. -/
def IsHomBasis (f : Hom J H) (b : I → J.A) : Prop :=
  letI := f.ψ.toAlgebra
  ∃ B : Module.Basis I H.A J.A, ∀ i, b i = B i

class EtaleInduction : Prop where
  induce {H J : Hall} {n I : Type} [DecidableEq n] [Fintype n] [DecidableEq I] [Fintype I]
    (f : Hom J H) (le : J.E ≤ H.E) (et : f.ψ.Etale) (b : I → J.A)
    (hb : IsHomBasis f b) (V : Coeff J n) (hv : V.Good) :
    ∃ W, Nonempty (Induced f b V W)

end OAI.AlgebraicGeometry.ZilberPink.Coefficients
