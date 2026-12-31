module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film
public import OAI.NumberTheory.Langlands.AF.Scales

/-!
# Input to chart comparison: paired samples
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

open ArithmeticIntersections Arith

variable
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {K : Ac.{0}} [Abel K] [Measured K] [Tensor K] [TensorMeasured K]
    {S : Arith} {j : TFun K S.C} {t' : CohomTape K} {l : Film j t'}

structure Link (k : Film i t) (l : Film j t') where
  F : TFun H K
  h : F.Scales 1
  G : TFun R.C S.C
  exact : G.Exact
  e : TI (i.seq G) (F.seq j)
  τ : ∀ {w} (hw : 0 < w), IsoA (F (t.T hw)) (t'.T hw)
  comm (p) {u v} (hu : 0 < u) (hv : 0 < v) (huv : u ≤ v) :
    F.map (t.rad p hu hv) ≫ₐ (τ hv).hom =
      (τ hu).hom ≫ₐ t'.rad p hu hv

namespace Link
variable (a : k.Link l)

def base {X} (P : Sb (i X)) : Sb (j (a.F X)) :=
  (a.e.app X).hom.push (a.G.sub P)

def transform {X w} (hw : 0 < w) (V : Sb (t.T hw ⊗ₒ X)) : Sb (t'.T hw ⊗ₒ a.F X) :=
  ((a.F.mul (t.T hw) X).inv ≫ₐ (a.τ hw).hom ▷ₐ a.F X).push (a.F.sub V)

def Paired {X} (P : Sb (i X)) : Prop :=
  ∃ s, k.Hit P s ∧ l.Hit (a.base P) (fun w => a.transform w.2 (s w))

def Matched : Prop := ∀ ⦃X⦄ (P : Sb (i X)), a.Paired P

end Link

end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
