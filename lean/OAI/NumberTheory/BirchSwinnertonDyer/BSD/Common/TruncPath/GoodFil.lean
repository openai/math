module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Splitting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic

/-!
# Holomorphic testing on paths

For the filtration hypothesis one can use the Hodge filtration, by variation
of MHS of the path module. We specify only the variation properties needed
here. We need not assume that the filtration is defined over the algebraic
numbers in a de Rham realization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.TruncPath

open scoped Analytic

def halfPlane (r : ℝ) : Set ℂ := {z | ‖Complex.exp z‖ < r}

/-- Map on the logarithmic half-plane obtained by restricting a holomorphic
disk in the compactification of a probe curve to the punctured disk. This
formulation saves choosing compactifications of X. -/
def Cusp (X : Sch ℂ) (r : ℝ) (x : ℂ → X.pts ℂ) : Prop :=
  ∃ (C U : Sch ℂ) (j : U ⟶ C) (f : U ⟶ X) (v : ℂ → C.pts ℂ),
    (∃ m : C.Model, SmoothOfRelativeDimension 1 m.obj.hom ∧
      IsProper m.obj.hom ∧ GeometricallyIntegral m.obj.hom) ∧
    IsOpenImmersion j.scheme.left ∧
    (∀ z ∈ Metric.ball 0 r, C.AnalyticPtAt v z) ∧
    ∀ z ∈ halfPlane r, ∃ t : U.pts ℂ,
      j.onPts ℂ t = v (Complex.exp z) ∧ f.onPts ℂ t = x z


lemma finFil {X : Type} [TopologicalSpace X] {a b : X} {d : ℕ} :
    FinFil (length (R:=ℂ) (d:=d) (a:=a) (b:=b)) (d+1) :=
  ⟨length_anti,rfl,length_end⟩

/-- Requirements on the subspaces in the path torsor variation:

* they induce constant flags on the (constant) length grading;
* they vary holomorphically;
* big-cell projector grows polynomially in logarithmic coordinates at punctures. -/
structure GoodFil (X : Sch ℂ) (d : ℕ) (a : X.pts ℂ) (F : Flag d a) : Prop where
  unit : 1 ∈ F a
  graded (b : X.pts ℂ) (p : Arc a b) :
    SameGr length (F a) (F.view p)
  interior (D : Set ℂ) (hD : IsOpen D) (p : Family a)
    (hx : ∀ z ∈ D, X.AnalyticPtAt p.x z) (hp : p.Flat D) :
    ∀ K, Split length K (F a) → ∀ z ∈ D, Reg (holAt z) (fun w => Split.pr K (F.family p w))
  cusp (p : Family a) (hx : Cusp X (Real.exp 1) p.x)
    (hp : p.Flat (halfPlane (Real.exp 1))) :
    ∀ K, Split length K (F a) →
      Modest (fun w : {z : ℂ // z.re ≤ 0} => ‖w.1‖) (fun w => Split.pr K (F.family p w.1))

lemma goodFil_top (X : Sch ℂ) (d : ℕ) (a : X.pts ℂ) :
    GoodFil X d a (fun _ => ⊤) where
  unit := trivial
  graded _ _ _ := rfl
  interior _ _ _ _ _ K _ _ _ := Reg.const (Split.pr K ⊤)
  cusp _ _ _ K _ := Reg.const (Split.pr K ⊤)

end BSD.Common.TruncPath

end OAI.NumberTheory.BirchSwinnertonDyer
