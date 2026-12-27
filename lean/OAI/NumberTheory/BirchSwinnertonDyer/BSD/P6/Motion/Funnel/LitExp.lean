module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Funnel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase.Literal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Funnel.Plume

/-! Equivariance on literal exponentials. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Funnel
open CategoryTheory P3.Vol Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C} {J D : Type} {M : PMBase W (J × D)}
variable {O : Stylus J} {A : Base W J} {X : M.arch.exact.Cat}

lemma literal_exp (F : Funnel M id O A) (G : EdgeKit W D)
    (hp : Moderate A.u A.prec)
    (hn : ∀ i, M.neg i ≤ 1) (hm : ∀ i, M.pos i ≤ 1)
    (a : (F.plain G).Hom (M.arch.fromExact.functor.obj X) (M.arch.fromExact.functor.obj X))
    {u : End X} {g} (h : M.Exponential u g)
    (q : (F.plain G).Equivar (M.arch.fromExact.functor.map u) a a) :
    (F.jet G).Equivar g ((F.embed G).edge a) ((F.embed G).edge a) := by
  exact via_plume F G hp hn hm a h q

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Funnel
