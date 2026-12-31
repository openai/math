module

public import OAI.NumberTheory.Langlands.DG.Arity.Diag
public import OAI.NumberTheory.Langlands.DG.Arity.Preserve

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Arity

open CategoryTheory Limits




variable {C : DGCat} [Stable C] {K L : Shape}

theorem vert_sum [HasCoproducts.{0} C.Obj] (i : K.Obj) :
    SumPres (vert C i).h :=
  fun {_ _ _ _} s => (sums_atV _).mp s i

theorem vert_prod [HasProducts.{0} C.Obj] (i : K.Obj) :
    ProdPres (vert C i).h :=
  fun {_ _ _ _} s => (prods_atV _).mp s i

theorem pull_sum [HasCoproducts.{0} C.Obj] (r : K.Hom L) :
    SumPres (r.pull C).h := by
  intro I x y j s
  apply (sums_atV _).mpr
  intro k
  have e : (fun i => atV ((r.pull C).h.map (j i)) k) = (fun i => atV (j i) (r.obj k)) :=
    funext (fun _ => atV_pull ..)
  rw [e]
  exact (sums_atV _).mp s _

theorem pull_prod [HasProducts.{0} C.Obj] (r : K.Hom L) :
    ProdPres (r.pull C).h := by
  intro I x y j s
  apply (prods_atV _).mpr
  intro k
  have e : (fun i => atV ((r.pull C).h.map (j i)) k) = (fun i => atV (j i) (r.obj k)) :=
    funext (fun _ => atV_pull ..)
  rw [e]
  exact (prods_atV _).mp s _

end Arity
end OAI.NumberTheory.Langlands.DG
