module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bright.Stock

/-!
# Basis transport on generator representations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open LatticeModifications

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
variable {G : Graph} {J : Type} {m : Seal.Mode} {p : J → Price A.triCat}
  {q : J → Price B.triCat} {r : J → Price C.triCat} {v : G.Rep A.Obj} {k l : ℝ}

namespace Basis

lemma iso (b : Basis m p v) {w : G.Rep A.Obj} (e : v ≅ w) :
    Basis m p w where
  rich := b.rich
  bright := b.bright.iso (Graph.Rep.isoAt e)
  ext {B} _ {_} c {_ _ F H} f h {x y} eqn := by
    refine b.ext c f h fun i => ?_
    apply (cancel_mono (H.h.map (e.hom.app i))).mp
    exact ((natH x).naturality _).symm.trans ((congrArg (F.h.map (e.hom.app i) ≫ ·)
      (eqn i)).trans ((natH y).naturality _))
  full {B} _ {_} c {_ _ F H} f h u nat := by
    let U : w.post F.h ⟶ w.post H.h := ⟨u,fun e => nat e⟩
    let S := (Graph.Rep.isoPost e F.h).hom ≫ U ≫ (Graph.Rep.isoPost e H.h).inv
    obtain ⟨x,hx⟩ := b.full c f h S.app (fun _ _ e => S.naturality e)
    refine ⟨x, fun i => (cancel_epi (F.h.map (e.hom.app i))).mp ?_⟩
    refine ((natH x).naturality _).trans ?_
    change atV x _ ≫ H.h.map _ = _
    rw [hx i]
    let E := Graph.Rep.isoAt e i
    change (F.h.map E.hom ≫ u i ≫ H.h.map E.inv) ≫ H.h.map E.hom = _
    rw [Category.assoc,Category.assoc,← H.h.map_comp,E.inv_hom_id,H.h.map_id]
    exact congrArg (F.h.map E.hom ≫ ·) (Category.comp_id (u i))

  lift a c _ d _ _ h _ g := by
    obtain ⟨F,k,⟨t⟩⟩ := b.lift a c d h ⟨g.some ≪≫ Graph.Rep.isoPost e.symm _⟩
    exact ⟨F,k,⟨Graph.Rep.isoPost e.symm _ ≪≫ t⟩⟩

end Basis

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
