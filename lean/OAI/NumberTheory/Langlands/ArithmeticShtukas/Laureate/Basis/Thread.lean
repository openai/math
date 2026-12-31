module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Sprig
public import OAI.NumberTheory.Langlands.DG.Brand.BrandAcross

/-!
# Isomorphisms read on generator vertices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open LatticeModifications

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
variable {G : Graph} {J : Type} {m : Seal.Mode} {p : J → Price A.triCat}
  {q : J → Price B.triCat} {r : J → Price C.triCat} {v : G.Rep A.Obj} {k l : ℝ}

open DG.Brand
variable {F H : Enh A B} {u w : Brand (Enh A B)}

namespace Basis

variable (b : Basis m p v) (c : Rich m q) (f : Speed p q k F) (h : Speed p q l H)
include b c f h

lemma word_ext (x : u.Fits F H) (y : w.Fits F H)
    (e : ∀ i, vertex (v.obj i) u = vertex (v.obj i) w) : u = w := by
  obtain ⟨x,rfl⟩ := x
  obtain ⟨y,rfl⟩ := y
  apply congrArg _
  apply Iso.ext
  apply b.ext c f h
  intro i
  specialize e i
  rw [←sig_vertex, ←sig_vertex] at e
  exact congrArg Iso.hom (Brand.injective e)

/-- A fitted word on each generator vertex, commuting with all generator edges,
lifts to an isomorphism. -/
lemma word (t : G.Obj → Brand B.Obj)
    (fit : ∀ i, (t i).Fits (F.ob (v.obj i)) (H.ob (v.obj i)))
    (nat : ∀ ⦃i j⦄ (e : G.edge i j), Across (t i) (t j)
      (F.h.map (v.map e)) (H.h.map (v.map e))) :
    ∃ z, Fits z F H ∧ ∀ i, vertex (v.obj i) z = t i := by
  have inv {i j} (e : G.edge i j) :
      H.h.map (v.map e) ≫ (fit j).iso.inv = (fit i).iso.inv ≫ F.h.map (v.map e) := by
    rw [Iso.comp_inv_eq, Category.assoc, (nat e).comm, Iso.inv_hom_id_assoc]

  obtain ⟨x,hx⟩ := b.full c f h (fun i => (fit i).iso.hom) (fun _ _ e => (nat e).comm)
  obtain ⟨y,hy⟩ := b.full c h f (fun i => (fit i).iso.inv) @inv
  have e : x ≫ y = 𝟙 _ := b.ext c f f fun i => by rw [atV_comp,hx,hy,Iso.hom_inv_id,atV_id]
  have j : y ≫ x = 𝟙 _ := b.ext c h h fun i => by rw [atV_comp,hx,hy,Iso.inv_hom_id,atV_id]
  refine ⟨_, fits ⟨x,y,e,j⟩, fun i => ?_⟩
  rw [←sig_vertex]
  exact (congrArg sig (Iso.ext (hx i))).trans (fit i).sig_iso

end Basis

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
