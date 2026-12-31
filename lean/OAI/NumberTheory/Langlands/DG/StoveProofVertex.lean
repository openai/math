module

public import OAI.NumberTheory.Langlands.DG.SeqClient
import OAI.NumberTheory.Langlands.DG.ScriptsLift

/-!
# A consequence of script presentation

When an enhanced functor into a diagram category admits realization
on each vertex, these realizations can be lifted simultaneously.
-/

public section

namespace OAI.NumberTheory.Langlands.DG.seq

open CategoryTheory

variable {R D T : DGCat.{0}} [Stable D] [Stable T]
  {K : Shape} {j : Enh R D} {S : Diag seq R → Prop}

private lemma respects (a : Admits S j) {L : Enh D T} {M : Enh R T}
    (r : Realizes S j L) (e : L.comp j ≅ M) :
    Admits S M ∧ RespectsNull S j M := by
  constructor
  · intro X x
    have h : ∃ Y, ∃ u : (L.comp j).comp X ⟶ Y, IsColim u := by
      rw [DGCat.Obj.comp_assoc]
      obtain ⟨_,_,c⟩ := a X x
      exact ⟨_,_,r X x _ _ c⟩
    obtain ⟨Y,u,c⟩ := h
    let i := (X.pre T).h.mapIso e
    exact ⟨Y,i.inv ≫ u,c.square i (Iso.refl _) (by simp)⟩
  · intro X x n Y y f
    let i := (X.pre T).h.mapIso e
    have t : i.hom ≫ f = 0 := r.respects a X x n _ y _
    rw [← i.inv_hom_id_assoc f, t]
    simp

local notation "vtx" => vert T (K := K)

theorem ScriptUP.of_vertex_lifts (a : Admits S j)
    (up : ScriptUP S j (K ⤇ T)) (up₁ : ScriptUP S j T)
    (F : Enh R (K ⤇ T)) (L : K.Obj → Enh D T)
    (r : ∀ i, Realizes S j (L i)) (e : ∀ i, (L i).comp j ≅ (vtx i).enh.comp F) :
    ∃ G : Enh D (K ⤇ T), Nonempty (G.comp j ≅ F) ∧
      ∀ i, Nonempty ((vtx i).enh.comp G ≅ L i) := by
  have h i := respects a (r i) (e i)
  obtain ⟨G,g,⟨u⟩⟩ := up.pointwise F (fun i => (h i).1) (fun i => (h i).2)
  refine ⟨G,⟨u⟩,fun i => ?_⟩
  obtain ⟨v,_⟩ := up₁.lift_iso (g i) (r i) (iso_under u _ ≪≫ (e i).symm)
  exact ⟨v⟩

end OAI.NumberTheory.Langlands.DG.seq

