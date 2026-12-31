module

public import OAI.NumberTheory.Langlands.DG.ScriptsLift
public import OAI.NumberTheory.Langlands.DG.SeqUP

/-!
# Lifting along a price-display, and splitting epimorphisms from script presentations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.seq

open CategoryTheory

variable {R D A B : DGCat.{0}}
  [Stable D] [Stable A] [Stable B]
  {S : Diag seq R → Prop} {j : Enh R D}
  {P : Price A.triCat} {Q : Price B.triCat}

/-- Like ScriptUP.post_lift, single component. -/
theorem ScriptUP.display_lift
    (a : Admits S j) (up : ScriptUP S j A) (up' : ScriptUP S j B)
    {α : Enh A B} (d : P.Display Q α.h)
    (dc : P.DirectComplete) (qc : Q.DirectComplete)
    {F : Enh R A} {L : Enh D B}
    (e : α.comp F ≅ L.comp j)
    (r : Realizes S j L)
    (fin : ∀ X, S X → Q.FiniteProfile (L.comp (j.comp X))) :
    ∃ (G : Enh D A) (u : G.comp j ≅ F) (v : α.comp G ≅ L),
      IsoOver j v (iso_under u α ≪≫ e) ∧ Realizes S j G := by
  have h X (x : S X) : GoodColim α (F.comp X) := by
    apply display_goodColim d dc qc
    have t := fin X x
    rw [← DGCat.Obj.comp_assoc _ j] at t
    rw [← DGCat.Obj.comp_assoc]
    exact t.iso ((X.pre B).h.mapIso e.symm)
  obtain ⟨G,g,⟨u⟩⟩ := up.extend F (fun X x => (h X x).admits)
    (respects_of_display d (r.respects a) e h)
  obtain ⟨v,s⟩ := up'.lift_over (g.post₂ α u h) r (iso_under u α ≪≫ e)
  exact ⟨G,u,v,s,g⟩

/-- A right inverse functor lifted from a lift on script inputs. -/
theorem Presents.display_split [Stable R] [RoofLaw]
    {j : Enh R B} (pres : Presents S j)
    (fin : ∀ X, S X → Q.FiniteProfile (j.comp X))
    {α : Enh A B} (d : P.Display Q α.h)
    (dc : P.DirectComplete) (qc : Q.DirectComplete)
    {F : Enh R A} (e : α.comp F ≅ j) :
    ∃ G : Enh B A, Nonempty (G.comp j ≅ F) ∧ Nonempty (α.comp G ≅ B.eta) := by
  obtain ⟨c,-⟩ := pres.cone
  have adm : Admits S j := fun X x => ⟨_,_,c.colim ⟨X,x⟩⟩
  have r : Realizes S j B.eta := by
    intro X x Y u h
    rw [DGCat.Obj.eta_post, DGCat.eta_h]
    exact h
  obtain ⟨G,u,v,-⟩ := (pres.up A).display_lift adm (pres.up B) d dc qc
    (e ≪≫ eqToIso (DGCat.Obj.eta_comp _).symm) r
    fun X x => by rw [DGCat.Obj.eta_comp]; exact fin X x
  exact ⟨G,⟨u⟩,⟨v⟩⟩

end OAI.NumberTheory.Langlands.DG.seq
