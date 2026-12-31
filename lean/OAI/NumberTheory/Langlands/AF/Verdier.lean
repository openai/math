module

public import OAI.NumberTheory.Langlands.FockTrio
public import OAI.NumberTheory.Langlands.AF.RF.RightFraction
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.BiATBasic
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Descending exact bifunctors
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AF

open CategoryTheory Limits
open scoped Ac

variable {A B C D E : TriCat.{0}}

structure TV (q : AF A.ac C.ac) : Prop extends q.RF where
  tri : q.Tri
  descend_tri : ∀ {E : TriCat.{0}} (F : AF C.ac E.ac), (q.seq F).Tri → F.Tri

def Null (F : AF A.ac E.ac) (x : A.ac) : Prop :=
  IsZero (E.unpack (F x))

variable {q : AF A.ac C.ac} {r : AF B.ac D.ac}

lemma TV.accepts (h : q.TV) {F : AF A.ac E.ac} (t : F.Tri)
    (kill : ∀ x, q.Null x → F.Null x) : RF.Accepts q F := by
  intro X Y f a
  obtain ⟨Z,_,d⟩ := A.cone f.untri
  have i : IsIso (q.trio.map f.untri) := (isIso_untri_trio _).mpr a
  exact (isIso_untri_trio _).mp ((t d).iso₁
    (kill (A.pack Z) ((h.tri d).iso₁_iff.mp i)))

lemma TV.desc (h : q.TV) {F : AF A.ac E.ac} (t : F.Tri)
    (kill : ∀ x, q.Null x → F.Null x) :
    ∃ G, Nonempty (AI (q.seq G) F) ∧ G.Tri := by
  obtain ⟨G,⟨e⟩⟩ := h.toRF.desc (h.accepts t kill)
  exact ⟨G,⟨e⟩,h.descend_tri G (.reflect_iso e t)⟩

private lemma TV.desc₂_left (h : q.TV) (k : r.TV)
    {F : BiAF A.ac B.ac E.ac} (t : ∀ x, (F.left x).Tri)
    {G : BiAF C.ac D.ac E.ac} (e : BiAI (G.pre q r) F) (X) :
    (G.left X).Tri := by
  obtain ⟨x,⟨i⟩⟩ := h.ess X
  have via : AI (r.seq (G.left X)) ((G.pre q r).left x) :=
    { app := fun y => G.iso i.symm (.refl (r y))
      natural := fun {Y Y'} f => by
        change G.map (aid X) (r.map f) ≫ₐ G.map i.inv (aid (r Y')) =
          G.map i.inv (aid (r Y)) ≫ₐ G.map (q.map (aid x)) (r.map f)
        rw [← G.map_seq, ← G.map_seq, q.map_aid]
        simp }
  exact k.descend_tri _ (.reflect_iso (via.trans (e.left x)) (t x))

lemma TV.desc₂ (h : q.TV) (k : r.TV) {F : BiAF A.ac B.ac E.ac} (t : F.Tri)
    (kill : ∀ x y, q.Null x ∨ r.Null y → IsZero (E.unpack (F x y))) :
    ∃ G : BiAF C.ac D.ac E.ac, Nonempty (BiAI (G.pre q r) F) ∧ G.Tri := by
  obtain ⟨G,⟨e⟩⟩ := h.toRF.desc₂ k.toRF
    (fun x => k.accepts (t.left x) fun y z => kill x y (.inr z))
    (fun y => h.accepts (t.right y) fun x z => kill x y (.inl z))
  exact ⟨G,⟨e⟩,h.desc₂_left k t.left e,
    k.desc₂_left h (G:=G.flip) (F:=F.flip) t.right e.flip⟩

end OAI.NumberTheory.Langlands.AF
