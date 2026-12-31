module

public import OAI.NumberTheory.Langlands.DG.Verd.Context.YContext
public import OAI.NumberTheory.Langlands.DG.Verd.YUnit

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Verd

open _root_.CategoryTheory Limits DGCat Vec _root_.OAI.NumberTheory.Langlands.DG.Left Arity

variable {C D : DGCat.{0}}

open scoped ZeroObject

theorem stable_image {A B : TriCat} {F : A ⥤ B} (ex : TriCat.Exact F) (r : HasRoofs F) :
    B.Stable F.essImage := by
  refine .of_susp ?_ ?_ ?_
  · exact ⟨0,⟨(ex.isZero (isZero_zero _)).iso (isZero_zero _)⟩⟩
  · intro X Y s
    constructor
    · rintro ⟨Y,⟨i⟩⟩
      obtain ⟨X,t⟩ := A.exists_loop Y
      exact ⟨X, ((t.map ex).of_iso (.refl _) i).iso' s⟩
    · rintro ⟨X,⟨i⟩⟩
      obtain ⟨Y,t⟩ := A.exists_susp X
      exact ⟨Y, ((t.map ex).of_iso i (.refl _)).iso s⟩
  · rintro X Y Z e ⟨X,⟨i⟩⟩ ⟨Z,⟨j⟩⟩
    obtain ⟨W,s⟩ := A.exists_loop Z
    obtain ⟨f,g,t⟩ := (e.of_iso i.symm (.refl _) j.symm).rot' (s.map ex)
    obtain ⟨_,u,k,_,h⟩ := r f
    obtain ⟨Y,_,t'⟩ := A.cone k
    refine ⟨Y, ((ex t').cone_iso (g' := g) ?_).nonempty⟩
    refine t.of_iso (asIso (F.map u)).symm (.refl _) (.refl _) ?_ ?_
    · simp [← h]
    · simp

variable [Stable C] [Stable D] {P : C.Obj → Prop}

theorem fractions (p : C.triCat.Thick P) (q : Enh C D)
    (g : D.Generates q.ob)
    (k : ∀ X, P X → IsZero (q.ob X))
    (w : (q.pre vec).QFF)
    (s : ∀ Y : Enh C vec, (∀ X, P X → IsZero (Y.ob X)) → (q.pre vec).h.essImage Y) :
    Fractions P q.h := by
  have c : Context C.y D.y (q.pre vec) P q.h (unit q) :=
    { thick := p
      exact := q.exact
      kills := k
      compact := by
        rintro _ ⟨T,⟨j⟩⟩
        exact ((C.y_rep T.unop).iso j).compact
      cover := fun Y r => s Y (fun X h => ((C.y_rep X).orth Y).mp (r X h))
      natural := natural q
      universal := universal q }
  have := C.y_qff.full
  have := C.y_qff.faithful
  have := D.y_qff.faithful
  have := w.full
  have := w.faithful
  have r := c.cospan.roofs q.exact
  exact r.fractions q.exact c.kernel
    ⟨g (stable_image q.exact r) (fun X => ⟨X,⟨.refl _⟩⟩)⟩

end Verd
end OAI.NumberTheory.Langlands.DG
