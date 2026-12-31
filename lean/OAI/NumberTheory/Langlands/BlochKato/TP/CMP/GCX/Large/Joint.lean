module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Large
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Ray
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Fold.FoldLES

/-! # Forming a Fold, and comparison on the local part -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open Function

open GroupTheory.Langlands.GC (GMod Cx Loc)

namespace Large

variable {G V : Type} [Group G] [TopologicalSpace G] [TopologicalSpace V]
    {L : Loc G} (D : Large V L)
    {R : Type} [Ring R] {F : Amp R}
    {A B : GMod G} [Finite A] [Finite B]
    {Y Z : DC R}
    (r : Ray F (D.loc A) Y) (s : Ray F (D.loc B) Z)

def fold : Fold F (D.compact A) (L.compact A) Y where
  bounded := D.bound Bound.finite
  res := D.res A
  quasi := D.quasi A
  send := r.send
  d := r.send_d
  homog := r.send_homog

lemma square (f : GMod.Hom A B) (g : DC.Hom Y Z)
    (h : ∀ i x, s.run i (F.map ((D.mapLocal f).f i) x) = g.f (r.run i x)) :
    Fold.Square (D.fold r) (D.fold s) (D.map f) (f.mapCompact L) g where
  small := D.res_map f
  big := by
    rintro (_|i) x
    · exact (map_zero g.f).symm
    · change s.run _ (F.map _ (F.map _ x)) = g.f (r.run _ _)
      rw [← h, ← F.comp, ← F.comp]
      rfl
lemma local_origin (i : ℕ) (x : F.obj ((D.locCx A).X i))
    (hx : F.map ((D.locCx A).d i) x = 0) :
    ∃ z, (D.fold r).alpha (i+1) (F.map (L.bd A i).range.subtype z) =
      Y.cls _ (r.run i x) := by
  let C := D.locCx A
  have ex : Exact (C.cycles i).subtype (C.d i) :=
    fun y ↦ ⟨fun h ↦ ⟨⟨y,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.2⟩
  obtain ⟨x,rfl⟩ := (F.exact_map ((D.bound_loc (A := A) Bound.finite i).subgroup _) _ _ ex _).mp hx
  let m := (L.bd A i).rangeRestrict.comp
    ((L.piH A i).toAddMonoidHom.comp (((D.pull A).h i).comp (C.π i)))
  refine ⟨F.map m x, ?_⟩
  rw [← F.comp]
  apply r.alpha_local _ rfl
  · exact fun t ↦ t.2
  · intro t
    change _ = L.bd A i (L.piH A i ((D.pull A).h i (C.π i t)))
    rw [← C.cls_val, (D.pull A).h_cls t.2, L.bd_piH,
      (L.loc A).bd_cls ((D.pull A).cycle t.2)]
    rfl

end Large
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX
