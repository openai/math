module

public import OAI.NumberTheory.Langlands.DG.Comma
import OAI.NumberTheory.Langlands.DG.Diag.ConeDiag
import OAI.NumberTheory.Langlands.DG.Tri
import OAI.NumberTheory.Langlands.DG.ShiftH

/-!
# Stability of comma categories

Although the collage needn't be stable, cones and shifts at the relevant
vertices are available, so we can take them on the arrow diagram too.
-/

public section

namespace OAI.NumberTheory.Langlands.DG.Comma

-- The projections here transport through multiple reindexings of dg
-- categories. Unfolding declared constants earlier reduces elaboration cost.
set_option backward.isDefEq.lazyProjDelta false

private lemma zero {T : DGCat} (A : Diag arrow T)
    (h : ∀ i, T.id (A.ob i) = 0) : (arrow ⤇ T).id A = 0 :=
  Diag.hom_ext fun {i j} _ => by
    have z (f : T.hom (A.ob i) (A.ob j)) : f = 0 := by rw [← T.comp_id f, h, map_zero]
    exact (z _).trans (z _).symm

private lemma shift {T : DGCat} {I : Type*} (e : I → T.Obj)
    {X n} (s : T.Shift (e X) n) (r : ∃ i, e i = s.obj) :
    Nonempty ((T.reindex e).Shift X n) := by
  obtain ⟨i,w⟩ := r
  obtain ⟨_,a,b,c,d,h,f,g⟩ := s
  cases w
  exact ⟨⟨i,a,b,c,d,h,f,g⟩⟩

private lemma cone {T : DGCat} {I : Type*} (e : I → T.Obj)
    {X Y} {f : (T.reindex e).Z X Y} (s : @DGCat.Cone T (e X) (e Y) f)
    (r : ∃ i, e i = s.obj) : Nonempty ((T.reindex e).Cone f) := by
  obtain ⟨i,w⟩ := r
  obtain ⟨_,a,b,c,d,t,g,h,l,m,n,o,p,q⟩ := s
  cases w
  exact ⟨⟨i,a,b,c,d,t,g,h,l,m,n,o,p,q⟩⟩

universe u v w w'

variable {C : DGCat.{u}} {D : DGCat.{v}} {E : DGCat.{w}}
    (F : Strict C E) (G : Strict D E)

instance [Stable C] [Stable D] : Stable (comma F G) where
  zero := by
    obtain ⟨x,z⟩ := Stable.zero (C := C)
    obtain ⟨y,z'⟩ := Stable.zero (C := D)
    let X := obj F G (x := x) (y := y) 0
    exact ⟨X, zero (pack F G X) (arrow.pair z z')⟩
  shift X n := by
    let a := C.shift X.x n
    let b := D.shift X.y n
    obtain ⟨s,w,_⟩ := Diag.shift (pack F G X) n
      (arrow.pair (a.map (Collage.left F G)) (b.map (Collage.right F G)))
    exact shift (pack F G) s (pack_range F G _ a.obj b.obj
      (congrFun w false) (congrFun w true))
  cone {X Y} f := by
    let a := C.cone ((p F G).zmap f)
    let b := D.cone ((q F G).zmap f)
    obtain ⟨s,w,_⟩ := Diag.cone (x := pack F G X) (y := pack F G Y) f
      (arrow.pair ((Collage.left F G).cone a) ((Collage.right F G).cone b))
    exact cone (pack F G) s (pack_range F G _ a.obj b.obj
      (congrFun w false) (congrFun w true))

end OAI.NumberTheory.Langlands.DG.Comma
