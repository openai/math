module

public import OAI.NumberTheory.Langlands.DG.DGCat.Yoneda
public import OAI.NumberTheory.Langlands.DG.Diag.Vertical
public import OAI.NumberTheory.Langlands.DG.CurrySpec

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Straight

open DGCat Diag Shape Vec

variable {C : DGCat.{0}}

variable {B : DGCat} (J : Strict C B)

@[instance_reducible]
def restricted : Strict B.op (C ⇉ vec) :=
  (yonedaAction J.enh).strict

theorem restricted_thin {X Y} (f : B.op.hom X Y) : Thin ((restricted J).map f) :=
  (yonedaAction J.enh).vertical_map f

theorem restricted_obj (X : B.op.Obj) :
    ∃ F : Strict C vec, F.enh = (restricted J).obj X := by
  refine ⟨(B.represented X.unop).comp J, ?_⟩
  rw [Strict.enh, Strict.comp_post]
  rfl

theorem restricted_map {X Y} (f : B.op.hom X Y) (i : C.bar.Obj) (x) :
    act ((vert vec i).map ((restricted J).map f)) x =
      B.op.comp (X := (J.obj i).op) f x := by
  unfold restricted
  rw [VerticalAction.vert_map]
  rfl

def inc (i : C.Obj) :
    (C ⇉ vec).Z (C.y.obj i.op) ((restricted J).obj (J.obj i).op) :=
  strict _ _ (fun _ => cycle J.map) (by
    intro j k a
    apply Vec.ext
    intro x
    exact J.map_comp (C.eta.on a) x)

theorem inc_map (i : C.Obj) (j : C.bar.Obj) (x) :
    act ((vert vec j).map (inc J i).1) x = J.map (X := i) x := by
  change act ((vert vec j).zmap (inc J i)).1 x = _
  rw [inc, vert_strict, act_cycle]

theorem inc_thin (i : C.Obj) : Thin (inc J i).1 := by
  rw [inc]
  exact thin_strict ..

structure Restrictor (A : Strict C.op B) where
  f (X : B.Obj) : MCData C.bar vec (fun i : C.Obj => B.hom (A.obj i.op) X)
  t : StrictData B (C ⇉ vec) (fun X => (f X).out)
  s (i : C.Obj) : (C ⇉ vec).Z (C.y.obj i.op) (t.out.obj (A.obj i.op))
  thin {X Y} (p : B.hom X Y) : Thin (t.out.map p)
  object (X : B.Obj) : ∃ F : Strict C vec, F.enh = t.out.obj X
  app {X Y} (p : B.hom X Y) (i : C.bar.Obj) (x) :
    act ((vert vec i).map (t.out.map p)) x =
      B.comp (X := A.obj (i : C.Obj).op) p x
  s_thin (i : C.Obj) : Thin (s i).1
  s_app (i j : C.Obj) (x : C.hom i j) :
    act ((vert vec (K := C.bar) j).map (s i).1) x = A.map (X := j.op) (Y := i.op) x


instance (A : Strict C.op B) : Nonempty (Restrictor A) :=
  let J := A.op.comp C.opop
  let T := (restricted J).comp B.opop
  ⟨{ f := fun X => asData (T.obj X)
     t := T.asData
     s := inc J
     thin := fun p => restricted_thin J (B.opop.map p)
     object := fun X => restricted_obj J X.op.op
     app := fun p i x => (restricted_map J (B.opop.map p) i x).trans
       (B.opop.map_comp (X := A.obj (i : C.Obj).op) p x).symm
     s_thin := inc_thin J
     s_app := inc_map J }⟩

end Straight
end OAI.NumberTheory.Langlands.DG
