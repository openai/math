module

public import OAI.NumberTheory.Langlands.DG.Straight.Core
public import OAI.NumberTheory.Langlands.DG.Gr.SignInv

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Straight

open DGCat Diag Shape Vec

variable {C : DGCat.{0}}

namespace Restrictor

variable {B : DGCat} {A : Strict C.op B} (R : Restrictor A)
variable {i : C.Obj} {X Y : B.Obj}

def key (p : B.hom (A.obj i.op) X) :
    (C ⇉ vec).hom (C.y.obj i.op) (R.t.out.obj X) :=
  (C ⇉ vec).comp (R.t.out.map p) (R.s i).1

theorem key_deg {p : B.hom (A.obj i.op) X} {m} (hp : Deg m p) : Deg m (R.key p) := by
  simpa only [add_zero,key] using (C ⇉ vec).comp_deg (R.t.out.map.deg hp) (R.s i).2.1

theorem key_thin {p : B.hom (A.obj i.op) X} {m} (hp : Deg m p) : Thin (R.key p) :=
  (R.thin p).comp (R.s_thin i) (R.t.out.map.deg hp)

theorem key_d {p : B.hom (A.obj i.op) X} {m} (hp : Deg m p) :
    ((C ⇉ vec).hom _ _).d (R.key p) = R.key ((B.hom _ _).d p) := by
  rw [key,(C ⇉ vec).d_comp _ (R.t.out.map.deg hp),(R.s i).2.2,
    map_zero,smul_zero,add_zero,R.t.out.map.d]
  rfl

theorem key_comp (q : B.hom X Y) (p : B.hom (A.obj i.op) X) :
    R.key (B.comp q p) = (C ⇉ vec).comp (R.t.out.map q) (R.key p) := by
  rw [key,R.t.out.map_comp,(C ⇉ vec).assoc]
  rfl

theorem key_app (p : B.hom (A.obj i.op) X) {j : C.Obj} (x : C.hom i j) :
    act ((vert vec (K := C.bar) j).map (R.key p)) x =
      B.comp p (A.map (X := j.op) (Y := i.op) x) := by
  rw [key,(vert vec _).map_comp,act_comp,R.s_app,R.app]

theorem key_id (p : B.hom (A.obj i.op) X) :
    act ((vert vec (K := C.bar) i).map (R.key p)) (C.id i) = p := by
  rw [R.key_app p (C.id i)]
  change B.comp p (A.map (C.op.id i.op)) = p
  rw [A.map_id,B.comp_id]

theorem open_key {Z} (q : (C ⇉ vec).hom (R.t.out.obj X) Z)
    {p : B.hom (A.obj i.op) X} {m} (hp : Deg m p)
    {j : C.Obj} (a : C.bar.edge i j) :
    act (eval q a) p =
      act (eval ((C ⇉ vec).comp q (R.key p)) ((C.bar.edge i j).signs m a)) (C.id i) := by
  rw [(R.key_thin hp).eval q (R.key_deg hp), Gr.signs_signs, act_comp, R.key_id]

theorem detect {Z} (q r : (C ⇉ vec).hom (R.t.out.obj X) Z)
    (h : ∀ (i : C.Obj) (p : B.hom (A.obj i.op) X) (m), Deg m p →
      (C ⇉ vec).comp q (R.key p) = (C ⇉ vec).comp r (R.key p)) :
    q = r := by
  apply hom_ext
  intro i j a
  apply Vec.ext
  intro p
  induction p using Gr.induction with
  | pure m p d =>
    rw [R.open_key q d, h i p m d, ← R.open_key r d]
  | add _ _ s t => rw [map_add,map_add,s,t]

end Restrictor

end Straight
end OAI.NumberTheory.Langlands.DG
