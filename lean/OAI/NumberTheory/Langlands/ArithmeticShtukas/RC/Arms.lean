module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Term
public import OAI.NumberTheory.Langlands.TransformationBasic
public import OAI.NumberTheory.Langlands.ImageTensor
public import OAI.NumberTheory.Langlands.FunctorStrict
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.ATBasic

/-! Combining arms of arenas. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

variable {N I L K : Ac.{0}} [Tensor N] [Tensor I] [Tensor L] [Tensor K]
  {i : TFun N I} {l : TFun N L} {k : TFun N K}
  {X Y Z W : N}

namespace Arm

variable (a : Arm i l) (b : Arm l k)

@[simp] theorem cast_aid (X) : a.cast (aid (i X)) = aid _ := by
  simp [cast]

@[simp] theorem cast_seq (f : Mor (i X) (i Y)) (g : Mor (i Y) (i Z)) :
    a.cast (f ≫ₐ g) = a.cast f ≫ₐ a.cast g := by
  simp [cast]

@[simp] theorem cast_zero (X Y) : a.cast (0 : Mor (i X) (i Y)) = 0 := by
  simp [cast]

@[simp] theorem cast_add (f g : Mor (i X) (i Y)) :
    a.cast (f + g) = a.cast f + a.cast g := by
  simp [cast, Mor.seq_add, Mor.add_seq]

@[simp] theorem cast_neg (f : Mor (i X) (i Y)) : a.cast (-f) = -a.cast f := by
  simp [cast]

theorem cast_inj (h : a.leg.Faithful) : Function.Injective (a.cast (X := X) (Y := Y)) := by
  intro f g e
  unfold cast at e
  exact h ((a.link.app Y).hom_isIso.cancel_right.mp
    ((a.link.app X).inv_isIso.cancel_left.mp e))

@[simp] theorem cast_tm (f : Mor (i X) (i Y)) (g : Mor (i Z) (i W)) :
    a.cast (i.tm f g) = l.tm (a.cast f) (a.cast g) := by
  let e U V := (i.seq a.leg).mul U V
  apply (a.link.app _).hom_isIso.cancel_left.mp
  rw [a.cast_sq]
  apply (e X Z).hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc _ (a.link.app _).hom, a.link.mul, Mor.seq_assoc, l.mul_tm,
    ← Mor.seq_assoc _ (a.cast f ⊗ₐ _), tMap_seq_tMap, a.cast_sq, a.cast_sq, tMap_seq,
    Mor.seq_assoc, ← a.link.mul]
  rw [← Mor.seq_assoc, ← Mor.seq_assoc (_ ⊗ₐ _)]
  congr 1
  change ((a.leg.mul _ _).hom ≫ₐ a.leg.map (i.mul _ _).hom) ≫ₐ _ =
    _ ≫ₐ (a.leg.mul _ _).hom ≫ₐ _
  rw [Mor.seq_assoc, ← a.leg.map_seq, i.mul_tm, a.leg.map_seq,
    ← Mor.seq_assoc (_ ⊗ₐ _), a.leg.mul_nat, Mor.seq_assoc]
  rfl

@[instance_reducible] def post (i : TFun N I) (f : TFun I L) : Arm i (i.seq f) :=
  ⟨f, .refl _⟩

@[simp] theorem post_cast (f : TFun I L) (g : Mor (i X) (i Y)) :
    (post i f).cast g = f.map g :=
  (Mor.aid_seq _).trans (Mor.seq_aid _)

@[instance_reducible] def refl (i : TFun N I) : Arm i i where
  leg := .id I
  link := (TI.refl i).copyEnds (i.seq_id).symm rfl

@[simp] theorem refl_cast (f : Mor (i X) (i Y)) : (refl i).cast f = f :=
  (Mor.aid_seq _).trans (Mor.seq_aid _)

@[instance_reducible] def seq : Arm i k where
  leg := a.leg.seq b.leg
  link := ((a.link.post b.leg).trans b.link).copyEnds (TFun.seq_assoc ..) rfl

@[simp] theorem seq_cast (f : Mor (i X) (i Y)) : (a.seq b).cast f = b.cast (a.cast f) := by
  change ((b.link.app _).inv ≫ₐ b.leg.map (a.link.app _).inv) ≫ₐ
      b.leg.map (a.leg.map f) ≫ₐ b.leg.map (a.link.app _).hom ≫ₐ (b.link.app _).hom = _
  simp [cast]

end Arm

namespace Arena

variable {D : Ac.{0}} [Tensor D] {v : TFun N D}

@[instance_reducible] def along (r : Arena i l K) (a : Arm r.wire v) : Arena i l D where
  wire := v
  active := r.active.seq a
  low := r.low.seq a

/-- Arena map property of an arm. -/
structure Compatible (r : Arena i l K) (s : Arena i l D) (a : Arm r.wire s.wire) : Prop where
  act {X Y : N} (f : Mor (i X) (i Y)) : a.cast (r.active.cast f) = s.active.cast f
  low {X Y : N} (f : Mor (l X) (l Y)) : a.cast (r.low.cast f) = s.low.cast f

variable {r : Arena i l K} {s : Arena i l D} {a : Arm r.wire s.wire}

theorem Compatible.eval (h : Compatible r s a) (p : Word i l X Y) :
    a.cast (r.sub.eval p) = s.sub.eval p := by
  induction p with
  | act => exact h.act _
  | low => exact h.low _
  | add _ _ u v => rw [Subst.eval_add,Subst.eval_add,Arm.cast_add,u,v]
  | seq _ _ u v => rw [Subst.eval_seq,Subst.eval_seq,Arm.cast_seq,u,v]

theorem compatible_along (b : Arm r.wire v) : Compatible r (r.along b) b where
  act _ := (Arm.seq_cast ..).symm
  low _ := (Arm.seq_cast ..).symm

end Arena

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
