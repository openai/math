module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.GeneratorCoherence
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.LiftSplit

/-! # Extending the symmetric monoidal structure -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr Slice

variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]
variable {j : C.Map D} [j.PP] [j.Sym]
variable {F : C.Map E} [F.PP] [F.Sym]
variable {H : D.Map E} [H.Total] [H.PP]
variable (h : H.ExtendsAlong j F)

namespace Compatible
variable {h} {u σ} (k : Compatible h u σ)
include k

private lemma unit_over : Over (H.slice 1) 1 u u := by
  rwₒ [← whole_one, H.slice_whole, ← whole_one]
  exact over_whole k.unit_on

variable [j.Spans]

lemma left (A) :
    u * (H.ob A).id ⊚ σ 1 A = (H.ob A).id := by
  obtain ⟨P,rfl⟩ := Presentation.exists_obj j A
  have v := P.valid.map H
  have t := k.over valid_one P.valid (by rw [one_mul]; exact P.valid)
  have l := (k.unit_over.mul_of_valid v.over_id t.tgt (by rw [one_mul]; exact v)).comp t
  have eq : u * (H.ob P.host).id ⊚ σ 1 P.host = (H.ob P.host).id := by
    rw [P.host_eq]
    exact k.gen_left P.dom
  rw [one_mul, one_mul, host_one, H.host_slice, eq] at l
  exact l.unique v.over_id

lemma right (A) :
    (H.ob A).id * u ⊚ σ A 1 = (H.ob A).id := by
  obtain ⟨P,rfl⟩ := Presentation.exists_obj j A
  have v := P.valid.map H
  have t := k.over P.valid valid_one (by rw [mul_one]; exact P.valid)
  have l := (v.over_id.mul_of_valid k.unit_over t.tgt (by rw [mul_one]; exact v)).comp t
  have eq : (H.ob P.host).id * u ⊚ σ P.host 1 = (H.ob P.host).id := by
    rw [P.host_eq]
    exact k.gen_right P.dom
  rw [mul_one, mul_one, host_one, H.host_slice, eq] at l
  exact l.unique v.over_id

variable [D.RightExact] [j.FlatImage]

lemma swap_eq (A B) :
    (H.ob A).swap (H.ob B) ⊚ σ A B = σ B A ⊚ H.arr (A.swap B) := by
  obtain ⟨P,rfl⟩ := Presentation.exists_obj j A
  obtain ⟨Q,rfl⟩ := Presentation.exists_obj j B
  have v := P.mul_valid Q
  have w := Q.mul_valid P
  have lr := k.over P.valid Q.valid v
  have rl := k.over Q.valid P.valid w
  have l := ((P.valid.map H).over_swap_of_valid (Q.valid.map H) lr.tgt rl.tgt).comp lr
  have r := rl.comp ((P.valid.over_swap_of_valid Q.valid v w).map H)
  rw [H.host_slice, H.host_slice, P.host_eq, Q.host_eq, k.gen_swap P.dom Q.dom] at l
  rw [P.host_eq, Q.host_eq] at r
  exact l.unique r

lemma assoc [E.RightExact] [F.FlatImage] (A B Z) :
    σ A B * (H.ob Z).id ⊚ σ (A*B) Z = (H.ob A).id * σ B Z ⊚ σ A (B*Z) := by
  obtain ⟨P,rfl⟩ := Presentation.exists_obj j A
  obtain ⟨Q,rfl⟩ := Presentation.exists_obj j B
  obtain ⟨R,rfl⟩ := Presentation.exists_obj j Z
  have v := P.mul_valid Q
  have w := Q.mul_valid R
  have triple := v.mul_flat R.valid (P.host_flat.mul Q.host_flat) R.mid_flat
  have l1 := k.over v R.valid triple
  have r1 := k.over P.valid w (by rw [← mul_assoc]; exact triple)
  have l2 := k.over P.valid Q.valid v
  have r2 := k.over Q.valid R.valid w
  have valid := l2.tgt.mul_flat (R.valid.map H)
    ((image_host_flat h P).mul (image_host_flat h Q)) (image_mid_flat h R)
  have l := (l2.mul_of_valid (R.valid.map H).over_id l1.tgt valid).comp l1
  have r := ((P.valid.map H).over_id.mul_of_valid r2 r1.tgt
      (by rw [← mul_assoc]; exact valid)).comp r1
  rw [mul_assoc, mul_assoc, host_mul, H.host_slice, P.host_eq, Q.host_eq, R.host_eq,
    k.gen_assoc P.dom Q.dom R.dom] at l
  rw [host_mul, H.host_slice, P.host_eq, Q.host_eq, R.host_eq] at r
  exact l.unique r

end Compatible

include h in
lemma extend_sym [C.Rectangle] [D.Rectangle] [E.Rectangle]
    [D.Reg] [D.RightExact] [E.Reg] [E.RightExact]
    [j.CutSurj] [j.Spans] [j.FlatImage] [F.FlatImage] [j.Rect] [F.Rect] :
    ∃ (_ : H.Sym), H.ExtendsSymAlong j F := by
  obtain ⟨u,on,iso,r⟩ := unit_choice h
  obtain ⟨σ,s,t⟩ := build_split h
  have k : Compatible h u σ := ⟨s,on,iso,r,t⟩
  let sym : H.Sym := {
    dom_one := H.dom_all _
    dom_mul := fun _ _ => H.dom_all _
    unit := u
    split := σ
    unit_on := on
    split_on := s.on
    unit_iso := iso
    split_iso := fun A B _ _ => s.iso A B
    split_one_mul := fun A _ => k.left A
    split_mul_one := fun A _ => k.right A
    split_assoc := fun A B Z _ _ _ => k.assoc A B Z
    natural := fun a b _ _ _ _ => s.nat a.on_self b.on_self
    swap := fun A B _ _ => k.swap_eq A B }
  exact ⟨sym,r,t⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
