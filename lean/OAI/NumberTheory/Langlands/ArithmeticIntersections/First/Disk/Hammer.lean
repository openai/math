module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Header
import OAI.NumberTheory.Langlands.WireOps

/-! # Testing a local entry by a shear -/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands
open EN OrdFrame Arrows

variable [Fire] [BoxBranchAPI] {o : OrdFrame} {p : Nat.Primes} {F : GField}

namespace Disk

variable (L : Disk o p)

abbrev face {t : ℝ} {m : Axes o} {W : Width o} (x : L.Sheet F m W 0 t) :=
  (L.W.lens 0 t).readWire (wire F m W) x

variable {L} {r : Header p F} {m : Axes o} {U W : Width o} {t : ℝ}

omit [BoxBranchAPI] in
lemma emits_face {x y : L.Sheet F m W 0 t} :
    Emits _ (L.face y).state (L.face x).state ↔ x ≤ y :=
  Em.le_def.symm.trans ((L.W.lens ..).readWire_le_readWire _)

lemma Works.face_read (e : L.Works r) (ht : 0 ≤ t) (hu : r.Exact U t) :
    (L.face (L.entry r m U 0 t)).state =
      L.M.read (vecRep F m U) (r.ink m U t) := by
  have a := (e.tag m (by rwa [sub_zero]) ht (U:=U)).state
  erw [mark,neg_zero, shift_zero,sub_zero] at a
  exact a

lemma Works.entry_test (e : L.Works r) (ht : 0 ≤ t) (hu : r.Exact U t)
    (z : State L.G (vecLab F m W).lab) :
    Emits _ z (L.face (L.entry r m W 0 t)).state ↔
      Emits (vecLab F m W) z 0 ∧
      Emit (vecLab F m U) (readMap F m W U) z (L.M.read (vecRep F m U) (r.ink m U t)) := by
  rw [← e.send m W (U:=U) (by rwa [sub_zero]) ht,rad_zero, ← e.face_read ht hu]
  have a := (L.W.lens 0 t).readWire_push (wire F m W) (wire F m U)
    (step W U (fun _ => .id _)) (L.entry r m U 0 t)
  rw [face]
  erw [a, Emits, Em.emit_pull_iff]
  rw [← anchor_zero]
  rfl

end Disk
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
