module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Bound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.LocalTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TwistShow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.LocalLat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic
import OAI.NumberTheory.Langlands.AcBasic

/-! # Pushforward of arrows and coherence -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Transfer

open scoped Ac
open Arith Rotor

variable {R S : Arith} (m : Map R S)
  {V : Set R.Place} {W : Set S.Place}
  (r : W ⊆ m.place '' V)

set_option backward.isDefEq.respectTransparency.types false in
theorem joint_gen (A : Ports R.B) :
    joint (m.onBoundT r) A = (S.bound W).incl.iso (joint m.bundleT A) := by
  induction A using Ports.induction with
  | one => exact m.onBoundT_unit r
  | leaf => exact IsoA.ext ((S.bound W).incl.map_aid _).symm
  | pair A B ih jh =>
    erw [joint_pair, joint_pair, ih, jh, m.onBoundT_mul]
    apply IsoA.ext
    simp only [IsoA.trans_hom, AF.iso, IsoA.tensor, AF.map_seq]
    congr 1
    symm
    exact Subtype.ext (Bundle.map_tensor ..)

theorem send_gen (A B : Ports R.B) (f : Mor A.obj B.obj) :
    send (m.onBoundT r) A B ((R.bound V).incl.map f) =
      (S.bound W).incl.map (send m.bundleT A B f) := by
  erw [send_def, send_def, joint_gen, joint_gen, AF.map_seq, AF.map_seq]
  erw [m.onBound_incl r]
  rfl

theorem send_budget (A B : Ports (R.boundCat V)) (f : Mor A.obj B.obj) {D : R.Twist}
    (hf : Bundle.Budget A.obj B.obj f.1 D) :
    Bundle.Budget (A.send (m.onBoundT r) 1).obj (B.send (m.onBoundT r) 1).obj
      (send (m.onBoundT r) A B f).1 (m.twist D) := by
  erw [send_def, joint_gen, joint_gen]
  have hx := (Bundle.integral_map _ _ (joint m.bundleT A).hom).budget
  have hy := (Bundle.integral_map _ _ (joint m.bundleT B).inv).budget
  have e := hx.seq ((m.budget hf).seq hy)
  rw [zero_add, add_zero] at e
  exact e

variable [SlopeTensor R] [SlopeTensor S]
  {v : R.Place} [v.Central] {w : S.Place} [w.Central] (h : m.place v = w)

theorem joint_loc (A : Ports R.B) :
    joint (m.onLT h) A = w.atL.iso (joint m.bundleT A) := by
  induction A using Ports.induction with
  | one => rfl
  | leaf => exact IsoA.ext (w.atL.map_aid _).symm
  | pair A B ih jh =>
    erw [joint_pair, joint_pair, ih, jh]
    apply IsoA.ext
    simp only [IsoA.trans_hom, AF.iso, IsoA.tensor, AF.map_seq, w.atL_tensor_map]
    rfl

theorem send_loc (A B : Ports R.B) (f : Mor A.obj B.obj) :
    send (m.onLT h) A B (v.atL.map f) = w.atL.map (send m.bundleT A B f) := by
  erw [send_def, send_def, joint_loc, joint_loc, AF.map_seq, AF.map_seq]
  erw [m.onL_atL h]
  rfl

theorem send_bound (A B : Ports v.L) {f : Mor A.obj B.obj} {a}
    (hf : v.HasBound f a) : w.HasBound (send (m.onLT h) A B f) a := by
  erw [send_def, joint_loc, joint_loc]
  have e := (w.hasBound_atL (joint m.bundleT A).hom).seq
    (((m.onL_hasBound h ..).mpr hf).seq (w.hasBound_atL (joint m.bundleT B).inv))
  rw [zero_add, add_zero] at e
  exact e

theorem on_spec (hv : v ∈ V) (hw : w ∈ W) {X Y : R.boundCat V} (f : Mor X Y) :
    (w.showT hw).map ((m.onBoundT r).map f) = (m.onLT h).map ((v.showT hv).map f) :=
  (m.onL_showing h (v.visible_of_inBounds hv f.2)
    (w.visible_of_inBounds hw (m.inBounds r f.2))).symm

theorem send_spec (hv : v ∈ V) (hw : w ∈ W) (A B : Ports (R.boundCat V))
    (f : Mor A.obj B.obj) :
    (w.showT hw).map (send (m.onBoundT r) A B f) =
      send (m.onLT h) A B ((v.showT hv).map f) := by
  erw [send_def, send_def, joint_gen, joint_gen, joint_loc, joint_loc,
    AF.map_seq, AF.map_seq, on_spec m r h hv hw f]
  simp only [AF.iso]
  erw [w.showT_incl, w.showT_incl]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Transfer
