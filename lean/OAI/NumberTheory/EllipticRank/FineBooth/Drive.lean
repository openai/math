module

public import OAI.NumberTheory.EllipticRank.FineBooth.View
public import OAI.NumberTheory.RankCircuits.Harp.Drive
public import OAI.NumberTheory.RankCircuits.Glaze.Congruence

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze

namespace Film
open NSA Growth ScaleSeq Arena Square HX

set_option synthInstance.maxSize 4096
variable {z : Archive}

structure Paid (z : Archive) (a : ActiveMat z.E) : Prop where
  full : NF.Full a
  price : NF.price a / z.main.n ≺ₐ[topS.v] hiSlot.mu

def drive (z : Archive) (a : ActiveMat z.E) : (V z).Aut :=
  (V z).act (z.main.pilot hiSlot (z.main.vert (z.mainLift a)))

@[legal] theorem legal_drive : Legal (drive z) := by unfold drive; legal

variable {a : ActiveMat z.E} (p : Paid z a)
include p

theorem Paid.ready : z.main.ReadyPilot (z.main.vert (z.mainLift a)) := by
  constructor
  · rw [z.main.priceB_vert]
    unfold Params.price
    trop only [p.price,z.mainLift_clone.price a]
  intro σ; rw [z.main.vert_apply]
  exact z.mainLift_clone.full p.full

theorem shift_drive (s : Shift z) (x) : s.act (drive z a x) = drive z a (s.act x) :=
  s.commutes p.ready (fun σ => by rw [z.main.vert_apply]; exact (NF.ditto_comm ..).symm) x

theorem drive_down [z.Ukulele] {x : (V z).Pt} (f : x.Fits topS) :
    down (drive z a x) = z.driveAux a (down x) := by
  let i := z.main.pilot hiSlot (z.main.vert (z.mainLift a))
  refine (z.Z.drop_act (h := S) (by trop) f i).trans ?_
  let w := down x
  have h : NF.Audition a := ⟨p.full,by trop [p.price]⟩
  have u : hiSlot.mu ≼ₐ[topS.v] z.High.unit.val := by rw [z.unit_High]; rtrop only
  have e (y : z.Z.Pt) : z.Z.act i w ≤ y ↔ z.driveAux a w ≤ y := by
    have t : w.leak i.hom y = w.leak (z.pilotZ a).hom y := by
      rw [z.main.pilot_hom (by trop) p.ready,z.pilotZ_hom h]
      exact (w.leak_congr_obs y (z.packed_eq_ver u p.price)).symm
    rw [Arena.Obj.leak_eq_owe (V := z.Z) (W := z.Z) i rfl,
      Arena.Obj.leak_eq_owe (V := z.Z) (W := z.Z) _ rfl] at t
    simpa using! (congrArg (· = 0) t).to_iff
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)
