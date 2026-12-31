module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Tuning
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.LatticeModifications.Narrow
import OAI.NumberTheory.Langlands.LatticeModifications.Sightline
import OAI.NumberTheory.Langlands.ArithmeticShtukas.NorthWork.Recovery
import OAI.NumberTheory.Langlands.MassBasic

/-!
A live roll value computes both phase bounds and fee on a heard generator,
via the studio sightline followed by the master mint.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.NorthWork

open LatticeModifications Probe Sweep ArithmeticGeometry.Langlands.Slot Filter Topology _root_.CategoryTheory

open Mountain Supply
open scoped Ac

/-- Usage: phase zero is an interval condition; includes zero objects. -/
abbrev Note {d : ℕ} {Y : Dial} (s : Sonar d Y) (X : Y.C.Obj) (u : ℚ) (m : ℝ) :=
  s.base.P.Icc 0 0 ((s.hear u).obj X) ∧ s.base.P.mass ((s.hear u).obj X) = m

variable [CanvasLaw] {F : Face} {W : Studio F} {b : Beam F} {d c : ℕ}
    (h : W.Valid F.cone c) (r : (b.tuner W).Rod d)
include h

lemma sound_price (pos : b.Positive) :
    ((b.tuner W).sonar (drum W.heart) r).TruePrice :=
  Tuner.Reads.truePrice _ (Beam.reads pos h ⟨r⟩) r

lemma sound_note (u : ℚ) (i) (live : W.roll.live i ((b.tuner W).wave r u)) :
    Note ((b.tuner W).sonar (drum W.heart) r) (((W.stage F.cone).gen .direct).obj i) u
      (len W.heart.C (W.roll.obj i ((b.tuner W).wave r u))) := by
  have g := W.heart.master.toGood
  obtain ⟨s⟩ := h.sightline .direct g
  unfold Note
  rw [Tuner.hear]
  let p := (b.tuner W).wave r u
  let v := W.roll.obj i p
  let e : ((b.tuner W).play p).obj (((W.stage F.cone).gen .direct).obj i) ≅
      W.heart.mint.up.obj v :=
    (b.tuner W).glance.objComp _ _ ≪≫
    (W.test.atPacket _ p).hArr.app _ ≪≫ s.iso i p live
  constructor
  · exact move_zero _ e (Metal.ok_zero g.metal (W.heart.mint.lift v).2)
  · exact (W.heart.mint.metal.price.mass_iso e).trans ((g.mass v).trans (one_mul _))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.NorthWork
