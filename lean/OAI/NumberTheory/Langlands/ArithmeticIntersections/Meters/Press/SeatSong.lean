module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Receiver.MicFlue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.CueAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Settlement
public import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Joint Jensen through a playback
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements Filter Node Node.Raw BLine Reel Jensen
open scoped Ac PF.PrimeCentral _root_.Topology

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]
variable {E : Finset Nat.Primes} {p : E} {d : Press B} {T : PlaceTower} {a : Archive B}
variable {S : StudyOf p} {V : Region p}

namespace Press

structure Song (d : Press B) (T : PlaceTower) (a : Archive B)
    (p : E) (S : StudyOf p) (V : Region p) where
  hr : d.Ready
  host : d.c.Hosts T a
  hv : S.Domain V
  cue (j : d.Step p) : d.Cues a S V j.n j.ω

lemma has_song [CueAPI] (hr : d.Ready) (hh : d.c.Hosts T a) (hv : S.Domain V) :
    Nonempty (d.Song T a p S V) :=
  ⟨⟨hr, hh, hv, fun _ => (CueAPI.cues hr hh hv _ _).some⟩⟩

namespace Song

variable (q : d.Song T a p S V)
variable {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law] {R : Printer (d.raw E) L}
variable {D : Node.Console R p} (H : D.Playback)
variable (e : (d.raw E).Sample p)

abbrev gens (j : Node.Tick) : Rack.Gens (seed e j).src (Ground p) :=
  (q.cue (seed e j)).gens

/-- Inputs admitted simultaneously on a literal sample. -/
def guests : Rack.Gens (D.site e) (Ground p) :=
  fun _ => { x | TameOn V x ∧ (∀ z, rk (x z) = 0) ∧
    (H.receiver.flue e).Finances V (q.gens e) x }

def Registers {A} (x : ∀ i, Ground p → D.site i A) : Prop :=
  (∀ i, x i ∈ q.guests H i A) ∧ ∃ b, ∀ i z, pt z ∈ V → dist (x i z) 0 ≤ b

theorem joint [DebtTransfer.{0,0,0,0,0,0}]
    (conv : LMS.ConvolutionAPI.{0}) :
    On (D.site e) V (q.guests H e) := by
  refine DebtTransfer.on ((conv _).mpr (D.sitePure e)) (H.receiver.legal e)
    q.hv.isOpen (g := q.gens e) ?_
    (fun _ _ hx => hx.1) ?_ (fun _ _ hx => hx.2.2)
  · exact .of_forall fun j => ⟨(q.hr.shines (seed e j).m _ _).pure, (q.cue (seed e j)).joint⟩
  · intro A x hx
    simp_rw [hx.2.1]
    exact harmOn_const _

end Song
end Press
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
