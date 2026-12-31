module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Song.SeatSongPanel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Seat.SeatPhys
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.MultiStencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PhysicalStencil
public import OAI.NumberTheory.Langlands.Digit.MovesBound

/-!
# Physical inputs on literal samples
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements _root_.Filter Node Node.Raw BLine Reel Jensen
open scoped Ac PF.PrimeCentral _root_.Topology

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]
variable {E : Finset Nat.Primes} {p : E} {d : Press B} {T : PlaceTower} {a : Archive B}
variable {S : StudyOf p} {V : Region p}

namespace Press

namespace Song

variable (q : d.Song T a p S V)
variable {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law] {R : Printer (d.raw E) L}
variable {D : Node.Console R p} (H : D.Playback)
variable (e : (d.raw E).Sample p)
variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]

open Digit BX
variable {stockN : Counts} [StackBook stockN]
variable (s : Story.Schedule)

open Physical
variable [PacketAPI] [CatalystAPI] [Pricing] [Digit.RowAPI]
variable {u : Basis} (h : d.U = u.U) (b : DialWeight u.single) (t w : PosReal)
variable (F : ALab finiteKit) [PPower p F] {X : Ground p → DShell p F}

include s

theorem physical [MeterMotion.{0}] (hx : MovesOn S V X) :
    q.Registers H (A := L.sensorRow (Rack.slot (U := u.U)
      u.single.loom (crown b) t (u.atlas w F.lab)))
      (fun e z => digit ((q.seat H e h).porch b t w) F (X z)) := by
  refine q.register H t (Physical.ready (d := b) (sch := s)) h
    ((stencil_valid T).multi u.atlas)
    (Stencil.Multi.mk w _ (Motion.mk F X hx)) ?_
  intro e'
  let P j := Physical.panel b t w (seed e' j).n
  refine MeterMotion.funded_physical q.hv.isOpen q.hv.sub F hx
    (t := fun j => (P j).factor * (seed e' j).m) (w := fun j => (P j).gain) ?_ ?_ ?_
  · change Tendsto (fun j => (1 : ℝ)*(seed e' j).m) _ _
    simpa only [one_mul] using q.tends_m e'
  · have hn := q.tends_n e'
    rw [h] at hn
    exact ((gain_limit b t w).comp hn).isBoundedUnder_le
  · refine .of_forall fun j => ?_
    apply q.byReading (seed e' j) (P j) F X
    intro z hz hs
    exact display b F t w _ (hx.isShell hz) hs

theorem still_phys (hx : MovesOn S V X) (z) (hz : pt z ∈ V) :
    ∀ᶠ y in 𝓝 z, ∀ e,
      let c := (q.seat H e h).porch b t w
      digit c F (X y) = digit c F (X z) := by
  have hy : ∀ᶠ y in 𝓝 z, pt y ∈ V := continuous_pt.continuousAt (q.hv.isOpen.mem_nhds hz)
  filter_upwards [hy, hx.presented.locallyConstant q.hv.sub q.hv.isOpen hz] with y hy he
  intro e c
  have a := voice ((q.seat H e h).south p.2 s b t w) F
  have k := a.iso (hx.isShell hy) (hx.isShell hz)
  rw [physical_dSq_zero_of_eqOn (hx.isShell hy) he, mul_zero] at k
  simpa using k

end Song
end Press
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
