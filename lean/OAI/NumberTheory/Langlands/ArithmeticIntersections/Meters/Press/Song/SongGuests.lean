module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.SeatSong
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Allow harmonic valuation in sample tests; synchronized families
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

namespace Press.Song

variable (q : d.Song T a p S V)
variable {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law]

variable {R : Printer (d.raw E) L} {D : Node.Console R p} (H : D.Playback)
variable (e : (d.raw E).Sample p)

/-- Joint inputs in a literal node sample; enlarge `guests`
(which required valuation zero). -/
def chorus : Rack.Gens (D.site e) (Ground p) :=
  fun _ => { x | TameOn V x ∧ HarmOn V (fun z => rk (x z)) ∧
    (H.receiver.flue e).Finances V (q.gens e) x }

theorem le_chorus : q.guests H e ≤ q.chorus H e := by
  refine fun _ x h => ⟨h.1, ?_, h.2.2⟩
  simp_rw [h.2.1]
  exact harmOn_const _

theorem chorus_joint [DebtTransfer.{0,0,0,0,0,0}]
    (conv : LMS.ConvolutionAPI.{0}) :
    On (D.site e) V (q.chorus H e) :=
  DebtTransfer.on ((conv _).mpr (D.sitePure e)) (H.receiver.legal e)
    q.hv.isOpen (g := q.gens e)
    (.of_forall fun j => ⟨(q.hr.shines (seed e j).m _ _).pure, (q.cue (seed e j)).joint⟩)
    (fun _ _ hx => hx.1) (fun _ _ hx => hx.2.1) (fun _ _ hx => hx.2.2)

/-- Synchronized inputs varying equicontinuously, uniformly metrically bounded. -/
structure Sings {A} (u : Ground p → D.T A)
    (x : ∀ i, Ground p → D.site i A) : Prop where
  mem (i) : x i ∈ q.chorus H i A
  bound : ∃ b, ∀ i z, pt z ∈ V → dist (x i z) 0 ≤ b
  equi (z) (hz : pt z ∈ V) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 z, ∀ i, dist (x i y) (x i z) ≤ ε
  agrees (z) : D.d.Rel (u z) (fun i => x i z)

lemma sings_of_still {A} {u : Ground p → D.T A} {x : ∀ i, Ground p → D.site i A}
    (hx : q.Registers H x)
    (still : ∀ z, pt z ∈ V → ∀ᶠ y in 𝓝 z, ∀ i, x i y = x i z)
    (agrees : ∀ z, D.d.Rel (u z) (fun i => x i z)) :
    q.Sings H u x where
  mem i := q.le_chorus H i A (hx.1 i)
  bound := hx.2
  equi z hz _ hε := (still z hz).mono fun y hy i => by rw [hy i, dist_self]; exact hε.le
  agrees := agrees

end Press.Song
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
