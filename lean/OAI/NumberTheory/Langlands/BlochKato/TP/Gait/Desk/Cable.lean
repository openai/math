module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Clock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Runway
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Reception

/-!
# Link in reception form

Transport along the projected ticket.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open scoped Echo.High

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

open Scale Studio _root_.Filter Amp
open scoped TargetRingTC

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  (d : Desk K) {D : Cadre K} {dye : D.Pigment} (T : TanShift D.E)
  (U : Zoom T.target)
  (I : Batch)

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma ticket_rep (a) (u : Braid.seats T U I a) :
    ∀ᶠ ω in (T.zoom U).env, ∀ i,
      (T.zoom U).rep (Braid.ticket T U I a u) ω i =
        (D.tower _).proj _ ((T.zoom U).rep u ω i) := by
  have h := (T.zoom U).rep_lin
    (fun n => LinearMap.piMap fun _ : I n => (D.tower (a n)).proj (mg n)) u
  exact h.mono fun _ e => congrFun e

variable (W : D.Swivel dye)
  {J : Type} [Fintype J] (r : Echo.Radar K J)
  (x y : ℕ) (l : ℕ → Label K) (k : ℕ → ℕ)

local notation "A" => Cadre.Swivel.aura W (TanShift.zoom T U)
local notation "ax" => (fun n => page d x (k n))
local notation "ay" => (fun n => page d y (following l k n))
local notation "track" => Wing.track d r x y l k I

lemma link_iff (price : HR)
    (u : J → Braid.seats T U I ax)
    (v : J → Braid.seats T U I ay) :
    Signal.Link (T.zoom U) (d.beatSignal r x y l k) r u v
      (Signal.Slide dye I _ _ price) ↔
    ∀ i, ∃ ε, (A).T.Smudge ((A).etching (track).vr) price ε ∧
      Echo.Reception («A» := A) r track i
        (Braid.ticket T U I ax (u i)) (fun j => Braid.ticket T U I ay (v j)) ε := by
  refine forall_congr' fun i => exists_congr fun e => and_congr_right fun _ => ?_
  apply eventually_congr
  filter_upwards [ticket_rep T U I ax (u i),
    eventually_all.mpr fun j => ticket_rep T U I ay (v j)] with ω a b
  refine forall_congr' fun h => ?_
  apply iff_of_eq
  unfold Signal.hum
  congr 1
  · exact congrArg Subtype.val (a h).symm
  · exact funext fun j => congrArg Subtype.val (b j h).symm

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
