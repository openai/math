module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.ControlOpticLens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Run
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Proper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload.Exchange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games.Session

/-!
# Exterior solver contract

Games at a single log value. We want to solve for the current exterior
*sources*, which depend on the log value used to play this game, while
eliciting interior corrections. This file's contract summarizes the outcome
as a ticket: a history change that solves the order in question.

A ticket is typically a single row; in a pinned game there is some extra
interpolation and an additional row for the pressure shift.
Later we'll interpolate across the different games to obtain an entire
history accurate to a higher order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Cyl Ultra Stab.Laser Stab.Laser.GlobalK
open Games

variable (w : Theater) (r : Ask) (d : Hy Gain) (n : ℕ)
    (bg : Hist Film) (u : Hist (Duo Film)) (ℓ : ℝ) (S : Hy (Duo View))

structure FocusRow (h : Hy (Duo Film)) : Prop where
  slow : SlowRow w r h
  blank : Ev (∀ i, (h i).v = 0)
  phase : Ev (∀ i, ∀ x ∈ w.site.aperture,
    w.site.D (h i).p x + w.site.drift (h i).g x = -(S i).2.1 x)

structure OpenRow (h : Hy (Duo Film)) : Prop extends FocusRow w r S h where
  mean : Ev (∀ i, ∀ x ∈ w.site.exterior,
    w.site.Lin (h i).g (h i).β (h i).j x = -(S i).1 x)
  rim : Rim.TicketA w r n bg u ℓ (fun i => (h i).g)
    (fun i => (h i).β) (fun i => (h i).j)

/-- A pinned row. There is an extra wave `v` at the preceding odd order.
(We only need these tickets on even orders.) -/
structure PinRow (h : Hy (Duo Film)) (v : Hy (Duo WaveFn)) : Prop
    extends FocusRow w r S h where
  wave : Wave w r (n-1) v
  shift : Ev (∀ i, ∀ x ∈ w.site.young, ∀ θ, w.site.W (v i) (x, θ) = 0)
  mean : Ev (∀ i, ∀ x ∈ w.site.exterior,
    w.site.Lin (h i).g (h i).β (h i).j x - plug w r (knob h) i x +
      w.site.crossAvg (w.site.lantern d) (v i) x = -(S i).1 x)
  listen (j : Job) : r = .reply j →
    Ev (∀ i, w.site.listen j.side j.band (h i).g =
      (Replay.probe i * (if n = 4 then j.goal else 0)).re)
  inactive (j : Job) : r = .reply j → Ev (¬j.band.active → knob h = 0)
  special (j : Job) : r = .reply j → j.Special → n = 4 → Ev (knob h = j.defect)

structure DriveRow (v : Hy (Duo WaveFn)) : Prop where
  wave : Wave w r n v
  solve : Ev (∀ i, ∀ x ∈ w.site.young, ∀ θ,
    w.site.W (v i) (x, θ) = -(S i).2.2 (x, θ))
  rim : ¬r.pin → Rim.TicketB w r n bg u ℓ v

structure ServeRow (v : Hy (Duo WaveFn)) : Prop where
  wave : Wave w r n v
  solve : Ev (∀ i, ∀ x ∈ w.site.young, ∀ θ, w.site.W (v i) (x, θ) = 0)
  brim : Ev (∀ i, ∀ x ∈ r.cue.brim, ∀ θ, v i (x, θ) = 0)

def Ticket (m : Games.Mode) (δ : Hist (Duo Film)) : Prop :=
  match m with
  | .free => ∃ h : Hy (Duo Film),
      OpenRow w r n bg u ℓ S h ∧ Ev (δ = raise n h)
  | .pin => ∃ h : Hy (Duo Film), ∃ k : ℕ, ∃ v : Fin (k+1) → Hy (Duo WaveFn),
      (∀ j, PinRow w r d n S h (v j)) ∧
      Ev (δ = raise n h + sweep (n-1) (fun j => spin (v j)))
  | .drive => ∃ v : Hy (Duo WaveFn),
      DriveRow w r n bg u ℓ S v ∧ Ev (δ = raise n (spin v))
  | .serve => ∃ v : Hy (Duo WaveFn),
      ServeRow w r n v ∧ Ev (δ = raise n (spin v))
  | .idle => Ev (δ = 0)

/-- Win condition at this log value, before outer interpolation.
The pin ticket may have already used its own, inner interpolation. -/
def win (T : ℝ) (s : Stage) : Games.EWin UnitID Film :=
  fun δ U =>
    Ticket w r d n bg u ℓ S (Games.mode r.kind n s) δ ∧
    ∀ q : HSlot UnitID, (venue w r).Live q →
      Games.Seen ((venue w r).harbor q.idx) T
        (fun b => w.site.eView q.idx (δ b q.bit)) (U q)

/-- Algorithm to play one game, excluding the nondeterministic exchanges. -/
abbrev Actor :=
  Settle → Cue → ℂ → ℝ → ℕ → Stage →
  (ℝ → Film) → (ℝ → Duo Film) → ℝ → Duo View → Games.EScript UnitID Film

def special : Ask → ℕ → Prop
  | .run, _ => False
  | .reply j, k => j.Special ∧ k = 4

def exchange (w : Theater) : Ask → ℕ → Games.Exchange UnitID
  | .run, _ => fun _ _ _ => True
  | .reply j, k => Payload.exchange w j (j.Special ∧ k = 4)

/-- The exterior solver.

On top of our current invariant we assume styled sources
which lift to the live radars. In the special zero-input case, we also
assume vanishing sources in stage A.

This produces winning tickets for that one game, matching received
corrections at the edges. -/
class PortrayAPI : Prop where
  play : ∃ act : Actor,
    ∀ (w : Theater) (r : Ask) (d : Hy Gain) (T : ℝ) (n : ℕ) (s : Stage)
      (bg : Hist Film) (u : Hist (Duo Film)) (ℓ : ℝ) (S : Hy (Duo View))
      (P : HSlot UnitID → Hy View),
      Proper w r d → Games.Range Way.L T → 2 ≤ n → (r.linear → 4 ≤ n) →
      Ready w r d n s bg u → Style w r n S → Legible w r T S P →
      (special r n → s = .a → Ev (S = 0)) →
      Games.EActs (venue w r) T n (Games.mode r.kind n s)
        (w.site.seed d) (special r n) (exchange w r n) P
        (act w.settle r.cue r.z T n s bg u ℓ S)
        (win w r d n bg u ℓ S T s)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic
