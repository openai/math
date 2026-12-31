module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Run
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Proper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games.Session
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload.Exchange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.ControlOpticLens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Plateau.Plateau

/-!
# Exterior expansion contract

Exterior cell of the laser games at a theater, plus evaluation estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Cyl Ultra Stab.Laser Stab.Laser.GlobalK
open Games

class API : Prop where
  /-- Nonlinear strategy from ordinary site data (including box). -/
  build : ∃ make : Settle → Games.EBuilder UnitID Film,
    ∀ w : Theater, w.Online →
      Games.EBuilds w.venue w.site.eView (slate w)
        (fun d : Hy Gain => w.site.seed d) (make w.settle)
  /-- Launching row 2 at the given gains. -/
  kick {w : Theater} {d : Hy Gain} :
    w.Online → Limited d →
      Ready w .run d 2 .a 0 (Optic.kick (w.site.lantern d)) ∧
      Shift w .run 1 (Optic.kick (w.site.lantern d))
  /-- Strategy for a linearized problem; background may itself be the
  result of interpolation or rebasing. -/
  respond {w : Theater} {d : Hy Gain} {j : Job} :
    w.Online → Limited d → j.Valid w d →
      ∃ e : Hy (Games.EResponder UnitID Film),
        Games.EResponds (venue w (.reply j)) w.site.eView (slate w) d (trial w d j)
          (Ask.reply j).kind (force w (.reply j)) (w.site.seed d) j.Special
          (fun n => Payload.exchange w j (j.Special ∧ n = 4)) e
  /-- Accuracy at evaluation, for either kind of history. -/
  rate {w : Theater} {r : Ask} {d : Hy Gain} {n k : ℕ}
      {bg : Hist Film} {u : Hist (Duo Film)} :
    Proper w r d → 2 ≤ n → (r.linear → 5 ≤ n) →
    Ready w r d n .a bg u → k ≤ n →
    Rate w r d k (bg w.scale.a) (u w.scale.a)
  /-- The output estimates are of the right type for saturation. -/
  plateau (w : Theater) (r : Ask) (d : Hy Gain) (n : ℕ) :
    Plateau (fun p : Hy (Film × Duo Film) => Rate w r d n p.1 p.2)

/-- Two more accuracy steps on arbitrary histories, for rebasing. -/
class Splice : Prop where
  /-- A shift of order n preserves sources below order n. -/
  stable {w : Theater} {Γ : Hy WaveFn} {x y : Hist (Duo Film)} {k n : ℕ} :
    w.Online → Form w .run Γ 0 x → Shift w .run n (y - x) → k < n →
    Ev (source w .run k 0 y = source w .run k 0 x)
  /-- If we miss the phase target at order n, we can repair it by
  corrections found one log node at a time. -/
  phase {w : Theater} {Γ : Hy WaveFn} {x y : Hist (Duo Film)} {n d : ℕ}
      (p : Fin (d+1) → Hy (Duo PhaseFn)) :
    w.Online → Form w .run Γ 0 x → Shift w .run n (y - x) → 1 ≤ n →
    Ev (P1 d (source w .run n 0 x)) →
    (∀ j, Phase w .run (p j)) →
    (∀ j : Fin (d+1), Ev (∀ i, ∀ z ∈ w.site.aperture,
      w.site.D (p j i) z = -(source w .run n 0 x j.val i).2.1 z)) →
    Ev (y = x + sweep n fun j i => Film.mk 0 (p j i) 0 0 0 0) →
    Ev (∀ ℓ i, ∀ z ∈ w.site.aperture, (source w .run n 0 y ℓ i).2.1 z = 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic
