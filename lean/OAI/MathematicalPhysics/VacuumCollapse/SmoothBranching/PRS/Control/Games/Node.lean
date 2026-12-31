module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games.Session

/-!
# Assembling laser games (PRS)

`Node` is an ensemble of interior cells together with an exterior cell,
in the nonlinear problem. `Brief` sets up a linear problem around
nonlinear backgrounds.

`Node.slate` and `Brief.trial` describe the assembly simply by requiring
the conditions cell by cell together with matching of histories along each
active slot.

`API` is our contract:
* If the individual cells can build, we can produce nonlinear tracks,
  including the family and synchronization properties in `Productive`.
* If moreover the cells can respond to a given linear problem, we can
  produce linear responses at any finite order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter
open scoped Topology ContDiff

open Ultra Stab Stab.Laser
open Stab.Laser.GlobalK hiding Slot Receipt Exchange Delivery Mediates
open Stab.Laser.Polar.Reef

/-- Raw history space of the assembly. -/
abbrev Team (I R X : Type) := (I → R) × X

structure Node (I R X : Type)
    [AddCommGroup R] [Module ℝ R] [AddCommGroup X] [Module ℝ X] where
  v : Venue I
  iView : Hy (I → R →ₗ[ℝ] View)
  eView : Hy (I → X →ₗ[ℝ] View)
  interior : Hy I → Slate R
  exterior : Slate X

variable {I R X : Type} [AddCommGroup R] [Module ℝ R] [AddCommGroup X] [Module ℝ X]

namespace Node

variable (N : Node I R X)

def Match (T : ℝ) (i : Hy I) (x : Hist (Team I R X)) : Prop :=
  Seen (N.v.harbor i) T
    (fun b => N.iView i ((x b).1 i))
    (fun b => N.eView i (x b).2)

structure Good (T : ℝ) (n : ℕ) (s : Stage) (d : Hy Gain) (x : Hist (Team I R X)) : Prop where
  inside (i : Hy I) : N.v.Used i →
    (N.interior i).Good T n s d (fun b => (x b).1 i)
  outside : N.exterior.Good T n s d (fun b => (x b).2)
  agrees (i : Hy I) : N.v.Used i → N.Match T i x

structure Shift (T : ℝ) (n : ℕ) (x : Hist (Team I R X)) : Prop where
  inside (i : Hy I) : N.v.Used i →
    (N.interior i).Shift T n (fun b => (x b).1 i)
  outside : N.exterior.Shift T n (fun b => (x b).2)

def slate : Slate (Team I R X) := ⟨N.Good, N.Shift⟩

/-- WKB builders and core assumptions. -/
structure Built (seed : Hy Gain → Hy (I → WaveFn))
    (ii : Hy (I → IBuilder R)) (e : Hy (EBuilder I X)) : Prop where
  pos : 0 < N.v.L
  core (i : Hy I) : N.v.Used i → (N.v.harbor i).Core
  inside (i : Hy I) : N.v.Used i →
    IBuilds (N.v.harbor i) (N.iView i) (N.interior i) (fun d => seed d i) (ii i)
  outside : EBuilds N.v N.eView N.exterior seed e

end Node

/-- Linear trial, paired. May restrict the set of slots (in particular if
the response is sought localized to part of the venue). -/
structure Brief (I R X : Type) where
  uses : Hy (I → Prop)
  interior : HSlot I → Trial R R
  exterior : Trial X (Bool → X)

namespace Brief

variable (B : Brief I R X) (N : Node I R X)

def venue : Venue I := N.v.set B.uses

structure Good (T : ℝ) (n : ℕ) (s : Stage)
    (bg : Hist (Team I R X)) (x : Hist (Bool → Team I R X)) : Prop where
  inside (q : HSlot I) : (B.venue N).Live q →
    (B.interior q).Good T n s (fun b => (bg b).1 q.idx) (fun b => (x b q.bit).1 q.idx)
  outside : B.exterior.Good T n s (fun b => (bg b).2) (fun b c => (x b c).2)
  agrees (q : HSlot I) : (B.venue N).Live q → N.Match T q.idx (fun b => x b q.bit)

def trial : Trial (Team I R X) (Bool → Team I R X) := ⟨B.Good N⟩

/-- Witness the availability of responders and a mediator for this brief. -/
structure Access (d : Hy Gain) where
  k : Kind
  force : Hy (Multi I MeanFn)
  W : Hy (I → WaveFn)
  special : Prop
  receipt : HSlot I → Receipt
  exchange : ℕ → Exchange I
  ii : Hy (Slot I → IResponder R)
  e : Hy (EResponder I X)
  limited : Limited d
  subset (i : Hy I) : (B.venue N).Used i → N.v.Used i
  mediates (n : ℕ) : 4 ≤ n → Even n → k = .pin →
    Mediates (B.venue N) (special ∧ n = 4) receipt (exchange n)
  inside (q : HSlot I) : (B.venue N).Live q →
    IResponds (N.v.harbor q.idx) (N.iView q.idx) (N.interior q.idx) d (B.interior q)
      k (force q.val) (W q.idx) special (receipt q) (ii q.val)
  outside :
    EResponds (B.venue N) N.eView N.exterior d B.exterior
      k force W special exchange e

end Brief

abbrev Factory (I R X : Type) :=
  ℝ → (I → Prop) → (I → IBuilder R) → EBuilder I X → Maker (Team I R X)

def Produces (make : Factory I R X) : Prop :=
  ∀ (N : Node I R X) (seed : Hy Gain → Hy (I → WaveFn))
    (ii : Hy (I → IBuilder R)) (e : Hy (EBuilder I X)), N.Built seed ii e →
    N.slate.Law N.v.L ∧
    N.slate.Productive N.v.L (make N.v.L N.v.board.uses ii e)

class API : Prop where
  produce (I R X : Type) [AddCommGroup R] [Module ℝ R]
      [AddCommGroup X] [Module ℝ X] :
    ∃ make : Factory I R X, Produces make
  respond {I R X : Type} [AddCommGroup R] [Module ℝ R]
      [AddCommGroup X] [Module ℝ X]
      {N : Node I R X} {seed : Hy Gain → Hy (I → WaveFn)}
      {ii : Hy (I → IBuilder R)} {e : Hy (EBuilder I X)}
      {B : Brief I R X} {d : Hy Gain} :
    N.Built seed ii e → B.Access N d →
    (B.trial N).Achievable N.v.L N.slate d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games
