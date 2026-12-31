module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTicket
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutWharf
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutLedger
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstLit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstBranch

/-!
# Packet matching at clip depth

Final interface of Match. For a lens, we replay a ticket to specify
incoming ribbon data in terms of a packet message. The result
compares (1) the resulting *total ribbon waves*, the Eulerian
addition in the tape solution, and (2) the *imprint*, the indicial
ansatz from this single message. For use where we splice the uncut
solution to a packet solution.

The recomposer theorem is in `MatchAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Packet Stitch ER
open Function Filter Topology

variable [Epoch]

namespace Reel
variable {n : ℕ} (r : Reel n) (l : ℋ Kit.Lens)
variable (S : ℋ (X n → Stage)) (m : ℋ (X n → CMsg))

/-- What imprints on an incoming ribbon. -/
def imprint : ℋ (X n → TenF) := fun q x => realPair ((S q).beam l.t (m q) x)

/-- Replaying this tape with matching past geometry. The metrics need not
agree exactly; the gap must decay as a strong power of depth. -/
structure Reprise : Prop where
  zero : Ev (r.p = 0)
  funded : Funded (ticket l) (r.pc l (Wharf.start l)) m
  pose : Ev (∀ q, (r.L l q).pose = fun t => ((S q).slots t).pose)
  frozen : Ev (∀ q, (r.L l q).frozen = (S q).fr)
  seed : Ev (∀ q, r.seed l q = (ticket l).seed)
  inc : Ev (∀ q, r.inc l q = (ticket l).play l.t (S q) (m q))
  lit (t : ℋ ℝ) : Ev (Wharf.time l t) →
    Lit S r.p t r.R (r.pc l t)
  gap (u : ℋ (X 4)) : Ev (Wharf.box l (ticket l).seed u) →
    r.Docked l (fun q => (r.L l q).G - (S q).g) u (H.val ^ 4)
      (Wharf.dt l u ^ (0.4 : ℝ))

/-- Comparison on a splice interval. The match is per visited tape.
`absent` allows dropping the message when we are off this tape. -/
structure Composed (x : ℋ (X 4)) : Prop where
  absent : (¬ ∃ y : ℋ (X 4), r.On l y x) →
    Ev (uncurry (imprint l S m) =ᶠ[𝓝 (r.p, x)] 0)
  matches_ (y : ℋ (X 4)) : r.On l y x →
    let cost : ℋ ℝ := H.val ^ Epoch.big 47_000_000 / Wharf.depth l (x 0)
    K.g.Sym ⊤ (uncurry fun q => r.waves q - imprint l S m q) (r.p, x)
      (Sum.elim (cost • r.pc l (x 0)) (fun _ => cost))
      (Wharf.depth l (x 0) ^ Source.m rates * K.val ^ (-1500 * theta))
      Mask.simple.left

/-- At base the reel uses the nominal pose. -/
def Rest : Prop := ∀ l : ℋ Kit.Lens, Ev l.Ok → Ev ((r.L l r.p).pose = (uLoomOn tuned).pose)

end Reel

/-- Replay theorem:
* `ink`: the resulting incoming data are admissible.
* `match_`: for a full solution on the tapes, the comparison
  holds in a band of depths needed for splicing.
* `settled`: on a tape, if splice size is tiny, depth agrees with
  splice size up to power-zero factors.
* `nominal`: the tuned solution itself fits the replay conditions. -/
structure Recomposer : Prop where
  ink {n} {r : Reel n} {l : ℋ Kit.Lens} {S : ℋ (X n → Stage)} {m : ℋ (X n → CMsg)} :
    r.Valid → Ev l.Ok → r.Reprise l S m →
    (r.test l).IncomingOK r.p (r.inc l)
  match_ {n} {r : Reel n} {l : ℋ Kit.Lens} {S : ℋ (X n → Stage)} {m : ℋ (X n → CMsg)} :
    r.Full → r.Rest → Ev l.Ok → r.Reprise l S m →
    ∀ x : ℋ (X 4),
      Ev (Wharf.depth l (x 0) ∈ Set.Icc (K.val ^ (-0.50 * p)) (K.val ^ (-0.30 * p))) →
      r.Composed l S m x
  settled {n} {r : Reel n} {l : ℋ Kit.Lens} {y x : ℋ (X 4)} :
    r.Valid → r.Rest → r.On l y x →
    let d : ℋ ℝ := Splice.size (chartInv x)
    (¬ K.Lo 0 d) → K.g.Dom d (Wharf.depth l (x 0)) ∧ K.g.Dom (Wharf.depth l (x 0)) d
  nominal (l : ℋ Kit.Lens) : Ev l.Ok →
    (uReel tuned).Reprise l (fun _ => hearth) (fun _ => (ticket l).letter)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
