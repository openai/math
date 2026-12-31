module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Ice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutMatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstShelf
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp

/-!
# Winding the virtual reels

The resolver plots run two stroke directions simultaneously about a
tuned solution. Here we take abstract plots of host and stage data:
one central loom (the slow host used on fresh shells), and one virtual
copy per ribbon, with early tapered drive. They agree on Eulerian regular
part and settings starting before slot time over the relevant depths;
they use different alignment charts. The transition hypotheses let us
use the virtual frame on the *whole* ribbon — including its incoming,
very deep portion.

We set up this interface including a choice of ribbon fields solving
the ribbon equations.
of choices on coordinate axes, including exact match with the tuned
reel at plot center.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false
open Filter Topology

open Wedge Ribbon ER Packet
open Function
variable [Epoch]

/-- One slice of the plot. -/
structure Shuttle where
  center : Loom
  /-- Regular part in Eulerian coordinates. -/
  B : TenF
  stage : Kit.Lens → Stage
  msg : Kit.Lens → CMsg

namespace Shuttle

variable (s : Shuttle)

/-- The virtual host. The regular metric comes with its own new alignment;
add the *same* Eulerian tail as for the center. -/
def loom (l : Kit.Lens) : Loom where
  G := (s.stage l).g + (s.center.G - s.B)
  a := (s.stage l).fr.a
  pose t := ((s.stage l).slots t).pose

variable [Cur]

def inc (l : Kit.Lens) : Incoming := (ticket l).play l.t (s.stage l) (s.msg l)

def tube (l : Kit.Lens) : Tube := (rail l).build (s.loom l) (ticket l).seed

def waves (Q : Kit.Lens → Fields) : TenF := album.waves s.tube Q 0
def noise (Q : Kit.Lens → Fields) : TenF := album.noise s.tube Q

end Shuttle

namespace Winding

variable (s : ℋ (X 2 → Shuttle)) (R γ : ℋ ℝ)

/-- Size allowance for metric estimates. -/
def slack : ℋ ℝ := H.val ^ (0.002 : ℝ)

/-- Input plot costs. -/
def cost : ℋ (ℝ → X 2) := fun t _ => slack * envelope γ t

/-- Output plot costs. -/
def pc : ℋ (ℝ → X 2) := fun t _ => H.val ^ (0.01 : ℝ) * envelope γ t

/-- Cost for a ribbon; in its past we anticipate its slot-time cost. -/
def escrow : ℋ (Kit.Lens → ℝ → X 2) :=
  fun l t _ => H.val ^ (0.01 : ℝ) * (envelope γ t + envelope γ (birth (bID l)).slot)

def central : ℋ (X 2 → Loom) := fun q => (s q).center
def reel (Q : ℋ (X 2 → Kit.Lens → Fields)) : Reel 2 where
  p := 0
  R := R
  L l q := (s q).loom l
  pc := escrow γ
  seed l _ := (ticket l).seed
  inc l q := (s q).inc l
  Q l q := Q q l

/-- Points where ordinary estimates are needed. -/
def Macro (x : ℋ (X 4)) :=
  Ev (x ∈ (drum 100).wedge) ∧ K.Lo 0 (Splice.size x)

/-- Active points where tail estimates are needed. -/
def Deep (x : ℋ (X 4)) :=
  let S : ℋ Slow := Spool.plain.slow
  Ev (x ∈ S.active ∩ S.punct) ∧ ¬ K.Lo 0 (Splice.size x)

/-- Times at which the virtual assumptions are used. -/
def reaches (l : ℋ Kit.Lens) (t : ℋ ℝ) :=
  Ev ((birth (bID l)).d t ≤ K.val ^ (0.03 * p))

section
variable (l : ℋ Kit.Lens)

/-- Change from virtual alignment to center alignment, through symbol costs.
`m` maps the coordinates used for testing (e.g. a tail box) to aligned points. -/
def Change (t : ℋ ℝ) (m : ℋ (X 4 → X 4)) (y cap : ℋ (X 4)) :=
  ∃ T : ℋ (X 2 → X 4 → X 4),
    Ev (T 0 y = y ∧ ∀ᶠ z in 𝓝 (0, y),
      (s z.1).center.chart (m (T z.1 z.2)) = ((s z.1).stage l).chart (m z.2)) ∧
    K.g.Fits ⊤ (uncurry T) (0, y) (Sum.elim (cost γ t) cap) cap Mask.simple.left

/-- Assumptions for one ribbon. -/
structure Scene : Prop where
  frozen : Ev (∀ q, ((s q).loom l).frozen = ((s q).stage l).fr)
  fixed (x : ℋ (X 4)) : reaches l (x 0) →
    (Reed.mk (fun q => (s q).loom l) 0 R (cost γ)).Fixed x
  lit (t : ℋ ℝ) : reaches l t →
    Lit (fun q => (s q).stage l) 0 t R (cost γ t)
  funded : Stitch.Funded (ticket l) (escrow γ l (Wharf.start l))
    (fun q => (s q).msg l)
  turn (x : ℋ (X 4)) : reaches l (x 0) →
    Ev (K.val ^ (-1.15 * p) ≤ (birth (bID l)).d (x 0)) →
    Ev (∀ᶠ z : X 2 × X 4 in 𝓝 (0, x),
      ((s z.1).stage l).g z.2 = (s z.1).B z.2 ∧
      ((s z.1).stage l).fr.a z.2 = (s z.1).center.a z.2)
  broad (x : ℋ (X 4)) : reaches l (x 0) → Macro x →
    Change s γ l (x 0) id x (fun _ => R)
  deep (x : ℋ (X 4)) :
    let d : ℋ ℝ := (birth (bID l)).d (x 0)
    let S : ℋ Slow := (roll R).slow
    reaches l (x 0) → Deep x → K.g.Dom d (S.ρ x) → K.g.Dom (S.ρ x) d →
      Change s γ l (x 0) (S.boxMap x) (S.boxPt x) (S.cap x)

end

/-- Input conditions. -/
structure Playable : Prop where
  rate : Ev (RI ≤ R ∧ R ≤ RSolver)
  weight : Weight γ
  base : Ev ((s 0).center = uLoomOn tuned ∧ (s 0).B = gPartOn tuned)
  pose (t : ℋ ℝ) : (Reed.mk (central s) 0 R (cost γ)).Pose t
  broad (x : ℋ (X 4)) : Macro x →
    K.g.Sym ⊤ (uncurry fun q => (s q).center.aligned)
      (0, x) (Sum.elim (cost γ (x 0)) (fun _ => R)) slack Mask.simple.left
  deep (x : ℋ (X 4)) : Deep x →
    let S : ℋ Slow := (roll R).slow
    K.g.Sym ⊤ (uncurry fun q =>
        ((s q).center.G - (s q).B) ∘ (s q).center.chart ∘ S.boxMap x)
      (0, S.boxPt x) (Sum.elim (cost γ (x 0)) (S.cap x))
      (slack * S.ρ x ^ Source.m rates) Mask.simple.left
  scene (l : ℋ Kit.Lens) : Ev l.Ok → Scene s R γ l

variable (Q : ℋ (X 2 → Kit.Lens → Fields))

/-- Output conditions. -/
structure Played : Prop where
  playable : Playable s R γ
  full : (reel s R γ Q).Full
  center : (reel s R γ Q).Center (central s) (pc γ)
  rest : (reel s R γ Q).Rest
  support : (reel s R γ Q).Support (central s)
  ledger : (reel s R γ Q).Ledger (central s) (pc γ)
  reprise (l : ℋ Kit.Lens) : Ev l.Ok →
    (reel s R γ Q).Reprise l (fun q => (s q).stage l) (fun q => (s q).msg l)
  tubes : Ev (∀ l : Kit.Lens, l.Ok → (s 0).tube l = uTubeOn tuned l)
  waves : Ev ((reel s R γ Q).waves 0 = uWavesOn tuned)
  noise : Ev ((reel s R γ Q).noise 0 = uNoiseOn tuned)
  anchor : Ev (Q 0 = uFieldsOn tuned ∧
    ∀ q (l : Kit.Lens), ¬ l.Ok → Q q l = uFieldsOn tuned l)
  fresh (x : ℋ (X 4)) :
    K.Lo (-0.45 * p) (Splice.size (chartInv x)) →
    (reel s R γ Q).Paid (pc γ) x ∧ (reel s R γ Q).Joined (central s) x

/-- Restriction along coordinate j agrees with another plot along its first axis. -/
def Links {E : Type} (j : Fin 2) (f g : ℋ (X 2 → E)) :=
  Ev (∀ u : ℝ, f (Pi.single j u) = g (Pi.single 0 u))

/-- Ability to play any of these plots while prescribing the other solutions
on both axes. Besides field equality, this gives `Links` for waves and noise,
which are defined slice-wise. -/
structure Winder : Prop where
  play {s : ℋ (X 2 → Shuttle)} {R γ : ℋ ℝ} : Playable s R γ → ∃ Q, Played s R γ Q
  pair {s : ℋ (X 2 → Shuttle)} {R γ : ℋ ℝ} {v : Fin 2 → ℋ (X 2 → Shuttle)}
      {r : Fin 2 → ℋ ℝ} {F : Fin 2 → ℋ (X 2 → Kit.Lens → Fields)} :
    Playable s R γ → (∀ j, Played (v j) (r j) γ (F j)) →
      (∀ j, Ev (r j ≤ R)) → (∀ j, Links j s (v j)) →
      ∃ Q, Played s R γ Q ∧ ∀ j, Links j Q (F j)

end Winding

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
