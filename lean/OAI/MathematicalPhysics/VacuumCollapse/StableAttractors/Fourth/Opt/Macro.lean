module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillRegion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.FourthMacroParams
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonScales
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.OptTable
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Box.SectionBox
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Seal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.ThirdKitRulings

-- internal

/-!
# Short optical boxes for macro propagation

There are two constructions, both deterministic, internal.
* A crossing of a ribbon, about a healthy point of an ideal ruling line.
* A dummy crossing, featuring only the host: build at an arbitrary healthy
  point, in an arbitrary (spatial momentum) direction.

See MacroAPI for the existence statement: under fixed health criterion
(subpower clearance), there exists some common radius at which
the constructions with that radius all work. By internal we mean
that `builders` are sequences of functions, at each epoch; as
usual the theorem guaranteeing their properties is with `Usually`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt

set_option autoImplicit false

public section
noncomputable section

open Ep (K H shutter)

/-- Opaque certificate for additional properties of charts
through a real ribbon (`Opt.Seal`, `Opt.Transfer`). -/
def Registered [Epoch] (R : Region) (l : ℋ Ruling) (d : ℋ Deck) : Prop := /-impl-/
  Pins R l d ∧ (R = .interior → Transfers d)

@[expose] section

variable [Epoch]

/-- Physical scale about reference time `s`. -/
def factor [Cur] (R : Region) (s : ℝ) (p : X 4) : ℝ :=
  R.rho p * Real.exp (if R = .exterior then p 0 - s else s - p 0)

/-- Box field matching in regular coordinates. -/
def Taken [Cur] (R : Region) (s : ℝ) (g : ER.TenF) (b : Box) : Prop :=
  b.g = g ∧ b.a = R.aux ∧ ∀ x ∈ b.dom, b.σ x = factor R s (b.y x)

/-- Waist choice and shutter width valuation. -/
structure Fast (d : ℋ Deck) : Prop where
  light : Ev (d.ℓ = Ep.waist 0.8 ∨ d.ℓ = Ep.waist 0.98)
  width : K.Mag (- Ep.a * Ep.dr) d.w

/-- Patch room around p, and bi-Lipschitz control. Both up to
subpower factors. -/
def Room (p : ℋ (X 4)) (b : ℋ Box) : Prop :=
  ∃ c : ℋ ℝ, K.Bd 0 c ∧
    Ev (0 < c ∧ Metric.closedBall p c⁻¹ ⊆ b.patch ∧
      ∀ x ∈ b.dom, ∀ x' ∈ b.dom, dist x x' ≤ c * dist (b.y x) (b.y x') ∧
        dist (b.y x) (b.y x') ≤ c * dist x x')

/-- Common properties, also in dummy crossings. -/
structure At (R : Region) (ρ δ : ℋ ℝ) (p : ℋ (X 4)) (d : ℋ Deck) : Prop
    extends Table K d (K.val ^ R.soft) (H.val ^ (10000 : ℝ)), Fast d where
  bounds : MacroBounds K d (K.val ^ R.soft) (p 0)
  host : Ev (Taken R (p 0) R.host d.host)
  dom : Ev (d.dom = Metric.ball 0 ρ)
  mid : Ev (d.mid = 0)
  small : Ev (d.host.patch ∪ d.act.patch ⊆ Metric.closedBall p (δ / 2))
  room_host : Room p d.host
  room_act : Room p d.act

/-- Dummy means no variation, both charts are for the host field. -/
structure Dummy (R : Region) (ρ δ : ℋ ℝ) (p : ℋ (X 4))
    (dir : ℋ (X 3)) (d : ℋ Deck) : Prop
    extends At R ρ δ p d where
  same : Ev (d.act = d.host)
  exact : Ev (d.host.y 0 = p ∧ d.host.genDir 0 = dir ∧ d.strong = ∅)

/-- Tracks the ruling on the central line in optical coordinates.
Comparison at shutter scale, allowing subpower losses. -/
def Tracks (l : ℋ Ruling) (s : ℋ ℝ) (b : ℋ Box) : Prop :=
  ∀ x : ℋ (X 4), Ev (x ∈ b.dom) → Ev (x 0 = 0 ∧ X.tail (X.tail x) = 0) →
    K.g.Dom (b.y x - l.pt (x 1 + s)) shutter ∧
    K.g.Dom (b.genDir x - l.dir (x 1 + s)) shutter

/-- Properties of a real crossing deck. Exact centering is not
required here; instead, both charts track the ruling. -/
structure TrueCrossing (R : Region) (ρ δ : ℋ ℝ) (l : ℋ Ruling)
    (s : ℋ ℝ) (d : ℋ Deck) : Prop extends At R ρ δ (l.pt s) d where
  registered : Registered R l d
  act : Ev (Taken R s R.actual d.act)
  around : Ev (Set.Ioo (s - ρ) (s + ρ) ⊆ l.times)
  tracks_host : Tracks l s d.host
  tracks_act : Tracks l s d.act

/-- One common radius suffices under a given clearance margin for all centers. -/
structure Available (R : Region) (lines : ℋ (Set Ruling)) (δ ρ : ℋ ℝ)
    (makeDummy : ℋ (X 4 → X 3 → Deck)) (makeReal : ℋ (Ruling → ℝ → Deck)) : Prop where
  pos : Ev (0 < ρ)
  size : K.Mag 0 ρ
  dummy (p : ℋ (X 4)) (dir : ℋ (X 3))
      (hp : Ev (R.safeAt δ p)) (hdir : Ev (len dir = 1)) :
    Dummy R ρ δ p dir (makeDummy p dir)
  real (l : ℋ Ruling) (s : ℋ ℝ)
      (hl : Ev (l ∈ lines)) (hs : Ev (s ∈ l.times))
      (hp : Ev (R.safeAt δ (l.pt s))) :
    TrueCrossing R ρ δ l s (makeReal l s)

/-- Two deck factories depending on radius. -/
structure Builders where
  dummy : ℝ → X 4 → X 3 → Deck
  real : ℝ → Ruling → ℝ → Deck
  deriving Inhabited

def Builders.Good (R : Region) (lines : ℋ (Set Ruling)) (b : ℋ Builders) : Prop :=
  ∀ δ : ℋ ℝ, K.Mag 0 δ → Ev (0 < δ) →
    ∃ ρ : ℋ ℝ, Available R lines δ ρ (b.dummy ρ) (b.real ρ)

end

/-- Selected pair of deck factories. -/
def builders [Epoch] (_R : Region) : ℋ Builders := /-impl-/
  Classical.epsilon (α := ℋ Builders) (Builders.Good _R _R.rulings)

/-- Short deck about a point of a ruling. -/
@[expose] def macroDeck [Epoch] [Cur] (R : Region) (ρ : ℝ) (l : Ruling)
    (s : ℝ) : Deck :=
  (builders R).real ρ l s

/-- Dummy crossing; only host, at general center and direction. -/
@[expose] def dummyDeck [Epoch] [Cur] (R : Region) (ρ : ℝ) (p : X 4)
    (dir : X 3) : Deck :=
  (builders R).dummy ρ p dir

/-- Both constructions valid with given radius and clearance, throughout. -/
abbrev Supply [Epoch] (R : Region) (lines : ℋ (Set Ruling)) (δ ρ : ℋ ℝ) :=
  Available R lines δ ρ (dummyDeck R ρ) (macroDeck R ρ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt
