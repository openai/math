module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Fleet
public import OAI.NumberTheory.Langlands.BlochKato.HSSlate
public import OAI.NumberTheory.Langlands.BlochKato.Radar.Valid
public import OAI.NumberTheory.Langlands.ScoreCAT
public import OAI.NumberTheory.Langlands.ScoreComplete

/-!
# Mint at the raw surface-model level

We have a baseline slate (two lotteries, decoupled grade readings)
supported on the axes (including remote). We consider relative-only
modifications of the free model. To measure their earnings, overlay
them onto that slate and average the Euler values. This makes the
combination and pricing rules for the mint available even though
Eulers can depend on both lottery draws.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.MeasureTheory TimeGroup Section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

/-- Room of relative modifications seen at one phase. -/
@[instance_reducible]
def gaugePool (g : Gauge F) : Pool (Score2 F.Generic) where
  space := g.scope.Room
  S a x := g.scope.sun (dilate a x)
  J w x := g.scope.J x w

variable {L : Bool → Lottery}

/-- Baseline slate with per-cell support slot, and radar. -/
structure Foundry (F : Fam B.D) (L : Bool → Lottery) where
  R : Radar F
  base : Slate F L
  wall : Slate.keys L → B.D

namespace Foundry

open Analysis.Langlands

variable (S : Foundry F L)

@[instance_reducible]
def pool (z) := gaugePool (S.R.rel z)

/-- Phase prescription read off a raw model. -/
def spot (M : F.Model) (z) : S.pool z := (S.R.rel z).scope.pt M

structure Valid : Prop where
  sound : B.score.Sound
  radar : S.R.Valid
  decoupled : S.base.Decoupled
  wall_nonneg k : 0 ≤ S.wall k
  wall_age k : B.age (S.wall k) = 0
  near k : Near (S.wall k) F.free (S.base.model k)
  adm k : (S.base.model k).Admissible

/-- Relative modification supported on f. -/
structure Modifies (f : Age G) (M : F.Model) : Prop where
  near : Near (B.rel f) F.free M
  adm : M.Admissible

def overlay (f : Age G) (M : F.Model) : Slate F L where
  model k := glue (B.rel f) (S.wall k) M (S.base.model k)

/-- Hypograph closure of raw modification Euler values. -/
def Paid (f : Age G) (m : ∀ z, S.pool z) (e : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : F.Model, Modifies f M ∧
    (∀ᵐ z ∂kappa G, dist (S.spot M z) (m z) ≤ ε * f z) ∧
    e - ε ≤ (S.overlay f M).chi

@[instance_reducible]
def basic : Mint B.score (kappa G) id where
  X := Score2 F.Generic
  d := S.base.pair
  w := F.lift F.free.spectral
  χ := S.base.chi
  P := S.pool
  bill := Bill.chosen _
  Earn := S.Paid

/-- Foundry mint: count earnings net of the quadratic. -/
@[instance_reducible]
def mint : Mint B.score (kappa G) id :=
  { S.basic with
    Earn := fun f m r => S.basic.Backed f m ∧ S.Paid f m (r + S.basic.deduction f m) }

lemma earns_iff {f m r} :
    S.mint.Earn f m r ↔ S.mint.Backed f m ∧ S.Paid f m (r + S.mint.deduction f m) :=
  Iff.rfl

lemma earns_sub_iff {f m e} :
    S.mint.Earn f m (e - S.mint.deduction f m) ↔ S.mint.Backed f m ∧ S.Paid f m e := by
  rw [earns_iff, sub_add_cancel]

/-- Stage mint target interface. -/
structure Licensed : Prop where
  law : S.mint.Law
  present {f M} : Paper B.score f → Modifies f M →
    ∃ m, S.mint.Earn f m ((S.overlay f M).chi - S.mint.deduction f m) ∧
      ∀ᵐ z ∂kappa G, m z = S.spot M z

end Foundry
end OAI.NumberTheory.Langlands.BlochKato.SR
