module

public import OAI.NumberTheory.Langlands.BlochKato.World.Fires
public import OAI.NumberTheory.Langlands.BlochKato.World.Lit.Stack
public import OAI.NumberTheory.Langlands.BlochKato.World.Aligned
public import OAI.NumberTheory.Langlands.Reel.Quality
public import OAI.NumberTheory.Langlands.Reel.Encoder.Certified
public import OAI.NumberTheory.Langlands.FrobLaw
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.GlobalLift.GlobalAPI
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PhysicalStencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds

/-!
# Firing with uniform radius for certified encoders
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open WeightMonodromy

open ArithmeticIntersections Mixed Meters

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {ℓ : Nat.Primes}

/-- Firing radii, independent of width, worlds, orientations. -/
def Burn (D : ℕ → C.Encoder ℓ) (radii : ℕ → ℝ) : Prop :=
  ∀ [Arith.HaveSun] [HaveMarker]
    {B E : Base} [E.Regular] [E.R.Full] [E.R.Ambient]
    {T : PlaceTower} {s : Spindle E.R} {d : Flow E s}
    {N : Sky finiteKit E.R} {g : GLift N} {M : Sky.Screen E N (Physical.script T)},
    s.Valid E.pal Set.univ 1 → d.Good T → g.Good → M.Valid Set.univ Physical.rate 1 →
    Marking.Joint (d.marking T ⊔ M.mark g Physical.stencil) →
    ∀ {r : Arith.Reversal B.R E.R} {k} {W : World C k B E r ⟨s,g.regs 1⟩} {H},
      W.Aligned → W.Lit g H → W.Fires H D radii

class FiresAPI : Prop where
  burn [PeriodRings] [Lift.GlobalLift]
      {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
      {C : Reel K} {ℓ : Nat.Primes} (h : C.Quality ℓ)
      (ram : ∀ k, ramPrimes (C.F k) ⊆ C.goodᶜ)
      {D : ℕ → C.Encoder ℓ} (hD : ∀ n, (D n).Certified) :
    ∃ radii, (∀ n, 0 < radii n) ∧ Burn D radii

end OAI.NumberTheory.Langlands.BlochKato.World
