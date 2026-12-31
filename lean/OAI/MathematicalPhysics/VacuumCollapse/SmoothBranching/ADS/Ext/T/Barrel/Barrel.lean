module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIChamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cask
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.HarborClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorTScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Kerr.ExteriorEllKerr

/-!
# Transfer of the ring expansion

The oscillatory expansion coming out of a block carries a *finite*
certificate. We keep that certificate on the unwarped compact chamber
metric of the final exterior, so it can cross diagonalization by a
single internal condition. This avoids transferring families indexed
by charges, testing periods of the final solution, or identifying
fields in different zooms.

Charge depth need not be bounded uniformly in the block. It can be
taken as large as needed, since we can separate the individual
wavenumbers in every fixed finite test before choosing representatives.

The condition is robust to seams and works for any of the event clock
shifts in a large window. It includes the subtraction of the comparison
Kerr metric; the soft part of the band need not be in the original
gauge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Barrel

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open Ultra Seed.Chamber
open scoped ContDiff FastInstances FastInstances.Normed Matrix.Norms.Elementwise

variable [Request] [Design]

section

variable [Moment]

/-- Local overlap with the chamber, and normalization of the comparison. -/
def Matches (g : Field) (k : KCore) (a : Field) : Prop :=
  ∃ (f : HarborClock) (offset : ℝ), f.Good ∧ |offset| ≤ (m ^ 2)⁻¹ ∧ ∀ (p : V 4),
    2.98 ≤ Ax.srad p → Ax.srad p ≤ 3.02 →
    a p = Coord.pullback (f.cap ∘ Ax.shiftT offset) g p ∧
    k.g p = Coord.pullback (HarborClock.cap ⟨1,0,1⟩) (Kerr.bl holeSpin) p

def loss : ℝ := d ^ (-(S 345 : ℝ))

def band : ℝ := 1 / 100

def Raised {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (principal units : ℝ) (f : V 4 → F) (q : V 4) : Prop :=
  ∀ l : List (Fin 4), l.length ≤ S 215 →
    ‖pds l f q‖ ≤ loss * principal * (l.map (rate units)).prod

def Mute {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V 4 → F) (q : V 4) : Prop :=
  ContDiffAt ℝ ∞ f q ∧
    ∀ l : List (Fin 4), l.length ≤ S 215 → ‖pds l f q‖ ≤ d ^ (S 425 : ℝ)

structure Clear (k : KCore) (a : Field) (spin : Bool → ℝ)
    (w : Winding) (A : Bands) : Prop where
  error (b : Bool) : |spin b - speed b| ≤ loss * h
  null_error (b : Bool) (q : V 4) : |q 0 - 3| < 2 ∧ q 2 = 3 ∧ q 3 = 0 →
    |quadratic (spin b) k.g q| ≤ loss * h ^ 2
  many : S 215 ≤ w.depth
  max_depth : w.depth ≤ loss
  gap (b : Bool) (s : Axis) : s ≠ 0 → ‖s‖ ≤ w.depth →
    |(w.turns b s : ℝ)| ∈ Set.Icc (loss⁻¹ * (h ^ 2)⁻¹) (loss * (h ^ 2)⁻¹)
  regular : Regular band A
  range (s : Charge) : A.amp s ≠ 0 → ‖s‖ * (S 215 : ℝ) ≤ w.depth
  soft (q : V 4) : Belt band q →
    Raised (h ^ 2) (h + normalGap q) A.soft q
  hard (s : Charge) (q : V 4) : Belt band q →
    Raised (h ^ 2) h (A.amp s) q
  mixed (s : Charge) (q : V 4) : Mixed s → Belt band q →
    Raised (h ^ 3) h (A.amp s) q
  rapid (s : Charge) (q : V 4) : Belt band q → loss * h < normalGap q →
    Mute (A.amp s) q
  expanded (q : V 4) : Belt band q →
    Mute (((a - k.g) ∘ Ax.polar) - (A.soft + Seed.Chamber.hard spin w A)) q

/-- Internal certificate for the compact chamber metric. -/
def Loaded (g : Field) : Prop :=
  ∀ k a, Matches g k a → ∃ spin w A, Clear k a spin w A

end

class Seal [Block] [Cask] : Prop where
  loaded : Ev (Loaded Cask.g)

end

open Ultra Seed.Chamber

class Rule : Prop where
  ring [Request] [Design] [Scene] [Sparse] (g : Hy Field) (k : Hy KCore) (a : Hy Field)
    (witness : Ev (Loaded g)) (matches' : Ev (Matches g k a)) : RingGood k a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Barrel
