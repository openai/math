module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Coloring
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Disk.Coupling
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Proof.EdgeInterpolation
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

section
variable [M : World] {e : ★ Engine}

abbrev ShortBand (e : ★ Engine) := Belt (engineArena e) rig two

@[implicit_reducible] def cost (K : Band) (x y : Color e) :=
  (x.band K).D (y.band K)

open OAI.NumberTheory.Transcendence.Schanuel.CAT in
@[implicit_reducible] def deposit (K : Band) (u : ShortBand e) :
    (K.wire two).Register (engineArena e) :=
  ☆(wCenter (loopRestrict (K.all _) u))

@[implicit_reducible] def wage (K : Band) (u v : ShortBand e) :=
  (deposit K u).D (deposit K v)

@[implicit_reducible] def Tuned (p : ★ ℝ) (x y : ShortPad e) (z : ★ ℂ) (u : ShortBand e) : Prop :=
  ☆(PairedDisks.Tune e p x y z u)

variable [Arith M]

structure Rings (x y : ShortPad e) (z : ★ ℂ) (u : ShortBand e) : Prop where
  tight : u.Tight
  near : u.hub.Near (r e) (picture x y z)
  plays (w : CircleFactor) : ∃ h, Limited (cnorm h) ∧ u w = picture x y h

end

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.FullBandLaws.holds

theorem rings : ∀ᵂ M, ∀ {e p} {x y : ShortPad e} {z u},
    Huge (r e) → Limited p → (couple x y).Viable → Tuned p x y z u →
    Rings x y z u := by
  eventually M =>
  intro e p x y z u h l v t
  refine ⟨?_, Limited.div_huge ?_ h.sqrt, ?_⟩

  · transfer [v,t]
    obtain ⟨b,c⟩ := OAI.NumberTheory.Transcendence.PeriodBounds.Grid.Coincidence.Vane.localize v.1
      (zero_lt_one.trans_le (le_max_left _ p))
    refine ⟨b,1, fun w => ?_⟩
    obtain ⟨h,l,q⟩ := t.rim w
    rw [q]
    exact c _ (l.trans (le_max_right ..))
  · refine l.sqrt.of_abs_le ?_
    transfer [t]
    rw [← abs_eq_max_neg, abs_of_nonneg dist_nonneg, dist_comm]
    exact Real.le_sqrt_of_sq_le t.center
  · intro w
    obtain ⟨h,a,b⟩ : ∃ h, cnorm h ≤ p ∧ u w = picture x y h := by
      transfer [t]
      exact t.rim w
    exact ⟨h,l.of_le (by transfer; exact norm_nonneg _) a,b⟩

theorem faint : ∀ᵂ M, ∀ {e p} {x y : Color e}, Huge (r e) →
    Limited p → x.rd y ≤ p → x.Near (r e) y := by
  eventually M =>
  exact fun h l d => (l.of_le (by transfer; exact dist_nonneg) d).div_huge h.sqrt

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
