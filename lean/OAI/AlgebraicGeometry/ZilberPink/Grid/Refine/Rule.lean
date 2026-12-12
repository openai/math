module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.LocalBand
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Estimates
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Center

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
variable [M : World] [Arith M] [BandRules M] [Side M]
variable {e : ★ Engine} {b : Base e}

structure CalibrationTest (d : ℕ) (x y : ShortPad e) (X Y : b.Orb Unit) (z : ★ ℂ) (u : ShortBand e)
    : Prop extends Segment d X Y, Rings x y z u where
  showPic (h : ★ ℂ) : b.Sound (picture x y h) (canvas X Y h)

namespace CalibrationTest
variable {d : ℕ} {x y : ShortPad e} {X Y : b.Orb Unit} {z : ★ ℂ} {u : ShortBand e}
variable (c : CalibrationTest d x y X Y z u)
include c

theorem exists_sound (w : CircleFactor) :
    ∃ h, Limited (cnorm h) ∧ b.Sound (u w) (canvas X Y h) := by
  obtain ⟨_,l,eq⟩ := c.plays w
  exact ⟨_,l,eq.symm ▸ c.showPic _⟩

theorem change_rep {K : Band} (bd : K.Bounded (r e)) {w : CircleFactor} {h}
    (n : (u w).Near (r e) (picture x y h)) :
    b.Rep ((u w).band K) (band K (canvas X Y h)) := by
  obtain ⟨_,_,s⟩ := c.exists_sound w
  exact s.band_eq (c.showPic h) n bd ▸ s.band K

end CalibrationTest
end

theorem chime : ∀ᵂ M, ∀ [BandRules M] [Side M] {e} {b : Base e} {d x y} {X Y : b.Orb Unit} {z u},
    CalibrationTest d x y X Y z u → ∀ {K : Band}, K.Holds (r e) d → K.Bounded (r e) →
      b.Rep (deposit K u) (band K (canvas X Y z)) := by
  eventually M =>
  intro _ _ e b d x y X Y z u c K wide bd
  obtain ⟨v,hub,eq⟩ : ∃ v : (K.wire two).Rim (engineArena e),
      deposit K u = v.hub ∧ ∀ w, (u w).band K = v w := by
    transfer
    exact ⟨_,rfl,fun w => (loopRestrict_apply ..).symm⟩
  rw [hub]
  choose f l s using c.exists_sound
  exact ((c.toSegment.interval wide).centers_of_near bd c.tight s
    (fun w => c.toSegment.box (l w)) (c.showPic z) c.near).rep_hub
      (fun w => eq w ▸ (s w).band K)

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
