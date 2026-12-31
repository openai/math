module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunAtom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Coupler.MacroTwin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroClock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.More

/-!
# Book of seam waves

For a clock, region and coupler, we'll issue seam waves for all tiles in
the working frequency range. Here we list the basic properties for users of ERun,
including WP displacement for Start atoms and seam currents, to be used whenever
a seam is unpaired.

The waves are built on the *host*, also when needlessly continuing a leg through a
crossing. They needn't solve the wave equation over the whole leg except for start
waves. We specify their accuracy **locally** in terms of a vacuum defect. This allows
us to use propagation in the exterior X right up to a thin solution-zone boundary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K)

variable [Epoch]

namespace Region
variable [Cur]

/-- Vacuum accuracy test on a ball of radius r (only values needed). -/
def Vac (R : Region) (g : ER.TenF) (x : X 4) (r q : ℝ) : Prop :=
  ∀ y, dist y x ≤ r →
    ‖R.frozen.C g y‖ ≤ K.val ^ q ∧ ‖R.frozen.F g y‖ ≤ K.val ^ q

/-- Canonical slab of the slow host for short eikonals. -/
def slab (R : Region) (d : ℝ) (p : X 4) : Seam.Slab :=
  ⟨ER.tensor R.host, Set.Ioo (p 0 - 10*d) (p 0 + 10*d), X.tail p, √d⟩

end Region

namespace Fourth.Run

structure Book [Cur] (R : Region) (k : Shape) where
  amp : Atom R k → k.Field

variable {R : Region} {k : Shape}

section
variable [Cur]

/-- Phase function normalized to unit spatial frequency at the seam. -/
def Atom.φ (a : Atom R k) : X 4 → ℝ :=
  Seam.plane (ER.tensor R.host) a.s a.p

def Atom.lot (a : Atom R k) (d : ℝ) : WKB.Lot :=
  ⟨R.slab d a.pt, a.s, a.p, R.grid.box a.z.1 1⟩

namespace Book

def wave (B : Book R k) (a : Atom R k) : k.Field :=
  WKB.wave a.φ a.M (B.amp a)

/-- Current for cutting the wave on over s..s+h. -/
def J (B : Book R k) (C : Coupler k) (a : Atom R k) : k.Field :=
  (C.back R).comm (R.cut a.s) (B.wave a)

/-- Step shaped like a freely traveling seam wave. -/
def leg (B : Book R k) (a : Atom R k) (t : ℝ) : k.Field :=
  fun x => (R.cut a.s x - R.cut t x) • B.wave a x

end Book
end

namespace Book

/-- Basic seam wave properties. Estimates for a frequency exponent m:
local error in values conditioned on vacuum defect; on start columns,
unconditional negligible error, including derivatives. -/
structure WorksAt (c : Clock) (C : ℋ (Coupler k)) (B : ℋ (Book R k))
    (a : ℋ (Atom R k)) (m : ℝ) : Prop where
  localized : WKB.Pack K Set.univ (a.lot c.d).tube R.mesh (100*m) (B.amp a)
  tame (x : ℋ (X 4)) : K.Tame x m (100*m) (B.wave a)
  tame_J (x : ℋ (X 4)) : K.Tame x m (100*m) (B.J C a)
  short_J : Ev (∀ x, B.J C a x ≠ 0 →
    x 0 ∈ Set.Icc a.s (a.s + R.h) ∧ dist x a.pt ≤ K.val ^ (-0.9 * R.mesh))
  start : Ev (∀ i, a.fiber = .inl i → ∀ y,
    B.wave a (X.cons a.s y) = Pi.single i (R.grid.euAtom a.tile y))
  error (x : ℋ (X 4)) (q : ℝ) :
    Ev (|x 0 - a.s| ≤ 8*c.d) →
    Ev (a.Start ∨ R.Vac R.host x (K.val ^ (-2*R.soft)) q) →
    K.Bd (q + 100*m) ((C.back R).act (B.wave a) x)
  start_null : Ev a.Start →
    (View.of K {x : X 4 | |x 0 - a.s| ≤ 8*c.d}).Null ((C.back R).act (B.wave a))

def Works (c : Clock) (C : ℋ (Coupler k)) (x : ℝ) (B : ℋ (Book R k)) : Prop :=
  ∀ (a : ℋ (Atom R k)), Ev (R.safeAt (0.75*c.δ) a.pt) →
    ∀ m ∈ Set.Icc (R.base/4) (2*x), K.Mag m a.M → WorksAt c C B a m

end Book
end Fourth.Run

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
