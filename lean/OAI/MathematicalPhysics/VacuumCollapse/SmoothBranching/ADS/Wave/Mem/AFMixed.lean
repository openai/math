module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.LowTame

/-!
# Mixed sector

For reflective proof (ADS hcell).

The cell profile chart describes only pure packets. `Stem.Half` asks
for inversion on the *mixed* rows of the full tangent problem. We
deduce it from detuning conditions on the **base** geometry of the
chart (assuming sufficiently small solution). We include a liftability
result as well.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Ultra

variable [Request] [Design]

/-- For width losses. -/
abbrev weaveScale (primary : Bool) : ℝ := if primary then a₀ else a₁

variable [Block] [Loom]

namespace Seat

variable (s : Seat)

/-- Carrier detuning relative to the big logarithm and to the local
kinematic frequency. -/
def miss (i : Clr) (ψ : K) : K :=
  (s.base.nu i / s.base.f i 0 ψ + s.β i * s.w 2 -
    s.W (KS2.longitude ψ 0) + s.base.b) / (-s.ell.log)

/-- Half of the total energy (satellite not counted). -/
def halfBallast : K :=
  (∑ i ∈ Finset.univ.erase (0 : Clr), s.base.energy i) / 2

/-- Ordinary detuning to a common nonzero value. Also ask that in a short
shot there is only sublogarithmic cancellation. -/
structure SkewOrd : Prop where
  ballast : s.halfBallast ≐ₖ[haze] 1
  gap {i} : s.Active i → ∀ ψ, (s.miss i ψ - s.halfBallast) ≺ₖ[haze] 1
  span {w} : s.board.Shot w →
    ∀ i ψ, w i * s.board.f i ψ ≲ₖ[haze] s.board.F w ψ

/-- Primary detuning: negligible on one side, decisive on the other
(negative flag side). The latter has smaller carrier frequency but
only by a sublogarithmic factor. -/
structure SkewPrim : Prop where
  major {i} : 0 < s.flag i → ∀ ψ, s.miss i ψ ≺ₖ[haze] 1
  minor {i} : s.flag i < 0 → ∀ ψ, s.miss i ψ ≐ₖ[haze] 1
  length : Loom.L ≲ₖ[haze] 1
  ratio {i j} : 0 < s.flag i → s.flag j = -s.flag i →
    s.board.f j 0 ≐ₖ[haze] s.board.f i 0 ∧
      Loom.L * s.board.f j 0 ≲ₖ s.board.f i 0
  radius {i} : s.Active i → s.β i ≐ₖ 1
  time {i} : s.Active i → s.τ i ≐ₖ 1
  times {i j} : s.Active i → s.Active j → |s.flag i| ≠ |s.flag j| →
    s.τ i - s.τ j ≐ₖ 1
  field (ψ : K) : s.W (KS2.longitude ψ 0) - s.base.b ≺ₖ[haze] s.ell.log

/-- Additional assumptions for solving the mixed rows. -/
structure Skew (primary : Bool) (r : ℝ) : Prop where
  ord : primary = false → 1 ≤ r ∧ s.SkewOrd
  prim : primary = true → s.SkewPrim
  mass (i) : i ≠ 0 → ∀ ψ, s.base.m i 0 ψ ≲ₖ[haze] 1
  w : Price (-r + 1000 * weaveScale primary * c 19) s.w
  b : Price 0 s.base.b
  W : Price 0 s.W
  field (ψ : K) {δ z} : Price 0.8 δ → Price 0.8 z →
    Price 0.5 (s.W (KS2.longitude (ψ+δ) z) - s.W (KS2.longitude ψ 0))

variable [Through]

/-- At a solution suited to mixed-row inversion. -/
structure Hardy (primary : Bool) (r sat : ℝ) (z : Vars) : Prop
    extends s.Hot primary r sat z where
  skew : s.Skew primary r
  hardy_price : Price (weaveScale primary * c 18) z
  freq : Price (r - 100 * weaveScale primary * c 19) z.f

end Seat

variable [Through]

class IrregularTheory : Prop where
  half {s : Seat} {primary r sat z} : s.Hardy primary r sat z →
    (s.form primary 0 (s.atZ z)).Half primary r

  joint {P R : Type} [Reps P R] {U : Set P} {s : P → Seat} {z : P → Vars} {primary : Bool}
      {x : P → Sheaf} {q : ℝ} :
    Seat.Joint s U → Vars.Joint z U →
    (∀ t ∈ U, ∃ r sat, (s t).Hardy primary r sat (z t)) →
    Sheaf.Joint x U →
    let c₀ t := (s t).form primary 0 ((s t).atZ (z t))
    (∀ t ∈ U, Sheaf.Fits (c₀ t).can primary auxTop (x t) ∧
      (c₀ t).Mixed (x t) ∧ Price q (x t)) →
    Sheaf.Joint (fun t => (c₀ t).halfBack primary (x t)) U

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
