module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsRainLink
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIDiagOptics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolar

/-!
# Angular forcing: split into current and response

Interface between the size estimates for packets of forcing
and two further properties needed in the soft argument:

* regularity in the Lorentz directions (in the empty model);
* pairing with modes of the Jacobi equation.

See ADS Xray, Ysoft.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open RM Micro Ultra Years Action WGeo Null

namespace Packet

/-- Choice of north (`true`) or south launch. -/
def angle (north : Bool) (n : S2) : S2 := if north then n else -n

/-- The empty null sheet. -/
def sheet (north : Bool) (t : ℝ) (n : S2) : ESU :=
  (t, if north then S3.polar t n else -S3.polar t (-n))

/-- Test integral at one launch (empty background). -/
def launch (γ : ℝ → Dens) (north : Bool) (K : ESU → S2 → ℂ) : ℂ :=
  ∫ n : S2, (∫ t : ℝ, γ t n • K (sheet north t n) (angle north n)) ∂area2

/-- The two slots used to describe a packet (current and response). -/
structure Raw where
  J : StateField
  T : StateField

def Raw.Finite (p : Raw) : Prop :=
  FinSupp p.J ∧ FinSupp p.T

variable [Request] [Design] [RawKit] [TieSym] [Vac]

section
variable [Moment]

def scales : Finset ℝ := dyads.filter fun k => k ≤ lowRadius

def Raw.actual [KitPt] (p : Raw) : Wave :=
  injectU† (p.J + opK p.T)

def Raw.clear (p : Raw) : Wave :=
  freeU† (p.J + opEmpty p.T)

/-- Current test including sign. -/
def testJ (b : RayBG) (v : StateField) (k : ℝ) (y : ESU) (a : S2) : ℂ :=
  smoothSign k y • (jLow (b.solder y) (b.dir y a) ⬝ᵥ toFn (projectConn (cut k v)) y)

/-- Response test including sign. -/
def testT (b : RayBG) (v : StateField) (s : Tile) (k : ℝ) (y : ESU) (a : S2) : ℂ :=
  smoothSign k y • ∫ x, b.reach s k x y a ⬝ᵥ toFn (cut k v) x ∂cylVol

end

/-- Index of a piece of the packet. -/
structure Label where
  k : ℝ
  tile : Tile
  north : Bool

variable [Scene] [Mosaic] [Span]

/-- One piece (empty model). -/
structure Piece (γ : Hy (ℝ → Dens)) (l : Hy Label) (p : Hy Raw) : Prop where
  mem : Ev (l.k ∈ scales ∧ l.tile ∈ tiles l.k)
  size : Ev (l.tile.R = 1)
  finite : Ev (p.Finite)
  j : Ev (∀ v, Fits 1 v → cbra p.J v =
    launch γ l.north fun y a => l.tile.weight y • testJ .clear v l.k y a)
  t : Ev (∀ v, Fits 1 v → cbra p.T v =
    launch γ l.north fun y a => l.tile.weight y • testT .clear v l.tile l.k y a)
  full : Full p.clear
  cost : OBall puff 1 p.clear (l.k ^ (-0.1 : ℝ))
  width : OBall puff (RM.full 2) p.clear (l.k ^ (3 : ℝ))

/-- Packet split up for commuting with boosts. -/
def Split (γ : Hy (ℝ → Dens)) (f : Hy Wave) : Prop :=
  ∃ (s : Hy (Finset Label)) (p : Hy (Label → Raw)),
    (↑s.card ≲[puff] 1) ∧
    Ev (f = -m • ∑ l ∈ s, ((p l).clear + reflectWave .wall (p l).clear)) ∧
    ∀ l : Hy Label, Ev (l ∈ s) → Piece γ l (p l)

/-- Empty model with current unfolded. -/
def Clear (γ : Hy (ℝ → Dens)) (f : Hy Wave) : Prop :=
  ∃ p : Hy Raw, Ev (p.Finite ∧ f = -m • p.clear ∧
    ∀ v, Fits 1 v → cbra p.J v = ∑ k ∈ scales, ∑ north, launch γ north (testJ .clear v k))

/-- Actual packet with current unfolded. -/
def Actual [Stage] [Kit] [Yard] (i : HPane) (γ : Hy (ℝ → Dens)) (f : Hy Wave) : Prop :=
  ∃ p : Hy Raw,
    RM.Near p.J i ∧ RM.Near p.T i ∧
    OBall puff 1 p.J 1 ∧ OBall puff 1 p.T 1 ∧
    Ev (p.Finite ∧ f = -m • p.actual ∧
      ∀ v, Fits 1 v → cbra p.J v = ∑ k ∈ scales, markIntegral γ (testJ .actual v k))

end Packet

open Packet

variable [Request] [Design] [Scene] [Mosaic] [Pace]
variable [Stage] [RawKit] [Kit] [Vac] [TieSym] [Yard] [Rain]

/-- Packet size estimates and decompositions. -/
class Silver : Prop where
  count : (↑allBands.card) ≲[puff] 1
  packets [Span] [GoodSpan] : Ev (tT = fullT) →
    ∃ f : Hy (ℕ → Dens → Wave),
      ∀ {j : Hy ℕ} {ρ : Hy Dens}, RainDay j ρ →
        Actual (paneAt (date j)) (pulse j ρ) (rain j ρ) ∧
        RainCost (paneAt (date j)) (f j ρ) ∧
        OBall coarse (full 10) (f j ρ) 1 ∧
        OBall puff (full 0.01) (rain j ρ - f j ρ) (m * Real.sqrt M) ∧
        ∃ σ : Hy Dens, Spray σ ∧ Clear (pulse j σ) (f j ρ) ∧ Split (pulse j σ) (f j ρ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
