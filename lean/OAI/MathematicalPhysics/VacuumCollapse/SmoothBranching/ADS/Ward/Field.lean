module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoRealCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Dia.CommonEmptyGeoDiamondAPI

/-!
# Free waves in the quartic variational formula

See ADS quartic and echo. In this part the legs are compact metric
variations. We use periodic fields over ℝ with values in complex
symmetric matrices, and pair with compact densities. All pairings are
complex **bilinear**.

The normalizable legs `Normal` and their sourced counterparts `Gentle`
need not be in exact FG gauge. In both cases we constrain only the 3-jet;
see `WBase.Action.FG`. An open leg should be normalizable, solve the free
equation, and be odd for the projective symmetry. The trivalent legs
`PairLeg` from a pair of open legs are even, and solve the mixed
(second variation) equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward

set_option autoImplicit false

@[expose] public section
noncomputable section

open RSec Ext MeasureTheory
open scoped Matrix Topology

/-- Take real part. -/
def ReT (h : TDisk) : FG.Disk ℝ ℝ := fun x => (h x).map Complex.re

/-- Entrywise conjugate. -/
def dag (h : TDisk) : TDisk := fun x => (h x).map star

structure Gentle (h : TDisk) : Prop extends TLocal h where
  nice (x) : x ∈ tube → Cal.niceM h x
  symm_near (x) : x ∈ tube → ∀ᶠ y in 𝓝 x, (h y).IsSymm
  soft (p : cyl) : FG.Soft h p.1 p.2.1
  tf (p : cyl) : FG.CubicTF baseB h p.1 p.2.1

structure Normal (h : TDisk) : Prop extends TLocal h where
  nice (x) : x ∈ tube → Cal.niceM h x
  symm_near (x) : x ∈ tube → ∀ᶠ y in 𝓝 x, (h y).IsSymm
  quiet (p : cyl) : FG.Quiet h p.1 p.2.1
  tf (p : cyl) : FG.CubicTF baseB h p.1 p.2.1

/-- Projective oddness on the tube. -/
def POdd (h : TDisk) : Prop := Set.EqOn (invert (shiftT Real.pi h)) (-h) tube

/-- Projective evenness on the tube. -/
def PEven (h : TDisk) : Prop := Set.EqOn (invert (shiftT Real.pi h)) h tube

/-- Second variation of compact Euler. -/
def M : TDisk → TDisk → TDisk :=
  WAction.d2S Collar.z volB baseB

/-- Third variation of compact Euler. -/
def N : TDisk → TDisk → TDisk → TDisk :=
  WAction.d3S Collar.z volB baseB

def Free (h : TDisk) : Prop :=
  ∀ x, 0 < defZ x → L h x = 0

def PairEq (h k p : TDisk) : Prop :=
  ∀ x, 0 < defZ x → L p x + M h k x = 0

structure OpenLeg (h : TDisk) : Prop extends Normal h where
  odd : POdd h
  free : Free h

structure PairLeg (h k p : TDisk) : Prop extends Normal p where
  even : PEven p
  eqn : PairEq h k p

/-- Compact cubic obstruction. -/
def obstruction (h₁ h₂ h₃ p₁₂ p₁₃ p₂₃ : TDisk) : TDisk :=
  N h₁ h₂ h₃ + M p₁₂ h₃ + M p₁₃ h₂ + M p₂₃ h₁

/-- Bulk pairing of metric variation and compact Euler. -/
def vote (h f : TDisk) (x : V 4) : ℂ :=
  ((defZ x) ^ 4)⁻¹ • EE.pair (h x) (f x)

/-- Boundary metric (and also its inverse), complexified. -/
def edge (p : cyl) : CM 3 :=
  (Collar.proj p.2.1 - Collar.nn p.2.1).map Complex.ofReal

def charge (a b : TWall) (p : cyl) : ℂ :=
  (a p * edge p * b p * edge p).trace

/-- Quartic evaluation by a bulk integral. The expected inputs are four
open legs and three pair legs, one for each channel. -/
def tally (h₁ h₂ h₃ h₄ p₁₂ p₁₃ p₂₃ : TDisk) : ℂ :=
  ∫ x in Dia.slab, vote h₄ (obstruction h₁ h₂ h₃ p₁₂ p₁₃ p₂₃) x

/-- Temporal Green form, with full `2π` secular slope convention. -/
def flux (h k : TDisk) : ℂ :=
  ∫ x in Dia.slab, vote h (L (affine 0 k)) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward
