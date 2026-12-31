module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke.Energy
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.ColumnSchedule


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set Matrix
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale]
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {X₀ : ℕ → Type} [Model X X₀]

/-! ## Spanning -/

/-- Three axes and a normal, to be evolved by a common trace-free gradient. -/
structure Fan (X : Type) where
  axis : Fin 3 → 𝓡 × X → AsymptoticVector3
  normal : 𝓡 × X → AsymptoticVector3
  grad : 𝓡 × X → AsymptoticMatrix3

namespace Fan

def wedge (f : Fan X) (i j : Fin 3) (p : 𝓡 × X) :=
  f.axis i p ⬝ᵥ (f.normal p ⨯₃ f.axis j p)

/-- Fitness: pricing, plane geometry including pairwise transversality, evolution. -/
structure Fit (f : Fan X) (k : Run X) (ways : Set (X → X)) (H : ℝ) : Prop where
  one_lt : 1 < H
  axis : ∀ i, Watch k ways (f.axis i) H
  normal : Watch k ways f.normal H
  grad : Watch k ways f.grad H
  transverse : ∀ i j, i ≠ j → ∀ p ∈ k.sheet.dom, f.wedge i j p ≠ 0
  angle : ∀ i j, i ≠ j → LineExtensionBound k.sheet (fun p => (f.wedge i j p)⁻¹) H
  dual : LineExtensionBound k.sheet (fun p => (f.normal p ⬝ᵥ f.normal p)⁻¹) H
  dot : ∀ p ∈ k.sheet.dom, ∀ i, f.axis i p ⬝ᵥ f.normal p = 0
  trace : ∀ p ∈ k.sheet.dom, (f.grad p).trace = 0
  axis_evolution : ∀ p ∈ k.sheet.dom, ∀ i,
    dirDerivWithin univ (1, 0) (f.axis i) p = f.grad p *ᵥ f.axis i p
  normal_evolution : ∀ p ∈ k.sheet.dom,
    dirDerivWithin univ (1, 0) f.normal p = -((f.grad p)ᵀ *ᵥ f.normal p)

end Fan

/-- Equality modulo isotropic stress. -/
def BundleEq (S T : AsymptoticMatrix3) : Prop := ∃ c : 𝓡, S - T = c • (1 : AsymptoticMatrix3)

/-- Vanishing (at a label) for all active times up to a cutoff. -/
def Silent (k : Run X) (f : 𝓡 × X → AsymptoticMatrix3) (x : X) (t : 𝓡) : Prop :=
  ∀ u ∈ k.time.dom, u ≤ t → f (u, x) = 0

/-! ## Error prices after energy completion -/

/-- Read the column of a desired stress (before applying energy completion). -/
def column (s : X → Seat) (V : 𝓡 × X → AsymptoticMatrix3) (p : 𝓡 × X) : Components :=
  (s p.2).read p.1 (V p)

/-- Delivery on one flag. -/
def rise (s : X → Seat) (m : Mesh) (beats : X → Beats)
    (f : X → 𝓡 → 𝓡 → 𝓡) (p : 𝓡 × X) : AsymptoticMatrix3 :=
  (s p.2).deliver m (beats p.2) (f p.2) p.1

/-- Plane defect, for an intended symmetric plane tensor. -/
def offAxis (s : X → Seat) (V : 𝓡 × X → AsymptoticMatrix3) (p : 𝓡 × X) :=
  V p *ᵥ ((s p.2).X p.1 ⨯₃ (s p.2).N p.1)

/-- Energy balance defect. -/
def deficit (s : X → Seat) (k : Run X)
    (V : 𝓡 × X → AsymptoticMatrix3) (p : 𝓡 × X) :=
  Stroke.bill k.time.dom (s p.2).grad (fun t => V (t, p.2)) p.1

/-- Price through the sharp width. -/
def Run.slim (k : Run X) (w : 𝓡) : Run X :=
  ⟨⟨k.time.dom, fun _ => {v | brim w |v|}⟩, k.land⟩

/-! ## Two clearance strokes -/

/-- A clearance transmission (on a plateau), before the ordinary P clock.
Includes the coefficient ν used for the two-form; one may take ν=0
to represent instantaneous transmission. -/
structure Clearance (X : Type) where
  stroke : X → Stroke
  launch : 𝓡
  ν : X → 𝓡 → AsymptoticMatrix3
  solve : X → Stroke.Op

namespace Clearance

variable (c : Clearance X)

def send (x : X) (S : 𝓡 → AsymptoticMatrix3) := (c.stroke x).via (c.solve x) c.launch S

def plaque (x : X) := Stroke.projector (c.stroke x).k

def tangents (p : 𝓡 × X) := (c.stroke p.2).F p.1 * c.plaque p.2

def coupling (p : 𝓡 × X) :=
  c.plaque p.2 * ((c.stroke p.2).B (c.ν p.2) p.1) * c.plaque p.2

/-- Cheap through active times on tangential columns, without charging
for the accumulated vertical column. The two-form on tangent pairs is
small on the used aperture. -/
structure Light (k : Run X) (a : 𝓡) (D : Set 𝓡) (H : ℝ) : Prop where
  start : c.launch ≤ a
  launch : c.launch ∈ D
  good : ∀ x ∈ k.land.dom, (c.stroke x).Good D
  solver : ∀ x ∈ k.land.dom, (c.stroke x).Solver D c.launch (c.ν x) (c.solve x)
  area : Timed k c.tangents H
  L : Timed k (fun p => (c.stroke p.2).L p.1) H
  K : LineExtensionBound k.sheet (fun p => (c.stroke p.2).K p.1) H
  N : Timed k (fun p => (c.stroke p.2).N p.1) H
  small : Timed k c.coupling (H⁻¹ ^ 2)

end Clearance

/-- Three clock settings after the clearances; a common mesh and slow clock parameters. -/
structure Pier (X : Type) where
  first : Clearance X
  next : Clearance X
  flag : Fan X
  seat : Fin 3 → X → Seat
  mesh : Mesh
  scroll : Scroll

namespace Pier

variable (p : Pier X)

structure Green (k : Run X) (D : Set 𝓡) (P H : ℝ) : Prop where
  stamp : ∀ i, p.scroll.Green k D (p.seat i) p.mesh P H
  first : p.first.Light k p.scroll.a D H
  next : p.next.Light k p.scroll.a D H
  clears : p.flag.Fit k ∅ H
  axis : ∀ i, ∀ y ∈ k.sheet.dom, ((p.seat i y.2).frame y.1).d = p.flag.axis i y
  grad : ∀ i, ∀ y ∈ k.sheet.dom, (p.seat i y.2).grad y.1 = p.flag.grad y

/-- Leading stress change after all passages (sum of all probe loads
with wavelengths absorbed into their weights). -/
def achieve (f : Fin 3 → X → 𝓡 → 𝓡 → 𝓡) (y : 𝓡 × X) :=
  (p.first.send y.2 (p.next.send y.2
    (fun t => ∑ i, (p.seat i y.2).deliver p.mesh p.scroll.beats (f i y.2) t))) y.1

/-- The purchase contract: `C` pays for densities, `A` for achieved stress,
`E` for the error modulo isotropic. -/
structure Sale (k : Run X) (D : Set 𝓡) (V : 𝓡 × X → AsymptoticMatrix3)
    (f : Fin 3 → X → 𝓡 → 𝓡 → 𝓡)
    (C A E : ℝ) : Prop where
  volume : ∀ i, Supply k.land p.scroll.beats.keys
    (fun x => p.scroll.licenses (p.seat i x)) (f i) C
  silent : ∀ x ∈ k.land.dom, (∀ t ∈ k.time.dom, V (t, x) = 0) → ∀ i, f i x = 0
  support : ∀ x ∈ k.land.dom, ∀ t ∈ D, Silent k V x t → p.achieve f (t, x) = 0
  bill : LineExtensionBound k.sheet (p.achieve f) A
  symmetric : ∀ y ∈ k.sheet.dom, (p.achieve f y)ᵀ = p.achieve f y
  deviator : LineExtensionBound k.sheet (fun y => (p.achieve f y - V y) -
    ((p.achieve f y - V y).trace / 3) • (1 : AsymptoticMatrix3)) E

end Pier

end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
