module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Room
public import OAI.Analysis.AsymptoticField.Stress.Definition
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayerExponents

/-!
# The film at the entrance of folding

Slot units at `ChargingGeometry.entry`. Paper II A4.11, with a global
through-coordinate $q$ instead of switches to cumulative vorticity.
We isolate here exactly what we use as input from the
charging stage (`Adapter`). The passage to folding uses
(as far as the charging data are concerned) only this interface.

Transverse derivatives may have exceedingly bad costs.

-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace HarmonicTransfer.FoldingLayer.Entry
open Analysis.AsymptoticField Meridian

variable [Scale]

/-- Values for one through profile, in a meridian. -/
structure Swatch where
  /-- Area offset. -/
  y : Plane → 𝓡
  /-- Momentum (differentiates to give vorticity). -/
  p : Plane → 𝓡
  /-- Stress mask (square-root). -/
  a : Plane → 𝓡
  /-- Marker multiplying the angular generator. -/
  g : Plane → 𝓡
  /-- Jump at the outer edge. -/
  j : 𝓡 → 𝓡

/-- Fixed across the family. -/
structure Band where
  /-- We work on an open extension of $[0,L]$. Its exterior is vacuum. -/
  L : 𝓡
  /-- A particular reference strip. -/
  ref : Swatch
  /-- Relative budget for changes in the area density. -/
  budget : ℝ

/-- Through derivative (increasing q). -/
abbrev dq := dirDerivWithin univ (0, 1) (Y := 𝓡) (X := Plane)

variable [Params]

/-- A very small parameter. -/
abbrev toll := ps (-0.001)

namespace Swatch
variable (s : Swatch)

/-- Density. -/
def D := dq s.y

end Swatch

/-- Metric density on the entry reference loop. -/
abbrev gg [MovingLoop] (x : 𝓡) := MovingLoop.g (ChargingGeometry.entry, x)

/-- Relative cost with the inverse metric, useful on the long loop. -/
abbrev readout [MovingLoop] (x : 𝓡) (c : ℝ) := scalePowerNorm c / ‖gg x‖

/-- Film derivative scales: metric unit horizontally, very small
through. -/
abbrev filmCap [MovingLoop] (x : 𝓡) : Set Plane :=
  {d | ‖d‖ ≤ ‖gg x‖⁻¹} ×ˢ {d | ‖d‖ ≤ ‖toll‖}

/-- Estimate at film scales. -/
abbrev Fine [MovingLoop] {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    (p : Plane) (f : Plane → Y) (A : ℝ) :=
  JetBound (filmCap p.1) f p A

namespace Band

variable (b : Band)

def openQ := Ioo (-toll) (b.L + toll)
def dom := (univ : Set 𝓡) ×ˢ b.openQ

section
variable {b} {q : 𝓡}

theorem left (h : q ∈ b.openQ) (l : q ≤ 0) : ‖q‖ ≤ ‖toll‖ := by
  rw [← norm_neg]
  exact norm_mono (neg_nonneg.mpr l) (neg_le.mpr h.1.le)

theorem right (h : q ∈ b.openQ) (l : b.L ≤ q) : ‖q - b.L‖ ≤ ‖toll‖ :=
  norm_mono (sub_nonneg.mpr l) (sub_le_iff_le_add'.mpr h.2.le)

theorem collar (l : 0 ≤ b.L) (h : q ∈ b.openQ) :
    ∃ y ∈ Icc 0 b.L, ‖q - y‖ ≤ ‖toll‖ := by
  rcases le_total q 0 with a | a
  · exact ⟨0, ⟨le_rfl, l⟩, (sub_zero q).symm ▸ left h a⟩
  rcases le_total b.L q with c | c
  · exact ⟨_, ⟨l, le_rfl⟩, right h c⟩
  exact ⟨q, ⟨a, c⟩, by simp only [sub_self, norm_zero, norm_nonneg]⟩

end

def periodic (f : Plane → 𝓡) : Prop :=
  ∀ x ∈ b.dom, f (x + (1, 0)) = f x

/-- Reference inner-edge displacement. -/
def center (x : 𝓡) : 𝓡 := b.ref.y (x, 0)

/-- Families vary analytically in film coordinates. -/
structure Plot (s : 𝓡 → Swatch) : Prop where
  y : ∀ x ∈ b.dom, Disc fun z => (s z).y x
  p : ∀ x ∈ b.dom, Disc fun z => (s z).p x
  a : ∀ x ∈ b.dom, Disc fun z => (s z).a x
  g : ∀ x ∈ b.dom, Disc fun z => (s z).g x

variable [MovingLoop]

/-- Estimates for one swatch of this band: positive density, jet bounds,
and edge data. -/
structure OK (s : Swatch) : Prop where
  reg_y : RegularOn s.y b.dom
  reg_p : RegularOn s.p b.dom
  reg_a : RegularOn s.a b.dom
  reg_g : RegularOn s.g b.dom
  per_y : b.periodic s.y
  per_p : b.periodic s.p
  per_a : b.periodic s.a
  per_g : b.periodic s.g
  D_pos : ∀ x ∈ b.dom, 0 < s.D x
  D_low : ∀ x ∈ b.dom, ‖toll‖ ≤ ‖s.D x‖
  D_diff : ∀ x ∈ b.dom,
    ‖s.D x - b.ref.D x‖ ≤ b.budget * ‖b.ref.D x‖
  jet_y : ∀ x ∈ b.dom,
    Fine x (fun z => s.y z - b.center z.1) (readout x.1 (-2.9))
  jet_D : ∀ x ∈ b.dom, Fine x s.D ‖s.D x‖
  jet_p : ∀ x ∈ b.dom, Fine x s.p 1
  jet_a : ∀ x ∈ b.dom, Fine x s.a 1
  jet_g : ∀ x ∈ b.dom, Fine x s.g 1
  full : ∀ x ∈ b.dom, s.a x ≠ 0 → s.g x = 1
  edge_ag : ∀ x ∈ b.dom, x.2 ∉ Icc 0 b.L → s.a x = 0 ∧ s.g x = 0
  edge_p0 : ∀ x ∈ b.dom, x.2 ≤ 0 → s.p x = 0
  edge_p1 : ∀ x ∈ b.dom, b.L ≤ x.2 → s.p x = s.j x.1
  jet_j (x) : JetBound {d | ‖d‖ ≤ ‖gg x‖⁻¹} s.j x (readout x (-0.98))
  potential : ∃ φ : 𝓡 → 𝓡, Regular φ ∧ Function.Periodic φ 1 ∧
    ∀ x, deriv φ x = gg x * s.j x

end Band

variable [MovingLoop] [MovingLoop.Wind]

abbrev here (x y : 𝓡) : Plane := MovingLoop.chartY ((ChargingGeometry.entry, x), y)

abbrev Swatch.pos (s : Swatch) (x : Plane) (θ : 𝓡) : AsymptoticVector3 :=
  MovingLoop.rev θ (here x.1 (s.y x))

namespace Band

variable (b : Band)

def disp (x : 𝓡) : Plane := here x (b.center x) - MovingLoop.Y (ChargingGeometry.entry, x)

/-- Good family. -/
structure Good : Prop where
  L_nonneg : 0 ≤ b.L
  budget : b.budget ∈ Ico 0 1
  ok : b.OK b.ref
  jet (x) : JetBound {d | ‖d‖ ≤ ‖gg x‖⁻¹} b.center x (scalePowerNorm (-0.6))
  /-- The movement of the inner bank preserves separations. -/
  lip (x x') :
    ‖b.disp x - b.disp x'‖ ≤ b.budget * ‖MovingLoop.Y
      (ChargingGeometry.entry, x) - MovingLoop.Y (ChargingGeometry.entry, x')‖

/-- Physical readout (needed on the set of actual stressed solutions). -/
structure Represents (s : Swatch) (f : Raw) : Prop where
  cover : ∀ z ∈ Function.support f, ∃ x : Plane, x.2 ∈ Icc 0 b.L ∧ ∃ θ, s.pos x θ = z
  vort (x : Plane) (hx : x.2 ∈ Icc 0 b.L) (θ) :
    f.ω (s.pos x θ) = (-dq s.p x / s.D x) • O2.spin (s.pos x θ)
  tangent (x : Plane) (hx : x.2 ∈ Icc 0 b.L) (θ) :
    f.W (s.pos x θ) = s.g x • O2.spin (s.pos x θ)
  weight (x : Plane) (hx : x.2 ∈ Icc 0 b.L) (θ) :
    f.a (s.pos x θ) = s.a x

end Band

end HarmonicTransfer.FoldingLayer.Entry

end

end OAI.MathematicalPhysics.NavierStokes
