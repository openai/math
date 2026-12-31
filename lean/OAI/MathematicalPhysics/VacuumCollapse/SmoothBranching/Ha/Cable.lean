module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabHaBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs

/-!
# The two chambers and support conventions

For Ha, particularly the two-region setup of Af and Xg. We pose reduced
(shrinking and expanding) wave equations in two charts I and E; time
runs to the future in both. The chambers overlap in a spacelike-crossing
region. Use fixed radii, in coordinates with room to extend to the torus;
the outer radius in E may vary. Channels are internal to each chamber and
kept off the overlap in both.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set EAlg Micro
open scoped ContDiff ENat Matrix.Norms.Elementwise

/-- Shrinking chamber (spatial set). -/
def ki : Set (V 3) := {x | rad x ≤ 0.133}

/-- Expanding chamber to the cap edge `r`. -/
def ke (r : ℝ) : Set (V 3) := {x | rad x ∈ Icc 0.123 r}

/-- Regular spatial-periodic profile. -/
structure Profile {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ∞) (f : Ground E) : Prop where
  cd : ContDiff ℝ k f.uncurry
  per : ∀ t, TPer (f t)

/-- Closed support in the central cube. -/
def footprint {E : Type*} [Zero E] (f : Ground E) : Set (V 4) :=
  tsupport f.uncurry ∩ sp ⁻¹' cube

namespace Setup

structure Keys (s s' : Setup) : Prop where
  span : s.span = s'.span
  nx : s.nx = s'.nx
  nc : s.nc = s'.nc
  na : s.na = s'.na

abbrev Wire :=
  PDE.Ein.Settings × Ten ℝ × Vec ℝ × Vec ℝ × Ten ℝ × Ten ℝ × Ten ℝ

def wires (s : Setup) (i : ℕ) : Ground Wire := fun t x =>
  (s.localS t x, s.recvX i t x, s.sendX i t x, s.recvC i t x, s.sendC i t x,
    s.recvA i t x, s.sendA i t x)

def sensors (s : Setup) : Set (V 4) :=
  ⋃ i, footprint (s.recvX i) ∪ footprint (s.recvC i) ∪ footprint (s.recvA i)

def senders (s : Setup) : Set (V 4) :=
  ⋃ i, footprint (s.sendX i) ∪ footprint (s.sendC i) ∪ footprint (s.sendA i)

def locus (s : Setup) : Set (V 4) := s.sensors ∪ s.senders

structure Smooth (s : Setup) (k : ℕ∞) : Prop where
  localS : Profile k s.localS
  recvX : ∀ i, Profile k (s.recvX i)
  sendX : ∀ i, Profile k (s.sendX i)
  recvC : ∀ i, Profile k (s.recvC i)
  sendC : ∀ i, Profile k (s.sendC i)
  recvA : ∀ i, Profile k (s.recvA i)
  sendA : ∀ i, Profile k (s.sendA i)

structure RightI (s : Setup) (k : ℕ∞) (P : ℝ) : Prop where
  smooth : s.Smooth k
  periodic : s.Periodic P
  timed : ∃ pad > 0, s.Timed pad
  no_alloc : s.na = 0
  supp : s.locus ⊆ {z | rad (sp z) < 0.120}

structure RightE (s : Setup) (k : ℕ∞) (P : ℝ) : Prop where
  smooth : s.Smooth k
  periodic : s.Periodic P
  timed : ∃ pad > 0, s.Timed pad
  supp : s.locus ⊆ {z | rad (sp z) ∈ Ioo 0.138 0.184}

end Setup

namespace Paint

abbrev Wire := Vec ℝ × ℝ × Ten ℝ × Vec ℝ

def wires (p : Paint) : Ground Wire := fun t x =>
  (p.dell t x, p.lam t x, p.recv t x, p.send t x)

structure Smooth (p : Paint) (k : ℕ∞) : Prop where
  dell : Profile k p.dell
  lam : Profile k p.lam
  recv : Profile k p.recv
  send : Profile k p.send

end Paint

structure Scene.Smooth (s : Scene) (k : ℕ∞) : Prop where
  setup : s.setup.Smooth k
  paint : s.paint.Smooth k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha
