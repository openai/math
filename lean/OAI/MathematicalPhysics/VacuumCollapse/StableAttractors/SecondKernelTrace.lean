module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelReading
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.More

/-!
# Kernel definitions

[V] I1–4. We start from retarded solutions for compact smooth input
accelerations in aligned coordinates. Two distributional outputs
on `Station.clear`, the open regular domain:

* `back`, unstable coefficient;
* `voice`, retarded reading (depending on receiver).

These have also a stress interpretation, via the pointwise zeroth
order conversion `toAccel`. In the physical pairing `stressPair`, this
expresses unstable coefficients as pairings against *adjoint fields*.

All distributions are represented by smooth sequences, enabling us
to define ray-integrated values as limits (`wlim`). This gives

* `B`, unstable emission kernel;
* `K`, direct transfer kernel (used away from contacts);
* `diffuse`, difference after removing unstable transfer.

The ray integrals stop shortly after exiting H, in the clear domain;
the value does not depend on that choice. Like `C`, these definitions
are total; their meaning at eligible ports under the necessary hypotheses
is established later (`Junction`, `Relay`, `System`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Aug Kernel Veil Weak MeasureTheory
open Source (Config)

namespace Kernel

/-- Stress to acceleration (trace reversal times scalar). -/
def toAccel (g f : Ten ℝ) := (-2 * normalizer g) • Raw.rev g (invTen g) f

/-- Pairing density for metric variation and stress; see [V] I1.3. -/
def stressPair (g w f : Ten ℝ) (t : ℝ) : ℝ :=
  Real.exp (-2 * t) * Real.sqrt |Mat.det (unpack g)| * Raw.pair (invTen g) w f

/-- Packed covariant tensor inducing a given packed-acceleration functional. -/
def dual (g v : Ten ℝ) (t : ℝ) : Ten ℝ :=
  Classical.epsilon fun w => ∀ f, stressPair g w f t = v ⬝ᵥ toAccel g f

/-- Contraction over packed indices. -/
def dot {E : Type} [AddCommMonoid E] [SMul ℝ E] (v : Ten E) (f : Ten ℝ) :=
  ∑ i, f i • v i

/-- From an action on packed-tensor tests to a distribution representative
(sequence of smooth fields), by mollifying in each tensor component. -/
def packedMoll {E : Type} (D : Set Pt) (T : TenF → E) : 𝒲 (Pt → Ten E) :=
  moll D (fun f i => T (fun x => Pi.single i (f x)))

/-- Evaluating an acceleration-distribution density on the stress of an
elementary emission. -/
def rayIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : TenF) (v : Pt → Ten E) (p : Port) (T : ℝ) : E :=
  ∫ t in Set.Icc p.time T,
    let x := p.hit (tensor g) t
    dot (v x) (toAccel (g x) (emission (tensor g) p t))

end Kernel

namespace Station

variable {c : Config} (s : Station c)

/-- Lab acceleration corresponding to a given stress. -/
def labFromStress (f : TenF) : TenF :=
  pullTen s.orbit.psi (fun x => toAccel (s.orbit.pull x) (f x))

/-- Unstable coefficient distribution. -/
def back : 𝒲 (Pt → Ten s.U) :=
  packedMoll s.clear (fun f => s.orbit.retU (pullTen s.orbit.psi f))

/-- Retarded reading distribution. -/
def voice (p : Port) : 𝒲 (Pt → Ten ℝ) :=
  packedMoll s.clear (fun f => s.orbit.retReading (pullTen s.orbit.psi f) p)

/-- Adjoint field of an unstable functional. -/
def adjointField (ell₀ : s.U →L[ℝ] ℝ) : 𝒲 TenF :=
  fun x => dual (s.orbit.pull x) (fun i => ell₀ (s.back x i)) (x 0)

/-- Safe terminal cut along a future ray. -/
def Exit (p : Port) (T : ℝ) : Prop :=
  p.2 ≠ 0 ∧ p.time < T ∧
  Ray.Segment s.glass p.time T (Sky.phase s.glass p.1 (ang p.2)) s.clear ∧
  0 < Cyl.gap (s.H .inner) (s.orbit.phi (p.hit s.glass T))

/-- A smooth choice of end time. -/
def finish : Port → ℝ :=
  Classical.epsilon fun t => ∀ p, (∃ T, s.Exit p T) → s.Exit p (t p) ∧ CAt ⊤ t p

/-- Unstable emission kernel. -/
def B (p : Port) : s.U :=
  wlim (rayIntegral s.orbit.pull s.back p (s.finish p))

/-- Retarded transfer kernel. -/
def K (p q : Port) : ℝ :=
  wlim (rayIntegral s.orbit.pull (s.voice q) p (s.finish p))

/-- Stable correction to retarded transfer. -/
def diffuse (p q : Port) : ℝ :=
  s.K p q - s.C q (s.B p)

end Station

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
