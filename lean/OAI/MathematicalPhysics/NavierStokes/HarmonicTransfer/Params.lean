module

public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Exponents
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField

section
variable [Scale]

/-! ## Waves -/

/-- Base; emission time scale. -/
abbrev emissionTimescale : 𝓡 := cpowN Ex.T

/-- Fast wavenumber scale. -/
abbrev K : 𝓡 := cpowN Ex.K

/-- Mass scale of a speed band. -/
abbrev hM : 𝓡 := cpowN Ex.hM

/-- Pressure amplitude scale. Beat balance: `T * A ^ 2 = K`. -/
abbrev A : 𝓡 := cpowN Ex.A

/-- Relative density response scale: `A * K ^ 2`. -/
abbrev eps : 𝓡 := cpowN Ex.eps

/-- Small denominator for pressure mismatch. -/
abbrev delta : 𝓡 := cpowN Ex.delta

/-- Intermediate scale for separating lines (phase speed differences around `D/K`). -/
abbrev D : 𝓡 := cpowN Ex.D

/-- Large intensity; e.g., use primary amplitudes on the scale `A √J`. -/
abbrev J : 𝓡 := cpowN Ex.J

/-- Plate wavenumber. -/
abbrev kd : 𝓡 := cpowN Ex.kd

/-- Plate width. -/
abbrev L : 𝓡 := cpowN Ex.L

/-- Plate scale; we normalize to frame speed `U = Bd/T` rather than scale `Bd/(kd*T)`. -/
abbrev Bd : 𝓡 := cpowN Ex.Bd

/-- Plate amplitude reference `√(Bd/T)` (allow powers of `kd`). -/
abbrev Ad : 𝓡 := cpowN Ex.Ad

/-- Moving-frame speed; the boost to velocity is in the *positive* axial direction. -/
abbrev U : 𝓡 := cpowN Ex.U

/-- Width (cap taper). In contrast with A19.1 we can fix it before cap order. -/
abbrev W : 𝓡 := cpowN Ex.W

/-! ## Envelopes -/

/-- Binding length. -/
abbrev X : 𝓡 := cpowN Ex.X

/-- Minimum length for narrow envelopes. -/
abbrev C : 𝓡 := cpowN Ex.C

/-- Tiny power for auxiliary bands (speed localization via detuning `≤ 1/Y` in norm). -/
abbrev Y : 𝓡 := cpowN Ex.Y

/-- Axial rate limit `1/C` for narrow envelopes. -/
abbrev rho : 𝓡 := cpowN Ex.rho

/-- Narrow time rate (a little faster than `1/T`). -/
abbrev sig : 𝓡 := cpowN Ex.sig

/-- Wide time rate (A7.2 Ω, not a side clock). -/
abbrev Om : 𝓡 := cpowN Ex.Om

/-- Width (e.g., limiting grating visibility to scale `Bf/K`). -/
abbrev Bf : 𝓡 := cpowN Ex.Bf

/-- Width (e.g., for packet localization). -/
abbrev B : 𝓡 := cpowN Ex.B

/-- Width (e.g., beginning of wake); A7.2 `B_*`. -/
abbrev Bs : 𝓡 := cpowN Ex.Bs

/-- Larger width (e.g., for the screen in a solve). -/
abbrev Bc : 𝓡 := cpowN Ex.Bc

/-! ## More scales -/

/-- Large scale in release estimates. -/
abbrev H : 𝓡 := cpowN Ex.H

/-- Fast-stream stiffness parameter `H^4`. -/
abbrev S : 𝓡 := cpowN Ex.S

/-- Time scale of strong stiffness in the approach to focus. -/
abbrev Qcut : 𝓡 := cpowN Ex.Qcut

/-- Longer time scale; for cutting off a stiffness profile. -/
abbrev s1 : 𝓡 := cpowN Ex.s1

/-- Speed scale of fast streams. -/
abbrev P : 𝓡 := cpowN Ex.P

/-- Length for main streams. -/
abbrev L0 : 𝓡 := cpowN Ex.L0

/-- Very small cell pitch scale. -/
abbrev eta : 𝓡 := cpowN Ex.eta

/-! ## Slot scaling -/

/-- Zoom ratio (our `n`). -/
abbrev Nscl := cpowN Ex.N

/-- Power with respect to `n`. -/
abbrev ns (x : ℝ) := cpowN (Ex.N * x)

/-- Norm of power with respect to `n`. -/
abbrev scalePowerNorm (x : ℝ) := Real.exp (Ex.N * x)

variable [Params]

/-- Aperture radius; normalizing radius of the regular jet. -/
abbrev Rc := cpowN Ex.Rc

end

/-! ## Choosing scales for the construction -/

class FarApart [p : Params] : Prop extends Separated p

theorem FarApart.step : WStep () (: FarApart) := by
  filter_upwards [eventually_isSeparated] with p hp
  intro
  exact ⟨⟩

theorem Capacity.portStep : WStep () (Capacity : Capacity.PortLaw) := by
  filter_upwards with p
  intro
  let c : Capacity := ⟨Ex.port, Ex.cap⟩
  exact ⟨c, rfl, le_rfl⟩

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
