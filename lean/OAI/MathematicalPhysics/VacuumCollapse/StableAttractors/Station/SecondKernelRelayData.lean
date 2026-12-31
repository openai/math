module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.String
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondLineup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff

/-!
# Microlocal kernel API

[V] I. We expose all the distributional properties needed for constructing
the kernels and proving emission identities in the lobby. Both kernels
are treated in a common scalar format: direct voice at a variable receiver,
and scalar components of the unstable output.

See `Trace` for our kernel definitions, `StringData` for chords,
`Relay` for the main theorem `Station.Good.relay`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

@[expose] public section
noncomputable section

open Kernel Veil ER Weak MeasureTheory Filter Topology

variable {c : Source.Config} (s : Station c)

/-- `none` for direct voice. -/
abbrev Listener := Option (s.U →L[ℝ] ℝ)

/-- Local linearized differential piece, as wave coefficients. -/
def strings : Wave.LinearEq IdS := s.orbit.ice.eWave s.orbit.pull

/-- Emitted acceleration density. -/
def beam (p : Port) (t : ℝ) : Ten ℝ :=
  toAccel (s.orbit.pull (p.hit s.glass t)) (emission s.glass p t)

/-- Ray integral with time weight. -/
def tap (v : TenF) (p : Port) (T : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Icc p.time T, w t * (v (p.hit s.glass t) ⬝ᵥ s.beam p t)

namespace Listener

variable {s} (m : s.Listener)

def Allowed (R : ℝ) (q : Port) := m = none → s.Inlet R q

/-- Strict forward (outlet-to-inlet) chronology or strict negative delay.
Only required for direct voice. -/
def Clear (p q : Port) : Prop :=
  m = none → Cyl.Ch (s.G .inner) p.1 q.1 ∨ q.time < p.time

/-- Combined retarded functional (applied to acceleration test). -/
def read (q : Port) (φ : TenF) : ℝ :=
  match m with
  | none => s.orbit.retReading (pullTen s.orbit.psi φ) q
  | some e => e (s.orbit.retU (pullTen s.orbit.psi φ))

/-- Ray source, zero for unstable. -/
def sound (q : Port) (φ : TenF) : ℝ :=
  match m with
  | none => reading s.glass φ q
  | some _ => 0

/-- Direct transfer or unstable emission component. -/
def kernel (p q : Port) : ℝ :=
  match m with
  | none => s.K p q
  | some e => e (s.B p)

/-- The readout functional in distribution form (smooth representative sequence). -/
def field (q : Port) : 𝒲 TenF := packedMoll s.clear (m.read q)

/-- For parametric microlocal statements. The parameter is the receiver `q`
(dummy in unstable case); for uniformity families we also have a dummy index `Unit`. -/
def family : Unit → 𝒲 (Port × Pt → Ten ℝ) := fun _ => fun z => m.field z.1 z.2

end Listener

/-- Actual `voice` is definitionally the field for this listener. -/
abbrev direct : s.Listener := none

/-- Microlocal relay in a lobby. -/
structure Relay (R : ℝ) : Prop where
  finite : FiniteDimensional ℝ s.U
  coeff : COn ⊤ s.strings s.clear
  prin {x} : x ∈ s.clear → (s.strings x).p = Wave.wpOf (s.glass x)
  frozen (φ) {x} : x ∈ s.clear → CAt 2 φ x →
    s.orbit.ice.linF s.orbit.pull φ x = wave s.strings φ x
  beam {p T} : s.Exit p T → ∀ t ∈ Set.Icc p.time T, CAt ⊤ (Function.uncurry s.beam) (p, t)
  beamOpen {p T} : s.Exit p T → ∀ t ∈ Set.Icc p.time T,
    ∀ᶠ z in 𝓝 (p, t), CAt ⊤ (Function.uncurry s.beam) z
  finish {p} : s.Outlet R p → s.Exit p (s.finish p)
  exit_near {p t} : s.Exit p t → ∀ᶠ p' in 𝓝 p, s.Exit p' t
  past {q} : s.Inlet R q → ∀ t ≤ q.time, Ray.Segment s.glass q.time t (s.aim q) s.clear

  -- Parametric validity and identification with actual response functionals.
  pw {m : s.Listener} : PWOn m.family {q | m.Allowed R q} s.clear
  action {m : s.Listener} : ParamAction {q | m.Allowed R q} s.clear (fun _ : Unit => m.read)
  tends {m : s.Listener} {q φ} : m.Allowed R q → Test s.clear φ →
    Tendsto (Weak.seq (∫ x, m.field q x ⬝ᵥ φ x)) atTop (𝓝 (m.read q φ))

  -- The transposed wave equation has only a ray source (direct case) and smooth
  -- terms away from the lobby (both cases).
  transpose (m : s.Listener) :
    ∃ f : Port → TenF,
      COn ⊤ (Function.uncurry f) ({q | m.Allowed R q} ×ˢ s.clear) ∧
      ∀ q, m.Allowed R q →
        (∀ x ∈ Cyl.tube R, f q x = 0) ∧
        ∀ φ, Test s.clear φ →
          m.read q (wave s.strings φ) = m.sound q φ + ∫ x, f q x ⬝ᵥ φ x
  wave_test {φ} : Test s.clear φ → Test s.clear (wave s.strings φ)
  -- Strong support properties (eventual exact zeros locally).
  zero {m : s.Listener} {q x} : m.Allowed R q → x ∈ s.clear →
    (0 < s.airGap x ∨ m = none ∧ q.time < x 0) →
    ∀ᶠ z : Pt × ℕ in 𝓝 x ×ˢ atTop, Weak.seq (m.field q z.1) z.2 = 0

  -- Front control and consequences for integration on emitting rays.
  front {q x ξ} : s.Inlet R q → x ∈ s.clear →
    PWF s.direct.family q x ξ → ChordFront s.glass s.clear q x ξ
  start {m : s.Listener} {p q} : m.Allowed R q → s.Outlet R p → m.Clear p q →
    ∀ ξ, ¬ PWF m.family q p.1 ξ
  /-- Only actual contact with a ray conormal can obstruct
  transversal restriction from an outlet. -/
  obstruction {m : s.Listener} {p q T} : m.Allowed R q → s.Outlet R p → m.Clear p q →
    s.Exit p T → ∀ t ∈ Set.Icc p.time T, ∀ ξ, PWF m.family q (p.hit s.glass t) ξ →
      ξ ⬝ᵥ p.l s.glass t = 0 →
      m = none ∧ t < q.time ∧ s.Contact p q ∧ p.hit s.glass t = q.hit s.glass t ∧
        ξ ⬝ᵥ q.l s.glass t = 0
  /-- Weighted ray integral is regular provided we cut out all possible obstructions. -/
  tap_regular {m : s.Listener} {p q T} : m.Allowed R q → s.Outlet R p → m.Clear p q →
    s.Exit p T → ∀ w : (Port × Port) × ℝ → ℝ,
    (∀ t ∈ Set.Icc p.time T, ∀ᶠ z in 𝓝 ((p, q), t), CAt ⊤ w z) →
    (m = none → s.Contact p q →
      ∀ t ∈ Set.Icc p.time T, t < q.time → p.hit s.glass t = q.hit s.glass t →
        w =ᶠ[𝓝 ((p, q), t)] 0) →
    Regular (fun _ : Unit => fun z => s.tap (m.field z.2) z.1 T (fun t => w (z, t))) (p, q)
  /-- The unweighted limit recovers the kernel (used in the no-contact case). -/
  tap_kernel {m : s.Listener} {p q T} : m.Allowed R q → s.Outlet R p → m.Clear p q →
    s.Exit p T → (m = none → ¬s.Contact p q) →
    wlim (s.tap (m.field q) p T 1) = m.kernel p q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
