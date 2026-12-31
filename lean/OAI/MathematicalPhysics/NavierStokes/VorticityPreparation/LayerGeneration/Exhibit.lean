module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.TierBudgets
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.ChartDefs
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Profiles
public import OAI.Analysis.IncompressibleFlow.Vorticity.PeriodicEvolution
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.Calculus.JetBounds.Derivative
import OAI.Analysis.VectorCalculus.FrechetDerivative

/-!
# Spectral preparation interface

Our version for the application of the preparation/unwinding theorem of
Paper I §39. As in the paper: a *module*, for one chamber, in prescribed
environment. Here we incorporate the frequency preparation, and interface
directly with the needs downstream (e.g. comparing fields after registration,
but not asking for comparison of individual bands).

`Plan.Ready`, at the end of this file, is the main contract:

* We fix the reference motion. Then the client picks carriers.
* We supply the programming design (affine in targets).
* Then, given targets, incident fields, impulses at memory meeting design
  specs, etc., and variations (chords of valid inputs) —
* We will realize the viscous evolution, with an Euler comparison solution
  launched right at the planar profile (or variant, see Echo), and tangents;
  moments controlled throughout; spectral description at the end;
  viscous/Euler comparison after registration.

`Zenith` in Summit packages this as a theorem asserting existence of all this
*including* the reference motion, given the deployment geometry.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration

open Set VortexLayer _root_.MeasureTheory
open scoped FastVector

/-! ## Settings and targets -/

/-- Settings:
* `L`: torus period, also localization for BS kernel.
* `H`: reference velocity.
* `g`, `s`, `f`: switch to graph, begin Euler comparison, endpoint.
* `T`: flat chart over rooms A and B (also bridges).
* `core`: buffered labels for endpoint spectra.
* `A`, `B`: buffered rooms, for target and quiet fiber test.
-/
structure Plan where
  L : ℝ
  H : ℝ → R3 → R3
  g : ℝ
  s : ℝ
  f : ℝ
  T : Chart
  core : Set R3
  A : Set R3
  B : Set R3

abbrev Plan.R (P : Plan) := P.T.R

def Plan.I (P : Plan) := Icc start P.f

def Plan.deep (P : Plan) := Icc P.s P.f

/-- A C¹ depth clock on an interval. -/
structure Clocked (R : ℝ → ℝ) (G : ℝ) (I : Set ℝ) : Prop where
  one (t : ℝ) : t ∈ I → 1 ≤ R t
  smooth : ContDiff ℝ 1 R
  rate (t : ℝ) : t ∈ I → |deriv R t| ≤ G * R t

/-- Price of the chart at the end and depth facts. -/
structure Plan.OK (P : Plan) (p : TierBudgets) : Prop where
  timeline : start ≤ P.g ∧ P.g ≤ P.s ∧ P.s ≤ P.f ∧ P.f ≤ 0.30
  depth : Clocked P.R p.geom (Icc P.g P.f)
  anti : AntitoneOn P.R (Icc P.g P.f)
  at_g : Within p.geom (P.R P.g) p.Rg
  at_s : Within p.geom (P.R P.s) p.Rs
  at_f : Within p.geom (P.R P.f) p.Rf
  chart : ChartBound P.T P.deep (p.tierBudget 111000)
  sub : P.core ⊆ P.T.dom
  size : ∀ t ∈ P.deep, ∀ x ∈ P.T.dom, ‖P.T.F t x‖ ≤ 6 * p.seat
  motion : ∀ t ∈ P.deep, ∀ x ∈ P.T.dom,
    HasDerivWithinAt (fun s => P.T.F s x) (P.H t (P.T.F t x)) P.deep t

/-- Permitted carriers (notation: Λ for the list with probe numbers,
not to be confused with p.Λ, an amplitude ratio). -/
abbrev Palette (p : TierBudgets) (Λ : Carriers) : Prop :=
  CarrierOK Λ p.κ p.P p.rows

open scoped ContDiff in
/-- Conditions on the target envelopes (§39). -/
structure TargetOK (p : TierBudgets) (P : Plan) (Λ : Carriers) (k : ℕ)
    (f : Target) : Prop extends
    Target.Bounds f Λ 2 p.κ p.P (p.Λ ^ (0.5:ℝ)) (high k) p.mixed where
  conj (a : ℝ) : a ∈ Λ.base → ∀ x, f (-a) x = star (f a x)
  per (a : ℝ) : a ∈ Λ.base → Function.Periodic (f a) (P.T.per • ez)
  smooth (a : ℝ) : a ∈ Λ.base → ContDiff ℝ ∞ (f a)
  support (a : ℝ) : a ∈ Λ.base → ∀ x, f a x ≠ 0 →
    x ∈ P.A ∨ (a = 0 ∧ x ∈ P.B)

/-!
## Site memory

Samples record the desired normalized averages over cubes of the impulse lifting
the **whole** vorticity. We require them with some accuracy, plus size bounds
and very small leakage outside. One spectator serves the entire class.
-/

inductive Store
  | data
  | spectator
  deriving DecidableEq

namespace TierBudgets

variable (p : TierBudgets)

def Tb : Store → ℝ
  | .data => p.T
  | .spectator => p.Ts

def hb (b : Store) := p.V ^ (-(2/3):ℝ) * p.Tb b

def pitch (b : Store) := p.hb b * p.Tb b ^ 40

def strength : Store → ℝ
  | .data => p.a * p.h₀ ^ 2
  | .spectator => p.q₀ ^ 2 * p.r / p.Sc₀ / p.Rt₀ ^ 2

def depot : Store → R3
  | .data => 0
  | .spectator => p.storage • unitVec 0

/-- Cubic lattice extending beyond the active region. -/
def lattice (b : Store) : Set R3 :=
  {x | ∀ i, ∃ n : ℤ, x i = p.depot b i - 4 * p.grid + n * p.pitch b}

def sites (b : Store) : Set R3 :=
  p.lattice b ∩ {x | ∀ i, x i - p.depot b i ∈ Ico (-(4 * p.grid)) (4 * p.grid)}

end TierBudgets

def cube (x : R3) (h : ℝ) : Set R3 :=
  {y | ∀ i, y i - x i ∈ Icc (-(h/2)) (h/2)}

/-- Programming instructions. -/
structure Design where
  enabled : Store → Set R3
  sample : Store → Target → R3 → R3

namespace Design

structure Programs (d : Design) (p : TierBudgets) (P : Plan) (Λ : Carriers) (k : ℕ) : Prop where
  sub (b) : d.enabled b ⊆ p.sites b
  affine (b) : ∃ l : Target →ᵃ[ℝ] (R3 → R3), ∀ f, TargetOK p P Λ k f → d.sample b f = l f
  fixed (f g) : d.sample .spectator f = d.sample .spectator g
  bound (b f) : TargetOK p P Λ k f → ∀ x ∈ d.enabled b, ‖d.sample b f x‖ ≤ p.Rf

def inside (d : Design) (p : TierBudgets) : Set R3 :=
  {y | ∃ b, ∃ x ∈ d.enabled b, ∀ i, |y i - x i| < 0.49 * p.pitch b}

/-- Required memory for the preparation module. -/
structure Reads (d : Design) (p : TierBudgets) (L : ℝ) (f : Target) (m : R3 → R3) : Prop where
  size (b : Store) (x : R3) (hx : x ∈ d.enabled b) (y : R3) (hy : y ∈ cube x (p.pitch b)) :
    max ‖m y‖ (p.hb b * ‖curl m y‖) ≤ p.Tb b ^ 130 * p.strength b
  mean (b : Store) (x : R3) (hx : x ∈ d.enabled b) :
    ‖(p.strength b * p.pitch b ^ 3)⁻¹ • (∫ y in cube x (p.pitch b), m y) - d.sample b f x‖ ≤
      p.Tb b ^ (-0.003:ℝ)
  quiet (x) : x ∈ cube 0 L → x ∉ d.inside p →
    max ‖m x‖ ‖curl m x‖ ≤ (p.bond 20000)⁻¹

end Design

/-! ## Inputs (and chords to carry variations) -/

/-- Target, viscosity multiplier deviation, memory impulse, prescribed velocity
perturbation, extra velocity defect. -/
structure Input where
  f : Target
  ζ : ℝ
  m : R3 → R3
  w : ℝ → R3 → R3
  e : ℝ → R3 → R3

def Plan.incUnit (P : Plan) (p : TierBudgets) (t : ℝ) :=
  if t ≤ P.g then p.V⁻¹ * p.T⁻¹ else P.R t ^ (-1.3:ℝ)

namespace Input

/-- External field for the chamber (apart from an extra velocity defect). -/
def ambient (d : Input) (P : Plan) := P.H + d.w

def ν (d : Input) (p : TierBudgets) := p.V ^ (-2:ℝ) * (1 + d.ζ)

/-- Entry conditions, for one chord value. -/
structure OK (d : Input) (p : TierBudgets) (P : Plan) (Λ : Carriers) (k : ℕ)
    (D : Design) : Prop where
  target : TargetOK p P Λ k d.f
  ζ : |d.ζ| ≤ p.V ^ (-0.001:ℝ)
  m_per : IsPer P.L d.m
  m_bound : JetBoundOn (high k) 1 1 d.m univ p.crude
  read : D.Reads p P.L d.f d.m
  w_reg : CxRPer (high k) P.L d.w P.I
  e_reg : CxRPer (high k) P.L d.e P.I
  w_div : ∀ t ∈ P.I, coordDivergence (d.w t) = 0
  e_div : ∀ t ∈ P.I, coordDivergence (d.e t) = 0
  w_jet : ∀ t ∈ P.I, ∀ k, JetBoundOn k 2 p.geom⁻¹ (d.w t) univ (p.P * P.incUnit p t)
  e_jet : ∀ t ∈ P.I, JetBoundOn (high k) 2 p.geom⁻¹ (d.e t) univ (p.P * P.incUnit p t)
  e_local : ∀ t ∈ P.I, JetBoundOn 2 1 1 (d.e t)
    (Metric.closedBall 0 (6 * p.seat)) (Real.exp (-(p.V ^ (0.001:ℝ))))

end Input

/-- Chord (admissibility to be imposed on [-1, 1]). -/
structure Scan where
  base : Input
  tan : Input

def Scan.pt (s : Scan) (x : ℝ) : Input where
  f := s.base.f + x • s.tan.f
  ζ := s.base.ζ + x • s.tan.ζ
  m := s.base.m + x • s.tan.m
  w := s.base.w + x • s.tan.w
  e := s.base.e + x • s.tan.e

def Scan.OK (s : Scan) (p : TierBudgets) (P : Plan) (Λ : Carriers) (k : ℕ) (D : Design) : Prop :=
  ∀ x : ℝ, |x| ≤ 1 → (s.pt x).OK p P Λ k D

/-! ### Alternative Euler inputs -/

/-- Alternative Euler inputs (ignore ζ, m and e). -/
structure EulerData (p : TierBudgets) (P : Plan) (Λ : Carriers) (k : ℕ)
    (d : Input) : Prop where
  target : TargetOK p P Λ k d.f
  reg : CxRPer (high k) P.L d.w P.deep
  div : ∀ t ∈ P.deep, coordDivergence (d.w t) = 0
  jet : ∀ t ∈ P.deep, ∀ m, JetBoundOn m 2 p.geom⁻¹ (d.w t) univ (p.P * P.R t ^ (-1.3:ℝ))

/-- For comparisons used with slightly different launches or prescriptions. -/
structure Echo (p : TierBudgets) (P : Plan) (Λ : Carriers) (k : ℕ)
    (s s' : Scan) (ε : ℝ) : Prop where
  input : ∀ u : ℝ, |u| ≤ 1 → EulerData p P Λ k (s'.pt u)
  min : p.Rs ^ (-1e-16:ℝ) ≤ ε
  max : ε ≤ p.mixed⁻¹
  launch : ∀ u : ℝ, |u| ≤ 1 → ∀ z,
    JetBoundOn 1 1 1 (fun X => (profile Λ (s.pt u).f - profile Λ (s'.pt u).f) (put X z))
      univ (ε ^ 100)
  drift : ∀ u : ℝ, |u| ≤ 1 → ∀ t ∈ P.deep,
    JetBoundOn 2 1 1 ((s.pt u).w t - (s'.pt u).w t) univ
      (ε ^ 100 * P.R t ^ (-1.3:ℝ))

/-! ## The evolutions -/

/-- Viscous trajectory, depending on chord parameter. -/
structure Viscous where
  ω : ℝ → ℝ → R3 → R3

namespace Viscous

def base (C : Viscous) (t : ℝ) := C.ω 0 t

/-- Vorticity differentiated keeping *physical* position fixed. -/
def δ (C : Viscous) (t : ℝ) (x : R3) := deriv (fun u => C.ω u t x) 0
def δ₂ (C : Viscous) (t : ℝ) (x : R3) := iteratedDeriv 2 (fun u => C.ω u t x) 0

structure Good (C : Viscous) (p : TierBudgets) (P : Plan) (k : ℕ) (s : Scan) : Prop where
  joint (u : ℝ) (hu : |u| ≤ 0.75) : ∀ t ∈ P.I, ∀ x,
    JetBoundAt (k+4) 1 1 (fun z : ℝ × R3 => C.ω z.1 t z.2) (u, x) p.loose
  reg (u : ℝ) (hu : |u| ≤ 0.75) : CxPer (↑k+3) P.L (C.ω u) P.I
  vort (u : ℝ) (hu : |u| ≤ 0.75) :
    VorticityEquation (fun _ => (s.pt u).ν p) (induced P.L ((s.pt u).ambient P + (s.pt u).e)
      (C.ω u)) 0 (C.ω u) P.I
  initial (u : ℝ) (hu : |u| ≤ 0.75) : C.ω u start = curl (s.pt u).m
  ω_size : ∀ t ∈ P.I, ∀ x, ‖C.base t x‖ ≤ (p.tierBudget 120000)⁻¹
  u_size : ∀ t ∈ P.I, ∀ x, ‖biotSavart P.L (C.base t) x‖ ≤ 1

/-! Slice prices for physical vorticity derivatives, from a joint jet estimate. -/

namespace Good

private lemma rate {k : ℕ} {f : ℝ × R3 → R3} {z A} (h : JetBoundAt (k+1) 1 1 f z A) :
    JetBoundAt k 1 1 (fun p => deriv (fun t => f (t, p.2)) p.1) z ((k+1:ℝ) * A) := by
  refine ((h.dir one_pos (1, 0)).weaken (by simp)).congr ?_
  filter_upwards [h.smooth.eventually (by simp)] with ⟨t, x⟩ hx
  exact fderiv_left_eq (f := fun t x => f (t, x)) (hx.differentiableAt (by simp)) 1

variable {C : Viscous} {p : TierBudgets} {P : Plan} {k : ℕ} {s : Scan}
    (h : C.Good p P k s)
    {t : ℝ} {j : ℕ}

include h

theorem slope (ht : t ∈ P.I) (hj : j ≤ k) :
    JetBoundOn j 1 1 (C.δ t) univ ((j+1:ℝ) * p.loose) :=
  fun x _ => (rate ((h.joint 0 (by norm_num) _ ht x).order (by omega))).slice_right

theorem curvature (ht : t ∈ P.I) (hj : j ≤ k) :
    JetBoundOn j 1 1 (C.δ₂ t) univ ((j+1:ℝ) * ((↑(j+1:ℕ)+1:ℝ) * p.loose)) := by
  unfold δ₂
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  exact fun x _ => (rate (rate ((h.joint 0 (by norm_num) _ ht x).order (by omega)))).slice_right

end Good
end Viscous

/-!
### Euler comparison

Through the deep leg. The tangent is specified simply by a potential π;
no assertion of differentiability of the Euler solution map in this API.
-/

def Plan.body (P : Plan) (t : ℝ) := P.T.inside P.L t P.core

/-- Exact launch, a push-forward of the planar impulse ψ dz. -/
structure Launches (P : Plan) (ψ : R3 → ℝ) (m : R3 → R3) : Prop where
  set : ∀ x ∉ P.body P.s, m x = 0
  value : ∀ x ∈ P.T.dom,
    transp (fderiv ℝ (P.T.F P.s) x) (m (P.T.F P.s x)) = ψ x • ez

/-- Stability in physical sup norm for passengers. -/
structure Passenger (p : TierBudgets) (P : Plan) (v : ℝ → R3 → R3) : Prop where
  impulse (a g : ℝ → R3 → R3) :
    CxPer 2 P.L a P.deep → Impulses 0 v g a P.deep →
    (∀ x, ‖a P.s x‖ ≤ p.loose⁻¹) →
    (∀ t ∈ P.deep, ∀ x ∉ P.body t, ‖g t x‖ ≤ p.loose⁻¹) →
    (∀ t ∈ P.deep, ∀ x, ‖g t x‖ ≤ P.R t ^ (-2.21:ℝ)) →
    ∀ t ∈ P.deep, ∀ x, ‖a t x‖ ≤ P.R t ^ (-2.20:ℝ)
  vort (a g : ℝ → R3 → R3) :
    CxPer 2 P.L a P.deep → VorticityEquation 0 v g a P.deep →
    (∀ x, ‖a P.s x‖ ≤ 1) →
    (∀ t ∈ P.deep, ∀ x, ‖g t x‖ ≤ 1) →
    ∀ t ∈ P.deep, ∀ x, ‖a t x‖ ≤ p.loose

/-- Euler impulse, tangent potential, longitude correction (for transporting a label). -/
structure Deep where
  m : ℝ → R3 → R3
  π : ℝ → R3 → R3
  ℓ : ℝ → R3 → ℝ

namespace Deep

def ω (E : Deep) (t : ℝ) := curl (E.m t)

def tangent (E : Deep) (t : ℝ) := curl (E.π t)

def v (E : Deep) (P : Plan) (s : Scan) := induced P.L (s.base.ambient P) E.ω

def dv (E : Deep) (P : Plan) (s : Scan) := induced P.L s.tan.w E.tangent

def label (E : Deep) (P : Plan) (t : ℝ) (x : R3) : R3 :=
  x + E.ℓ t (P.T.F t x) • ez

structure Good (E : Deep) (p : TierBudgets) (P : Plan) (Λ : Carriers) (k : ℕ) (s : Scan) : Prop where
  m_reg : CxPer (↑k+3) P.L E.m P.deep
  m_imp : Impulses 0 (E.v P s) 0 E.m P.deep
  launch : Launches P (profile Λ s.base.f) (E.m P.s)
  π_reg : CxPer (↑k+3) P.L E.π P.deep
  π_imp : Impulses 0 (E.v P s) (fun t x => cross (E.dv P s t x) (E.ω t x)) E.π P.deep
  start : Launches P (profile Λ s.tan.f) (E.π P.s)
  support : ∀ t ∈ P.deep, ∀ x ∉ P.body t, E.m t x = 0 ∧ E.π t x = 0
  size : ∀ t ∈ P.deep, ∀ x, ‖E.ω t x‖ ≤ P.R t ^ (-0.999:ℝ)
  m_crude : ∀ t ∈ P.deep, JetBoundOn (k+3) 1 1 (E.m t) univ p.loose
  π_crude : ∀ t ∈ P.deep, JetBoundOn (k+3) 1 1 (E.π t) univ p.loose
  passenger : Passenger p P (E.v P s)
  ℓ_reg : CxPer 2 P.L E.ℓ P.deep
  ℓ_small : ∀ t ∈ P.deep, JetBoundOn 1 1 1 (E.ℓ t) (P.body t) 1
  ℓ_box : ∀ t ∈ P.deep, ∀ x ∈ P.body t, ‖E.ℓ t x‖ ≤ (P.R t ^ 3)⁻¹
  ℓ_start : E.ℓ P.s = 0
  ℓ_transport : ∃ f, Passive 0 (E.v P s) f E.ℓ P.deep ∧
      ∀ t ∈ P.deep, ∀ x ∈ P.core,
      f t (P.T.F t x) =
        - ((fderiv ℝ (P.T.F t) x).inverse ((E.v P s t - P.H t) (P.T.F t x))) 2

end Deep

/-!
## Spectrum ledger at the handoff

Formulated directly for fields needed at registration (through second
derivatives along real input lines as well). We need not relate the
frequency pieces individually, just supply pieces and a physical
comparison.
-/

def cylinder (x : R2) : Set R3 := {y | dist (hor y) x ≤ 1}

def Plan.d (P : Plan) (p : TierBudgets) := (p.V * P.R P.f ^ 2)⁻¹

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Finite waves on all vertical intervals in a cylinder. -/
def Bands (p : TierBudgets) (P : Plan) (Λ : Carriers) (k : ℕ) (A K : ℝ) (u : R3 → F) : Prop :=
  ∀ x, ∃ (ks : Finset R2) (center : R2 → ℝ) (c : WaveTable F),
    (ks.card : ℝ) ≤ p.Rf ∧
    (∀ i ∈ ks, center i ∈ Λ.sums p.rows ∧
      ‖i - !₂[center i, 0]‖ ≤ p.κ ^ (0.990:ℝ)) ∧
    (cylinder x ⊆ P.B → ∀ i ∈ ks, center i = 0) ∧
    (∀ i ∈ ks, Function.Periodic (c i) P.T.per) ∧
    c.Bounds ks (Λ.probe ∘ center) (P.d p) k A K ∧
    DJetOn k (P.d p) (u - c.synth ks) (P.core ∩ cylinder x) p.err

def Sharp (p : TierBudgets) (P : Plan) (Λ : Carriers) (k : ℕ) :=
  Bands (F := F) p P Λ k (p.Λ ^ (0.5:ℝ)) p.reg

/-- Physical field, typically **after** composition with registration.
Its spectrum is assessed after composition with the reference chart. -/
structure Covered (p : TierBudgets) (P : Plan) (Λ : Carriers) (k : ℕ)
    (u : R3 → F) : Prop where
  size : JetBoundOn k 1 p.V⁻¹ u univ p.reg
  spectrum : Sharp p P Λ k (u ∘ P.T.F P.f)

structure Matched (p : TierBudgets) (P : Plan) (Λ : Carriers) (k : ℕ) (ε : ℝ)
    (u v : R3 → F) : Prop where
  visc : Covered p P Λ k u
  euler : Covered p P Λ k v
  close : JetBoundOn k 1 p.V⁻¹ (u - v) univ ε

/-- Looser version of Covered: spectrum only, larger allowances. -/
structure BasicBand (p : TierBudgets) (P : Plan) (Λ : Carriers) (k : ℕ)
    (u : R3 → F) : Prop where
  spectrum : Bands p P Λ k (p.Λ ^ (0.4:ℝ)) p.loose (u ∘ P.T.F P.f)

end

/-- Registrations Γ viscous and Γe Euler; vector field Z to correct Euler tangent;
potential π of the viscous tangent vorticity. -/
structure Ledger where
  Γ : R3 ≃ R3
  Γe : R3 ≃ R3
  Z : R3 → R3
  π : R3 → R3

def inverter (f : R3 → R3) (x : R3) := (fderiv ℝ f x).inverse

/-- Qualifications for a registration map in the whole chamber. -/
structure Registration (p : TierBudgets) (P : Plan) (k : ℕ) (G : R3 ≃ R3) : Prop where
  per : IsPer P.L (fun x => G x - x)
  supp : ∀ x ∈ cube 0 P.L, 6 * p.seat < ‖x‖ → G x = x
  cont : ContDiff ℝ (↑k+1) G
  symm : ContDiff ℝ (↑k+1) G.symm

/-- Spectra (after registration); viscous/Euler comparisons; graph condition
tying Euler registration to Deep.label. -/
structure Ledger.Good (l : Ledger) (p : TierBudgets) (P : Plan) (Λ : Carriers) (k : ℕ)
    (ε : ℝ) (C : Viscous) (E : Deep) : Prop where
  γ : Registration p P k l.Γ
  γe : Registration p P k l.Γe
  graph : ∀ x ∈ P.core, E.label P P.f x ∈ P.T.dom ∧
    l.Γe (P.T.F P.f (E.label P P.f x)) = P.T.F P.f x
  tangent : curl l.π = C.δ P.f
  π_reg : SpatiallyPeriodic (↑k+1) P.L l.π
  Z_reg : SpatiallyPeriodic (↑k+1) P.L l.Z
  Z_supp : ∀ x ∈ cube 0 P.L, 6 * p.seat < ‖x‖ → l.Z x = 0

  position : Matched p P Λ k ε (fun x => l.Γ x - x) (fun x => l.Γe x - x)
  jacobian : Matched p P Λ k ε (fderiv ℝ l.Γ) (fderiv ℝ l.Γe)
  inverse : Matched p P Λ k ε (inverter l.Γ) (inverter l.Γe)

  vorticity : Matched p P Λ k ε (C.base P.f ∘ l.Γ) (E.ω P.f ∘ l.Γe)
  potential : Matched p P Λ k ε (l.π ∘ l.Γ) (E.π P.f ∘ l.Γe)

  position_tan : Covered p P Λ k (l.Z ∘ l.Γe)
  jacobian_tan : Covered p P Λ k (fderiv ℝ l.Z ∘ l.Γe)
  covariant_tan : Covered p P Λ k
    ((E.tangent P.f + lieTwo l.Z (E.ω P.f)) ∘ l.Γe)
  first : BasicBand p P Λ k (C.δ P.f ∘ l.Γ)
  second : BasicBand p P Λ k (C.δ₂ P.f ∘ l.Γ)

  reference : Sharp p P Λ k (P.T.F P.f)
  derivative : Sharp p P Λ k (fderiv ℝ (P.T.F P.f))

/-! ## Weak moments and final contract -/

def MomentSmall (L : ℝ) (w : R3 → R3) (A : ℝ) : Prop :=
  ∀ φ : R3 → R3, IsPer L φ → JetBoundOn 3 1 1 φ univ 1 →
    |∫ x in perBox L, dot (w x) (φ x)| ≤ A

structure EarlyMoments (p : TierBudgets) (P : Plan) (w : ℝ → R3 → R3) : Prop where
  early : ∀ t ∈ Icc start P.g, MomentSmall P.L (w t) (p.V⁻¹ * p.T ^ (-20:ℝ))
  late : ∀ t ∈ Icc P.g P.s, MomentSmall P.L (w t) (p.τ * P.R t ^ (-1.3:ℝ))

structure DeepMoments (P : Plan) (ε : ℝ) (v w : ℝ → R3 → R3) : Prop where
  size : ∀ t ∈ P.deep, MomentSmall P.L (w t) (P.R t ^ (-1.999:ℝ))
  close : ∀ t ∈ P.deep, MomentSmall P.L (v t - w t) (ε * P.R t ^ (-1.3:ℝ))

structure Exhibit where
  C : Viscous
  E : Deep
  l : Ledger

structure Exhibit.Good (x : Exhibit) (p : TierBudgets) (P : Plan) (Λ : Carriers)
    (k : ℕ) (s s' : Scan) (ε : ℝ) : Prop where
  visc : x.C.Good p P k s
  euler : x.E.Good p P Λ k s'
  ledger : x.l.Good p P Λ k ε x.C x.E
  early : EarlyMoments p P x.C.base
  early_tangent : EarlyMoments p P x.C.δ
  deep : DeepMoments P ε x.C.base x.E.ω
  deep_tangent : DeepMoments P ε x.C.δ x.E.tangent

def Design.Supplies (D : Design) (p : TierBudgets) (P : Plan) (Λ : Carriers) (k : ℕ) : Prop :=
  D.Programs p P Λ k ∧
    ∀ (s s' : Scan) ε, s.OK p P Λ k D → Echo p P Λ k s s' ε →
      ∃ x : Exhibit, x.Good p P Λ k s s' ε

/-- Preparation works on this schedule. -/
structure Plan.Ready (P : Plan) (p : TierBudgets) (k : ℕ) : Prop extends P.OK p where
  prepare : ∀ Λ, Palette p Λ → ∃ D : Design, D.Supplies p P Λ k

end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
