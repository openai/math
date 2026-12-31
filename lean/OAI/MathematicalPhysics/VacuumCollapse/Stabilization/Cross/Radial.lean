module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Stencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc.Symbol
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polarization
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Cubic crossing symbol on a successful stencil: interface and ray integrals

`M` is the principal *source* at a resonant triple of geometric optics inputs
in the acceleration-form reduced Einstein equation. Thus it uses **minus**
Taylor coefficients of the residual, on jets with differential multiplier
`iξ`, keeping terms of total derivative degree two. Inputs include pairwise
off-shell corrections (also computed by the same recursion). `m` pairs the
result with a fourth amplitude, whose ray meets the others with total phase
stationary. Here `ξ` includes the **signs**; amplitudes are complex and not
conjugated in these definitions.

For every local metric and every realization of our stencil, the frequencies
are in crossing configuration; on Lorenz amplitudes the output is Lorenz and
this pairing is **the same no matter which triple** is used. It depends only
on polarizations modulo pure gauge, and can be nonzero. This is the algebraic
means to read a combination of four line integrals with a common coefficient.

The proof will reuse the four-wave calculation (`Cc.Stress`): reciprocity by
stress conservation, nonvanishing near a pole, covariance via real-mask
solutions.

See Cross.Crossing for existence of a successful stencil and the
transpose interaction symbol, Cross.Local for quantitative stability near
a reference crossing, and Cross.PairProfile for testing a returned beam.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open SmoothBranching.Cc SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Branching.EAlg.Reduced Stabilization.Branching.Stab.Laser
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "H" => Ten ℂ

/-- Bilinear TT pairing (half of `pairTT`). -/
def ttPair (u : G) (x y : H) : ℂ :=
  x ⬝ᵥ cmul (tt u) y

/-- Cubic crossing symbol: output at the triple complementary to `i`. -/
def M (u : G) (ξ : Fin 4 → X) (A : Fin 4 → H) (i : Fin 4) : H :=
  output (topTable Reduced.form u) ξ (charDen (psym u) ξ) (Finset.univ.erase i) A

def m (u : G) (ξ : Fin 4 → X) (A : Fin 4 → H) : ℂ :=
  ttPair u (A 0) (M u ξ A 0)

/-- Quadratic symbol for the transpose interaction at opposite frequencies,
in **source** sign. Contracts against input `h` by bilinearity. -/
def Bsource (u : G) (ζ : X) (A Z : H) : H :=
  fun j => Z ⬝ᵥ binary (topTable Reduced.form u) ζ (-ζ) A (Pi.single j 1)

/-- Lorenz inputs. -/
def OneWay (u : G) (ξ : Fin 4 → X) (A : Fin 4 → H) : Prop :=
  ∀ i, lorOK u (ξ i) (A i)

/-- Also consider all sign changes (when inputs contain conjugate pairs). -/
def twist (ε : Fin 4 → Bool) (ξ : Fin 4 → X) (i : Fin 4) : X :=
  if ε i then ξ i else -ξ i

structure Law (u : G) (ξ : Fin 4 → X) : Prop where
  good : Good u
  ne (i) : ξ i ≠ 0
  null (i) : quadChar (body u) (ξ i) = 0
  pair {i j} : i ≠ j → bil (psym u) (ξ i) (ξ j) ≠ 0
  pair_nonchar (ε) {S : Finset (Fin 4)} : S.card = 2 →
    charDen (psym u) (twist ε ξ) S ≠ 0
  freq_ne (ε : Fin 4 → Bool) {S : Finset (Fin 4)} : S.Nonempty →
    ¬ (S = Finset.univ ∧ ∀ i, ε i = ε 0) → freq (twist ε ξ) S ≠ 0
  lorenz {A} : OneWay u ξ A → OneWay u ξ (M u ξ A)
  reciprocity {A} : OneWay u ξ A → ∀ i, ttPair u (A i) (M u ξ A i) = m u ξ A
  gauge {A A'} : OneWay u ξ A → OneWay u ξ A' →
    (∀ i, ∃ v, A' i = A i + cmul (sJ u (ξ i)) v) → m u ξ A' = m u ξ A
  onto (z : ℂ) : ∃ A, OneWay u ξ A ∧ m u ξ A = z

def Success (s : Stencil) : Prop :=
  ∀ ⦃u ξ⦄, Good u → s.IsValid (decode u) ξ → Law u ξ

section
open Finset

theorem triple_slot (u ξ i) :
    SlotLinear ℂ (univ \ {i}) (fun A => M u ξ A i) := by
  rw [sdiff_singleton_eq_erase]
  exact output_slotLinear (topTable Reduced.form u) ξ (charDen (psym u) ξ)

theorem m_slot (u ξ) : SlotLinear ℂ univ (m u ξ) :=
  (triple_slot u ξ 0).paired
    ((dotProductBilin ℂ ℂ).compl₂ (cmul (tt u)).toLinearMap)

theorem m_smul (u ξ) (c : Fin 4 → ℂ) (A : Fin 4 → H) :
    m u ξ (fun i => c i • A i) = (∏ i, c i) * m u ξ A :=
  (m_slot u ξ).bundled.map_smul_univ c A
end

open SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom in
/-- Algebraic law and quantitative nondegeneracies used by the WKB calculation. -/
structure StrongLaw [Zoom] (u : Hy (Ten ℝ)) (ξ : Hy (Fin 4 → X)) : Prop where
  law : Ev (Law u ξ)
  balance : Ev (∑ i, ξ i = 0)
  pair (ε : Fin 4 → Bool) {S : Finset (Fin 4)} : S.card = 2 →
    charDen (psym u) (twist ε ξ) S ≐[subp] 1
  velocity {i j : Fin 4} : i ≠ j →
    ‖rayVel (body u) (ξ i) - rayVel (body u) (ξ j)‖ ≐[subp] 1
  nonstationary (ε : Fin 4 → Bool) {S : Finset (Fin 4)} : S.Nonempty →
    ¬ (S = Finset.univ ∧ ∀ i, ε i = ε 0) →
    ‖freq (twist ε ξ) S‖ ≐[subp] 1

/-! ## The two ray integrals in the quartic test -/

open Stabilization.Beam

/-- Here `ζ` is a signed covector, `z` tests a source in acceleration
normalization, and `τ` is time elapsed since the event. -/
def readout (u : Ten ℝ) (ζ : V 4) (z : Ten ℝ) (τ : ℝ) : ℝ :=
  (z ⬝ᵥ emit u ζ) / (2 * (psym u *ᵥ ζ) 0 * (flux u * Real.exp τ)^2)

/-- Readout along the outgoing ray. -/
def radialZ (b : BackgroundE) (l : Lane) (Z : V 4 → Ten ℝ) (stop : ℝ) : ℝ :=
  ∫ t in l.event..stop,
    readout (b.u (l.z t)) (l.ξ t) (Z (l.z t)) (t - l.event)

/-- Change of phase along the incoming ray. -/
def radialY (b : BackgroundE) (l : Lane) (Δ : V 4 → Mat 4 4) : ℝ :=
  ∫ t in l.gate₂..l.event, b.Y l Δ t

/-- Leading forcing in the returned beam equation. -/
def forcing (b : BackgroundE) (l : Lane) (a : ℝ → Ten ℂ) (Z : V 4 → Ten ℝ)
    (t : ℝ) : Ten ℂ :=
  Bsource (b.u (l.z t)) (l.ξ t) (a t) (Stab.Laser.cVec (Z (l.z t)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross
