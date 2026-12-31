module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysDefs

/-!
# Covariance transport hypotheses

This is the symbol side of Rf2.5, for the Rf system. A spectrum
gives a desired covariance symbol, split into its two wave-polarized
parts. We ask that:

* its mean quadratic stress, at principal-symbol level,
  balance the source very accurately;
* it have sharp rapid symbol estimates and live on the respective
  wave spaces;
* at subprincipal order, the diagonal wave blocks of the covariance
  evolution have zero defect (a transport law).

We work with the *actual* frequency ξ (`2πk` for Fourier mode `k`).
No lower support condition of the form |ξ| ≥ c N is needed here;
we use vanishing at low frequency plus rapid weights both ways.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open scoped Extensions.Matrix

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Symbols for the two signs. -/
abbrev Spectrum (I : Type) := Bool → ℝ → MSym 3 I I

variable {I : Type} {X : Indices}

/-- The desired covariance symbol. -/
def qsum (q : Spectrum I) (t : ℝ) : MSym 3 I I :=
  ∑ i, q i t

variable [Fintype I]

namespace Sys

variable (s : Sys I X)

/-- Frozen principal quadratic vertex (before applying the order-zero
output operator), symmetrized and applied to the covariance symbol.
The frequencies at the inputs are ξ and −ξ. -/
def frozenPair (t : ℝ) (q : MSym 3 I I) (z : PS 3) : Arr X.V₀ :=
  ∑ i, ∑ j, q z i j • (2 : ℂ)⁻¹ •
    (s.frozen₀ t z.1 z.2 (-z.2) (unit i) (unit j) +
      s.frozen₀ t z.1 (-z.2) z.2 (unit j) (unit i))

/-- Mean principal stress. -/
def principalStress (N t : ℝ) (q : MSym 3 I I) : FSeq 3 I :=
  s.V₀.op t (vanalyze (fiberMean N (s.frozenPair t q)))

/-- Covariance transport defect.

We use **left** quantization. G denotes the principal symbol; h the
next term, also taken in left quantization. In the paired equation
`∂ₜC = HC + CH*`, principal order asks for
`G q + q Gᴴ = 0`. At the next order:

* Left composition with `G` generates `G_ξ q_x / i`.
* Right composition with `Gᴴ` generates `q_ξ (Gᴴ)_x / i`.
* Converting the adjoint to left quantization also generates a term
  `q (Gᴴ)_ξx / i`.
-/
def covDefect (h q : ℝ → MSym 3 I I) (t : ℝ) : MSym 3 I I :=
  let G := s.G t 0
  let A : MSym 3 I I := fun z => (G z)ᴴ
  fun z => deriv (fun u => q u z) t - h t z * q t z - q t z * (h t z)ᴴ -
    Complex.I⁻¹ • ∑ i,
      (pξ i G z * px i (q t) z +
        pξ i (q t) z * px i A z +
        q t z * px i (pξ i A) z)

attribute [irreducible] frozenPair principalStress covDefect

end Sys

/-- Expansion and transport assumptions for a given order-zero
homogeneous correction to the generator symbol. -/
structure Transport (s : Hy (Sys I X)) (q : Hy (ℝ → MSym 3 I I))
    (h : Hy (ℝ → MSym 3 I I)) : Prop where
  reg : HomGood 0 h
  expansion (t : Hy ℝ) (ht : Ev (t ∈ Set.Icc (0 : ℝ) 1)) :
    StdOp sharp (-1) (s.H t - qt 0 (homCut (s.G t 0 + h t)))
  projected : Ev (∀ i t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ z, z.2 ≠ 0 →
    s.wave i t 0 z * s.covDefect h q t z * (s.wave i t 0 z)ᴴ = 0)

variable [Freq]

local notation "N" => Freq.N

/-- Rapid time-dependent symbol (all times). Jets in t and zoomed
phase space have sharp decay in the distance to frequency scale N,
besides the ordinary symbol weight. -/
structure TRapidSym {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℝ) (a : Hy (ℝ → PS 3 → E)) : Prop where
  per : Ev (∀ t ξ, TPer fun x => a t (x, ξ))
  jet (t : Hy ℝ) (z : Hy (PS 3)) (d : ℝ) :
    AllJetAt sharp (brk z.2 ^ m * (brk z.2 / N) ^ d)
      (fun h : ℝ × PS 3 => a h.1 (symZoom 1 0 z h.2)) (t, 0)

/-- Modeled covariance for a system: two rapid symbols meeting
wave, transport and mean stress specifications. -/
structure TorusModel (s : Hy (Sys I X)) (q : Hy (Spectrum I)) : Prop where
  rapid (i : Bool) : TRapidSym 0 (q i)
  low : Ev (∀ i t z, eucl z.2 ≤ 3 → q i t z = 0)
  wave : Ev (∀ i t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ z, z.2 ≠ 0 →
    s.wave i t 0 z * q i t z * (s.wave i t 0 z)ᴴ = q i t z)
  transport : ∃ h : Hy (ℝ → MSym 3 I I), Transport s (qsum q) h
  mean (t : Hy ℝ) (ht : Ev (t ∈ Set.Icc (0 : ℝ) 1)) :
    OBall sharp (vsob 1) (s.d t + s.principalStress N t (qsum q t)) N⁻¹

/-- Like `Engine`, for hypotheses on spectra in modeled pair evolutions. -/
class Spectral where
  model {I : Type} {X : Indices} [Fintype I] [Freq]
    (s : Hy (Sys I X)) (q : Hy (Spectrum I)) : Prop

@[reducible, instance low] def torusSpectral : Spectral := ⟨TorusModel⟩

abbrev Model [Spectral] (s : Hy (Sys I X)) (q : Hy (Spectrum I)) : Prop :=
  Spectral.model s q

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance low] SmoothBranching.Stat.Rf.torusSpectral

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
