module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc.Mix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc.Pattern
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Reduced
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cc

/-!
# Soft graviton calculation: result

Here is the interface for Cc4 (Cc4.1, Cc4.2). This is the
algebraic part of constructing quartic gates in vacuum:
the four-wave symbol and its nonvanishing in the designed
configurations. It does not include error estimates or
application to actual waves.

* The inputs are four signed metric waves. The signs are
  `Hb.sign` (`++--`). Amplitudes are complex; at negative
  signs the input amplitude should *already* be conjugated.
* `Cc.kernel` is the mixed Fourier calculation directly
  in the variables of the reduced equation, using the
  nonlinear Taylor coefficients of the negative residual
  as sources. Thus its result is also in source normalization
  (for the acceleration-form equation).
* Its two uses are ordinary (logic) and soft residue
  (write). In the latter there is a zero total phase and
  an additional covector, the first-order mismatch at the
  soft pole.
* The denominator choice `Cc.denom` is important. At
  pairs and (for logic) triples it uses the principal
  symbol at the summed signed covector; at write triples
  it uses instead the pole denominator from soft deformation.
  The write kernel also selects the terms involving a triple.

The result `SymbolAPI.bank` gives a bank of phase patterns,
one for logic and one per axis of red (write) transverse trace-free
coordinates. They are kinematically `Bank.Good` and also `Strong`.

## Using strength

Below `GateLaw` is the actual conclusion at a gate.
`ξ` are the (unsigned) covectors, with input indices `some i`
and output index `none`; `e` are screens. To use `Strong`,
take a physical context as specified there:

* `ξ` and `e` from the pattern and a Minkowski frame `F`
  (scaled by `b`) at a good background `u`. Use the body
  metric, not including any conformal factor from decoding,
  in `FrameUse`. (For instance, if the frame normalizes the
  conformally scaled metric, `b` reflects the scale difference.)
* A real `r ≠ 0`, making the write mismatch `r • ξ none`.
  In logic mode this `r` is a dummy.
* Any jet and parameters at this background, to compute
  `Cc.taylor`.

Then the kernel denominators at sizes 2–3 are nonzero and
it satisfies `GateLaw` with coefficient

    λ / (b² (-g⁰⁰))                  logic
    λ / (b² (-g⁰⁰)) / r              write

where `λ` is fixed and nonzero for the pattern and `g`
is the body metric. If using a scaled output covector
(e.g., transfer), note that `Strong` uses it here **without**
that scaling; the screen may stay the same, and a Lorenz
condition there is also unaffected by nonzero rescaling.

All this uses the actual signed spikes on the input side:
kernels are multilinear in the signed amplitudes. The TT
coordinates are in real-axes convention complexified; to
read circular coordinates apply `helMatrix`. `GateLaw`
computes the positive component at logic output; it computes
both coordinates at write output, which is along the
prescribed axis in real-axes convention.

`SymbolAPI` also has two form-of-equation facts needed
for the symbol calculus: in jet coordinates, coefficients
of total derivative count above two vanish, and those of
count exactly two depend only on background.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Cc

open Branching.EAlg SmoothBranching.EAlg EAlg.Reduced SmoothBranching.WJ
open scoped Matrix
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-- Complex amplitudes are in reduced variables.
`sC` includes the `lift` to physical metric variation
(with conformal scale stripped). -/
def Lorenz (u : Ten ℝ) (ζ : V 4) (v : Ten ℂ) : Prop :=
  (sC u ζ).map Complex.ofReal *ᵥ v = 0

/-- TT reading of a reduced amplitude. -/
def readTT (u : Ten ℝ) (e : Fin 2 → V 4) (v : Ten ℂ) : Fin 2 → ℂ :=
  (screen e * lift u).map Complex.ofReal *ᵥ v

/-- Desired TT coordinate on input `i`: positive helicity
at a `+` input and conjugate polarization at a `-` input. -/
def spinIn (i : Fin 4) (s : ℂ) : Fin 2 → ℂ :=
  ![s, Complex.I * (Hb.sign i : ℂ) * s]

def signedInputs (ξ : Option (Fin 4) → V 4) (i : Fin 4) : V 4 :=
  Hb.sign i • ξ (some i)

/-- Algebraic conclusion for kernel `K` on a design gate,
with coefficient `c`. Includes Lorenz propagation even
without the TT input condition. -/
structure GateLaw (axis : Option (Fin 2))
    (u : Ten ℝ) (ξ : Option (Fin 4) → V 4) (e : Option (Fin 4) → Fin 2 → V 4)
    (K : (Fin 4 → Ten ℂ) → Ten ℂ) (c : ℂ) : Prop where
  lorenz (h : Fin 4 → Ten ℂ) : (∀ i, Lorenz u (ξ (some i)) (h i)) →
    Lorenz u (ξ none) (K h)
  logic : axis = none → ∀ (h : Fin 4 → Ten ℂ) (s : Fin 4 → ℂ),
    (∀ i, Lorenz u (ξ (some i)) (h i)) →
    (∀ i, readTT u (e (some i)) (h i) = spinIn i (s i)) →
    (helMatrix *ᵥ readTT u (e none) (K h)) 0 = c * ∏ i, s i
  write (a : Fin 2) : axis = some a → ∀ (h : Fin 4 → Ten ℂ) (s : Fin 4 → ℂ),
    (∀ i, Lorenz u (ξ (some i)) (h i)) →
    (∀ i, readTT u (e (some i)) (h i) = spinIn i (s i)) →
    readTT u (e none) (K h) = Pi.single a (c * ∏ i, s i)

/-- Context for using a pattern. The screen vectors may be
adjusted along the null direction; e.g., to make them spatial
in a given slicing. -/
structure FrameUse (P : Pattern) (u : Ten ℝ) (b : ℝ) (F : Mat 4 4)
    (ξ : Option (Fin 4) → V 4) (e : Option (Fin 4) → Fin 2 → V 4) : Prop where
  good : Reduced.Good u
  pos : 0 < b
  gram : Fᵀ * mat (body u) * F = b ^ 2 • eta 4
  phase (i) : ξ i = (F⁻¹)ᵀ *ᵥ P.phase i
  scr (i j) : ∃ t : ℝ, e i j =
    b⁻¹ • (F *ᵥ P.scr i j) + t • ((mat (body u))⁻¹ *ᵥ ξ i)

/-- Uniform law, at coefficient `lam` before frame and
mismatch scaling. -/
def Effective (P : Pattern) (axis : Option (Fin 2)) (lam : ℂ) : Prop :=
  ∀ (u : Ten ℝ) (b : ℝ) (F : Mat 4 4)
    (ξ : Option (Fin 4) → V 4) (e : Option (Fin 4) → Fin 2 → V 4),
    FrameUse P u b F ξ e →
    ∀ (r : ℝ), r ≠ 0 →
    let k := signedInputs ξ
    let d := denom (psym u) k axis.isSome (r • ξ none)
    let c := lam / Complex.ofReal (b ^ 2 * Reduced.den u)
    (∀ S : Finset (Fin 4), 2 ≤ S.card → S.card ≤ 3 → d S ≠ 0) ∧
    ∀ z : Reduced.Param × Jet2 (Ten ℝ), z.2.1.1 = u →
      GateLaw axis u ξ e
        (kernel (taylor Reduced.form z) k d axis.isSome)
        (if axis.isSome then c / Complex.ofReal r else c)

def Strong (P : Pattern) (axis : Option (Fin 2)) : Prop :=
  ∃ lam : ℂ, lam ≠ 0 ∧ Effective P axis lam

class SymbolAPI : Prop where
  bank : ∃ B : Bank, B.Good ∧ ∀ axis, Strong (B axis) axis
  taylor_high {z : Reduced.Param × Jet2 (Ten ℝ)} (h : Reduced.Good z.2.1.1)
    {n : ℕ} {i : Fin n → JetIx SymIx} (hi : 2 < jetDegree i) :
    taylor Reduced.form z n i = 0
  taylor_two {z z' : Reduced.Param × Jet2 (Ten ℝ)} (h : Reduced.Good z.2.1.1)
    (he : z.2.1.1 = z'.2.1.1)
    {n : ℕ} {i : Fin n → JetIx SymIx} (hi : jetDegree i = 2) :
    taylor Reduced.form z n i = taylor Reduced.form z' n i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cc
