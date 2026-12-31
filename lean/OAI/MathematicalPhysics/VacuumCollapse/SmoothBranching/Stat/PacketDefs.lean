module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Freq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierUltraDefs

/-!
# Packets (V.D1.1): definitions

We use the unit torus (see `Micro`). Targets are typically real or complex
arrays of fixed shape, or another fixed finite-dimensional space.

Frequencies `p : Hy ℝ` should be `Scale p` (for `Low`) or `High p` (for
`Packet`). We also support finer frequency ranges via `Packed b`, where
`b ≤ subpow`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra Micro

section

variable {n : ℕ} {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bounds of size `A` with losses in the budget `b`, on jets
normalized to length scale `1/p`. -/
def NiceAt (b : Budget) (p A : Hy ℝ) (f : Hy (X → E)) (x : Hy X) : Prop :=
  AllJetAt b A (fun y => f (x + p⁻¹ • y)) 0

/-- Normalized jet bounds everywhere. -/
def Nice (b : Budget) (p A : Hy ℝ) (f : Hy (X → E)) : Prop :=
  ∀ x : Hy X, NiceAt b p A f x

variable [Freq]

/-- A weak baseline of regularity. -/
def Moderate (f : Hy (X → E)) : Prop :=
  ∀ x : Hy X, AllJetAt poly 1 f x

/-- Varying no faster than frequency `p` (Fourier-independent).
Important: the envelope is common to all orders. -/
def Speed (p : Hy ℝ) (f : Hy (X → E)) : Prop :=
  ∃ A : Hy ℝ, Tame A ∧ Nice subpow p A f

/-- Weak baseline of regularity on the torus. -/
structure TReg (f : Hy (V n → E)) : Prop where
  per : Ev (TPer f)
  mod : Moderate f

/-- Effective Fourier support. Symmetric convention:
in the complex case tests both signs of frequency. -/
def Spect (f : Hy (V n → E)) (k : Hy (Λ n)) : Prop :=
  ∃ L : E →L[ℝ] ℂ, ¬ Tiny ‖analyze (L ∘ f) k‖

/-- Fourier support in a ball of radius `p` up to subpower losses. -/
structure Low (p : Hy ℝ) (f : Hy (V n → E)) : Prop where
  reg : TReg f
  spect ⦃k : Hy (Λ n)⦄ : Spect f k → ‖freq k‖ ≲ₛ p

/-- Fourier support in the `b`-annulus at frequency `p`. -/
structure Packed (b : Budget) (p : Hy ℝ) (f : Hy (V n → E)) : Prop where
  reg : TReg f
  spect ⦃k : Hy (Λ n)⦄ : Spect f k → ‖freq k‖ ≐[b] p

/-- Fourier support in an annulus at frequency `p` up to subpower losses. -/
abbrev Packet (p : Hy ℝ) (f : Hy (V n → E)) : Prop := Packed subpow p f

end

/-!
## Absolute slice costs (V.D1.1)

Wave operators are to have absolute slice cost: on an output time slice,
a representation (up to negligible errors, on packets of the given class)
as a superposition of bounded operators from input slices, with control
on the total cost — crucially, a common representation for a whole family
of inputs. We want closure under composing such operations.

To express and apply such bounds uniformly (for deterministic estimates,
Wick bounds, etc.), we use an *abstract tariff*: a notion of "unit cost"
on families, closed under bounded operators, negligible errors and
convex combinations. Absolute estimates will say that operations respect
**every** tariff.
-/

variable [Freq] {b : Budget} {I X : Hy Type}

/-- Tiny in ℓ². -/
abbrev Dust (f : Family (Arr X)) : Prop :=
  RBall poly.Little 1 f 1

/-- An abstract notion of cost for `I`-indexed families in ℓ². -/
structure Tariff (b : Budget) (I : Hy Type) where
  Accept {X : Hy Type} (f : Family (I → Arr X)) : Prop
  free {X : Hy Type} {f : Family (I → Arr X)} :
    (∀ i : Family I, Dust (f i)) → Accept f
  congr {X : Hy Type} {f g : Family (I → Arr X)} :
    Accept f → Ev (f = g) → Accept g
  map {X Y : Hy Type} {f : Family (I → Arr X)} {T : Family (Op X Y)} :
    Accept f → OBd b 1 1 T 1 → Accept (fun i => T (f i))
  convex {X J : Hy Type} [Testable J] (f : Family (J → I → Arr X))
      (s : Family (Finset J)) (w : Family (J → ℝ))
      (hn : Ev (∀ j ∈ s, 0 ≤ w j)) (hw : Ev (∑ j ∈ s, w j ≤ 1))
      (h : ∀ j : Family J, Ev (j ∈ s) → Accept (f j)) :
    Accept (∑ j ∈ s, w j • f j)

namespace Tariff

variable (t : Tariff b I) {n : ℕ} {ι : Type}

/-- A tariff closed under complex conjugation. -/
def IsReal : Prop :=
  ∀ {X : Hy Type} {f : Family (I → Arr X)}, t.Accept f → t.Accept (star f)

/-- Cost bounded by `A` (nonzero). -/
def Cost (f : Family (I → Arr X)) (A : Hy ℝ) : Prop :=
  Ev (A ≠ 0) ∧ t.Accept (A⁻¹ • f)

/-- Cost for an indexed family of torus fields. -/
def FieldCost (f : Family (I → V n → ι → ℂ)) (A : Hy ℝ) : Prop :=
  t.Cost (fun i => vanalyze (f i)) A

/-- Cost for a spacetime family, uniformly on time slices. -/
def SliceCost (f : Family (I → V (n + 1) → ι → ℂ)) (A : Hy ℝ) : Prop :=
  ∀ s : Hy ℝ, t.FieldCost (fun i x => f i (tx s x)) A

end Tariff

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
