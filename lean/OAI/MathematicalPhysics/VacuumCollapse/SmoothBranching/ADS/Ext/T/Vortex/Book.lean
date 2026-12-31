module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Packet

/-!
# Vortex profile inverse interface

See ADS, the torus pair in `ttorus`, in particular "The angular Hessian
and the profile inverse". This is a contract for use by
the gravitational-wave solver. All normalizations are at model radius
one and model frequencies `Round.kap`. In the application we rescale
to the well strengths at the different centers. Inverse claims need
only cover fixed harmonics; no uniformity of prices in the
Schwartz/real bounds is required, just a common exponent loss.

* `Rapid` uses the **total** wave on the plane. Thus a positive
  fundamental looks like exp(i ℓ arg) times a slower amplitude.
* The scalar inverse resolves higher harmonics, and (modulo the unit
  state line) the orthogonal polarization.
* The pair inverse couples the two positive fundamentals and varies
  the two eigenvalues. We provide mass right hand sides but don't
  require any slice conditions. Indeed the iteration can fix slices
  implicitly just using these maps. There are phase and translation
  obstructions; here translation obstructions use the first hand only.
* Both inverses are linear over K on the relevant domains.
* Both inverses have a reality condition (reversal) on their output
  given the corresponding one on their input.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ComplexConjugate

variable [Request] [Design] [Block]

abbrev Wave := KV 2 → KC
abbrev Pair := Hand → Wave

def Reversible (f : Wave) : Prop :=
  ∀ Z, f (Ell.Mer.swap Z) = conj (f Z)

def V (f : Pair) (i : Hand) : KV 2 → K :=
  Soft.field (fun Z => KC.normSq (f i.rev Z))

def cross (f g : Wave) (Z : KV 2) : K :=
  2 * KC.re (conj (f Z) * g Z)

variable [Radii.Spec]

/-- Twisted ring class for positive harmonic m in hand i. -/
structure Rapid (i : Hand) (m : ℕ) (f : Wave) : Prop where
  lifts : Lifts f
  ring (Z) : f Z ≠ 0 → Luma.Ring Z
  core : Luma.SmoothCore (fun Z => KC.wave (-(m : K) * Luma.turn Round.wind Z i) * f Z)

section
variable (f : Pair) (E : Hand → K)

def op (i : Hand) (m : ℕ) (g : Wave) (Z : KV 2) : KC :=
  (-(2 * ((m : K) * Round.kap i) ^ 2)⁻¹) • Soft.lap2 g Z +
    (V f i Z - E i) • g Z

structure Model : Prop where
  rapid (i) : Rapid i 1 (f i)
  rev (i) : Reversible (f i)
  price : Price (-τVal) f
  eigen (i) : op f E i 1 (f i) = 0
  mass (i) : (∫ᶻ Z, KC.normSq (f i Z)) = 1
  level : Price 0 E

structure IsScalarInv (i : Hand) (m : ℕ) (T : Wave → Wave) : Prop where
  rapid {b} : Rapid i m b → Rapid i m (T b)
  rev {b} : Rapid i m b → Reversible b → Reversible (T b)
  price {p : ℝ} {b} : Rapid i m b → Price p b → Price (p - s 260) (T b)
  linear {b c} : Rapid i m b → Rapid i m c → ∀ a : K, T (a • b + c) = a • T b + T c
  solves {b} : Rapid i m b →
    ∃ α : KC, op f E i m (T b) = b + (if m = 1 then α • f i else 0)

/-- The scalar entries are eigenvalue variations in the solution,
mass variations on the right hand side. -/
abbrev Tandem := Pair × (Hand → K)

def lin (x : Tandem) : Tandem :=
  (fun i Z => op f E i 1 (x.1 i) Z +
    (Soft.field (cross (f i.rev) (x.1 i.rev)) Z - x.2 i) • f i Z,
   fun i => ∫ᶻ Z, cross (f i) (x.1 i) Z)

def defects (α : Hand → K) (t : KV 2) : Tandem :=
  (fun i Z => (α i • KC.I + KC.ofK (if i = 0 then t ⬝ᵥ Z else 0)) * f i Z, 0)

def Admissible (x : Tandem) : Prop := ∀ i, Rapid i 1 (x.1 i)

structure IsPairInv (T : Tandem → Tandem) : Prop where
  rapid {b} : Admissible b → Admissible (T b)
  rev {b} : Admissible b → (∀ i, Reversible (b.1 i)) → ∀ i, Reversible ((T b).1 i)
  price {p : ℝ} {b} : Admissible b → Price p b → Price (p - s 260) (T b)
  linear {b c} : Admissible b → Admissible c → ∀ a : K, T (a • b + c) = a • T b + T c
  solves {b} : Admissible b → ∃ α t, lin f E (T b) = b + defects f α t

end

class Book where
  f : Pair
  E : Hand → K
  model : Model f E
  scalar (i : Hand) (m : ℕ) : 1 ≤ m → ∃ T, IsScalarInv f E i m T
  pair : ∃ T, IsPairInv f E T

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex
