module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Patch
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Punctured-space quantization

A global, dilation-covariant and properly supported left quantization. Acts on actual
fields (of sufficiently high regularity); symbol variable is frequency times radius.
When using it in an annulus there is an *exact* local symbol to feed to `PDO`'s torus
calculus. Also fixes canonical low-pass and dyadic operators.

Part of [V] C–D.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS

set_option autoImplicit false

@[expose] public section
noncomputable section

open PDO (Symb)
open Torus (br wave cvol ft roll)
open scoped ComplexConjugate

variable {d : ℕ}

def bump (s : ℝ) : ℝ :=
  Real.smoothTransition (2 - s)

/-- Spatial cutoff: `z` is displacement divided by radius. -/
def mask (z : X d) : ℝ :=
  bump (2000 * len z)

/-- Symbol reality; why taking real part is harmless on real inputs. -/
def realSym (a : Symb d) : Prop :=
  ∀ (x : X d), x ≠ 0 → ∀ ξ, a (x, -ξ) = conj (a (x, ξ))

/-- Periodicity for dilation of space at fixed dimensionless frequency. -/
def echoSym (k : ℕ) (a : Symb d) : Prop :=
  ∀ ξ, Per k (fun x => a (x, ξ))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left operator with real part of kernel, on punctured space.
Set to zero at the origin by convention. -/
def op (a : Symb d) (f : X d → E) (x : X d) : E :=
  if x = 0 then 0 else
    cvol d • ∫ ξ, ∫ z,
      ((a (x, ξ) * wave (-ξ) z).re * mask z) • f (x + len x • z)

/-- Symbol of operator including the mask. -/
def masked (a : Symb d) : Symb d :=
  fun z => cvol d • ∫ η, ft (fun x => mask x) η * a (z.1, z.2 + η)

/-- Symbol seen on annulus at scale `2^i`, with window `φ`. -/
def draw (φ : X d → ℝ) (i : ℤ) (a : Symb d) : Symb d :=
  fun z => roll (fun x => φ x • a ((2 : ℝ) ^ i • x, len x • z.2)) z.1

/-- Exact local left symbol. -/
def model (φ : X d → ℝ) (i : ℤ) (a : Symb d) : Symb d :=
  draw φ i (masked a)

def level (j : ℕ) : ℝ := 2 ^ j

/-- For `p ≥ 1`, floor of log base 2. -/
def index (p : ℝ) : ℕ := Nat.findGreatest (fun j => level j ≤ p) ⌊p⌋₊

def lowSym (p : ℝ) : Symb d :=
  fun z => bump (len z.2 / p)

def dySym : ℕ → Symb d
  | 0 => lowSym 1
  | j + 1 => lowSym (level (j+1)) - lowSym (level j)

/-- Low pass (`p ≥ 1`). -/
def low (p : ℝ) (f : X d → E) : X d → E :=
  op (lowSym p) f

/-- Band pass, or low pass at `j=0`. -/
def dy (j : ℕ) (f : X d → E) : X d → E :=
  op (dySym j) f

/-- Isotropic derivative exponents, compatible with changes of frequency variables. -/
structure Regime where
  g : Gauge
  ρ : ℝ
  δ : ℝ
  δ_nonneg : 0 ≤ δ
  lt : δ < ρ
  ρ_le : ρ ≤ 1
  sum : 1 ≤ ρ + δ

def standard (g : Gauge) : Regime :=
  ⟨g, 1, 0, le_rfl, zero_lt_one, le_rfl, by rw [add_zero]⟩

variable (r : Regime)

def Regime.plan : PDO.Plan d :=
  ⟨.iso r.ρ r.δ r.δ_nonneg r.lt r.ρ_le, r.g, 1, Ev.all le_rfl⟩

def Regime.cap (z : X d × X d) : PDO.Letter d → ℝ :=
  Sum.elim (fun _ => br z.2 ^ r.δ / len z.1) (fun _ => br z.2 ^ (-r.ρ))

/-- Symbol bounds off the origin. Frequency dimensionless. -/
def Regime.S (m : ℝ) (s : ℋ ℝ) (a : ℋ (Symb d E)) : Prop :=
  ∀ z : ℋ (X d × X d), Ev (z.1 ≠ 0) →
    r.g.Sym ⊤ a z (r.cap z) (s * br z.2 ^ m)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS
