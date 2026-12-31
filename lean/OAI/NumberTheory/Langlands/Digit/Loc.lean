module

public import OAI.ArithmeticGeometry.Langlands.AinfBrackets
public import OAI.NumberTheory.Langlands.Digit.Period
public import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Localization by a positive bracket; raw submodule operations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open ArithmeticGeometry.Langlands

variable (p : ℕ) [Fact p.Prime]
variable (M : Type) [AddCommGroup M] [Module (AinfC p) M]

/-- Powers of the unit-depth bracket (depth log p). -/
abbrev denoms : Submonoid (AinfC p) := Submonoid.powers (boxBracket p 1)

/-- Module localized inverting a positive bracket. -/
def Loc := LocalizedModule (denoms p) M

instance : AddCommGroup (Loc p M) := by unfold Loc; infer_instance

instance : Module (AinfC p) (Loc p M) :=
  (inferInstance : Module (AinfC p) (LocalizedModule (denoms p) M))

/-- Localization map. -/
def inc : M →ₗ[AinfC p] Loc p M := LocalizedModule.mkLinearMap (denoms p) M

instance : IsLocalizedModule (denoms p) (inc p M) := by
  change IsLocalizedModule (denoms p) (LocalizedModule.mkLinearMap (denoms p) M)
  infer_instance

/-- Multiplication by a (possibly negative-exponent) bracket, by clearing denominators. -/
def qmul (q : ℚ) : Loc p M →ₗ[AinfC p] Loc p M :=
  let n := ⌈-q⌉₊
  boxBracket p (q + n) • LocalizedModule.divBy (M := M)
    (⟨boxBracket p 1 ^ n, ⟨n, rfl⟩⟩ : denoms p)

/-- Raw representatives of fiber lattices. -/
abbrev Raw := Submodule (AinfC p) (Loc p M)

/-- Standard lattice. -/
def std : Raw p M := LinearMap.range (inc p M)

variable {p M}

/-- Shift by q (depth q log p). -/
def qshift (q : ℚ) (U : Raw p M) : Raw p M :=
  U.map (qmul p M q)

/-- Shift by real depth, using an open cut off the value group. -/
def shift (t : ℝ) (U : Raw p M) : Raw p M :=
  ⨆ q : ℚ, ⨆ (_ : t ≤ q * logP p), qshift q U

/-- Literal fiber temperature interval (with the standard lattice as origin). Here
the endpoints are depths rather than temperatures, so one must multiply a temperature
by the radius r at the fiber in question. -/
def Between (a b : ℝ) (U : Raw p M) : Prop :=
  shift b (std p M) ≤ U ∧ U ≤ shift a (std p M)

/-- A valid fiber lattice. We allow non-fg to represent limits in bounded windows. -/
def IsLat (U : Raw p M) : Prop :=
  ∃ a b : ℝ, Between a b U

variable {N : Type} [AddCommGroup N] [Module (AinfC p) N]

/-- Localize a linear map. -/
def locMap : (M →ₗ[AinfC p] N) →ₗ[AinfC p] Loc p M →ₗ[AinfC p] Loc p N :=
  IsLocalizedModule.map (denoms p) (inc p M) (inc p N)

end OAI.NumberTheory.Langlands.Digit
