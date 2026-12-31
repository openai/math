module

public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.Analysis.AsymptoticField.StandardScale.ArchBase
public import OAI.Analysis.AsymptoticField.Magnitude
public import OAI.Analysis.AsymptoticField.NI
public import OAI.Analysis.AsymptoticField.Point


open OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace StandardScale
open Set Filter

section

variable [Scale]
variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [Model X (fun _ => X₀)] [ModelNorm X (fun _ => X₀)]
variable {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [Model Y (fun _ => Y₀)] [ModelNorm Y (fun _ => Y₀)]

/-- Strictly bounded by some ordinary constant, measured using the internal magnitude. -/
def Limited (x : X) : Prop := cmag x ≼ₐ 1

/-- Infinitely close in ordinary units. -/
def ANear (x y : X) : Prop := cmag (x - y) ≺ₐ 1
scoped infix:50 " ≈ₛ " => ANear

/-- Standard part; only use it for limited points. -/
def residue (x : X) : X₀ := Filter.limUnder ultra (reprSeq x)

variable (X) in
/-- Embed a standard point. -/
def sfixed (x : X₀) : X := realiz X (fun _ => x)

/-- Neighborhoods on the standard scale, i.e., uniform on some box of standard
positive radius. Use also when x itself isn't limited. -/
def aNhd (x : X) : Filter X := ⨅ (r : ℝ) (_ : 0 < r),
  𝓟 {y | cmag (y - x) < fixed r}

def AOpen (U : Set X) : Prop := ∀ ⦃x⦄, x ∈ U → U ∈ aNhd x

/-- Control of all fixed-order derivatives at `x` (including the value)
in test directions ranging over `P`. Cost `A`, allowing constant
(`v = .arch`) or polylogarithmic (`v = .poly`) factors. -/
structure VJet (v : VScale) (P : Set X) (f : X → Y) (x : X) (A : 𝓡) : Prop where
  reg : RegularAt f x
  bound : ∀ ds : List X, (∀ d ∈ ds, d ∈ P) → v.le (cmag (cds univ ds f x)) A

/-- Like `VJet`, omitting the bound on the value. -/
def VJetOffset (v : VScale) (P : Set X) (f : X → Y) (x : X) (A : 𝓡) : Prop :=
  VJet v P (fun y => f y - f x) x A

/-- Limited derivatives at a point. -/
abbrev AJet (f : X → Y) (x : X) : Prop :=
  VJet .arch {d | Limited d} f x 1

/-- Regularity and limited derivative bounds on a standard neighborhood. -/
def AvRegAt (f : X → Y) (x : X) : Prop :=
  ∃ U ∈ aNhd x, RegularOn f U ∧ ∀ y ∈ U, AJet f y

/-- Standard-scale regularity and derivative bounds at all limited points. -/
def AvReg (f : X → Y) : Prop := ∀ ⦃x⦄, Limited x → AvRegAt f x

end

/-!
## Optional instance shortcuts for `AvReg`

`open scoped FastNormed FastCol FastAv`

* Shortcuts for `FiniteDimensional ℝ` on reals, products and finite pi,
  avoiding e.g. attempts to find a complex structure.
* Shortcuts for `ModelNorm` with a fixed (not varying) modeling space.
* A normed-space alias for finite pi, similar to `FastNormed` on products.

We use abbreviations here to target instances on a normed space with
parameters precisely through the `NormedAddCommGroup` and `NormedSpace`
instances; this helps align expressions in the `AvReg` calculus. See also
`NormEstimates.ScopedInstances` for rationale and caveats.
-/

open scoped FastNormed FastCol

namespace FastAv

abbrev FD (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  FiniteDimensional ℝ X

scoped instance (priority := 2000) : FD ℝ := inferInstance

scoped instance (priority := 2000) {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FD E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FD F] : FD (E × F) :=
  inferInstance

variable [Scale]

abbrev MN (X X₀ : Type) [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] :=
  ModelNorm X (fun _ => X₀)

scoped instance (priority := 2000) : MN 𝓡 ℝ := inferInstance

scoped instance (priority := 2000) {X Y X₀ Y₀ : Type}
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Model X (fun _ => X₀)]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [MN X X₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Model Y (fun _ => Y₀)]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [MN Y Y₀] :
    MN (X × Y) (X₀ × Y₀) := inferInstance

section Pi
variable {ι : Type} [Fintype ι]

@[reducible] scoped instance (priority := 2000) {𝕜 : Type} [NormedField 𝕜]
    {X : ι → Type} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] :
    @NormedSpace 𝕜 (∀ i, X i) _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  inferInstance

scoped instance (priority := 2000) {X : ι → Type}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)] [∀ i, FD (X i)] :
    FD (∀ i, X i) := inferInstance

scoped instance (priority := 2000) {X X₀ : ι → Type}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝓡 (X i)]
    [∀ i, Model (X i) (fun _ => X₀ i)]
    [∀ i, NormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)]
    [∀ i, MN (X i) (X₀ i)] :
    MN (∀ i, X i) (∀ i, X₀ i) := inferInstance

end Pi

end FastAv

end StandardScale

end

end OAI.Analysis.AsymptoticField
