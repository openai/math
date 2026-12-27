module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Conj
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Reduce
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.WeightDefs

/-!
# The archimedean-relative determinant

Strict 1-cocycles. Relative cochains and their cohomology.
The magnitude of a family of strict cocycles: in the case of
a rational frame and finite second cohomology, the weight
relative to the integral lattice of strict cocycles, minus
the length of the second cohomology (shortfall).

For the index and magnitude of clean coefficients, see [Flood](../../P4/Coeff/Flood.lean).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open Function
open _root_.CochainComplex CochainComplex CategoryTheory

variable {S : Finset Nat.Primes}
local notation "Γ" => GalAbs ℚ
local notation "ΓS" => GalS ℚ S

variable {A : Type} [CommRing A]

def PrAbs (W : CRep A Γ) : Submodule A (Γ → W) :=
  W.cocycles ⊓ LinearMap.ker (LinearMap.proj qbarConj)

lemma mem_PrAbs (W : CRep A Γ) (z : Γ → W) :
    z ∈ W.PrAbs ↔ z ∈ W.cocycles ∧ z qbarConj = 0 :=
  Iff.rfl

section
variable (M : CRep A (GalS ℚ S))

def Pr : Submodule A (ΓS → M) :=
  M.cocycles ⊓ LinearMap.ker (LinearMap.proj (GalS.proj ℚ S qbarConj))

lemma mem_Pr (z : ΓS → M) :
    z ∈ M.Pr ↔ z ∈ M.cocycles ∧ z (GalS.proj ℚ S qbarConj) = 0 :=
  Iff.rfl

abbrev plusComplex : CochainComplex (ModuleCat A) ℤ :=
  mappingFiber (M.locAt (.canon ℚ) (.infinite ratInf))

abbrev plusH (i : ℤ) := M.plusComplex.homology i

end

variable {p : Nat.Primes}
local notation "R" => ℤ_[p]
local notation "K" => ℚ_[p]
variable (M : CRep ℤ_[p] (GalS ℚ S))

def PrOK : Prop :=
  Module.finrank R M.Pr = Module.finrank R M

def shortfall : ℕ :=
  alog p (M.plusH 2)

/-- Finite-precision quantity, eventually equal to shortfall if OK,
otherwise never below `n`, in the finite-free case with `p ∈ S`.
See `prRank`. -/
def gapPr [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M] (n : ℕ) : ℕ :=
  alog p (M.modPow n).Pr - n * Module.finrank R M

variable {E : Type} [AddCommGroup E] [Module ℚ_[p] E]
local notation "toK" => algebraMap ℤ_[p] ℚ_[p]

/-- Inflate and push coefficients. If `f` embeds continuously
and equivariantly, this embeds
integral strict cocycles as absolute rational cocycles. -/
def prLift (f : M →ₛₗ[toK] E) : M.Pr →ₛₗ[toK] (Γ → E) where
  toFun z g := f (z.val (GalS.proj ℚ S g))
  map_add' _ _ := funext fun _ => map_add f _ _
  map_smul' r _ := funext fun _ => f.map_smulₛₗ r _

lemma prLift_apply (f : M →ₛₗ[toK] E) (z : M.Pr) (g : Γ) :
    M.prLift f z g = f (z.val (GalS.proj ℚ S g)) := rfl

def mag {ι : Type} (f : M →ₛₗ[toK] E) (w : ι → Γ → E) : ℤ :=
  ZWeight.weight p (M.prLift f) w - M.shortfall

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
