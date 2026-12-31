module

public import OAI.NumberTheory.Langlands.ParamFamilyArtinDefs
public import OAI.NumberTheory.Langlands.ParamFamily.Euler
public import OAI.NumberTheory.Langlands.LocalWeil.UpperRam
public import OAI.NumberTheory.Langlands.HeckeChar.Euler
public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs
public import OAI.NumberTheory.Langlands.MerUnits.Order

/-!
# Twisted Artin completions

API; assume `[ArtinTheory]`. Arithmetic convention.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open NumberField Filter

namespace OAI.NumberTheory.Langlands

open Langlands
open Langlands.WeilDegree

variable {F : Type} [Field F] [NumberField F]
variable (P : Param (AbsGal F)) (χ : HeckeChar F)

/-- Inertia invariant part, after twisting. -/
def artinInv (v : FinPlace F) : Param (LocalWeil v.Comp) :=
  (artinLocal P χ v.toPlace).fixed (inertia _)

/-- Conductor exponent via upper numbering. -/
def artinExponent (v : FinPlace F) : ℝ :=
  P.dim - (artinInv P χ v).dim + (artinLocal P χ v.toPlace).swan

/-- Real place shift, given an eigenvalue ±1 of complex conjugation. -/
def artinShift (v : InfinitePlace F) (a : ℂ) : ℂ :=
  let ψ := χ.localComponent v.toPlace
  ψ.param + if a * (-1) ^ ψ.weight = 1 then 0 else 1

/-- Euler data of the twisted representation. -/
def artinEuler : EulerData F :=
  (artinFamily P χ).euler

/-- Global complex conjugation via localization (at a complex place, 1). -/
def artinConj (v : InfinitePlace F) : AbsGal F :=
  v.loc.galMap (AbsGal.archConj _)

structure ArtinLaws : Prop where
  roots (v : FinPlace F) (φ : LocalWeil v.Comp) (h : deg φ = 1) :
    (artinEuler P χ).roots v = (artinInv P χ v).roots φ
  card_roots_le (v : FinPlace F) : ((artinEuler P χ).roots v).card ≤ P.dim
  arch_real (v : InfinitePlace F) (hv : absDegree v.Comp = 1) :
    (artinEuler P χ).arch v = (P.roots (artinConj v)).map (artinShift χ v)
  arch_complex (v : InfinitePlace F) (hv : absDegree v.Comp = 2) :
    (artinEuler P χ).arch v = P.dim • (χ.localComponent v.toPlace).shifts
  artin (v : FinPlace F) :
    ((artinFamily P χ).finite v).artin = artinExponent P χ v
  conductor : (artinEuler P χ).conductor = |(discr F : ℝ)| ^ P.dim *
    ∏ᶠ v : FinPlace F, (v.q : ℝ) ^ artinExponent P χ v
  almostUnramified : (artinFamily P χ).AlmostUnramified
  eventually_inv : ∀ᶠ v in cofinite, artinInv P χ v = artinLocal P χ v.toPlace
  eventually_exponent : ∀ᶠ v in cofinite, artinExponent P χ v = 0
  unitary (hχ : χ.IsUnitary) : (artinFamily P χ).Unitary
  tempered (hχ : χ.IsUnitary) : (artinEuler P χ).Tempered
  continuation (hχ : χ.IsUnitary) : (artinEuler P χ).HasContinuation
  quotOrderOne (hχ : χ.IsUnitary) : (artinEuler P χ).completed.QuotOrderOne
  hasFE (hχ : χ.IsUnitary) : ∃ ε, (artinEuler P χ).HasFE ε

class ArtinTheory : Prop where
  artinLaws {F : Type} [Field F] [NumberField F] (P : Param (AbsGal F)) (χ : HeckeChar F) :
    ArtinLaws P χ
  artinEuler_one {F : Type} [Field F] [NumberField F] (χ : HeckeChar F) :
    artinEuler 1 χ = χ.euler

export Langlands.ArtinTheory (artinLaws artinEuler_one)

end OAI.NumberTheory.Langlands
