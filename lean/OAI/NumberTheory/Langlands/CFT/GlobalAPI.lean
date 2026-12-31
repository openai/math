module

public import OAI.NumberTheory.Langlands.CFT.Loc
public import OAI.NumberTheory.Langlands.CFT.LocalAPI
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# The invariant for idèle classes

Statement interface for the global class formation theorem. Compatible
with the local invariant (arithmetic normalization).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Langlands

open Function

abbrev GlobalInvFamily : Type 1 :=
  ∀ {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    (f : K →+* L), H2 (classAct f) →* Multiplicative QZ

/-- Characteristic properties of the global invariant. -/
structure GlobalInvLaws (I : GlobalInvFamily) : Prop where
  isInvariant {K L : Type}
      [Field K] [NumberField K]
      [Field L] [NumberField L]
      {f : K →+* L} (hf : f.IsGalois) :
      IsInvariant f.degree (I f)
  res {K L K' L' : Type}
      [Field K] [NumberField K]
      [Field L] [NumberField L]
      [Field K'] [NumberField K']
      [Field L'] [NumberField L']
      {f : K →+* L} (hf : f.IsGalois)
      {f' : K' →+* L'} (hf' : f'.IsGalois)
      (i : K →+* K') (j : L →+* L') (sq : j.comp f = f'.comp i)
      (x : H2 (classAct f)) :
      I f' (classRes hf f' i j sq x) = I f x ^ i.degree
  sum {K L : Type}
      [Field K] [NumberField K]
      [Field L] [NumberField L]
      {f : K →+* L} (hf : f.IsGalois)
      (w : Place K → Place L) (h : ∀ v, (w v).restrict f = v)
      (x : H2 (ideleAct f)) :
      I f (toClass f x) =
        ∏ᶠ v : Place K, localInv _ (ideleLoc hf (h v) x)

/-- Invariant for the idèle class module, totalized on non-Galois field
extensions. See `GlobalFormation`. -/
def globalInv : GlobalInvFamily :=
  @Classical.epsilon GlobalInvFamily _ GlobalInvLaws

/-- Global fundamental class. -/
@[expose] def globalFund {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    (f : K →+* L) : H2 (classAct f) :=
  invGen f.degree (globalInv f)

/-- The global class formation theorem. -/
class GlobalFormation : Prop where
  vanH1 {K L : Type}
      [Field K] [NumberField K]
      [Field L] [NumberField L]
      {f : K →+* L} (hf : f.IsGalois) : VanH1 (classAct f)
  laws : GlobalInvLaws globalInv
  loc {K L : Type}
      [Field K] [NumberField K]
      [Field L] [NumberField L]
      {f : K →+* L} (hf : f.IsGalois)
      {v : Place K} {w : Place L} (h : w.restrict f = v) :
      H2.pull (classAct f) (decompGal hf h) (globalFund f) =
      classSingle hf h (localFund (Place.map f h))

theorem globalInvLaws_of_exists (h : ∃ I, GlobalInvLaws I) :
    GlobalInvLaws globalInv :=
  Classical.epsilon_spec h

theorem globalInv_fund [GlobalFormation] {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    {f : K →+* L} (hf : f.IsGalois) :
    globalInv f (globalFund f) = Multiplicative.ofAdd (QZ.frac f.degree) :=
  (GlobalFormation.laws.isInvariant hf).invGen_spec

end OAI.NumberTheory.Langlands.CFT
