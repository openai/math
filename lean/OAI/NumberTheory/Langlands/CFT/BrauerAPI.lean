module

public import OAI.NumberTheory.Langlands.CFT.Decomp
public import OAI.NumberTheory.Langlands.CFT.LocalAPI
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Global Brauer injection and sum of invariants

Relative statement, sufficient also to treat absolute classes by finite descent.
One may choose any prolongation of places.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Langlands

open Function

/-- Injectivity of localization. -/
class BrauerInjection : Prop where
  eq_one {K L : Type}
      [Field K] [NumberField K]
      [Field L] [NumberField L]
      {f : K →+* L} (hf : f.IsGalois)
      (w : Place K → Place L) (h : ∀ v, (w v).restrict f = v)
      (x : Br f) (hx : ∀ v, brLoc hf (h v) x = 1) : x = 1
  finite {K L : Type}
      [Field K] [NumberField K]
      [Field L] [NumberField L]
      {f : K →+* L} (hf : f.IsGalois)
      (w : Place K → Place L) (h : ∀ v, (w v).restrict f = v)
      (x : Br f) : {v | brLoc hf (h v) x ≠ 1}.Finite

/-- Brauer reciprocity. Combine with finite support from `BrauerInjection`. -/
class BrauerSum : Prop where
  eq_one {K L : Type}
      [Field K] [NumberField K]
      [Field L] [NumberField L]
      {f : K →+* L} (hf : f.IsGalois)
      (w : Place K → Place L) (h : ∀ v, (w v).restrict f = v)
      (x : Br f) :
      ∏ᶠ v : Place K, localInv _ (brLoc hf (h v) x) = 1

end OAI.NumberTheory.Langlands.CFT
