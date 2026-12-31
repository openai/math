module

public import OAI.NumberTheory.Langlands.CFT.Brauer
public import OAI.NumberTheory.Langlands.Place.Map

/-! Localization of relative classes at a place. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Langlands

open Function

variable {K L : Type}
  [Field K] [NumberField K]
  [Field L] [NumberField L]
  {f : K →+* L} (hf : f.IsGalois) {v : Place K} {w : Place L}
  (h : w.restrict f = v)

theorem placeSquare : (algebraMap L w.Comp).comp f =
    (Place.map f h).comp (algebraMap K v.Comp) := by
  ext x; simp

/-- Decomposition homomorphism. -/
def decompGal : (Place.map f h).Gal →* f.Gal :=
  hf.restrict _ _ _ (placeSquare h)

theorem decompGal_apply (g : (Place.map f h).Gal) (x : L) :
    algebraMap L w.Comp (decompGal hf h g x) = g (algebraMap L w.Comp x) :=
  hf.map_restrict _ _ _ (placeSquare h) g x

/-- Localization. -/
def brLoc : Br f →* Br (Place.map f h) :=
  brRes hf _ _ _ (placeSquare h)

end OAI.NumberTheory.Langlands.CFT
