module

public import OAI.NumberTheory.Langlands.CFT.Decomp
public import OAI.NumberTheory.Langlands.Place.DecompGal
import OAI.NumberTheory.Langlands.RingHom.Gal.Aut

/-!
# Decomposition homomorphism

Its range is precisely the stabilizer of the place.
-/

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

/-- Compatibility of the explicit square model with the place API. -/
theorem decompGal_eq : decompGal hf h = Place.decompGal hf h := by
  ext g x
  apply (algebraMap L w.Comp).injective
  rw [decompGal_apply, Place.algebraMap_decompGal]

theorem restrict_decompGal (g : (Place.map f h).Gal) :
    w.restrict (decompGal hf h g).toRingHom = w := by
  rw [decompGal_eq, Place.restrict_decompGal]

theorem map_decompGal (g : (Place.map f h).Gal) (x : w.Comp) :
    Place.map _ (restrict_decompGal hf h g) x = g x :=
  w.comp_ext (Place.continuous_map ..)
    (g.continuous_local (Place.continuous_map f h))
    (fun y => by rw [Place.map_algebraMap]; exact decompGal_apply hf h g y) x

theorem decompGal_injective : Injective (decompGal hf h) := by
  rw [decompGal_eq]
  exact Place.decompGal_injective ..

theorem mem_range_decompGal (g : f.Gal) :
    g ∈ (decompGal hf h).range ↔ w.restrict g.toRingHom = w := by
  rw [decompGal_eq, Place.mem_range_decompGal]

omit [NumberField K] in
theorem restrict_gal_injective (g : f.Gal) :
    Injective (fun w : Place L => w.restrict g.toRingHom) := by
  intro w v hwv
  dsimp only at hwv
  apply Place.ext
  intro x
  obtain ⟨x, rfl⟩ := g.toRingEquiv.surjective x
  rw [show g.toRingEquiv x = g.toRingHom x from rfl,
    ← Place.abv_restrict, ← Place.abv_restrict, hwv]

end OAI.NumberTheory.Langlands.CFT
