module

public import OAI.NumberTheory.Langlands.ClosureHom.Res
public import OAI.NumberTheory.Langlands.OpenNumberField
public import OAI.NumberTheory.Langlands.FRep.OpenKer

/-!
# Inflation from a finite Galois group
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open Langlands

open Topology

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    {E : Type} [Field E]
    (i : ClosureHom F K) (h : i.base.IsGalois)
    (τ : FRep E i.base.Gal)

/-- Inflate a representation of Gal(K/F) to the absolute Galois group of F. -/
abbrev inflateGal : FRep E (AbsGal F) :=
  τ.comp (i.res i.finite h)

lemma range_le_ker_inflateGal : i.range ≤ (τ.inflateGal i h).ρ.ker := by
  rw [← i.ker_res i.finite h]
  intro g hg
  change τ.ρ (i.res i.finite h g) = 1
  rw [show i.res i.finite h g = 1 from hg, map_one]

lemma openKer_inflateGal : (τ.inflateGal i h).OpenKer := by
  rw [openKer_iff_eventually]
  have hs : ∀ᶠ g in 𝓝 1, g ∈ i.range := (i.isOpen_range i.finite).mem_nhds i.range.one_mem
  exact hs.mono fun _ hg => τ.range_le_ker_inflateGal i h hg

end OAI.NumberTheory.Langlands.FRep
