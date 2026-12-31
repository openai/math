module

public import OAI.NumberTheory.Langlands.Gal
public import OAI.NumberTheory.Langlands.TimeGroupIndex
public import OAI.NumberTheory.Langlands.OpenNumberField

/-!
# Field motion groups

For a compact group over the absolute Galois group of ℚ, defines open subgroups
associated to number fields, and their products with the time direction ℝ.
-/

public noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

/-- Compact group pulled back to the number field `F` with chosen inclusion.
Here `ι` encodes an embedding `F → AlgClosure ℚ` via its inverse. -/
def KF : OpenSubgroup K :=
  OpenSubgroup.comap (GalCompact.gal K).toMonoidHom (GalCompact.gal K).continuous
    ⟨ι.galMap.toMonoidHom.range, ι.isOpen_range ι.finite⟩

theorem mem_KF (k : K) :
    k ∈ KF K ι ↔ GalCompact.gal K k ∈ Set.range ι.galMap := Iff.rfl

/-- Field motion group. -/
abbrev ZF := TimeGroup (KF K ι)

namespace KF

open Langlands

/-- Canonical inclusion. -/
abbrev subtype : KF K ι →ₜ* K := (KF K ι).subtypeₜ

/-- Galois projection at the field subgroup. -/
def gal : KF K ι →ₜ* AbsGal F :=
  ContinuousMonoidHom.liftAlong ι.galMap ((GalCompact.gal K).comp (KF.subtype K ι))
    (ι.galMap.continuous.isClosedEmbedding (ι.injective_galMap ι.finite)).isEmbedding
    (by rintro _ ⟨k, rfl⟩; exact (mem_KF K ι k).mp k.2)

theorem galMap_gal (k : KF K ι) :
    ι.galMap (gal K ι k) = GalCompact.gal K k :=
  ContinuousMonoidHom.liftAlong_apply ..

theorem gal_surjective : Function.Surjective (gal K ι) := by
  intro σ
  obtain ⟨k, hk⟩ := GalCompact.gal_surjective K (ι.galMap σ)
  refine ⟨⟨k, (mem_KF K ι k).mpr ⟨σ, hk.symm⟩⟩, (ι.injective_galMap ι.finite) ?_⟩
  rwa [galMap_gal]

instance subtype_finiteIndex :
    (subtype K ι).toMonoidHom.range.FiniteIndex := by
  change (KF K ι).toSubgroup.subtype.range.FiniteIndex
  rw [Subgroup.range_subtype]
  infer_instance

end KF

namespace ZF

/-- Canonical inclusion. -/
abbrev subtype : ZF K ι →ₜ* TimeGroup K :=
  TimeGroup.incl (KF K ι)

theorem subtype_apply (z : ZF K ι) :
    subtype K ι z = (z.1, (z.2 : K)) := rfl

/-- Galois projection at the field subgroup. -/
@[expose] def gal : ZF K ι →ₜ* AbsGal F :=
  (KF.gal K ι).comp (ContinuousMonoidHom.snd _ _)

theorem gal_apply (z : ZF K ι) :
    gal K ι z = KF.gal K ι z.2 := rfl

theorem galMap_gal (z : ZF K ι) :
    ι.galMap (gal K ι z) = TimeGroup.gal K (subtype K ι z) :=
  KF.galMap_gal K ι z.2

theorem gal_surjective : Function.Surjective (gal K ι) := by
  intro σ
  obtain ⟨k, hk⟩ := KF.gal_surjective K ι σ
  exact ⟨(1, k), hk⟩

theorem subtype_isOpenEmbedding : IsOpenEmbedding (subtype K ι) :=
  TimeGroup.isOpenEmbedding_incl _

theorem subtype_injective : Function.Injective (subtype K ι) :=
  (subtype_isOpenEmbedding K ι).injective

theorem range_subtype : (subtype K ι).toMonoidHom.range =
    (⊤ : Subgroup (Multiplicative ℝ)).prod (KF K ι).toSubgroup := by
  ext z
  exact ⟨by rintro ⟨x, rfl⟩; exact ⟨trivial, x.2.2⟩,
    fun hz => ⟨(z.1, ⟨z.2, hz.2⟩), rfl⟩⟩

instance subtype_finiteIndex :
    (subtype K ι).toMonoidHom.range.FiniteIndex :=
  TimeGroup.finiteIndex_map (KF.subtype K ι)

end ZF

end OAI.NumberTheory.Langlands
