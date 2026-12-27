module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GeoCharts
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-!
# Affine thickenings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits AlgebraicGeometry

namespace BSD.Common

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace Arch

lemma spec_ker_nilpotent {S T : CommRingCat.{0}} (i : S ⟶ T)
    (hn : IsNilpotent (RingHom.ker i.hom)) :
    IsNilpotent (Spec.map i).ker := by
  obtain ⟨n, hn⟩ := hn
  refine ⟨n, Scheme.IdealSheafData.ext_of_isAffine ?_⟩
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
  have le : (Spec.map i).ker.ideal ⟨⊤, isAffineOpen_top _⟩ ≤
      Ideal.map (Scheme.ΓSpecIso S).inv.hom (RingHom.ker i.hom) := by
    apply ((Spec.map i).ideal_ker_le ⟨⊤, isAffineOpen_top _⟩).trans
    intro x hx
    obtain ⟨a,rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso S).inv).2 x
    apply Ideal.mem_map_of_mem
    rw [RingHom.mem_ker]
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso T).inv).1
    change _ = ((Scheme.ΓSpecIso T).inv.hom) 0
    rw [map_zero]
    exact congr($(Scheme.ΓSpecIso_inv_naturality i) a).trans hx
  change _ = ⊥
  refine eq_bot_iff.mpr ((Ideal.pow_right_mono le _).trans ?_)
  rw [← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot]

lemma spMap_surjective (i : S →+* T) (hi : Function.Surjective i)
    (hn : IsNilpotent (RingHom.ker i)) : Function.Surjective (spMap i) := by
  change Function.Surjective (PrimeSpectrum.comap i)
  rw [← Set.range_eq_univ, range_comap_of_surjective _ _ hi,
    PrimeSpectrum.zeroLocus_eq_univ_iff]
  intro x hx
  obtain ⟨n,hn⟩ := hn
  exact ⟨n, hn ▸ Ideal.pow_mem_pow hx n⟩

end Arch

namespace Sch

variable {X Y : Sch R} {f : R →+* S} {g : R →+* T}

lemma thickening_ext (u : X ⟶ Y) [FormallyUnramified u.scheme.left]
    (i : S →+* T) (e : i.comp f = g)
    (hi : Function.Surjective i) (hn : IsNilpotent (RingHom.ker i))
    {x y : X.pt f} (h : X.map i e x = X.map i e y)
    (h' : u.app f x = u.app f y) : x = y := by
  have : IsClosedImmersion (spOverMap i e).left :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom i) hi
  apply (X.model.equiv f).injective
  ext1
  apply FormallyUnramified.hom_ext (spOverMap i e).left
    (Arch.spec_ker_nilpotent (CommRingCat.ofHom i) hn) u.scheme.left
  · rw [← Over.comp_left, ← Over.comp_left, ← X.model.naturality, ← X.model.naturality, h]
  · rw [← Over.comp_left, ← Over.comp_left, scheme_app, scheme_app, h']

lemma mem_range_open_map_iff (u : X ⟶ Y) [IsOpenImmersion u.scheme.left]
    (i : S →+* T) (e : i.comp f = g) (hi : Function.Surjective (spMap i)) (y : Y.pt f) :
    Y.map i e y ∈ Set.range (u.app g) ↔ y ∈ Set.range (u.app f) := by
  rw [u.range_app_of_open, u.range_app_of_open, probe_map]
  change Set.range (Y.probe y ∘ spMap i) ⊆ _ ↔ _
  rw [hi.range_comp]

end Sch

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
