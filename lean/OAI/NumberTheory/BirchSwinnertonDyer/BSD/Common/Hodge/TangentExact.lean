module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.LeftExact

/-!
# Tangents of an exact sequence
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function

namespace BSD.Common.Hodge

variable {p : Nat.Primes} {K : Base p} {V W U : CRep ℚ_[p] (GalAbs K)}
    {f : V ⟶ W} {g : W ⟶ U} {lo hi : ℤ}

lemma Tangent.map_surjective (h : IsDR K V) (hf : Surjective f.hom) :
    Surjective (Tangent.map K f) := by
  intro u
  obtain ⟨x, rfl⟩ := Tangent.mk_surjective K W u
  obtain ⟨y, rfl⟩ := h.map_surjective hf x
  exact ⟨_, Tangent.map_mk K f y⟩

lemma Tangent.map_exact (h : IsDR K W)
    (hf : Injective f.hom) (he : Exact f.hom g.hom) (hg : Surjective g.hom) :
    Exact (map K f) (map K g) := by
  have hx := D.map_exact .dr hf he
  intro u
  constructor
  · obtain ⟨x, rfl⟩ := mk_surjective K W u
    rw [map_mk, mk_eq_zero]
    intro hu
    obtain ⟨y, hy, hy'⟩ := IsDR.fil_surjective h hg hu
    obtain ⟨z, hz⟩ := (hx (x - y)).mp (by rw [map_sub, hy', sub_self])
    exact ⟨mk K V z, by rw [map_mk, hz, map_sub, (mk_eq_zero ..).mpr hy, sub_zero]⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨z, rfl⟩ := mk_surjective K V v
    rw [map_mk, map_mk, hx.apply_apply_eq_zero]
    exact map_zero _

lemma Weights.tangent_zero (h : Weights K V lo 0) (u : Tangent K V) : u = 0 := by
  obtain ⟨x, rfl⟩ := Tangent.mk_surjective K V u
  have ht := h.1
  rw [neg_zero] at ht
  rw [Tangent.mk_eq_zero, ht]
  trivial

lemma Tangent.map_bijective (h : IsDR K W)
    (hf : Injective f.hom) (he : Exact f.hom g.hom) (hg : Surjective g.hom)
    (hU : Weights K U lo 0) : Bijective (map K f) :=
  ⟨map_injective hf, fun x => (map_exact h hf he hg x).mp (hU.tangent_zero _)⟩

lemma Weights.extension (h : IsDR K W)
    (hf : Injective f.hom) (he : Exact f.hom g.hom) (hg : Surjective g.hom)
    (hv : Weights K V lo hi) (hu : Weights K U lo hi) : Weights K W lo hi := by
  have hx := D.map_exact .dr hf he
  constructor
  · apply top_unique
    intro x _
    have hm : DR.map K g x ∈ DR.fil K U (-hi) := by rw [hu.1]; trivial
    obtain ⟨y, hy, hy'⟩ := IsDR.fil_surjective h hg hm
    obtain ⟨z, hz⟩ := (hx (x - y)).mp (by rw [map_sub, hy', sub_self])
    rw [← sub_add_cancel x y, ← hz]
    exact Submodule.add_mem _ (DR.map_mem_fil _ _ (by rw [hv.1]; trivial)) hy
  · apply bot_unique
    intro x hm
    have hy := DR.map_mem_fil K g hm
    rw [hu.2, Submodule.mem_bot] at hy
    obtain ⟨z, rfl⟩ := (hx x).mp hy
    have hz := (DR.map_mem_fil_iff hf ..).mp hm
    rw [hv.2, Submodule.mem_bot] at hz
    rw [Submodule.mem_bot, hz, map_zero]

end BSD.Common.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
