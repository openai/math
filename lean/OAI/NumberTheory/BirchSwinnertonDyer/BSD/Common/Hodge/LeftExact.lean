module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DMap

/-!
# Left exactness and induced filtration for periods
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function

namespace BSD.Common.Hodge

variable {p : Nat.Primes}

namespace Periods

variable {V W U : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    [Module ℚ_[p] V] [Module ℚ_[p] W] [Module ℚ_[p] U]
    {f : V →ₗ[ℚ_[p]] W} {g : W →ₗ[ℚ_[p]] U}

lemma map_injective (hf : Injective f) : Injective (map p f) := by
  intro _ _ h
  ext l
  obtain ⟨r, rfl⟩ := LinearMap.dualMap_surjective_of_injective hf l
  exact DFunLike.congr_fun h r

lemma map_mem_fil_iff (hf : Injective f) (i : ℤ) (x : Periods p V) :
    map p f x ∈ fil p W i ↔ x ∈ fil p V i := by
  refine ⟨fun h l => ?_, map_mem_fil f⟩
  obtain ⟨r, rfl⟩ := LinearMap.dualMap_surjective_of_injective hf l
  exact h r

lemma map_leftExact (hf : Injective f) (h : Exact f g) :
    Exact (map p f) (map p g) := by
  intro x
  constructor
  · intro hx
    obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    refine ⟨map p r x, ?_⟩
    ext l
    rw [map_apply, map_apply, ← sub_eq_zero, ← map_sub]
    have h' : (l.comp f).comp r - l ∈ LinearMap.range g.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, h.linearMap_ker_eq,
        ← LinearMap.ker_dualMap_eq_dualAnnihilator_range, LinearMap.mem_ker, map_sub,
        sub_eq_zero]
      change ((l.comp f).comp r).comp f = _
      rw [LinearMap.comp_assoc, hr]
      rfl
    obtain ⟨l',hl⟩ := h'
    rw [← hl]
    exact DFunLike.congr_fun hx l'
  · rintro ⟨_, rfl⟩
    rw [← map_comp, h.linearMap_comp_eq_zero, map_zero_left]

end Periods

variable (k : Kind) {K : Base p}
    {V W U : CRep ℚ_[p] (GalAbs K)}
    {f : V ⟶ W} {g : W ⟶ U}

namespace D

lemma map_injective (hf : Injective f.hom) : Injective (map k K f) :=
  fun _ _ h => D.ext (Periods.map_injective hf (congrArg val h))

lemma map_mem_iff (hf : Injective f.hom) (x : Periods p V) :
    Periods.map p f.hom x ∈ space k K W ↔ x ∈ space k K V := by
  refine ⟨?_, map_mem _ _ _ f.comm⟩
  intro hx
  constructor
  · intro σ
    apply Periods.map_injective hf
    rw [← Periods.gal_map K V W σ _ (f.comm σ)]
    exact hx.1 _
  · intro l
    obtain ⟨r, rfl⟩ := LinearMap.dualMap_surjective_of_injective hf l
    exact hx.2 r

lemma map_exact (hf : Injective f.hom) (h : Exact f.hom g.hom) :
    Exact (map k K f) (map k K g) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (Periods.map_leftExact hf h x.val).mp (congrArg val hx)
    exact ⟨⟨y, (map_mem_iff k hf y).mp (hy.symm ▸ x.property)⟩, D.ext hy⟩
  · rintro ⟨_, rfl⟩
    apply D.ext
    rw [val_map, val_map]
    exact (Periods.map_leftExact hf h _).mpr ⟨_,rfl⟩

end D

lemma DR.map_mem_fil_iff (hf : Injective f.hom) (i : ℤ) (x : DR K V) :
    map K f x ∈ fil K W i ↔ x ∈ fil K V i :=
  Periods.map_mem_fil_iff hf i x.val

lemma Tangent.map_injective (hf : Injective f.hom) :
    Injective (map K f) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x
  obtain ⟨d, rfl⟩ := mk_surjective K V x
  rw [map_mk, mk_eq_zero, mk_eq_zero]
  exact (DR.map_mem_fil_iff hf ..).mp

end BSD.Common.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
