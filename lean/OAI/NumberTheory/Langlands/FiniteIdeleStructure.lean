module

public import OAI.NumberTheory.Langlands.NormOneIdeleClassCompactness
public import OAI.NumberTheory.Langlands.AdeleDecomposition
import OAI.NumberTheory.Langlands.FractionalIdealOfIdele
import OAI.NumberTheory.Langlands.RestrictedProduct.Split
import OAI.NumberTheory.Langlands.Place.Approximation

/-!
# Structure and density of finite ideles; open subgroup index
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

open Set

variable (K)

namespace Idele

theorem denseRange_principal_pi {ι : Type} [Finite ι] (v : ι → Place K)
    (hv : Function.Injective v) : DenseRange (fun a => fun i => principal K a (v i)) := by
  cases isEmpty_or_nonempty ι
  · exact (show Function.Surjective _ from fun y => ⟨1, Subsingleton.elim _ _⟩).denseRange
  have h := (Place.denseRange_pi v hv).preimage
    (IsOpenEmbedding.piMap (fun i => Units.isOpenEmbedding_val)).isOpenMap
  apply h.mono
  rintro y ⟨a, ha⟩
  have ha' : a ≠ 0 := by
    intro h
    subst a
    rw [map_zero] at ha
    exact (y _).ne_zero (congrFun ha.symm Classical.ofNonempty)
  exact ⟨Units.mk0 a ha', funext (fun i => Units.ext (congrFun ha i))⟩

end Idele

namespace IdeleClass

open Langlands

/-- Finite ideles as classes. -/
@[expose] def ofFinite : FiniteIdele K →ₜ* IdeleClass K :=
  (mk K).comp (Idele.ofFinite K)

@[simp] theorem mk_ofFinite (x : FiniteIdele K) :
    mk K (Idele.ofFinite K x) = ofFinite K x := rfl

theorem ofFinite_injective : Function.Injective (ofFinite K) := by
  rw [injective_iff_map_eq_one]
  intro x h
  obtain ⟨a, ha⟩ := (mk_eq_one (Idele.ofFinite K x)).mp h
  have he : a = 1 := by
    let v : InfinitePlace K := Classical.ofNonempty
    have := congrArg (fun y : Idele K => (y v.toPlace).val) ha
    simp only [Idele.principal_apply_val, Idele.ofFinite_infinite, Units.val_one] at this
    exact Units.ext ((algebraMap K v.Comp).injective (this.trans (map_one _).symm))
  simpa [he] using congrArg (Idele.finPart K) ha.symm

/-- Even omitting finitely many places, one gets a dense image in the class group. -/
theorem dense_supported {s : Set (Place K)} (hs : sᶜ.Finite) :
    Dense (mk K '' (Idele.supported s)) := by
  let f (x : Idele K) (v : ↥(sᶜ)) := x v.val
  have : Finite ↥(sᶜ) := hs
  have ho : IsOpenMap f :=
    RestrictedProduct.finiteHomeo.isOpenMap.comp (isOpenMap_fst.comp
      ((RestrictedProduct.split sᶜ Place.isOpen_ringUnits).isOpenMap.comp
        (Idele.equiv K).toHomeomorph.isOpenMap))
  have hd := (Idele.denseRange_principal_pi K Subtype.val Subtype.val_injective).preimage ho
  apply ((mk_surjective K).denseRange.dense_image (mk K).continuous hd).mono
  rintro _ ⟨x, ⟨a, h⟩, rfl⟩
  refine ⟨x / Idele.principal K a, ?_, by simp⟩
  rw [SetLike.mem_coe, Idele.mem_supported]
  intro v hv
  rw [RestrictedProduct.units_div_apply, div_eq_one]
  exact (congrFun h ⟨v, hv⟩).symm

theorem denseRange_ofFinite : DenseRange (ofFinite K) := by
  have h : ((range (Place.infinite (K := K)))ᶜ)ᶜ.Finite := by
    rw [compl_compl]
    exact finite_range _
  apply (dense_supported K h).mono
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Idele.finPart K x, ?_⟩
  rw [← mk_ofFinite]
  congr 1
  apply DFunLike.ext
  rintro (v|v)
  · simp
  · rw [Idele.ofFinite_infinite]
    exact (hx _ (not_not.mpr ⟨v, rfl⟩)).symm

variable {K}

theorem sectionTime_mem_of_isOpen {H : Subgroup (IdeleClass K)}
    (h : IsOpen (H : Set (IdeleClass K))) (t) : sectionTime K t ∈ H := by
  have hc : IsClopen (H : Set (IdeleClass K)) := ⟨H.isClosed_of_isOpen h, h⟩
  have : PreconnectedSpace (Multiplicative ℝ) := inferInstanceAs (PreconnectedSpace ℝ)
  have he := (hc.preimage (sectionTime K).continuous).eq_univ
    ⟨1, by simp⟩
  exact (Set.ext_iff.mp he t).mpr trivial

theorem finiteIndex_of_isOpen {H : Subgroup (IdeleClass K)}
    (h : IsOpen (H : Set (IdeleClass K))) : H.FiniteIndex := by
  have : DiscreteTopology (IdeleClass K ⧸ H) := QuotientGroup.discreteTopology_iff.mpr h
  rw [Subgroup.finiteIndex_iff_finite_quotient, ← finite_univ_iff]
  have e : (QuotientGroup.mk' H) '' (modOne K) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H x
    refine ⟨x / sectionTime K (time K x), by simp [mem_modOne_iff_time], ?_⟩
    rw [map_div, show QuotientGroup.mk' H (sectionTime K _) = 1 from
      (QuotientGroup.eq_one_iff _).mpr (sectionTime_mem_of_isOpen h _), div_one]
  rw [← e]
  exact ((isCompact_modOne K).image QuotientGroup.continuous_mk).finite
    (isDiscrete_iff_discreteTopology.mpr inferInstance)

end IdeleClass

theorem sUnits_empty :
    sUnits (∅ : Set (Place K)) = (Idele.fromUnit K).range := by
  have h {x : Kˣ} (hx : x ∈ sUnits (K := K) ∅) : ∃ a : 𝓞 K, (a : K) = x := by
    rw [mem_sUnits, Idele.mem_level_empty] at hx
    exact (mem_ringOfIntegers_iff x.val).mpr fun v => by
      rw [← Place.norm_algebraMap, ← Idele.principal_apply_val]
      exact (hx v).1
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha⟩ := h hx
    obtain ⟨b, hb⟩ := h (inv_mem hx)
    have hab : a * b = 1 := Subtype.ext (by change (a : K) * b = 1; rw [ha, hb]; exact x.val_inv)
    exact ⟨⟨a, b, hab, by rwa [mul_comm]⟩, Units.ext ha⟩
  · rintro _ ⟨x, rfl⟩
    exact Idele.principal_fromUnit_mem_level _

namespace IdeleClass

variable {K}

theorem eq_top_of_eventually_single {H : Subgroup (IdeleClass K)}
    (hc : IsClosed (H : Set (IdeleClass K)))
    (h : ∀ᶠ v in cofinite, ∀ x, single v x ∈ H) : H = ⊤ := by
  classical
  let s := {v | ∀ x, single v x ∈ H}
  apply top_unique
  intro x _
  refine closure_minimal ?_ hc (dense_supported K (s := s) h x)
  rintro _ ⟨y, hy, rfl⟩
  rw [← (Idele.equiv K).symm_apply_apply y]
  apply (hc.preimage ((mk K).continuous.comp (Idele.equiv K).symm.continuous)).mem_of_tendsto
    (RestrictedProduct.tendsto_mulCut (Idele.equiv K y))
  apply Eventually.of_forall
  intro t
  change mk K ((Idele.equiv K).symm
    (RestrictedProduct.mulCut (t : Set (Place K)) (Idele.equiv K y))) ∈ H
  induction t using Finset.induction with
  | empty => simp
  | @insert v t hv ih =>
    rw [Finset.coe_insert, RestrictedProduct.mulCut_insert hv, map_mul, map_mul]
    refine mul_mem ?_ ih
    change mk K (Idele.single v (y v)) ∈ H
    rw [mk_single]
    by_cases hv : v ∈ s
    · exact hv _
    · simp [hy v hv]

theorem eq_top_of_single {H : Subgroup (IdeleClass K)}
    (hc : IsClosed (H : Set (IdeleClass K)))
    (h : ∀ v : FinPlace K, ∀ x, single v.toPlace x ∈ H) : H = ⊤ :=
  eq_top_of_eventually_single hc (Place.eventually_iff_finite.mpr (Eventually.of_forall h))

theorem mk_mem_level_iff (x : Idele K) (s : Set (Place K)) :
    mk K x ∈ level s ↔ ∃ a, x * Idele.principal K a ∈ Idele.level s := by
  rw [mem_level]
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨a, ha⟩ := (mk_eq_one (y / x)).mp (by rw [map_div, he, div_self'])
    exact ⟨a, by rwa [ha, mul_comm, div_mul_cancel]⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, ha, by simp⟩

variable (K) in
theorem level_empty_of_pid [IsPrincipalIdealRing (𝓞 K)] :
    level (K := K) ∅ = ⊤ := by
  have : Subsingleton (ClassGroup (𝓞 K)) :=
    Fintype.card_le_one_iff_subsingleton.mp card_classGroup_eq_one.le
  exact top_unique (fun x _ => (idealClass_eq_one x).mp (Subsingleton.elim _ _))

end IdeleClass

end OAI.NumberTheory.Langlands
