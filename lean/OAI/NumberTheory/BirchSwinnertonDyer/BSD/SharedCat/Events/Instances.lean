module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Closed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Complete
public import Mathlib.Topology.Separation.Profinite
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Completeness properties for length categories

* On a profinite space, clopen projectors extend (by closed reconstruction).
* Commuting idempotents give clopen projectors on a Boolean cube. We see this by
  passing to a commutative subring: idempotents are identified with clopens of its
  spectrum, and we just pull back along the continuous map classifying the given family.
* `HasCube` and `HasPasting` instances.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter TopologicalSpace _root_.CategoryTheory CategoryTheory Limits
open OAI.NumberTheory.BirchSwinnertonDyer (CategoryTheory.End.coeHom)

namespace BSD.SharedCat.Events

open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {X : Type*} [TopologicalSpace X]
  {C : Type*} [Category* C] [Abelian C] {V : C}

/-- Boolean algebra laws for projectors on clopens. -/
structure ClopenLaws {R : Type*} [Ring R] (p : Clopens X → R) : Prop where
  top : p ⊤ = 1
  compl (s : Clopens X) : p sᶜ = 1 - p s
  inf (s t : Clopens X) : p (s ⊓ t) = p s * p t

namespace ClopenLaws

section

variable {R : Type*} [Ring R] {p : Clopens X → R} (h : ClopenLaws p)
include h


theorem map {S : Type*} [Ring S] (φ : R →+* S) : ClopenLaws (φ ∘ p) where
  top := by rw [Function.comp_apply, h.top, map_one]
  compl _ := by rw [Function.comp_apply, h.compl, map_sub, map_one]; rfl
  inf _ _ := by rw [Function.comp_apply, h.inf, map_mul]; rfl

theorem bot : p ⊥ = 0 := by rw [← compl_top, h.compl, h.top, sub_self]

theorem idempotent (s) : IsIdempotentElem (p s) := by
  rw [IsIdempotentElem, ← h.inf, inf_idem]

theorem commute (s t) : Commute (p s) (p t) := by
  show _ * _ = _ * _
  rw [← h.inf, ← h.inf, inf_comm]

theorem sup' (s t) : p (s ⊔ t) = p s + p (t ⊓ sᶜ) := by
  rw [sup_comm, ← compl_compl (t ⊔ s), compl_sup, h.compl, h.inf, h.compl t,
    sub_mul, one_mul, sub_sub_eq_add_sub, add_sub_right_comm, h.inf, h.compl, sub_sub_cancel]

end


variable {p : Clopens X → End V} (h : ClopenLaws p)
include h

private theorem idem (s) : (p s).coeHom ≫ (p s).coeHom = (p s).coeHom :=
  congrArg End.coeHom (h.idempotent s)


theorem image_mono {s t} (hst : s ≤ t) :
    imageSubobject (p s).coeHom ≤ imageSubobject (p t).coeHom := by
  rw [Subobject.image_le_image_idem_iff _ (h.idem t), ← End.coeHom_mul, ← h.inf,
    inf_eq_right.mpr hst]

theorem image_compl (s) :
    imageSubobject (p sᶜ).coeHom = kernelSubobject (p s).coeHom := by
  rw [h.compl, End.coeHom_sub, End.coeHom_one, Subobject.image_id_sub_of_idem (h.idem s)]

theorem disjoint_image {s t : Clopens X} (hd : Disjoint (s : Set X) (t : Set X)) :
    Disjoint (imageSubobject (p s).coeHom) (imageSubobject (p t).coeHom) :=
  (Subobject.isCompl_image_kernel (h.idem s)).disjoint.mono_right
    ((h.image_mono (show t ≤ sᶜ from hd.symm.subset_compl_right)).trans (h.image_compl s).le)

theorem image_sup (s t) :
    imageSubobject (p (s ⊔ t)).coeHom =
      imageSubobject (p s).coeHom ⊔ imageSubobject (p t).coeHom := by
  refine le_antisymm ?_ (sup_le (h.image_mono le_sup_left) (h.image_mono le_sup_right))
  rw [h.sup', End.coeHom_add, ← Subobject.push_top]
  apply Subobject.push_add_le_same
  · rw [Subobject.push_top]; exact le_sup_left
  · rw [Subobject.push_top]
    exact (h.image_mono inf_le_left).trans le_sup_right

end ClopenLaws


section Profinite

variable [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]

theorem isClosedBasis_clopen : IsClosedBasis {s : Set X | IsClopen s} where
  closed _ hs := IsClopen.isClosed hs
  union_mem _ _ := IsClopen.union
  insert _ _ hs ht h := by
    obtain ⟨b,hb,hsb,hbt⟩ := exists_clopen_of_closed_subset_open hs ht h
    exact ⟨b,hb,by rw [hb.isOpen.interior_eq]; exact hsb,hbt⟩

variable [MeasurableSpace X] [BorelSpace X] [Length C]

theorem ClopenLaws.exists_regular [Length.Complete C] {p : Clopens X → End V}
    (h : ClopenLaws p) :
    ∃ E : Events X (End V), E.IsCountablyAdditive ∧ E.measure.Regular ∧
      ∀ s : Clopens X, E s = p s := by
  classical
  let U (s) := if hs : IsClopen s then imageSubobject (p ⟨s,hs⟩).coeHom else ⊥
  have hu {s} (hs : IsClopen s) : U s = imageSubobject (p ⟨s,hs⟩).coeHom := _root_.dite_eq_left hs
  have hl : HasClosedLawsOn {s | IsClopen s} U := by
    constructor
    · rw [hu isClopen_univ]
      change imageSubobject (p ⊤).coeHom = ⊤
      rw [h.top, End.coeHom_one, ← Subobject.push_top, Subobject.push_id]
    · intro s t hs ht hd
      rw [hu hs, hu ht]
      exact h.disjoint_image hd
    · intro s t hs ht
      rw [hu (IsClopen.union hs ht), hu hs, hu ht]
      exact h.image_sup ⟨s,hs⟩ ⟨t,ht⟩
  let E := hl.events isClosedBasis_clopen

  refine ⟨E, hl.isCountablyAdditive _, hl.regular _, ?_⟩
  have he (s : Clopens X) : E.obj s = imageSubobject (p s).coeHom :=
    (hl.obj_open _ s.isClopen s.isClopen.isOpen).trans (hu s.isClopen)
  intro s
  apply End.coeHom_injective
  rw [Subobject.idem_eq_iff (E.comp_self _) (h.idem s),
    ← E.obj_compl s.isClopen.isOpen.measurableSet, ← h.image_compl]
  exact ⟨(he s).le, (he sᶜ).le⟩

theorem IsCountablyAdditive.ext_clopen {E F : Events X (End V)}
    [E.measure.WeaklyRegular] [F.measure.WeaklyRegular]
    (hE : E.IsCountablyAdditive) (hF : F.IsCountablyAdditive)
    (h : ∀ s : Clopens X, E s = F s) : E = F :=
  hE.eq_of_basis hF isClosedBasis_clopen fun s (hs : IsClopen s) => by
    have he : E s = F s := h ⟨s,hs⟩
    rw [hs.isOpen.interior_eq, ← E.image_eq_obj, he, F.image_eq_obj]

end Profinite


section Cube

variable {ι : Type*}

@[expose] def bit (i : ι) : Clopens (ι → Bool) :=
  ⟨{x | x i = true}, (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply i)⟩


open PrimeSpectrum in
private theorem clopen_cube_comm {R : Type*} [CommRing R] (a : ι → R)
    (hid : ∀ i, IsIdempotentElem (a i)) :
    ∃ p : Clopens (ι → Bool) → R, ClopenLaws p ∧ ∀ i, p (bit i) = a i := by
  classical
  let e := isIdempotentElemEquivClopens (R := R)
  let c (i) := e ⟨a i, hid i⟩
  let f (x : PrimeSpectrum R) (i) := if x ∈ c i then true else false
  have hf : Continuous f := by
    refine continuous_pi fun i => continuous_if ?_ continuousOn_const continuousOn_const
    intro x hx
    change x ∈ frontier (c i : Set (PrimeSpectrum R)) at hx
    rw [(c i).isClopen.frontier_eq] at hx
    exact hx.elim
  let g (s : Clopens (ι → Bool)) : Clopens (PrimeSpectrum R) :=
    ⟨f ⁻¹' s, s.isClopen.preimage hf⟩
  refine ⟨fun s => (e.symm (g s)).val, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact congrArg Subtype.val (isIdempotentElemEquivClopens_symm_top (R := R))
  · exact fun s => congrArg Subtype.val (isIdempotentElemEquivClopens_symm_compl (g s))
  · exact fun s t => congrArg Subtype.val (isIdempotentElemEquivClopens_symm_inf (g s) (g t))
  · intro i
    have : g (bit i) = e ⟨a i, hid i⟩ := by
      ext x
      change f x i = true ↔ x ∈ c i
      simp [f]
    dsimp only
    rw [this, e.symm_apply_apply]


open scoped IsMulCommutative in
theorem clopen_cube {R : Type*} [Ring R] (a : ι → R)
    (hid : ∀ i, IsIdempotentElem (a i)) (hc : ∀ i j, Commute (a i) (a j)) :
    ∃ p : Clopens (ι → Bool) → R, ClopenLaws p ∧ ∀ i, p (bit i) = a i := by
  let S := Subring.closure (range a)
  have : IsMulCommutative S := Subring.isMulCommutative_closure (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact hc i j)
  obtain ⟨p,h,ha⟩ := clopen_cube_comm (fun i => (⟨a i, Subring.subset_closure
    (mem_range_self _)⟩ : S)) (fun i => Subtype.ext (hid i))
  exact ⟨_, h.map S.subtype, fun i => congrArg S.subtype (ha i)⟩

variable [Length C] [Length.Complete C]

theorem regular_cube [MeasurableSpace (ι → Bool)] [BorelSpace (ι → Bool)] (a : ι → End V)
    (hid : ∀ i, IsIdempotentElem (a i)) (hc : ∀ i j, Commute (a i) (a j)) :
    ∃ E : Events (ι → Bool) (End V), E.IsCountablyAdditive ∧ E.measure.Regular ∧
      ∀ i, E {x | x i = true} = a i := by
  obtain ⟨p,h,ha⟩ := clopen_cube a hid hc
  obtain ⟨E,hE,hr,hp⟩ := h.exists_regular
  exact ⟨E,hE,hr,fun i => (hp (bit i)).trans (ha i)⟩


theorem measurable_cube (a : ι → End V)
    (hid : ∀ i, IsIdempotentElem (a i)) (hc : ∀ i j, Commute (a i) (a j)) :
    ∃ E : Events (ι → Bool) (End V), E.IsCountablyAdditive ∧
      ∀ i, E {x | x i = true} = a i := by
  let m := (inferInstance : MeasurableSpace (ι → Bool))
  have hb (i : ι) : MeasurableSet {x : ι → Bool | x i = true} := measurableSet_bit i
  let := borel (ι → Bool)
  have : BorelSpace (ι → Bool) := ⟨rfl⟩
  obtain ⟨E,hE,_,ha⟩ := regular_cube a hid hc
  have hm : @Measurable _ _ (borel _) m (id : (ι → Bool) → (ι → Bool)) :=
    measurable_pi_iff.mpr fun i => (continuous_apply i).measurable
  refine ⟨_, hE.push (mY := m) id hm, fun i => ?_⟩
  rw [push_apply (mY := m) _ _ _ (hb i)]
  exact ha i

instance : HasCube (End V) := ⟨measurable_cube⟩

end Cube


section Paste

open scoped Function

variable [Length C] {W : C} {Y ι : Type*} [MeasurableSpace Y]
  (E : Events Y (End V)) {s : ι → Set Y} (hs : ∀ i, MeasurableSet (s i))
  (hd : Pairwise (Disjoint on s))

include hs hd
theorem summable_size : Summable (fun i => size (E.obj (s i))) := by
  refine summable_of_sum_le (c := len V) (fun _ => size_nonneg _) fun I => ?_
  rw [← E.size_obj_biUnion_finset hs hd]
  exact size_le_len _

variable [Length.Complete C]

theorem summable_pre (f : ι → (V ⟶ W)) :
    Summable (fun i => (E (s i)).coeHom ≫ f i) :=
  (E.summable_size hs hd).of_norm_bounded fun _ => rk_comp_le_left ..

theorem pre_paste (f : ι → (V ⟶ W)) (i) :
    (E (s i)).coeHom ≫ (∑' j, (E (s j)).coeHom ≫ f j) = (E (s i)).coeHom ≫ f i := by
  have h := (E.summable_pre hs hd f).hasSum.map (Preadditive.leftComp W (E (s i)).coeHom)
    (RankMetric.lipschitzWith_pre _).continuous
  refine h.tsum_eq.symm.trans ?_
  change (∑' j, (E (s i)).coeHom ≫ (E (s j)).coeHom ≫ f j) = _
  rw [tsum_eq_single i, E.comp_self_assoc]
  intro j hj
  rw [← Category.assoc, ← End.coeHom_mul, E.mul_of_disjoint (hd hj),
    End.coeHom_zero, zero_comp]


theorem summable_post (f : ι → (W ⟶ V)) :
    Summable (fun i => f i ≫ (E (s i)).coeHom) :=
  (E.summable_size hs hd).of_norm_bounded fun _ => rk_comp_le_right ..

theorem post_paste (f : ι → (W ⟶ V)) (i) :
    (∑' j, f j ≫ (E (s j)).coeHom) ≫ (E (s i)).coeHom = f i ≫ (E (s i)).coeHom := by
  have h := (E.summable_post hs hd f).hasSum.map (Preadditive.rightComp W (E (s i)).coeHom)
    (RankMetric.lipschitzWith_post _).continuous
  refine h.tsum_eq.symm.trans ?_
  change (∑' j, (f j ≫ (E (s j)).coeHom) ≫ (E (s i)).coeHom) = _
  rw [tsum_eq_single i, Category.assoc, E.comp_self]
  intro j hj
  rw [Category.assoc, ← End.coeHom_mul, E.mul_of_disjoint (hd hj.symm),
    End.coeHom_zero, comp_zero]

end Paste

instance [Length C] [Length.Complete C] : HasPasting (End V) where
  exists_paste E _ a :=
    ⟨End.coeEnd (∑' j, (E {j}).coeHom ≫ (a j).coeHom), E.pre_paste measurableSet_singleton
      (fun _ _ hij => disjoint_singleton.mpr hij) (fun i => (a i).coeHom)⟩

end BSD.SharedCat.Events

end OAI.NumberTheory.BirchSwinnertonDyer
