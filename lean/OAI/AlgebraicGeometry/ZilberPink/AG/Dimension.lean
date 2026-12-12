module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Components
public import OAI.AlgebraicGeometry.ZilberPink.AG.Subtype
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension

/-!
# Dimension via generic points
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y : Type} [Var X] [Var Y] {s t : Set X} {f : X → Y}

lemma dim_subset_le_iff {u : Set (model X).X} (hu : IsLocallyClosed u) (n : WithBot ℕ∞) :
    topologicalKrullDim u ≤ n ↔ ∀ x ∈ u, (Order.height x : WithBot ℕ∞) ≤ n := by
  obtain ⟨A,i,_,h,rfl⟩ := exists_reduced_sub _ _ hu
  rw [← i.hom.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq,
    Scheme.topologicalKrullDim_eq, Order.krullDim_eq_iSup_height, iSup_le_iff, forall_mem_range]
  simp only [(model X).π.height_eq_of_isPreimmersion i.hom]

lemma dimZ_le_dim_iff (n : ℕ) :
    dimZ s ≤ n ↔ topologicalKrullDim (schClosure s) ≤ n := by
  have h := lt_of_le_of_lt (topologicalKrullDim_subspace_le _ (schClosure s))
    ((model X).π.topologicalKrullDim_lt_top)
  unfold dimZ
  revert h
  generalize topologicalKrullDim (schClosure s) = d
  cases d with
  | bot => simp
  | coe d =>
    intro h
    have hd : d < ⊤ := WithBot.coe_lt_coe.mp h
    rw [WithBot.unbotD_coe, ← WithBot.coe_natCast, WithBot.coe_le_coe]
    exact (Nat.cast_le (α := ℕ∞)).symm.trans (by rw [ENat.natCast_toNat hd.ne])

lemma dimZ_le_iff (n : ℕ) :
    dimZ s ≤ n ↔ ∀ x ∈ schClosure s, Order.height x ≤ n := by
  rw [dimZ_le_dim_iff, dim_subset_le_iff isClosed_schClosure.isLocallyClosed]
  simp only [← WithBot.coe_natCast, WithBot.coe_le_coe]

lemma height_le_dimZ {x : (model X).X} (hx : x ∈ schClosure s) :
    Order.height x ≤ dimZ s :=
  (dimZ_le_iff _).mp le_rfl x hx

lemma dimZ_mono (h : s ⊆ t) : dimZ s ≤ dimZ t :=
  (dimZ_le_iff _).mpr fun _ hx => height_le_dimZ (schClosure_mono h hx)

lemma dimZ_mono_zcl (h : s ⊆ zcl t) : dimZ s ≤ dimZ t :=
  (dimZ_mono h).trans dimZ_zcl.le

@[simp] lemma dimZ_empty : dimZ (∅ : Set X) = 0 := by
  apply le_antisymm _ (Nat.zero_le _)
  rw [dimZ_le_iff]; simp [schClosure]

lemma dimZ_union (s t : Set X) : dimZ (s ∪ t) = max (dimZ s) (dimZ t) := by
  apply le_antisymm _ (max_le (dimZ_mono subset_union_left) (dimZ_mono subset_union_right))
  rw [dimZ_le_iff, schClosure, image_union, closure_union]
  rintro x (h|h)
  · exact (height_le_dimZ h).trans (Nat.cast_le.mpr (le_max_left ..))
  · exact (height_le_dimZ h).trans (Nat.cast_le.mpr (le_max_right ..))

lemma dimZ_biUnion {ι : Type*} (I : Finset ι) (a : ι → Set X) :
    dimZ (⋃ i ∈ I, a i) = I.sup (fun i => dimZ (a i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi h => rw [Finset.set_biUnion_insert, dimZ_union,h,Finset.sup_insert]

lemma dimZ_biUnion_le {ι : Type*} {I : Set ι} (hI : I.Finite) {a : ι → Set X} {n : ℕ}
    (h : ∀ i ∈ I, dimZ (a i) ≤ n) : dimZ (⋃ i ∈ I, a i) ≤ n := by
  simpa using ((dimZ_biUnion hI.toFinset a).le.trans (Finset.sup_le (a := n) (by simpa using h)))

lemma dimZ_components (s : Set X) : dimZ s = (components s).sup dimZ := by
  simpa only [iUnion_components] using dimZ_biUnion (components s) (fun t => t)

lemma dimZ_le_iff_comp (n : ℕ) : dimZ s ≤ n ↔ ∀ t, Comp s t → dimZ t ≤ n := by
  rw [dimZ_components,Finset.sup_le_iff]
  simp only [mem_components]

lemma exists_comp_dimZ (h : s.Nonempty) : ∃ t, Comp s t ∧ dimZ t = dimZ s := by
  have hn : (components s).Nonempty := by
    obtain ⟨x,hx⟩ := h
    obtain ⟨t,ht,_⟩ := exists_mem_comp hx
    exact ⟨t,mem_components.mpr ht⟩
  obtain ⟨t,ht,e⟩ := Finset.exists_mem_eq_sup _ hn dimZ
  exact ⟨t,mem_components.mp ht,by rw [dimZ_components s,e]⟩

def ZI.eta (h : ZI s) : (model X).X :=
  (isIrreducible_schClosure.mpr h).genericPoint

lemma ZI.generic (h : ZI s) : IsGenericPoint h.eta (schClosure s) :=
  (isIrreducible_schClosure.mpr h).closure_genericPoint isClosed_schClosure

lemma ZI.height_eta (h : ZI s) : Order.height h.eta = dimZ s := by
  have e := ENat.natCast_toNat ((model X).π.height_lt_top h.eta).ne
  refine (height_le_dimZ h.generic.mem).antisymm ?_
  conv_rhs => rw [← e]
  rw [Nat.cast_le, dimZ_le_iff, e]
  intro x hx
  exact Order.height_mono (h.generic.specializes hx)

lemma ZI.zcl_eq_zcl_of_dimZ (ht : ZI t) (hne : s.Nonempty)
    (a : s ⊆ AG.zcl t) (h : dimZ t ≤ dimZ s) :
    AG.zcl s = AG.zcl t := by
  obtain ⟨u,hu,e⟩ := exists_comp_dimZ hne
  have b : schClosure s ⊆ schClosure t := by
    rw [← schClosure_zcl (s := t)]
    exact schClosure_mono a
  have le : hu.zi.eta ≤ ht.eta :=
    ht.generic.specializes (b (schClosure_mono hu.subset hu.zi.generic.mem))
  have eq : hu.zi.eta = ht.eta := by
    by_contra w
    have l : hu.zi.eta < ht.eta := lt_of_le_not_ge le (fun z => w (Specializes.antisymm z le).eq)
    have k := Order.height_strictMono l ((model X).π.height_lt_top _)
    rw [height_eta, height_eta, Nat.cast_lt,e] at k
    exact k.not_ge h
  rw [← preimage_schClosure,← preimage_schClosure]
  congr 1
  refine b.antisymm ?_
  rw [← ht.generic.def,← eq,hu.zi.generic.def]
  exact schClosure_mono hu.subset

lemma ZI.eq_of_dimZ (ht : ZI t) (hne : s.Nonempty) (hs : ZC s)
    (a : s ⊆ t) (h : dimZ t ≤ dimZ s) : s = t :=
  a.antisymm (by rw [← hs.zcl_eq,ht.zcl_eq_zcl_of_dimZ hne (a.trans subset_zcl) h]; exact subset_zcl)

lemma schClosure_image (hf : Morph f) (s : Set X) :
    schClosure (f '' s) = closure (hf.arrow.hom '' schClosure s) := by
  rw [schClosure,schClosure,closure_image_closure hf.arrow.hom.continuous,
    image_image,image_image]
  simp_rw [hf.hom_supp]

lemma ZI.eta_image (h : ZI s) (hf : Morph f) :
    (h.image hf).eta = hf.arrow.hom h.eta := by
  apply (h.image hf).generic.eq
  rw [schClosure_image hf]
  exact h.generic.image hf.arrow.hom.continuous

lemma dimZ_image_components (f : X → Y) (s : Set X) :
    dimZ (f '' s) = (components s).sup (fun u => dimZ (f '' u)) := by
  conv_lhs => rw [← iUnion_components s]
  rw [image_iUnion₂, dimZ_biUnion]

lemma dimZ_image_le (hf : Morph f) (s : Set X) :
    dimZ (f '' s) ≤ dimZ s := by
  rw [dimZ_image_components, dimZ_components]
  apply Finset.sup_mono_fun
  intro u hu
  have h := (mem_components.mp hu).zi
  change dimZ (f '' u) ≤ _
  rw [← Nat.cast_le (α := ℕ∞), ← h.height_eta, ← (h.image hf).height_eta, h.eta_image hf]
  exact (model Y).π.height_apply_le _ _

lemma Imm.dimZ_image (hf : Imm f) (s : Set X) :
    dimZ (f '' s) = dimZ s := by
  have := hf.prop
  rw [dimZ_image_components, dimZ_components]
  apply Finset.sup_congr rfl
  intro u hu
  have h := (mem_components.mp hu).zi
  change dimZ (f '' u) = _
  rw [← Nat.cast_inj (R := ℕ∞), ← h.height_eta, ← (h.image hf.morph).height_eta, h.eta_image hf.morph]
  exact (model Y).π.height_eq_of_isPreimmersion _ _

lemma dimZ_subtype [Fact (ZLC s)] :
    dimZ (univ : Set s) = dimZ s := by
  rw [← imm_val.dimZ_image (univ : Set s), image_univ, Subtype.range_val]

@[simp] lemma dimZ_singleton (x : X) : dimZ ({x} : Set X) = 0 := by
  apply le_antisymm _ (Nat.zero_le _)
  rw [dimZ_le_dim_iff, schClosure, image_singleton,
    (isClosed_supp_singleton x).closure_eq, Nat.cast_zero]
  exact topologicalKrullDim_zero_of_discreteTopology _

lemma ZI.exists_singleton (h : ZI s) (d : dimZ s = 0) :
    ∃ x, s = ({x} : Set X) := by
  obtain ⟨x,hx⟩ := h.nonempty
  exact ⟨x, (h.eq_of_dimZ zi_singleton.nonempty zc_singleton
    (singleton_subset_iff.mpr hx) (d.le.trans (Nat.zero_le _))).symm⟩

lemma dimZ_eq_zero : dimZ s = 0 ↔ s.Finite := by
  constructor
  · intro h
    rw [← iUnion_components s]
    refine (components s).finite_toSet.biUnion ?_
    intro t ht
    have k := mem_components.mp ht
    obtain ⟨x,rfl⟩ := k.zi.exists_singleton
      (le_antisymm ((dimZ_mono k.subset).trans h.le) (Nat.zero_le _))
    exact finite_singleton _
  · intro h
    induction s, h using Finite.induction_on with
    | empty => exact dimZ_empty
    | insert _ _ h => rw [← singleton_union,dimZ_union,h,dimZ_singleton,max_self]

end OAI.AlgebraicGeometry.ZilberPink.AG
