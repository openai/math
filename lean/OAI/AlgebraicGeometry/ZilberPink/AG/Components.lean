module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Support

/-!
# Irreducible components
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open TopologicalSpace
attribute [local instance high] zar

variable {X Y : Type} [Var X] [Var Y] {s t u v : Set X}

lemma zi_iff_closed : ZI s ↔ s.Nonempty ∧
    ∀ u v, ZC u → ZC v → s ⊆ u ∪ v → s ⊆ u ∨ s ⊆ v :=
  and_congr_right (fun _ => isPreirreducible_iff_isClosed_union_isClosed)

lemma ZI.subset_union (h : ZI s) (hu : ZC u) (hv : ZC v)
    (hs : s ⊆ u ∪ v) : s ⊆ u ∨ s ⊆ v :=
  (zi_iff_closed.mp h).2 _ _ hu hv hs

lemma ZI.subset_sUnion (h : ZI s) {a : Set (Set X)} (ha : a.Finite) (hc : ∀ u ∈ a, ZC u)
    (hs : s ⊆ ⋃₀ a) : ∃ u ∈ a, s ⊆ u := by
  have k := isIrreducible_iff_sUnion_isClosed.mp h ha.toFinset
  simp only [Finite.mem_toFinset, Finite.coe_toFinset] at k
  exact k hc hs

lemma ZI.subset_iUnion {ι : Sort*} [Finite ι] {a : ι → Set X}
    (h : ZI s) (hc : ∀ i, ZC (a i)) (hs : s ⊆ ⋃ i, a i) : ∃ i, s ⊆ a i := by
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := h.subset_sUnion (finite_range a) (forall_mem_range.mpr hc) hs
  exact ⟨i,hi⟩

lemma ZI.subset_biUnion {ι : Type*} {I : Set ι} {a : ι → Set X}
    (h : ZI s) (hI : I.Finite) (hc : ∀ i ∈ I, ZC (a i))
    (hs : s ⊆ ⋃ i ∈ I, a i) : ∃ i ∈ I, s ⊆ a i := by
  have := hI.fintype
  rw [biUnion_eq_iUnion] at hs
  obtain ⟨⟨i,hi⟩,h⟩ := h.subset_iUnion (fun i : I => hc i i.2) hs
  exact ⟨i,hi,h⟩

lemma ZI.of_zcl_eq (h : ZI s) (e : AG.zcl t = AG.zcl s) : ZI t :=
  zi_zcl.mp (e.symm ▸ h.zcl)

lemma ZI.mono (h : ZI s) (a : s ⊆ t) (b : t ⊆ AG.zcl s) : ZI t :=
  h.of_zcl_eq ((zcl_minimal b zc_zcl).antisymm (zcl_mono a))

lemma ZI.subset_zcl_inter (h : ZI s) (hu : ZO u) (hn : (s ∩ u).Nonempty) :
    s ⊆ AG.zcl (s ∩ u) :=
  subset_closure_inter_of_isPreirreducible_of_isOpen h.2 hu hn

lemma ZI.zcl_inter (h : ZI s) (hu : ZO u) (hn : (s ∩ u).Nonempty) :
    AG.zcl (s ∩ u) = AG.zcl s :=
  (zcl_mono inter_subset_left).antisymm (zcl_minimal (h.subset_zcl_inter hu hn) zc_zcl)

lemma ZI.inter (h : ZI s) (hu : ZO u) (hn : (s ∩ u).Nonempty) : ZI (s ∩ u) :=
  h.of_zcl_eq (h.zcl_inter hu hn)

/-- `Comp s t` means `t` is an irreducible component of `s`. No constructibility assumed. -/
def Comp (s t : Set X) : Prop :=
  ZI t ∧ t ⊆ s ∧ ∀ u, ZI u → t ⊆ u → u ⊆ s → t = u

namespace Comp

lemma zi (h : Comp s t) : ZI t := h.1
lemma nonempty (h : Comp s t) : t.Nonempty := h.1.nonempty
lemma subset (h : Comp s t) : t ⊆ s := h.2.1
lemma maximal (h : Comp s t) (hu : ZI u) (a : t ⊆ u) (b : u ⊆ s) : t = u :=
  h.2.2 u hu a b

lemma eq_of_subset (h : Comp s t) (k : Comp s u) (a : t ⊆ u) : t = u :=
  h.maximal k.zi a k.subset

lemma inter_zcl (h : Comp s t) : s ∩ zcl t = t := by
  have a : t ⊆ s ∩ zcl t := subset_inter h.subset subset_zcl
  exact (h.maximal (h.zi.mono a inter_subset_right) a inter_subset_left).symm

lemma eq_of_subset_zcl (h : Comp s t) (k : Comp s u) (a : t ⊆ zcl u) : t = u := by
  apply h.eq_of_subset k
  rw [← k.inter_zcl]
  exact subset_inter h.subset a

lemma zc (h : Comp s t) (hs : ZC s) : ZC t := by
  rw [← h.inter_zcl]; exact hs.inter zc_zcl

lemma zlc (h : Comp s t) (hs : ZLC s) : ZLC t := by
  rw [← h.inter_zcl]; exact hs.inter zc_zcl.zlc

lemma zk (h : Comp s t) (hs : ZK s) : ZK t := by
  rw [← h.inter_zcl]; exact hs.inter zc_zcl.zk

lemma restrict (h : Comp s t) (a : t ⊆ u) (b : u ⊆ s) : Comp u t :=
  ⟨h.zi,a,fun _ hv htv hvu => h.maximal hv htv (hvu.trans b)⟩

end Comp

@[simp] lemma comp_self : Comp s s ↔ ZI s :=
  ⟨Comp.zi, fun h => ⟨h, subset_rfl, fun _ _ => Subset.antisymm⟩⟩

private lemma comp_of_subspace {p : Set s} (hp : p ∈ irreducibleComponents s) :
    Comp s (Subtype.val '' p) := by
  have hi := IsInducing.subtypeVal (t := s)
  refine ⟨(irreducible_image_iff hi).mpr hp.1, image_subset_iff.mpr (fun x _ => x.2), ?_⟩
  intro u hu hpu hus
  have e : Subtype.val '' (Subtype.val ⁻¹' u : Set s) = u :=
    image_preimage_eq_of_subset (by rwa [Subtype.range_val])
  have k := hp.2 ((irreducible_image_iff hi).mp (e.symm ▸ hu)) (image_subset_iff.mp hpu)
  exact hpu.antisymm (e ▸ image_mono k)

private lemma subset_image_comp (ht : ZI t) (hts : t ⊆ s) :
    ∃ p ∈ irreducibleComponents s, t ⊆ Subtype.val '' p := by
  have e : Subtype.val '' (Subtype.val ⁻¹' t : Set s) = t :=
    image_preimage_eq_of_subset (by rwa [Subtype.range_val])
  obtain ⟨p,hp,k⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
    ((irreducible_image_iff IsInducing.subtypeVal).mp (e.symm ▸ ht))
  exact ⟨p,hp,e ▸ image_mono k⟩

lemma ZI.exists_comp (ht : ZI t) (hts : t ⊆ s) : ∃ u, Comp s u ∧ t ⊆ u := by
  obtain ⟨p,hp,k⟩ := subset_image_comp ht hts
  exact ⟨_,comp_of_subspace hp,k⟩

lemma exists_mem_comp {x : X} (hx : x ∈ s) : ∃ u, Comp s u ∧ x ∈ u := by
  simpa using zi_singleton.exists_comp (singleton_subset_iff.mpr hx)

lemma finite_comp (s : Set X) : {t | Comp s t}.Finite := by
  refine (NoetherianSpace.finite_irreducibleComponents.image
    (fun p : Set s => Subtype.val '' p)).subset ?_
  intro t (ht : Comp s t)
  obtain ⟨p,hp,k⟩ := subset_image_comp ht.zi ht.subset
  exact ⟨p,hp,(ht.eq_of_subset (comp_of_subspace hp) k).symm⟩

/-- Finite set of irreducible components. -/
def components (s : Set X) : Finset (Set X) :=
  (finite_comp s).toFinset

@[simp] lemma mem_components : t ∈ components s ↔ Comp s t :=
  Finite.mem_toFinset _

instance : Finite {t | Comp s t} := finite_comp s
instance : Finite {t // Comp s t} := finite_comp s

lemma iUnion_comp (s : Set X) : (⋃ t, ⋃ _ : Comp s t, t) = s := by
  ext x
  rw [mem_iUnion₂]
  exact ⟨fun ⟨_,h,k⟩ => h.subset k, fun hx => by obtain ⟨u,h,k⟩ := exists_mem_comp hx; exact ⟨u,h,k⟩⟩

lemma iUnion_components (s : Set X) : (⋃ t ∈ components s, t) = s := by
  simp only [mem_components, iUnion_comp]

@[simp] lemma components_empty : components (∅ : Set X) = ∅ := by
  ext t
  simp only [mem_components,Finset.notMem_empty,iff_false]
  exact fun h => h.nonempty.mono h.subset |>.ne_empty rfl

lemma ZI.components_eq (h : ZI s) : components s = {s} := by
  ext t
  rw [mem_components,Finset.mem_singleton]
  exact ⟨fun k => k.maximal h k.subset subset_rfl, fun e => e.symm ▸ comp_self.mpr h⟩

lemma zc_biUnion {ι : Type*} {I : Set ι} {a : ι → Set X} (hI : I.Finite) (hc : ∀ i ∈ I, ZC (a i)) :
    ZC (⋃ i ∈ I, a i) := by
  have := hI.fintype
  rw [biUnion_eq_iUnion]
  exact zc_iUnion fun i => hc i i.2

lemma ZI.exists_comp_zcl (ht : ZI t) (h : t ⊆ AG.zcl s) :
    ∃ u, Comp s u ∧ t ⊆ AG.zcl u := by
  apply ht.subset_biUnion (finite_comp s) (fun _ _ => zc_zcl)
  refine h.trans (zcl_minimal ?_ (zc_biUnion (finite_comp s) (fun _ _ => zc_zcl)))
  exact fun _ hx => by obtain ⟨u,k,w⟩ := exists_mem_comp hx; exact mem_biUnion k (subset_zcl w)

lemma Comp.zcl (h : Comp s t) : Comp (zcl s) (zcl t) := by
  refine ⟨h.zi.zcl, zcl_mono h.subset, ?_⟩
  intro u hu a b
  obtain ⟨v,k,w⟩ := hu.exists_comp_zcl b
  obtain rfl := h.eq_of_subset_zcl k (subset_zcl.trans (a.trans w))
  exact a.antisymm w

lemma comp_zcl_iff : Comp (zcl s) t ↔ ∃ u, Comp s u ∧ t = zcl u := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨u,k,w⟩ := h.zi.exists_comp_zcl h.subset
    exact ⟨u,k,h.eq_of_subset k.zcl w⟩
  · rintro ⟨u,k,rfl⟩; exact k.zcl

lemma Comp.inter (h : Comp s t) (hu : ZO u) (hn : (t ∩ u).Nonempty) :
    Comp (s ∩ u) (t ∩ u) := by
  refine ⟨h.zi.inter hu hn, inter_subset_inter_left u h.subset, ?_⟩
  intro v hv a b
  obtain ⟨w,k,c⟩ := hv.exists_comp (b.trans inter_subset_left)
  obtain rfl := h.eq_of_subset_zcl k
    ((h.zi.subset_zcl_inter hu hn).trans (zcl_mono (a.trans c)))
  exact a.antisymm (subset_inter c (b.trans inter_subset_right))

lemma comp_inter_iff (hu : ZO u) :
    Comp (s ∩ u) t ↔ t.Nonempty ∧ ∃ v, Comp s v ∧ t = v ∩ u := by
  refine ⟨fun h => ⟨h.nonempty,?_⟩, ?_⟩
  · obtain ⟨v,k,c⟩ := h.zi.exists_comp (h.subset.trans inter_subset_left)
    have d := subset_inter c (h.subset.trans inter_subset_right)
    exact ⟨v,k,h.eq_of_subset (k.inter hu (h.nonempty.mono d)) d⟩
  · rintro ⟨hn,v,k,rfl⟩
    exact k.inter hu hn

lemma Comp.exists_open (h : Comp s t) :
    ∃ u, ZO u ∧ (t ∩ u).Nonempty ∧ s ∩ u ⊆ t := by
  let I := {v | Comp s v} \ {t}
  have hI : I.Finite := (finite_comp s).sdiff
  let b := ⋃ v ∈ I, AG.zcl v
  have c : ZC b := zc_biUnion hI fun _ _ => zc_zcl
  refine ⟨_,c.compl,?_,?_⟩
  · apply not_subset.mp
    intro hs
    obtain ⟨v,⟨k,hn⟩,w⟩ := h.zi.subset_biUnion hI (fun _ _ => zc_zcl) hs
    exact hn (h.eq_of_subset_zcl k w).symm
  · rintro x ⟨a,n⟩
    obtain ⟨v,k,hx⟩ := exists_mem_comp a
    by_cases e : v = t
    · exact e ▸ hx
    exact (n (mem_biUnion (show v ∈ I from ⟨k,e⟩) (subset_zcl hx))).elim

end OAI.AlgebraicGeometry.ZilberPink.AG
