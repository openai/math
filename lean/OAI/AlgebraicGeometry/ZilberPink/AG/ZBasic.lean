module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Morph
public import Mathlib.Topology.NoetherianSpace
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-!
# Zariski topology

This file is primarily topology. We provide both
name wrappers for Zariski topology (`ZI`, `zcl` etc.) and lemmas for
use when `attribute [local instance high] zar`.

Morphisms are continuous in both topologies.

-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y Z : Type} [Var X] [Var Y] [Var Z]
  {f : X → Y} {g : Y → Z}

variable {s t : Set X}

lemma range_supp : range (supp : X → _) = closedPoints (model X).X := by
  let e := (points X).trans (model X).ratPtEquivClosed
  change range (Subtype.val ∘ e) = _
  rw [range_comp, Equiv.range_eq_univ, image_univ, Subtype.range_val]

@[fun_prop] lemma continuous_supp : Continuous (supp : X → _) :=
  Scheme.pt.continuous_support.comp
    (continuous_subtype_val.comp (pointsHomeo X).continuous)

lemma continuous_to_zar : Continuous[Var.topology, zar X] (@id X) :=
  continuous_induced_rng.mpr continuous_supp

lemma ZC.isClosed (h : ZC s) : IsClosed s :=
  @IsClosed.preimage X X _ (zar X) _ continuous_to_zar _ h

lemma ZO.isOpen (h : ZO s) : IsOpen s :=
  @IsOpen.preimage X X _ (zar X) _ continuous_to_zar _ h

lemma ZLC.isLocallyClosed (h : ZLC s) : IsLocallyClosed s :=
  @IsLocallyClosed.preimage X X _ (zar X) _ h _ continuous_to_zar

open TopologicalSpace

attribute [local instance high] zar

lemma supp_isEmbedding : IsEmbedding (supp : X → _) :=
  ⟨⟨rfl⟩, supp_injective⟩

instance : NoetherianSpace X :=
  supp_isEmbedding.isInducing.noetherianSpace

instance : T1Space X where
  t1 x := by
    have h : IsClosed ({supp x} : Set _) :=
      show supp x ∈ closedPoints _ from by rw [← range_supp (X := X)]; exact mem_range_self _
    have e : supp ⁻¹' {supp x} = {x} := ext fun _ => supp_injective.eq_iff
    simpa only [e] using h.preimage supp_isEmbedding.continuous

@[simp] lemma zc_empty : ZC (∅ : Set X) := isClosed_empty
@[simp] lemma zc_univ : ZC (univ : Set X) := isClosed_univ

lemma ZC.compl (h : ZC s) : ZO sᶜ := (show IsClosed s from h).isOpen_compl

lemma ZC.sdiff (h : ZC s) (h' : ZO t) : ZC (s \ t) := IsClosed.sdiff h h'

lemma ZC.union (h : ZC s) (h' : ZC t) : ZC (s ∪ t) := IsClosed.union h h'

lemma zc_iUnion {ι : Sort*} [Finite ι] {u : ι → Set X}
    (h : ∀ i, ZC (u i)) : ZC (⋃ i, u i) :=
  isClosed_iUnion_of_finite h

lemma ZC.inter (h : ZC s) (h' : ZC t) : ZC (s ∩ t) := IsClosed.inter h h'

lemma zc_iInter {ι : Sort*} {u : ι → Set X}
    (h : ∀ i, ZC (u i)) : ZC (⋂ i, u i) :=
  isClosed_iInter h

lemma ZC.preimage {s : Set Y} (hs : ZC s) (hf : Morph f) : ZC (f ⁻¹' s) :=
  IsClosed.preimage hf.zcontinuous hs

lemma ZC.zlc (h : ZC s) : ZLC s := IsClosed.isLocallyClosed h

@[simp] lemma zo_empty : ZO (∅ : Set X) := isOpen_empty
@[simp] lemma zo_univ : ZO (univ : Set X) := isOpen_univ

lemma ZO.compl (h : ZO s) : ZC sᶜ := IsOpen.isClosed_compl h

lemma ZO.sdiff (h : ZO s) (h' : ZC t) : ZO (s \ t) := IsOpen.sdiff h h'

lemma ZO.union (h : ZO s) (h' : ZO t) : ZO (s ∪ t) := IsOpen.union h h'

lemma zo_iUnion {ι : Sort*} {u : ι → Set X}
    (h : ∀ i, ZO (u i)) : ZO (⋃ i, u i) :=
  isOpen_iUnion h

lemma ZO.inter (h : ZO s) (h' : ZO t) : ZO (s ∩ t) := IsOpen.inter h h'

lemma zo_iInter {ι : Sort*} [Finite ι] {u : ι → Set X}
    (h : ∀ i, ZO (u i)) : ZO (⋂ i, u i) :=
  isOpen_iInter_of_finite h

lemma ZO.preimage {s : Set Y} (hs : ZO s) (hf : Morph f) : ZO (f ⁻¹' s) :=
  IsOpen.preimage hf.zcontinuous hs

lemma ZO.zlc (h : ZO s) : ZLC s := IsOpen.isLocallyClosed h

@[simp] lemma zk_empty : ZK (∅ : Set X) := IsConstructible.empty
@[simp] lemma zk_univ : ZK (univ : Set X) := IsConstructible.univ

lemma ZK.compl (h : ZK s) : ZK sᶜ := IsConstructible.compl h

lemma ZK.sdiff (h : ZK s) (h' : ZK t) : ZK (s \ t) := IsConstructible.sdiff h h'

lemma ZK.union (h : ZK s) (h' : ZK t) : ZK (s ∪ t) := IsConstructible.union h h'

lemma zk_iUnion {ι : Sort*} [Finite ι] {u : ι → Set X}
    (h : ∀ i, ZK (u i)) : ZK (⋃ i, u i) :=
  IsConstructible.iUnion h

lemma ZK.inter (h : ZK s) (h' : ZK t) : ZK (s ∩ t) := IsConstructible.inter h h'

lemma zk_iInter {ι : Sort*} [Finite ι] {u : ι → Set X}
    (h : ∀ i, ZK (u i)) : ZK (⋂ i, u i) :=
  IsConstructible.iInter h

lemma retro_noeth {T : Type*} [TopologicalSpace T] [NoetherianSpace T] (s : Set T) :
    IsRetrocompact s :=
  fun _ _ _ => NoetherianSpace.isCompact _

lemma constr_open {T : Type*} [TopologicalSpace T] [NoetherianSpace T]
    {s : Set T} (h : IsOpen s) : IsConstructible s :=
  IsRetrocompact.isConstructible h (retro_noeth s)

lemma constr_closed {T : Type*} [TopologicalSpace T] [NoetherianSpace T]
    {s : Set T} (h : IsClosed s) : IsConstructible s := by
  simpa only [compl_compl] using (constr_open h.isOpen_compl).compl

lemma constr_lc {T : Type*} [TopologicalSpace T] [NoetherianSpace T]
    {s : Set T} (h : IsLocallyClosed s) : IsConstructible s := by
  obtain ⟨_,_,hu,hv,rfl⟩ := h
  exact (constr_open hu).inter (constr_closed hv)

lemma constr_preimage {T U : Type*} [TopologicalSpace T] [NoetherianSpace T] [TopologicalSpace U]
    {f : T → U} (hf : Continuous f) {s : Set U} (hs : IsConstructible s) :
    IsConstructible (f ⁻¹' s) :=
  hs.preimage hf fun _ _ _ => retro_noeth _

lemma ZK.preimage {s : Set Y} (hs : ZK s) (hf : Morph f) : ZK (f ⁻¹' s) :=
  constr_preimage hf.zcontinuous hs

lemma ZLC.preimage {s : Set Y} (hs : ZLC s) (hf : Morph f) : ZLC (f ⁻¹' s) :=
  IsLocallyClosed.preimage hs hf.zcontinuous

lemma ZLC.inter (hs : ZLC s) (ht : ZLC t) : ZLC (s ∩ t) :=
  IsLocallyClosed.inter hs ht

lemma ZC.zk (h : ZC s) : ZK s := constr_closed h
lemma ZO.zk (h : ZO s) : ZK s := constr_open h
lemma ZLC.zk (h : ZLC s) : ZK s := constr_lc h

@[simp] lemma zc_singleton {x : X} : ZC ({x} : Set X) := isClosed_singleton
@[simp] lemma zk_singleton {x : X} : ZK ({x} : Set X) := zc_singleton.zk
@[simp] lemma zlc_singleton {x : X} : ZLC ({x} : Set X) := zc_singleton.zlc
@[simp] lemma zlc_empty : ZLC (∅ : Set X) := zc_empty.zlc
@[simp] lemma zlc_univ : ZLC (univ : Set X) := zc_univ.zlc

@[simp] lemma zi_singleton {x : X} : ZI ({x} : Set X) := isIrreducible_singleton

lemma ZI.image (hs : ZI s) (hf : Morph f) : ZI (f '' s) :=
  IsIrreducible.image hs f hf.zcontinuous.continuousOn

lemma ZI.nonempty (hs : ZI s) : s.Nonempty := hs.1

@[simp] lemma zi_zcl : ZI (zcl s) ↔ ZI s := isIrreducible_iff_closure
lemma ZI.zcl (hs : ZI s) : ZI (AG.zcl s) := zi_zcl.mpr hs

lemma subset_zcl : s ⊆ zcl s := subset_closure
lemma zcl_mono (h : s ⊆ t) : zcl s ⊆ zcl t := closure_mono h
lemma zcl_minimal (h : s ⊆ t) (ht : ZC t) : zcl s ⊆ t := closure_minimal h ht
@[simp] lemma zc_zcl : ZC (zcl s) := isClosed_closure
lemma ZC.zcl_eq (h : ZC s) : zcl s = s := IsClosed.closure_eq h
@[simp] lemma zcl_zcl : zcl (zcl s) = zcl s := zc_zcl.zcl_eq
@[simp] lemma zcl_empty : zcl (∅ : Set X) = ∅ := zc_empty.zcl_eq
@[simp] lemma zcl_univ : zcl (univ : Set X) = univ := zc_univ.zcl_eq
@[simp] lemma zcl_singleton {x : X} : zcl ({x} : Set X) = {x} := zc_singleton.zcl_eq

lemma zcl_union (s t : Set X) : zcl (s ∪ t) = zcl s ∪ zcl t := closure_union

@[simp] lemma zcl_subset_zcl_iff : zcl s ⊆ zcl t ↔ s ⊆ zcl t :=
  ⟨fun h => subset_zcl.trans h, fun h => zcl_minimal h zc_zcl⟩

lemma MapsTo_zcl (hf : Morph f) {u : Set Y} (h : MapsTo f s u) : MapsTo f (zcl s) (zcl u) :=
  h.closure hf.zcontinuous

lemma image_zcl_subset (hf : Morph f) : f '' zcl s ⊆ zcl (f '' s) :=
  (MapsTo_zcl hf (mapsTo_image ..)).image_subset

lemma zcl_image_zcl (hf : Morph f) : zcl (f '' zcl s) = zcl (f '' s) :=
  (zcl_minimal (image_zcl_subset hf) zc_zcl).antisymm (zcl_mono (image_mono subset_zcl))

@[simp] lemma preimage_schClosure : supp ⁻¹' schClosure s = zcl s :=
  (supp_isEmbedding.isInducing.closure_eq_preimage_closure_image _).symm

lemma isClosed_schClosure : IsClosed (schClosure s) := isClosed_closure
lemma schClosure_mono (h : s ⊆ t) : schClosure s ⊆ schClosure t := closure_mono (image_mono h)

@[simp] lemma schClosure_zcl : schClosure (zcl s) = schClosure s :=
  (closure_minimal (image_subset_iff.mpr (by rw [preimage_schClosure]))
    isClosed_schClosure).antisymm (schClosure_mono subset_zcl)

@[simp] lemma dimZ_zcl : dimZ (zcl s) = dimZ s := by rw [dimZ, dimZ, schClosure_zcl]

end OAI.AlgebraicGeometry.ZilberPink.AG
