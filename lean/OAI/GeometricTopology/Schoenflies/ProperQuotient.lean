module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import OAI.AlgebraicTopology.OpenCell.Recognition

/-! A proper surjection is a homeomorphism away from its exceptional fibers. A neighborhood embedding lifts across an isolated fiber. -/

namespace OAI

@[expose] public section
/-!
Point-set machinery for the proposed double trick. We need only the cellular reading of Brown's
Schoenflies argument (two singular fibers of a proper quotient of Euclidean space). No Jordan /
sector assumptions, no transversality. This version avoids the actual sequence of shrinks for
finite decomposition: engulf supported *homeomorphisms* of the domain and descend them to the
quotient. Does NOT show Bing shrink criterion; use a full shrink proof for CH.
-/
namespace GeometricTopology.Schoenflies
open Topology Filter Set Function TopologicalSpace Metric
noncomputable section
structure ProperQuotient (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (S : Set Y) where
 f : X → Y
 surjective : Surjective f
 proper : IsProperMap f
 injective_off : ∀ x x', f x = f x' → f x ∉ S → x = x'

namespace ProperQuotient
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set Y} (c : ProperQuotient X Y S)
abbrev fiber (y : Y) := c.f ⁻¹' {y}
@[simp] theorem mem_fiber (x : X) (y : Y) : x ∈ c.fiber y ↔ c.f x = y := Iff.rfl
theorem fiber_nonempty (y : Y) : (c.fiber y).Nonempty := c.surjective y
variable (N : Set X) (a : Y)
theorem exists_preimage_subset (oN : IsOpen N) (na : c.fiber a ⊆ N) :
  ∃ P ∈ 𝓝 a, c.f ⁻¹' P ⊆ N := by
 let P := (c.f '' Nᶜ)ᶜ
 have ap : a ∈ P := by rintro ⟨x, n, e⟩; exact n (na e)
 refine ⟨P, (c.proper.isClosedMap Nᶜ oN.isClosed_compl).isOpen_compl.mem_nhds ap, ?_⟩
 intro x hx
 by_contra h
 exact hx (mem_image_of_mem _ h)

def regularTarget : Set Y := Sᶜ
abbrev regularSource : Set X := c.f ⁻¹' Sᶜ
abbrev regularMap : c.regularSource → (Sᶜ : Set Y) := (Sᶜ).restrictPreimage c.f

theorem proper_regularMap : IsProperMap c.regularMap := c.proper.restrictPreimage _
theorem bijective_regularMap : Bijective c.regularMap := by
 constructor
 · intro x y e; exact Subtype.ext (c.injective_off _ _ (congrArg Subtype.val e) x.prop)
 intro y
 obtain ⟨x, e⟩ := c.surjective y.val
 exact ⟨⟨x, mem_preimage.mpr (e ▸ y.prop)⟩, Subtype.ext e⟩
def regularHomeomorph : c.regularSource ≃ₜ (Sᶜ:Set Y) :=
 (Equiv.ofBijective _ c.bijective_regularMap).toHomeomorphOfContinuousClosed c.proper_regularMap.continuous
  c.proper_regularMap.isClosedMap

lemma map_regularHomeomorph_symm (y : (Sᶜ : Set Y)) : c.f (c.regularHomeomorph.symm y) = y :=
 congrArg Subtype.val (c.regularHomeomorph.apply_symm_apply _)
end ProperQuotient

-- plunging between chutes.
structure NeighborhoodEmbedding {Y : Type*} [TopologicalSpace Y] (S : Set Y) (a : Y) where
 h : Y → Y
 openEmbedding : IsOpenEmbedding h
 locally_id : h =ᶠ[𝓝 a] id
 avoids_other_fibers : ∀ y, h y ∈ S → y = a

namespace NeighborhoodEmbedding
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set Y} {a : Y}
  (p : NeighborhoodEmbedding S a) (c : ProperQuotient X Y S)
@[simp] theorem fixes_point : p.h a = a := p.locally_id.eq_of_nhds

open scoped Classical in
def lift (x : X) : X := if t : c.f x = a then x else
 ((c.regularHomeomorph.symm (⟨p.h (c.f x), fun u => t (p.avoids_other_fibers _ u)⟩ : (Sᶜ : Set Y))) : X)

theorem lift_eq_self {x : X} (e : c.f x = a) : p.lift c x = x := dite_eq_left e
theorem map_lift (x : X) : c.f (p.lift c x) = p.h (c.f x) := by
 unfold lift; split_ifs with e
 · rw [e, p.fixes_point]
 exact c.map_regularHomeomorph_symm _
theorem lift_constant_off {x x' : X} (e : c.f x = c.f x') (n : c.f x ≠ a) :
    p.lift c x = p.lift c x' := by
 apply c.injective_off
 · rw [map_lift, map_lift, e]
 rw [map_lift]; exact fun t => n (p.avoids_other_fibers _ t)
end NeighborhoodEmbedding

namespace ProperQuotient
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S O : Set Y}
variable {a : Y} (c : ProperQuotient X Y S) (p : NeighborhoodEmbedding S a)
variable (oE : IsOpen O) (aO : a ∈ O) (sE : O ∩ S ⊆ {a})
include aO oE sE
theorem continuous_lift [T1Space Y] : Continuous (p.lift c) := by
 apply continuous_iff_continuousAt.mpr
 intro x; by_cases e : c.f x = a
 · apply continuousAt_id.congr_of_eventuallyEq
   have q := p.locally_id.and (oE.mem_nhds aO)
   have t := c.proper.continuous.continuousAt (x := x)
   unfold ContinuousAt at t
   rw [e] at t
   filter_upwards [t q] with z w
   rcases eq_or_ne (c.f z) a with E|E; exact p.lift_eq_self c E
   exact c.injective_off _ _ ((p.map_lift ..).trans w.1) (by
     rw [p.map_lift, w.1]; exact fun s => E (sE ⟨w.2, s⟩))
 -- off f⁻¹'a open domain
 let U : Set X := c.f ⁻¹' (({a} : Set Y)ᶜ)
 let e' (x : U) : (Sᶜ : Set Y) := ⟨p.h (c.f x), fun s => x.prop (p.avoids_other_fibers _ s)⟩
 have v : Continuous (fun z : U => p.lift c z.val) := by
   have h (z : U) : p.lift c z.val = (c.regularHomeomorph.symm (e' z)).val := dite_eq_right z.prop
   simpa [h, Function.comp_def, e'] using (continuous_subtype_val.comp (c.regularHomeomorph.symm.continuous.comp
     ((p.openEmbedding.continuous.comp (c.proper.continuous.comp continuous_subtype_val)).subtype_mk
      (fun x : U => (e' x).prop))))
 have q : ContinuousOn (p.lift c) U := continuousOn_iff_continuous_domRestrict.mpr v
 exact q.continuousAt ((isOpen_compl_singleton.preimage c.proper.continuous).mem_nhds
   (x := x) e)

omit aO oE sE
abbrev localizedSource := c.f ⁻¹' range p.h
theorem isOpen_localizedSource : IsOpen (c.localizedSource p) :=
    p.openEmbedding.isOpen_range.preimage c.proper.continuous

def localize (x : X) : c.localizedSource p := ⟨p.lift c x, ⟨c.f x, (p.map_lift c x).symm⟩⟩

include oE aO sE
theorem continuous_localize [T1Space Y] : Continuous (c.localize p) :=
 (c.continuous_lift p oE aO sE).subtype_mk _
omit oE aO sE in
theorem surjective_localize : Surjective (c.localize p) := by
 intro z
 obtain ⟨y, e⟩ := z.prop
 rcases eq_or_ne y a with h|n
 · refine ⟨z.val, Subtype.ext (p.lift_eq_self c ?_)⟩
   rw [← e, h, p.fixes_point]
 obtain ⟨x, k⟩ := c.surjective y
 refine ⟨x, Subtype.ext (c.injective_off _ _ ((p.map_lift ..).trans ?_) ?_)⟩
 · rw [k, e]
 · change c.f (p.lift c x) ∉ S
   rw [p.map_lift, k]; exact fun t => n (p.avoids_other_fibers _ t)

variable [T2Space Y] [T2Space X] [CompactlyCoherentSpace (c.localizedSource p)] -- first countable X

theorem proper_localize : IsProperMap (c.localize p) := by
 refine isProperMap_iff_isCompact_preimage.mpr ⟨c.continuous_localize p oE aO sE, fun {K} v => ?_⟩
 let L : Set Y := p.h ⁻¹' ((fun z : c.localizedSource p => c.f z.val) '' K)
 have l : IsCompact L := p.openEmbedding.toIsEmbedding.isCompact_iff.mpr (by
     unfold L
     rw [image_preimage_eq_of_subset (by rintro y ⟨x, h, rfl⟩; exact x.prop)]
     exact v.image (c.proper.continuous.comp continuous_subtype_val))
 refine (c.proper.isCompact_preimage l).of_isClosed_subset
   (v.isClosed.preimage (c.continuous_localize p oE aO sE)) ?_
 intro x hx
 exact ⟨_, hx, p.map_lift c x⟩
end ProperQuotient
end
end GeometricTopology.Schoenflies

end

end OAI
