module

public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import OAI.GeometricTopology.Schoenflies.Double

/-! When a collared double is a four-sphere, each open half is homeomorphic to Euclidean four-space. -/

namespace OAI

@[expose] public section
/-!
Recognition of the open cell in a double by the generalized Schoenflies theorem.
-/
namespace GeometricTopology.Schoenflies
open Topology Filter Set Function TopologicalSpace
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev puncture {Y : Type*} (y : Y) : Set Y := {y}ᶜ
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
abbrev S4 := AlgebraicTopology.Compactification.Stereographic.S4
theorem punctured_sphere_homeomorphic (y:Y) (h : Nonempty (Y ≃ₜ S4)) : Nonempty
    ((puncture y)≃ₜE4) := by
 obtain ⟨e⟩ := h
 exact ⟨(e.subtype (fun z => by simp [puncture])).trans (AlgebraicTopology.Compactification.Stereographic.openSphere (e y))⟩
namespace ProperQuotient
variable {b a t : Y} (c : ProperQuotient X Y ({b, a} : Set Y))
variable (n : t ∉ ({b, a} : Set Y)) (e : X) (v : c.f e = t)
include n v
-- identify preimage of hole
lemma preimage_puncture : c.f ⁻¹' puncture t = puncture e := by
 ext x; constructor
 · intro u h; exact u ((show x = e from h) ▸ v)
 intro u s
 exact u (c.injective_off _ _ ((show c.f x = t from s).trans v.symm) ((show c.f x = t from s) ▸ n))
omit [TopologicalSpace X] [TopologicalSpace Y] v in
lemma first_mem_puncture : b ∈ puncture t := fun k => n ((show b = t from k) ▸ mem_insert _ _)
omit [TopologicalSpace X] [TopologicalSpace Y] v in
lemma second_mem_puncture : a ∈ puncture t := fun k => n ((show a = t from k) ▸ mem_insert_of_mem _ (mem_singleton _))

def puncturedMap : (puncture e) → (puncture t) := fun x => ⟨c.f x.val, mem_preimage.mp ((c.preimage_puncture n e v).symm ▸ x.prop)⟩
def punctureHomeomorph : (puncture e) ≃ₜ (c.f ⁻¹' puncture t) :=
    Homeomorph.setCongr (c.preimage_puncture n e v).symm
-- puncture a nonsingular value in proper quotient to get cell
def restrictPuncture : ProperQuotient (puncture e) (puncture t)
    {⟨b, first_mem_puncture n⟩, ⟨a, second_mem_puncture n⟩} where
 f := c.puncturedMap n e v
 surjective x := by
   obtain ⟨y, h⟩ := c.surjective x.val
   exact ⟨⟨y, c.preimage_puncture n e v ▸ (mem_preimage.mpr (h ▸ x.prop))⟩, Subtype.ext h⟩
 proper := by
   change IsProperMap ((puncture t).restrictPreimage c.f ∘ (c.punctureHomeomorph n e v))
   refine (c.proper.restrictPreimage _).comp (c.punctureHomeomorph n e v).isProperMap
 injective_off x x' u z := Subtype.ext (c.injective_off _ _ (congrArg Subtype.val u) (fun w => z (by
   rcases (mem_insert_iff.mp w) with h|h
   · exact mem_insert_iff.mpr (Or.inl (Subtype.ext h))
   exact mem_insert_iff.mpr (Or.inr (Subtype.ext h)))))

variable {e} {c}
variable [T2Space X] [T2Space Y]
-- when both domain and target spheres, twin beds have arbitrary cell neighborhoods disjoint e
-- Q sphere homeo purely topological; never gave chart on Q!
include n v
theorem cell_neighborhood_in_sphere (d : Nonempty (X≃ₜ S4)) (h : Nonempty (Y≃ₜ S4)) (g : a ≠ b)
    (W : Set X) (o : IsOpen W) (x : c.fiber a ⊆ W) :
    ∃ j : E4 → X, IsOpenEmbedding j ∧ c.fiber a ⊆ range j ∧ range j ⊆ W := by
 obtain ⟨f⟩ := punctured_sphere_homeomorphic e d
 obtain ⟨l⟩ := punctured_sphere_homeomorphic t h
 let A := c.restrictPuncture n e v
 obtain ⟨F, u, q, v'⟩ := cell_neighborhood_two_fibers f l.isOpenEmbedding ⟨a, second_mem_puncture n⟩ ⟨b, first_mem_puncture n⟩ A (fun s => g (congrArg Subtype.val s)) (Subtype.val ⁻¹' W)
    (o.preimage continuous_subtype_val) (fun _ y => x (congrArg Subtype.val (A.mem_fiber .. |>.mp y)))
 refine ⟨Subtype.val ∘ F, isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp u,
   fun y b => ?_, fun _ k => ?_⟩
 have : y ∈ puncture e := by
   intro m; apply second_mem_puncture n; exact (c.mem_fiber .. |>.mp b).symm.trans ((show y = e from m) ▸ v)
 obtain ⟨z, k⟩ := q (A.mem_fiber (⟨y, this⟩ : puncture e) ..|>.mpr (Subtype.ext (c.mem_fiber ..|>.mp b)))
 exact ⟨z, congrArg Subtype.val k⟩
 rcases k with ⟨z, rfl⟩; exact v' (mem_range_self _)
end ProperQuotient

variable {e : Collar X E4} {q : Double e Y}
noncomputable section
variable [T2Space Y] [CompactSpace X]
open RadialCollapse
abbrev pointAtInfinity := @OnePoint.infty E4
abbrev origin := OnePoint.some (0 : E4)
-- the SOP result on open half of double sphere
theorem interior_homeomorphic_of_double (q : Double e Y) (b : Nonempty (Y≃ₜ S4)) : Nonempty
    (((e.boundaryᶜ:Set X):Type _)≃ₜE4) := by
 let : T2Space X := q.closedEmbedding_left.toIsEmbedding.t2Space
 let L : (e.boundaryᶜ:Set X)≃ₜ (q.leftInterior:Set Y):= q.closedEmbedding_left.toIsEmbedding.homeomorphImage _
 have oi : IsOpenEmbedding ((q.l ∘ Subtype.val) : (e.boundaryᶜ : Set X) → Y) := by
   have h : IsOpen q.leftInterior := q.leftInterior_eq_compl ▸ q.closedEmbedding_right.isClosed_range.isOpen_compl
   exact h.isOpenEmbedding_subtypeVal.comp L.isOpenEmbedding
 let P := b.some
 let : SecondCountableTopology ((e.boundaryᶜ : Set X) : Type _) := (P.isOpenEmbedding.comp oi).toIsEmbedding.toIsInducing.secondCountableTopology
 let : LocallyCompactSpace ((e.boundaryᶜ : Set X) : Type _) := (P.isOpenEmbedding.comp oi).locallyCompactSpace
 apply AlgebraicTopology.OpenCell.homeomorphic_of_compact_engulfing
 intro K h
 have hp := h.image continuous_subtype_val
 obtain ⟨u, p, v⟩ := e.exists_depth_disjoint _ hp (by rintro _ w ⟨x, k, rfl⟩; exact x.prop w)
 let : Nonempty (UnitSphere E4) := nonempty_subtype.mpr (NormedSpace.sphere_nonempty.mpr zero_le_one)
 obtain ⟨c, n, F, C⟩ := q.exists_properQuotient p
 let a : UnitSphere E4 := Classical.arbitrary _
 let t := (OnePoint.some a.val)
 have m : t ∉ ({origin, pointAtInfinity} : Set (OnePoint E4)) := by
   intro v; rcases mem_insert_iff.mp v with h|k
   · exact (zero_ne_one : (0 : ℝ) ≠ 1) (by have y := norm_eq_one a; rwa [show a.val = 0 from OnePoint.coe_injective h, norm_zero] at y)
   exact OnePoint.coe_ne_infty _ k
 have o : IsOpen q.leftInterior := q.leftInterior_eq_compl ▸ q.closedEmbedding_right.isClosed_range.isOpen_compl
 obtain ⟨j, gj, qj, pj⟩ := ProperQuotient.cell_neighborhood_in_sphere m (F a) b ⟨onePointEquivSphereOfFinrankEq (by simp [E4])⟩ (OnePoint.infty_ne_coe _) q.leftInterior o n
 let k : E4 → (e.boundaryᶜ : Set X) := L.symm ∘ fun x => ⟨j x, pj (mem_range_self _)⟩
 refine ⟨k, L.symm.isOpenEmbedding.comp (.of_comp _ o.isOpenEmbedding_subtypeVal gj), fun x hx => ?_⟩
 obtain ⟨i, H⟩ := qj (C x.val (fun a l => v a (l ▸ ⟨x, hx, rfl⟩)))
 exact ⟨i, L.symm_apply_eq.mpr (Subtype.ext H)⟩
end
end GeometricTopology.Schoenflies

end

end OAI
