module

public import OAI.GeometricTopology.Schoenflies.BallCompression

/-! Exceptional fibers admit arbitrarily small open cell neighborhoods. -/

namespace OAI

@[expose] public section
namespace GeometricTopology.Schoenflies.ProperQuotient
open Topology TopologicalSpace Filter Set Function
variable {E X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set Y}
namespace Descent
variable {c : ProperQuotient X Y S}

theorem descend_homeomorph (H : X ≃ₜ X) (p : ∀ x, c.f x∈S→ H x=x) :
 ∃ J : Y≃ₜY, J ∘ c.f=c.f ∘ H := by
 let F : C(X, Y) := ⟨_, c.proper.continuous⟩
 have a : IsQuotientMap (F : X → Y) := c.proper.isClosedMap.isQuotientMap c.proper.continuous c.surjective
 have v (D : X≃ₜX) (p : ∀ x, c.f x∈S→ D x=x) :
     ∃ L : C(Y, Y), (L : Y → Y) ∘ c.f = c.f ∘ D := by
   let G : C(X, Y) := ⟨c.f ∘ D, F.continuous.comp D.continuous⟩
   have m : FactorsThrough (G : X → Y) F := by
     intro x y e
     change c.f x = c.f y at e
     by_cases s : c.f x ∈ S
     · change c.f (D x) = c.f (D y)
       rwa [p x s, p y (e ▸ s)]
     rw [c.injective_off _ _ e s]
   exact ⟨a.lift G m, funext (DFunLike.congr_fun (a.lift_comp G m))⟩
 obtain ⟨L, l⟩ := v H p
 obtain ⟨Q, q⟩ := v H.symm (fun x s => H.symm_apply_eq.mpr (p x s).symm)
 have w (x) : L (c.f x) = c.f (H x) := congrFun l x
 have k (x) : Q (c.f x) = c.f (H.symm x) := congrFun q x
 exact ⟨{
  toFun := L
  invFun := Q
  left_inv := c.surjective.forall.mpr (fun x => by rw [w, k, H.symm_apply_apply])
  right_inv := c.surjective.forall.mpr (fun x => by rw [k, w, H.apply_symm_apply])
  continuous_toFun := L.continuous
  continuous_invFun := Q.continuous }, l⟩
end Descent
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (d : X≃ₜE) {l : Y→E} (land : IsOpenEmbedding l)

def HasCellNeighborhood (_d : X≃ₜE) (K : Set X) (N : Set X) : Prop :=
 ∃ e : E → X, IsOpenEmbedding e ∧ K ⊆ range e ∧ range e ⊆ N
variable (a : Y) (c : ProperQuotient X Y S) [T2Space Y]
include land

omit [T2Space Y] in
theorem exists_localization (iso : a ∉ closure (S \ {a})) (N : Set X) (oN : IsOpen N)
    (V : c.fiber a ⊆ N) :
 ∃ p : NeighborhoodEmbedding S a, c.localizedSource p ⊆ N := by
 obtain ⟨M, w, z⟩ := c.exists_preimage_subset N a oN V
 let U := M ∩ (closure (S\{a}))ᶜ
 have h : U ∈ 𝓝 a := inter_mem w (isClosed_closure.isOpen_compl.mem_nhds iso)
 obtain ⟨k, K, r, t⟩ := BallCompression.exists_embedding_into_nhds land a U h
 refine ⟨⟨k, K, r, fun y s => ?_⟩, preimage_mono (t.trans inter_subset_left) |>.trans z⟩
 have : k y = a := by
   by_contra n
   exact (t (mem_range_self _)).2 (subset_closure (show k y ∈ S\{a} from ⟨s, n⟩))
 exact K.injective (this.trans r.eq_of_nhds.symm)

include d
variable [T2Space X] (c1 : ProperQuotient X Y ({a} : Set Y))
/-- Single singular fiber over an *open subset* of Euclidean space as target of proper quotient
from a Euclidean cell. Arbitrarily small cell neighborhoods. -/
theorem cell_neighborhood_one_fiber (N : Set X) (v : IsOpen N) (k : c1.fiber a ⊆ N) :
    HasCellNeighborhood d (c1.fiber a) N := by
 let : FirstCountableTopology X := d.isEmbedding.toIsInducing.firstCountableTopology
 obtain ⟨p, w⟩ := c1.exists_localization land a (by simp) N v k
 have jp : IsProperMap (c1.localize p) := c1.proper_localize p isOpen_univ (mem_univ _) inter_subset_right
 have H : Bijective (c1.localize p) := by
   refine ⟨fun x z e => ?_, c1.surjective_localize p⟩
   have u : p.lift c1 x = p.lift c1 z := congrArg Subtype.val e
   have v : c1.f x = c1.f z := p.openEmbedding.injective (by rw [← p.map_lift c1 x, u, p.map_lift])
   by_cases b : c1.f x = a
   · rwa [p.lift_eq_self c1 b, p.lift_eq_self c1 (v ▸ b)] at u
   exact c1.injective_off _ _ v b
 let e := (Equiv.ofBijective _ H).toHomeomorphOfContinuousClosed jp.continuous jp.isClosedMap
 let i : c1.localizedSource p → X := Subtype.val
 refine ⟨i ∘ e ∘ d.symm, (c1.isOpen_localizedSource p).isOpenEmbedding_subtypeVal.comp
      (e.isOpenEmbedding.comp d.symm.isOpenEmbedding), fun x u => ?_, fun _ y => ?_⟩
 · exact ⟨d x, (by change p.lift c1 (d.symm (d x)) = x; rw [d.symm_apply_apply]; exact p.lift_eq_self c1 u)⟩
 obtain ⟨y, rfl⟩ := y
 exact w ((e (d.symm y)).prop)

variable [ProperSpace E] [SigmaCompactSpace Y]
include a c1
theorem homeomorphic_of_one_fiber : Nonempty (Y≃ₜE) := by
 let J := c1
 apply AlgebraicTopology.OpenCell.homeomorphic_of_compact_engulfing
 intro K h
 -- get E chart in Y centered at a just via l
 obtain ⟨r, R, B⟩ := Metric.isOpen_iff.mp land.isOpen_range (l a) (mem_range_self _)
 let u := OpenPartialHomeomorph.univBall (l a) r
 let G := land.toIsEmbedding.toHomeomorph
 let g : E → Y := fun x => G.symm ⟨u x, B ((OpenPartialHomeomorph.univBall_target (l a) R) ▸ u.map_source
    (by simp [u]))⟩
 have lines (x) : l (g x) = u x := congrArg Subtype.val (G.apply_symm_apply _)
 have rg : IsOpenEmbedding g := .of_comp g land (by
   rw [show l ∘ g = u from funext lines]; exact u.isOpenEmbedding (by simp [u]))
 have ag : g 0 = a := land.injective (by rw [lines, show u 0 = l a from OpenPartialHomeomorph.univBall_apply_zero ..])
 have oN := rg.isOpen_range.preimage J.proper.continuous
 obtain ⟨j, hj, wj, pj⟩ := cell_neighborhood_one_fiber d land a J _ oN (preimage_mono (singleton_subset_iff.mpr ⟨_, ag⟩))
 obtain ⟨D, q, s,-⟩ := AlgebraicTopology.OpenCell.engulf hj d.symm.isOpenEmbedding (d.symm.surjective.range_eq ▸ subset_univ _)
    (J.proper.isCompact_preimage (isCompact_singleton (x := a))) wj (J.proper.isCompact_preimage h)
     (d.symm.surjective.range_eq ▸ subset_univ _)
 obtain ⟨T, v⟩ := Descent.descend_homeomorph (c := J) D (fun x a => s a)
 refine ⟨T.symm ∘ g, T.symm.isOpenEmbedding.comp rg, ?_⟩
 intro y hy
 obtain ⟨x, rfl⟩ := J.surjective y
 obtain ⟨t, e⟩ := pj (q (mem_preimage.mpr hy))
 exact ⟨t, T.symm_apply_eq.mpr (e.trans (congrFun v x).symm)⟩

omit [SigmaCompactSpace Y] c1
variable (b : Y) (c2 : ProperQuotient X Y ({b, a} : Set Y))
/-- Two (potential) singular fibers of proper quotient cell → open in cell. -/
theorem cell_neighborhood_two_fibers (e : a ≠ b) (N : Set X) (v : IsOpen N)
    (k : c2.fiber a ⊆ N) : HasCellNeighborhood d (c2.fiber a) N := by
 let : FirstCountableTopology X := d.isEmbedding.toIsInducing.firstCountableTopology
 have eq : ({b, a} : Set Y)\{a} = {b} := by ext x; simp; grind
 obtain ⟨p, w⟩ := c2.exists_localization land a (by rw [eq, isClosed_singleton.closure_eq]; exact e) N v k
 have jc : IsProperMap (c2.localize p) := c2.proper_localize p (isOpen_compl_singleton (x := b)) e (by
   intro y hy
   exact (mem_insert_iff.mp hy.2).resolve_left hy.1)
 obtain ⟨x, t⟩ := c2.surjective b
 let c' : ProperQuotient X (c2.localizedSource p) {c2.localize p x} :=
   { f := c2.localize p, proper := jc, surjective := c2.surjective_localize p, injective_off := by
       intro y z u n
       have m := congrArg Subtype.val u
       change p.lift _ _ = p.lift _ _ at m
       have L : c2.f y = c2.f z := p.openEmbedding.injective (by rw [← p.map_lift c2 y, m, p.map_lift])
       by_cases h : c2.f y = a
       · rwa [p.lift_eq_self c2 h, p.lift_eq_self c2 (L ▸ h)] at m
       refine c2.injective_off _ _ L (fun v => n ?_)
       have e := (mem_insert_iff.mp v).resolve_right h
       exact Subtype.ext (p.lift_constant_off c2 (e.trans t.symm) h) }
 let i : c2.localizedSource p → E := d ∘ Subtype.val
 have hi : IsOpenEmbedding i := d.isOpenEmbedding.comp (c2.isOpen_localizedSource p).isOpenEmbedding_subtypeVal
 let : LocallyCompactSpace (c2.localizedSource p) := hi.locallyCompactSpace
 -- sigma compact
 let : SecondCountableTopology (c2.localizedSource p) := Topology.IsInducing.secondCountableTopology hi.toIsEmbedding.toIsInducing
 obtain ⟨z⟩ := homeomorphic_of_one_fiber d hi (c2.localize p x) c'
 refine ⟨Subtype.val ∘ z.symm, (c2.isOpen_localizedSource p).isOpenEmbedding_subtypeVal.comp z.symm.isOpenEmbedding,
   fun x u => ?_, fun x u => ?_⟩
 · refine ⟨z (c2.localize p x),?_⟩
   simp only [comp_apply, z.symm_apply_apply]
   exact p.lift_eq_self c2 u
 rcases u with ⟨x, rfl⟩; exact w (z.symm x).prop
end GeometricTopology.Schoenflies.ProperQuotient

end

end OAI
