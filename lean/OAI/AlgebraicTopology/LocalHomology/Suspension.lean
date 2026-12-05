module

public import OAI.AlgebraicTopology.LocalHomology.RealLine
public import Mathlib.Analysis.Normed.Module.Connected

namespace OAI

@[expose] public section
/-!
# punctured Euclidean space calculation, rotation-free
-/
namespace AlgebraicTopology.LocalHomology
open Set Function Topology Filter SingularChains Chains Rel unitInterval
noncomputable section
namespace Suspension
variable (R : Type*) [CommRing R]
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
abbrev puncturedProduct := (Punctured (0 : ℝ× V))
def slitComplement (sign : ℝ) : Set (puncturedProduct V) := {p| 0 < sign*p.val.1 ∨ p.val.2 ≠ 0}
omit [NormedSpace ℝ V] in
lemma isOpen_slitComplement (sign) : IsOpen (slitComplement V sign) := (isOpen_lt continuous_const (continuous_const.mul (continuous_fst.comp continuous_subtype_val))).union ((isOpen_compl_singleton).preimage (continuous_snd.comp continuous_subtype_val)) -- fill type
lemma mem_puncture_of_sign {V : Type*} [Zero V] {v : ℝ×V} (e : ℝ) (h : 0< e*v.1 ∨ v.2 ≠ 0) :
    v ∈ puncturedSet 0 := by rintro (rfl : v = 0); simp at h
variable {V} {u : ℝ}
lemma segment_mem (h : u ≠ 0) (a : I) (p : ↥(slitComplement V u)) :
    let v : ℝ×V := (((1-(a : ℝ))*p.val.val.1 + (a : ℝ)*u : ℝ), (1-(a : ℝ)) • p.val.val.2)
    0 < u*v.1 ∨ v.2 ≠ 0 := by
 have w : 0<u*p.val.val.1 ∨ p.val.val.2 ≠ 0 := p.property; dsimp; have s : 0<u*u := mul_self_pos.mpr h
 by_cases k : a = 1
 · left; subst a; simpa
 have l : 0< 1-(a : ℝ) := sub_pos.mpr (lt_of_le_of_ne a.prop.2 (fun y => k (Subtype.ext y)))
 rcases w with w|w
 · left; rw [mul_add, mul_left_comm u _ p.val.val.1, mul_left_comm u (a : ℝ)]; exact add_pos_of_pos_of_nonneg (mul_pos l w) (mul_nonneg a.prop.1 s.le)
 exact Or.inr (smul_ne_zero l.ne' w)
variable (V)
def axisPoint (h : u ≠ 0) : (slitComplement V u) :=
    ⟨⟨(u, 0), mem_puncture_of_sign u (Or.inl (mul_self_pos.mpr h))⟩, Or.inl (mul_self_pos.mpr h)⟩
def contraction (h : u ≠ 0) : ContractionTo (axisPoint V h) where
 toFun p := ⟨⟨_, mem_puncture_of_sign u (segment_mem h p.1 p.2)⟩, segment_mem h p.1 p.2⟩
 continuous_toFun := by fun_prop
 map_zero_left x:= by ext <;> simp -- ext?
 map_one_left x := by ext <;> simp [axisPoint]
instance contractible_upper : ContractibleSpace (↥(slitComplement V 1)) :=
    (contractible_iff_id_nullhomotopic _).mpr ⟨_, ⟨contraction V one_ne_zero⟩⟩
instance contractible_lower : ContractibleSpace (↥(slitComplement V (-1))) :=
    (contractible_iff_id_nullhomotopic _).mpr ⟨_, ⟨contraction V (neg_ne_zero.mpr one_ne_zero)⟩⟩
abbrev lowerSet := slitComplement V (-1)
abbrev upperSet := slitComplement V 1
omit [NormedSpace ℝ V] in
lemma cover : range (incl (upperSet V)) ∪ lowerSet V = univ := by
 refine eq_univ_of_forall fun p =>?_ ; rw [show range (incl (upperSet V)) = (upperSet V) from Subtype.range_coe_subtype]; change p ∈ _ ∨ _; by_cases h : p.val.2 = 0
 · have k : p.val.1 ≠ 0 := fun t => p.property (show p.val = (0 : ℝ×V) from Prod.ext t h); rcases lt_or_gt_of_ne k with k|k; right; exact Or.inl (by simp_all); left; exact Or.inl (by simp_all)
 exact Or.inl (Or.inr h)
def overlap := incl (upperSet V) ⁻¹' lowerSet V
def secondProjection : C(↥(upperSet V),V) := .comp ContinuousMap.snd ((incl (puncturedSet (0:ℝ× V))).comp (incl (upperSet V))) -- inc second types W
omit [NormedSpace ℝ V] in
lemma mem_overlap (p : ↥(upperSet V)) : p ∈ overlap V ↔ p.val.val.2 ≠ 0 := by
 constructor
 · intro h; have t : 0<1*p.val.val.1 ∨ p.val.val.2 ≠ 0 := p.prop; change 0< -1*p.val.val.1 ∨ p.val.val.2 ≠ 0 at h; intro v; simp [v] at h t; linarith
 intro t; exact Or.inr t
omit [NormedSpace ℝ V] in
lemma mapsTo_puncture : MapsTo (secondProjection V) (overlap V) (puncturedSet 0) := fun p h => (mem_overlap V p).1 h
abbrev proj := restrictMap (overlap V) _ (secondProjection V) (mapsTo_puncture V)
def overlapCoordinates : C(ℝ× (Punctured (0 : V)), ↥(overlap V)) where
 toFun p := ⟨⟨⟨(p.1, p.2.val), mem_puncture_of_sign 1 (Or.inr p.2.prop)⟩, Or.inr p.2.prop⟩, Or.inr p.2.prop⟩
 continuous_toFun := by fun_prop
def height : C(↥(overlap V), ℝ) := ⟨fun p => p.val.val.val.1, by fun_prop⟩
omit [NormedSpace ℝ V] in
lemma quasiIso_projection : (inducedMap R (proj V)).IsQuasiIso := by
 let f := ContinuousMap.comp (overlapCoordinates V) (ContinuousMap.prodMk (.const _ 0) (.id _)); apply Homology.via_inv R (proj V) f _ (ContinuousMap.Homotopic.refl _); refine ⟨{ toFun := fun p => overlapCoordinates V ((p.1 : ℝ)*height V p.2, proj V p.2), continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }⟩
 · fun_prop
 · intro; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Prod.ext; exact zero_mul _; rfl
 intro; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Prod.ext; exact one_mul _; rfl
lemma relative_quasiIso_projection :
    (inducedRelativeMap R (overlap V) _ (secondProjection V) (mapsTo_puncture V)).IsQuasiIso :=
    q_pair R _ _ (secondProjection V) (mapsTo_puncture V) (Homology.vanish_maps _ _) (quasiIso_projection R V)
def exc_map := inducedRelativeMap R (overlap V) (lowerSet V) (incl (upperSet V)) (fun _ h => h)
omit [NormedSpace ℝ V] in
lemma exc_h : (exc_map R V).IsQuasiIso :=
    Rel.excision R _ (isOpen_slitComplement ..) ((isOpen_slitComplement V 1).isOpenEmbedding_subtypeVal) (cover V)
def suspensionEquiv (n) : relativeHomology R (puncturedSet (0:ℝ× V))
    (n+2)≃ₗ[R] relativeHomology R (puncturedSet (0:V)) (n+1) :=
    ((connectingEquiv R _ n).trans (LinearEquiv.ofBijective _ (bijective_proj_positive_degree R (lowerSet V) n))).trans ((ChainMap.homologyEquiv _ (exc_h R V) (n+1)).symm.trans (ChainMap.homologyEquiv _ (relative_quasiIso_projection R V) (n+1)))

-- standard Fin coordinates (sup norm)
def lineHomeomorph : coordinateSpace 1≃ₜ ℝ where
 toFun x := x 0
 invFun x _ := x
 left_inv x := funext (fun i => by dsimp; rw [Subsingleton.elim i 0])
 continuous_toFun := by fun_prop
 continuous_invFun := by fun_prop

def splitCoordinates (n:ℕ) : coordinateSpace (n+1)≃ₜ (ℝ × coordinateSpace n) where
 toFun v := (v 0, fun i => v i.succ)
 invFun p := Fin.cons p.1 p.2
 left_inv v := by funext k; cases k using Fin.cases <;> simp
 right_inv p := by simp
 continuous_toFun := by fun_prop
 continuous_invFun := by apply Continuous.finCons; exact continuous_fst; exact continuous_snd
lemma splitCoordinates_zero (n) : splitCoordinates n 0 = 0 := rfl
instance pathConnected_puncturedSpace (n : ℕ) : PathConnectedSpace
    (Punctured (0 : coordinateSpace (n+2))) := by
 apply isPathConnected_iff_pathConnectedSpace.mp; refine isPathConnected_compl_singleton_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank ?_) _; simp
-- lemmas for induction (positive dimensions)
def rel_top : ∀ n:ℕ, relativeHomology R (puncturedSet (0:coordinateSpace (n+1))) (n+1) ≃ₗ[R] R
 | 0 => (punctureEquiv R lineHomeomorph 0 0 rfl _).trans (LineOne.localHomology_one_equiv R)
 | n+1 => ((punctureEquiv R (splitCoordinates (n+1)) 0 0 (splitCoordinates_zero _) _).trans (suspensionEquiv R (coordinateSpace (n+1)) n)).trans (rel_top n)
lemma rel_else (n j) (h : j ≠ n+1) : Subsingleton
    (relativeHomology R (puncturedSet (0 : coordinateSpace (n+1))) j) := by
 induction n generalizing j with
 | zero => have := LineOne.vanishes_elsewhere R j h; exact (punctureEquiv R lineHomeomorph 0 0 rfl j).injective.subsingleton
 | succ n ih =>
   cases j with
   | zero => exact vanishes_zero ..
   | succ j => cases j with
      | zero => exact vanishes_one ..
      | succ j => have := ih (j+1) (by omega); exact ((punctureEquiv R (splitCoordinates (n+1)) 0 0 (splitCoordinates_zero _) _).trans (suspensionEquiv R _ j)).injective.subsingleton
end Suspension
end
end AlgebraicTopology.LocalHomology

end

end OAI
