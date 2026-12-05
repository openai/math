module

public import OAI.AlgebraicTopology.AugmentedSingular.PuncturedEuclidean
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases

namespace OAI

@[expose] public section

/-!
Hemisphere chains and the reduced homology of punctured Euclidean space with coefficients
modulo two.
-/
namespace GeometricTopology.InvarianceOfDomain
open Function Set Topology TopologicalSpace Filter Metric ContinuousMap
open AlgebraicTopology AugmentedSingular AugmentedComplex AugmentedComplex.Subcomplex

set_option autoImplicit false
noncomputable section
variable {n i m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Characteristic 2. -/
abbrev ModTwo := ZMod 2

/-- For maps on spaces with involution and this step of the proof, use `Involution`. -/
structure Involution (X : Type*) [TopologicalSpace X] where
  map : C(X, X)
  involutive : Involutive map

variable (p : Involution X) (q : Involution Y)

theorem twice_zero {M : Type*} [AddCommGroup M] [Module ModTwo M] (v : M) : v+v = 0 := by
  rw [← show (1 : ModTwo) • v = v from one_smul _ _, ← add_smul, show (1 : ModTwo)+1 = 0 from by decide, zero_smul]

namespace Involution

abbrev inducedMap := mapChains p.map (k := ModTwo)
abbrev symmetrize := Hom.add (AugmentedComplex.Hom.id _) p.inducedMap

@[simp] lemma both_chain (x : ChainGroup ModTwo X i) : p.symmetrize.f x = x+p.inducedMap.f x := rfl

lemma induced_sq : p.inducedMap.compose p.inducedMap = AugmentedComplex.Hom.id _ := by
  rw [inducedMap, map_comp, show p.map.comp p.map = ContinuousMap.id _ from ContinuousMap.ext p.involutive, AugmentedSingular.map_id]

lemma induced_involutive (v : ChainGroup ModTwo X i) : p.inducedMap.f (p.inducedMap.f v) = v :=
  congrArg (fun f : AugmentedComplex.Hom (chain ModTwo X) (chain ModTwo X) => f.f v) p.induced_sq

lemma symmetrize_sq_zero (v : ChainGroup ModTwo X i) : p.symmetrize.f (p.symmetrize.f v) = 0 := by
  simp_rw [both_chain, map_add, p.induced_involutive]; rw [add_comm _ v, twice_zero]

/-- Involution on a rank-one homology group (over F2). -/
theorem homologyMap_eq_self (U : (chain ModTwo X).RankOneAt i)
    (v : augmentedHomology ModTwo X i) : p.inducedMap.homologyMap i v = v := by
  obtain ⟨e⟩ := U.rank_one
  by_cases h : v = 0
  · rw [h, map_zero]
  have t : Injective (p.inducedMap.homologyMap i) := by
    apply LeftInverse.injective (g := p.inducedMap.homologyMap i); intro x
    exact LinearMap.congr_fun ((p.inducedMap.homologyMap_comp p.inducedMap).symm.trans ((congrArg (fun g => AugmentedComplex.Hom.homologyMap g i) p.induced_sq).trans Hom.homologyMap_id)) x
  have k (a) (ha : a ≠ (0 : augmentedHomology ModTwo X i)) : e a = 1 := by
    generalize r : e a = z
    have v : z ≠ 0 := r ▸ (mt e.map_eq_zero_iff.mp ha)
    revert v; clear r; decide +revert
  apply e.injective; exact (k _ (mt (map_eq_zero_iff _ t).mp h)).trans (k _ h).symm

lemma symmetrized_boundary {v : ChainGroup ModTwo X i} (d : (chain ModTwo X).RankOneAt m)
    (t : (chain ModTwo X).Cycle v) :
    (chain ModTwo X).IsBoundary (p.symmetrize.f v) := by
  by_cases h : i = m
  · subst i
    apply (class_zero (p.symmetrize.cycle t)).mp -- use homologyMap
    rw [← p.symmetrize.homologyMap_class t]
    unfold symmetrize; rw [Hom.homologyMap_add, Hom.homologyMap_id, LinearMap.add_apply, LinearMap.id_apply, p.homologyMap_eq_self d, twice_zero]
  exact d.vanishes_elsewhere _ h _ (p.symmetrize.cycle t)

/-- Hemisphere chain choice, recording inductively its symmetric cycle in each dimension
necessary. In slot 0 (dimension `-1` !) the answer is the augmented empty-simplex generator.
In slot 1 take boundary a filling of this, i.e. use any one vertex, then symmetrize it. And so on.
-/
def Hemisphere : (i : ℕ) → ChainGroup ModTwo X i → Prop
| 0, x => x = basis default
| i+1, x => ∃ y : ChainGroup ModTwo X (i+1), p.symmetrize.f y = x ∧ Hemisphere i ((chain ModTwo X).d y)

lemma symmetrize_eq_zero (x : ChainGroup ModTwo X i) (h : p.Hemisphere i x) :
    p.symmetrize.f x = 0 := by
  cases i with
  | zero =>
    rw [h, both_chain, inducedMap, map_basis, Subsingleton.elim (p.map.comp _) (default : Simplex X 0), twice_zero]
  | succ n => obtain ⟨w, rfl,-⟩ := h; exact p.symmetrize_sq_zero _

lemma hemisphere_cycle (x : ChainGroup ModTwo X i) (h : p.Hemisphere i x) :
    (chain ModTwo X).Cycle x := by
  cases i with
  | zero => exact Cycle.degree_zero _
  | succ n => obtain ⟨w, rfl, h⟩ := h; exact (Cycle.iff_d_eq_zero _).2 ((p.symmetrize.comm w).trans (p.symmetrize_eq_zero _ h))

lemma symmetrize_natural {f : C(X, Y)} (h : ∀ x, f (p.map x) = q.map (f x))
    (x : ChainGroup ModTwo X i) :
    q.symmetrize.f ((mapChains f).f x) = (mapChains f).f (p.symmetrize.f x) := by
  rw [both_chain, both_chain, map_add]; unfold inducedMap; rw [pushforward_comp, pushforward_comp]
  rw [show q.map.comp f = f.comp p.map from (ContinuousMap.ext fun x => (h x).symm)]

theorem hemisphere_map (f : C(X, Y)) (h : ∀ x, f (p.map x) = q.map (f x))
    (x : ChainGroup ModTwo X i) :
    p.Hemisphere i x → q.Hemisphere i ((mapChains f).f x) := by
  induction i with
  | zero =>
    intro t; rw [show x = basis default from t, map_basis, Subsingleton.elim (f.comp _) (default : Simplex Y 0)]
    rw [Hemisphere]
  | succ n ih =>
    rintro ⟨v, rfl, g⟩
    rw [Hemisphere]
    exact ⟨(mapChains f).f v, p.symmetrize_natural q h _, (mapChains f).comm v |>.symm ▸ ih _ g⟩

-- Proof of independence: can't just directly induct saying differences are IsBoundary; at n+1 if prior difference
-- is IsBoundary then modifying two fillings diff by *a chain* filling diff but D(filling) can cycle
-- representing nonzero top; need F of form D applied to some previous filler! Prove strong induct.
theorem exists_invariant_prism (d : (chain ModTwo X).RankOneAt n) (h : i < n)
    (x y : ChainGroup ModTwo X i) :
    p.Hemisphere i x → p.Hemisphere i y → ∃ a : ChainGroup ModTwo X (i+1), (chain ModTwo X).d a = x-y ∧ p.symmetrize.f a = 0 := by
  induction i with
  | zero => intro a b; rw [a, b, sub_self]; exact ⟨0, map_zero _, map_zero _⟩
  | succ i ih =>
    rintro ⟨v, rfl, m⟩ ⟨w, rfl, k⟩
    obtain ⟨z, u, b⟩ := ih (by omega) _ _ m k
    have a : (chain ModTwo X).Cycle (v-w-z) := (Cycle.iff_d_eq_zero _).2 (by rw [map_sub, map_sub, u, sub_self])
    obtain ⟨t, r⟩ := d.vanishes_elsewhere (i+1) (Nat.ne_of_lt h) _ a
    refine ⟨p.symmetrize.f t, ?_, p.symmetrize_sq_zero t⟩
    rw [p.symmetrize.comm, r, map_sub, map_sub, b, sub_zero]

theorem hemisphere_class_eq (d : (chain ModTwo X).RankOneAt n) (x y : ChainGroup ModTwo X n)
    (h : p.Hemisphere n x) (k : p.Hemisphere n y) :
    homologyClass x (p.hemisphere_cycle x h) = homologyClass y (p.hemisphere_cycle y k) := by
  apply (class_eq ..).mpr
  cases n with
  | zero => rw [h, k, sub_self]; exact IsBoundary.zero
  | succ n =>
    obtain ⟨v, rfl, a⟩ := h
    obtain ⟨w, rfl, b⟩ := k
    obtain ⟨t, c, l⟩ := p.exists_invariant_prism d (Nat.lt_add_one n) _ _ a b
    have i : (chain ModTwo X).Cycle (v-w-t) := (Cycle.iff_d_eq_zero _).2 (by rw [map_sub, map_sub, c, sub_self])
    have H := p.symmetrized_boundary d i
    rwa [map_sub, map_sub, l, sub_zero] at H

end Involution
end
end GeometricTopology.InvarianceOfDomain

end

end OAI
