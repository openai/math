module

public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.GaloisMap

import Mathlib.FieldTheory.Galois.Infinite

/-!
# Simultaneous globalization by matching roots

We work with finite sets in local algebraic closures, invariant under Galois.
Given a family of such sets (all of one cardinality), use approximation to
produce a single monic polynomial whose roots match each given set
equivariantly. The generality on places here just assumes approximation.
-/

noncomputable section
open Polynomial

namespace OAI.NumberTheory.Langlands

namespace Deform

variable {K L : Type} [Field K] [Field L]

private def pol {n : ℕ} (a : Fin n → K) : K[X] :=
  X ^ n + ∑ m, C (a m) * X ^ (m : ℕ)

private lemma monic {n : ℕ} (a : Fin n → K) : (pol a).Monic :=
  monic_X_pow_add (degree_sum_fin_lt a)

private lemma deg {n : ℕ} (a : Fin n → K) : (pol a).natDegree = n := by
  apply natDegree_eq_of_degree_eq_some
  rw [pol, degree_add_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt a

private lemma map_pol {n : ℕ} (a : Fin n → K) (f : K →+* L) :
    (pol a).map f = pol (fun i => f (a i)) := by simp [pol, Polynomial.map_sum]

private lemma target [PerfectField K] (S : Finset (AlgClosure K))
    (h : ∀ σ : AbsGal K, ∀ x ∈ S, σ x ∈ S) :
    ∃ a : Fin S.card → K, ∀ x ∈ S, aeval x (pol a) = 0 := by
  let P : Polynomial (AlgClosure K) := ∏ x ∈ S, (X - C x)
  have hm : P.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hd : P.natDegree = S.card := by
    rw [show P = _ from rfl, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hs (σ : AbsGal K) : P.map σ.toAlgHom.toRingHom = P := by
    rw [show P = _ from rfl, Polynomial.map_prod]
    refine Finset.prod_nbij' σ σ.symm (h σ) (h _) (by simp) (by simp) ?_
    simp
  have hc (m : ℕ) : P.coeff m ∈ (⊥ : IntermediateField K (AlgClosure K)) := by
    rw [InfiniteGalois.mem_bot_iff_fixed]
    intro σ
    exact (coeff_map _ m).symm.trans (congrArg (fun Q => Q.coeff m) (hs σ))
  choose a ha using fun m => IntermediateField.mem_bot.mp (hc m)
  let b : Fin S.card → K := fun m => a m
  have e : (pol b).map (algebraMap K (AlgClosure K)) = P := by
    rw [map_pol, pol]
    simpa only [hd, Finset.sum_range, b, ha] using hm.as_sum.symm
  refine ⟨b, fun x hx => ?_⟩
  rw [← eval_map_algebraMap, e, show P = _ from rfl, eval_prod]
  exact Finset.prod_eq_zero hx (by simp)

private lemma lower {A : Type} [NormedField A] (x : A)
    {r : ℝ} (hr : 0 < r) (t : Multiset A) (ht : ∀ y ∈ t, r ≤ dist x y) :
    r ^ t.card ≤ ‖(t.map (x - ·)).prod‖ := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons y t ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul,
      ← dist_eq_norm]
    exact mul_le_mul (ht y (by simp)) (ih fun z hz => ht z (by simp [hz])) (by positivity)
      dist_nonneg

variable {B : Type} [NontriviallyNormedField B] [AlgClosure.HasVal B]

private lemma root (f : ClosureHom K B) {n : ℕ} (a : Fin n → K)
    {x : AlgClosure B} {r : ℝ} (hr : 0 < r)
    (h : ‖aeval x (pol (fun m => f.base (a m)))‖ < r ^ n) :
    ∃ y ∈ (pol a).aroots (AlgClosure K), dist x (f.bar y) < r := by
  let P := (pol a).map (algebraMap K (AlgClosure K))
  have e : aeval x (pol (fun m => f.base (a m))) = (P.map f.bar).eval x := by
    rw [← eval_map_algebraMap]
    simp only [P, map_pol, f.commutes]
  have hs := IsAlgClosed.splits (map f.bar P)
  rw [e, hs.eval_eq_prod_roots_of_monic (((monic a).map _).map _)] at h
  by_contra! bad
  apply h.not_ge
  refine le_trans ?_ (lower x hr _ ?_)
  · rw [← hs.natDegree_eq_card_roots]
    simp [P, deg]
  · rw [(IsAlgClosed.splits P).roots_map]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz
    exact bad y hy

open Filter Topology
private lemma radius (S : Finset (AlgClosure B)) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, ∀ y ∈ S, dist x y < r + r → x = y := by
  have h (x y : S) : ∀ᶠ r in 𝓝[>] (0:ℝ), dist x.1 y.1 < r + r → x.1 = y.1 := by
    by_cases e : x.1 = y.1
    · exact Eventually.of_forall fun _ _ => e
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos (dist_pos.mpr e)))]
      with r hr
    intro hr'
    linarith
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x y : S, dist x.1 y.1 < r + r → x.1 = y.1 := by
    simpa only [eventually_all] using h
  obtain ⟨r,hr,h⟩ := ((eventually_mem_nhdsWithin).and he).exists
  exact ⟨r, hr, fun x hx y hy => h ⟨x,hx⟩ ⟨y,hy⟩⟩

private lemma isOpen_target {n : ℕ} (S : Finset (AlgClosure B)) (d : ℝ) :
    IsOpen {a : Fin n → B | ∀ x : S, ‖aeval x.1 (pol a)‖ < d} := by
  rw [Set.ofPred_forall]
  refine isOpen_iInter_of_finite (fun x => isOpen_lt ?_ continuous_const)
  simp only [pol, map_add, map_pow, map_sum, map_mul, aeval_X, aeval_C]
  simp only [Algebra.algebraMap_eq_smul_one]
  fun_prop

-- Vary B over a finite family.
variable {I : Type} [Finite I] (A : I → Type)
  [∀ i, NontriviallyNormedField (A i)] [∀ i, CompleteSpace (A i)]
  [∀ i, AlgClosure.HasVal (A i)] [∀ i, PerfectField (A i)]

public lemma realize
    (f : ∀ i, ClosureHom K (A i)) (hf : DenseRange (fun x : K => fun i => (f i).base x))
    (S : ∀ i, Finset (AlgClosure (A i))) {n : ℕ} (hn : ∀ i, (S i).card = n)
    (h : ∀ i (σ : AbsGal (A i)), ∀ x ∈ S i, σ x ∈ S i) :
    ∃ T : Finset (AlgClosure K), (∀ σ : AbsGal K, ∀ y ∈ T, σ y ∈ T) ∧
      ∀ i, ∃ e : S i ≃ T, ∀ (σ : AbsGal (A i)) (x : S i),
        (f i).galMap σ (e x).1 = (e ⟨σ x.1, h i σ _ x.2⟩).1 := by
  classical
  -- Open condition: evaluation at each old root is tiny.
  choose r hr sep using fun i => radius (S i)
  let U := {a : Fin n → ∀ i, A i | ∀ i, ∀ x : S i,
    ‖aeval x.1 (pol (fun m => a m i))‖ < r i ^ n}
  have ho : IsOpen U := by
    unfold U
    rw [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    exact (isOpen_target _ _).preimage (show Continuous
      (fun a : Fin n → ∀ i, A i => fun m => a m i) from by fun_prop)
  have hu : U.Nonempty := by
    have b (i : I) : ∃ a : Fin n → A i, ∀ x ∈ S i, aeval x (pol a) = 0 := by
      rw [← hn i]
      exact target _ (h i)
    choose a ha using b
    refine ⟨fun m i => a i m, fun i x => ?_⟩
    simpa only [ha i _ x.2, norm_zero] using pow_pos (hr i) n
  obtain ⟨a,ha⟩ := (DenseRange.piMap (fun _ : Fin n => hf)).exists_mem_open ho hu
  -- The global set.
  let T := ((pol a).aroots (AlgClosure K)).toFinset
  have stable : ∀ σ : AbsGal K, ∀ y ∈ T, σ y ∈ T := by
    intro σ y
    simp only [T, Multiset.mem_toFinset, mem_aroots']
    rintro ⟨hz,hy⟩
    exact ⟨hz, by rw [aeval_algHom_apply, hy, map_zero]⟩
  refine ⟨T, stable, fun i => ?_⟩
  -- Match: each old root has a new neighbor (product formula);
  -- unique by separation and cardinality.
  have b (x : S i) : ∃ y : T, dist x.1 ((f i).bar y.1) < r i := by
    obtain ⟨y, hy, hy'⟩ := root (f i) a (hr i) (ha i x)
    exact ⟨⟨y, Multiset.mem_toFinset.mpr hy⟩, hy'⟩
  choose g hg using b
  have uniq (x z : S i) (hx : dist x.1 ((f i).bar (g z).1) < r i) : x = z :=
    Subtype.ext (sep i _ x.2 _ z.2
      ((dist_triangle_right _ _ _).trans_lt (add_lt_add hx (hg z))))
  have inj : Function.Injective g := by
    intro x z hx
    apply uniq x z
    rw [← hx]
    exact hg x
  have bij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).2
      ⟨inj, (Fintype.card_le_of_injective _ inj).antisymm ?_⟩
    rw [Fintype.card_coe, Fintype.card_coe, hn i]
    refine (Multiset.toFinset_card_le _).trans ?_
    rw [aroots_def, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map, deg]
  refine ⟨Equiv.ofBijective g bij, fun σ x => ?_⟩
  obtain ⟨z, ez⟩ := bij.2 ⟨_, stable ((f i).galMap σ) _ (g x).2⟩
  have eq : (⟨σ x.1, h i σ _ x.2⟩ : S i) = z := by
    apply uniq
    rw [ez]
    simp only [(f i).bar_galMap]
    exact ((isometry_smul _ σ).dist_eq _ _).trans_lt (hg x)
  rw [eq]
  exact congrArg Subtype.val ez.symm

end OAI.NumberTheory.Langlands.Deform
