module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.GaussDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Std
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Criterion

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss

open Filter Topology
open scoped Classical

/-- A crude bound, sufficient for compactness with fixed quasi constant. -/
theorem sum_bound {ι A : Type*} [AddCommMonoid A]
    (v : A → ℝ) (z : v 0 = 0) {K : ℝ} (K1 : 1 ≤ K)
    (add : ∀ x y, v (x + y) ≤ K * max (v x) (v y))
    (x : ι → A) (s : Finset ι) {M : ℝ} (M0 : 0 ≤ M)
    (h : ∀ i ∈ s, v (x i) ≤ M) : v (∑ i ∈ s, x i) ≤ K ^ s.card * M := by
  induction s using Finset.induction_on with
  | empty => simpa [z]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
    refine (add _ _).trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (zero_le_one.trans K1))
    · exact (h i (by simp)).trans (le_mul_of_one_le_left M0 (one_le_pow₀ K1))
    · exact ih (fun j hj => h j (by simp [hj]))

variable {d : Type} [Fintype d]

theorem one_le_tagCost (s : Finset (Point d)) : 1 ≤ tagCost s :=
  Real.one_le_rpow (by norm_num) (zero_le_one.trans (le_max_left ..))

theorem Geometric.bound {p : SVal d} (h : Geometric p)
    {I} [Fintype I] (F : Format (Point d) I) (a : I → ℚ)
    (s : Finset (Point d)) (hs : F.On s) :
    p F a ≤ tagCost s ^ Fintype.card I := by
  let b (i j : I) := a i * if i = j then 1 else 0
  have e : a = ∑ i, b i := by ext; simp [b]
  rw [e, ← mul_one (_ ^ _)]
  refine sum_bound (p F) (h.zero _) (one_le_tagCost _) (h.add _ F hs) b _ zero_le_one
    (fun i _ => h.toScalar.sep_le ?_)
  exact .mul (.const _) (.eq_test (G := F) _ _ (fun _ => F.refl _ _) (fun h => h))


variable {ι : Type*}

theorem tendsto_of_bound (l : Ultrafilter ι) {f : ι → ℝ} {M : ℝ}
    (h : ∀ᶠ i in l, 0 ≤ f i ∧ f i ≤ M) :
    Tendsto f l (𝓝 (limUnder l f)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds (s := Set.Icc 0 M)
    (l.map f) (le_principal_iff.mpr h)
  exact ⟨x,hx⟩

theorem tendsto_combine {l : Filter ι} (w : ℝ)
    {J : Type} [Fintype J] [Nonempty J] {f : J → ι → ℝ} {a : J → ℝ}
    (h : ∀ j, Tendsto (f j) l (𝓝 (a j))) :
    Tendsto (fun i => combine w (fun j => f j i)) l (𝓝 (combine w a)) := by
  by_cases hw : 0 < w
  · simp only [combine, _root_.ite_eq_left hw]
    apply Tendsto.rpow_const _ (Or.inr hw.le)
    exact tendsto_finsetSum _ (fun j _ => (h j).rpow_const (Or.inr (by positivity)))
  · simp only [combine, _root_.ite_eq_right hw]
    exact Tendsto.finset_sup'_nhds_apply _ (fun j _ => h j)

/-- Pointwise ultralimit of geometric scalar values again geometric. -/
theorem scalar_limit (l : Ultrafilter ι) (p : ι → SVal d)
    (h : ∀ i, Geometric (p i)) :
    ∃ q : SVal d, Geometric q ∧
      ∀ {I} (F : Format (Point d) I) (a : I → ℚ),
        Tendsto (fun i => p i F a) l (𝓝 (q F a)) := by
  let q : SVal d := fun _ F a => limUnder l (fun i => p i F a)
  have t {I} (F : Format (Point d) I) (a) : Tendsto (fun i => p i F a) l (𝓝 (q F a)) := by
    have := F.finite
    let := Fintype.ofFinite I
    exact tendsto_of_bound l (Eventually.of_forall fun i =>
      ⟨(h i).toScalar.nonneg _ _, (h i).bound F a F.finite_support.toFinset fun _ hx =>
        (Set.Finite.mem_toFinset _).mpr hx⟩)
  obtain ⟨i,_⟩ := (eventually_true (l : Filter ι)).exists
  refine ⟨q, ?_, t⟩
  exact {
    zero F := tendsto_nhds_unique_of_eventuallyEq (t _ _) tendsto_const_nhds
      (Eventually.of_forall fun j => (h j).zero F)
    one_le F a ha := le_of_tendsto_of_tendsto' tendsto_const_nhds (t _ _)
      (fun j => (h j).one_le F a ha)
    mul F G a b := tendsto_nhds_unique_of_eventuallyEq (t _ _) ((t _ _).mul (t _ _))
      (Eventually.of_forall fun j => (h j).mul F G a b)
    restrict F G a K hk := le_of_tendsto_of_tendsto' (t _ _) (t _ _)
      (fun j => (h j).restrict F G a K hk)
    diag n _ _ := tendsto_nhds_unique_of_eventuallyEq (t _ _) tendsto_const_nhds
      (Eventually.of_forall fun j => (h j).diag n)
    add s _ F hf u v := le_of_tendsto_of_tendsto' (t _ _)
      (tendsto_const_nhds.mul ((t _ _).max (t _ _))) (fun j => (h j).add s F hf u v)
    width_nonneg := (h i).width_nonneg
    width_pair := (h i).width_pair
    homogeneity P r hr _ F u := tendsto_nhds_unique_of_eventuallyEq (t _ _)
      ((t _ _).rpow_const (Or.inr hr.le))
      (Eventually.of_forall fun j => (h j).homogeneity P r hr F u)
    page_law P s hs _ _ _ _ _ A := tendsto_nhds_unique_of_eventuallyEq (t _ _)
      (tendsto_combine _ (fun j => t _ _))
      (Eventually.of_forall fun j => (h j).page_law P s hs A)
  }


/-! ## Permanence in the UL category -/

open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : ι → Type*} [∀ i, Category* (C i)] [∀ i, Abelian (C i)]
  [∀ i, Length (C i)] [∀ i, Linear ℚ (C i)]

omit [Fintype d] in
/-- Passing to the limit with length normalization. -/
theorem Safe.ul {U : Ultra C} [Linear ℚ U.Bdd] [Linear ℚ U.UL]
    {w : ι → ℝ} (hc : U.ScaledBy w)
    {p : SVal d} (hp : Scalar p) (pi : ι → SVal d)
    (t : ∀ {I} (F : Format (Point d) I) (a : I → ℚ),
      Tendsto (fun i => pi i F a) U.u (𝓝 (p F a)))
    (X : U.UL) (h : ∀ᶠ i in U.u, Safe (pi i) (X.rep i)) :
    Safe p X := by
  let lim (i : ι) : PreservesFiniteLimits (U.Bounded.ι ⋙ Pi.eval C i) :=
    comp_preservesFiniteLimits _ _
  let colim (i : ι) : PreservesFiniteColimits (U.Bounded.ι ⋙ Pi.eval C i) :=
    comp_preservesFiniteColimits _ _
  exact Safe.of_limit U.Q (fun i => U.Bounded.ι ⋙ Pi.eval C i) U.u
    U.Q_subobjectSurjective w (hc.mono fun _ hi => hi.1)
    (fun A => hc.tendsto_len (U.Q.obj A)) pi hp t X.family h

/-- Gaussian permanence in weighted rank ultralimits. -/
theorem Gaussian.ul {U : Ultra C} [Linear ℚ U.Bdd] [Linear ℚ U.UL]
    {w : ι → ℝ} (hc : U.ScaledBy w)
    (h : ∀ i, Gaussian (C i)) : Gaussian U.UL := by
  intro d _ _
  choose pi hp hr hs using fun i => h i d
  obtain ⟨q,hq,t⟩ := scalar_limit U.u pi hp
  obtain ⟨r,hR,tr⟩ := scalar_limit U.u _ hr
  have : r = reversed q := by
    funext I F a
    exact tendsto_nhds_unique (tr F a) (t _ a)
  subst r
  exact ⟨q,hq,hR, fun X => Safe.ul hc hq.toScalar pi t X (Eventually.of_forall fun i => hs i _)⟩

theorem Gaussian.ul_std (u : Ultrafilter ι)
    [Linear ℚ (Ultra.std C u).Bdd] [Linear ℚ (Ultra.std C u).UL]
    (h : ∀ i, Gaussian (C i)) : Gaussian (Ultra.std C u).UL :=
  ul Ultra.std_scaledBy h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss
