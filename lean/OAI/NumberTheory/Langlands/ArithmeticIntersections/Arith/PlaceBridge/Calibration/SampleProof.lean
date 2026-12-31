module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Calibration.EvalTest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleAPI

import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# All continuous tests admit a common evaluation lift
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}


namespace PlaceBridge.Calibration

open Filter Set _root_.MeasureTheory Place Place.LenStat

variable {S : Arith} {p : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}
  {br : PlaceBridge p v w}

namespace Test

variable {f : ∀ i, C((v i).Eval, ℝ)} {x : C(w.Eval, ℝ)}

theorem approx (h : ∀ δ : ℝ, 0 < δ → ∃ g y, Test br g y ∧ dist x y ≤ δ ∧
    ∀ᶠ i in U.f, dist (f i) (g i) ≤ δ) : Test br f x := by
  constructor
  · obtain ⟨g,y,hg,_,hf⟩ := h 1 one_pos
    obtain ⟨B,hB⟩ := hg.bound
    simp only [eventually_map] at hB
    refine ⟨B+1,eventually_map.mpr ((hf.and hB).mono fun i k => ?_)⟩
    exact (norm_le_norm_add_norm_sub' (f i) (g i)).trans
      (by simpa only [← dist_eq_norm] using add_le_add k.2 k.1)
  · intro L K c
    obtain ⟨B,hB⟩ := c.bound
    simp only [eventually_map] at hB
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,d⟩ : ∃ δ : ℝ, 0 < δ ∧ B * δ + δ + ‖K‖ * δ < ε := by
      have s : Continuous (fun δ => B * δ + δ + ‖K‖ * δ) := by fun_prop
      apply Filter.Eventually.exists (f := 𝓝[>] 0)
      exact (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
        (((s.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa)))
    obtain ⟨g,y,hg,hx,hf⟩ := h δ hδ
    filter_upwards [hB,hf,Metric.tendsto_nhds.mp (hg.tends c) _ hδ] with i b a t
    calc
      _ ≤ _ := dist_triangle4 (L i (f i)) (L i (g i)) (K y) (K x)
      _ ≤ _ := add_le_add (add_le_add (((L i).lipschitzWith.dist_le_mul ..).trans
        (mul_le_mul_of_nonneg b a (norm_nonneg (L i)) hδ.le)) t.le)
          (K.lipschitzWith.dist_le_mul ..)
      _ < _ := lt_of_le_of_lt (by
        rw [dist_comm y x]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (norm_nonneg K))) d

variable [GoodModelAPI] [EvalSimplex]

private def pol (P : Polynomial ℝ) : C(ℝ,ℝ) := ⟨fun a => P.eval a,P.continuous⟩

private theorem polynomial (h : Test br f x) (P : Polynomial ℝ) :
    Test br (fun i => (pol P).comp (f i)) ((pol P).comp x) := by
  induction P using Polynomial.induction_on with
  | C a =>
    have t : pol (.C a) = .const ℝ a := ContinuousMap.ext fun z => Polynomial.eval_C
    rw [t]
    exact Test.const br a
  | add P Q hp hq =>
    have t : pol (P+Q) = pol P + pol Q := ContinuousMap.ext fun _ => Polynomial.eval_add
    rw [t]
    exact hp.add hq
  | monomial n a hp =>
    have t (P : Polynomial ℝ) : pol (P * .X) = pol P * .id ℝ := by
      ext; simp [pol]
    rw [pow_succ, ← mul_assoc, t]
    exact hp.mul h

theorem comp (h : Test br f x) (φ : C(ℝ,ℝ)) :
    Test br (fun i => φ.comp (f i)) (φ.comp x) := by
  obtain ⟨B,hB⟩ := h.bound
  simp only [eventually_map] at hB
  apply Test.approx
  intro δ hδ
  let M := max ‖x‖ B
  obtain ⟨P,hp⟩ := exists_polynomial_near_of_continuousOn (-M) M φ φ.continuous.continuousOn δ hδ
  have q {α : Type} [TopologicalSpace α] [CompactSpace α] (g : C(α,ℝ)) (hg : ‖g‖ ≤ M) :
      dist (φ.comp g) ((pol P).comp g) ≤ δ := by

    rw [dist_comm]
    apply (ContinuousMap.dist_le hδ.le).mpr
    intro z
    rw [Real.dist_eq]
    have m : |g z| ≤ M := (g.norm_coe_le_norm z).trans hg
    exact (hp _ (abs_le.mp m)).le
  exact ⟨_,_,h.polynomial P,q _ (le_max_left ..),
    hB.mono fun i b => q _ (b.trans (le_max_right ..))⟩

end Test

variable [GoodModelAPI] [EvalSimplex] (br : PlaceBridge p v w) (e : w.Eval)

/-- Co-large on some test support over e. -/
private def F : Filter (Σ i, (v i).Eval) where
  sets := {s | ∃ f x, Test br f x ∧ (∀ z, 0 ≤ x z) ∧ 0 < x e ∧
    ∃ Z : ∀ i, Set (v i).Eval, Tendsto (fun i => (v i).law (Z i)) U.f (𝓝 0) ∧
      ∀ᶠ i in U.f, ∀ z, z ∉ Z i → f i z ≠ 0 → ⟨i,z⟩ ∈ s}
  univ_sets := ⟨_,_,Test.one _,fun _ => zero_le_one,one_pos,
    fun _ => ∅,by simp, .of_forall fun _ _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨f,x,h,hx,p,Z,t,u⟩ le
    exact ⟨_,_,h,hx,p,Z,t,u.mono fun _ hi z a b => le (hi z a b)⟩
  inter_sets := by
    rintro _ _ ⟨f,x,h,hx,p,Z,t,u⟩ ⟨g,y,k,hy,q,Z',t',u'⟩
    refine ⟨_,_,h.mul k,fun z => mul_nonneg (hx z) (hy z), mul_pos p q,
      fun i => Z i ∪ Z' i, ?_,?_⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using t.add t') (fun _ => zero_le)
        (fun i => measure_union_le ..)

    · filter_upwards [u,u'] with i a b z hz n
      change f i z * g i z ≠ 0 at n
      exact ⟨a z (hz ∘ Or.inl) (left_ne_zero_of_mul n),
        b z (hz ∘ Or.inr) (right_ne_zero_of_mul n)⟩

private theorem neBot : (F br e).NeBot := by
  rw [Filter.neBot_iff, ne_eq, ← empty_mem_iff_bot]
  rintro ⟨f,x,h,hx,p,Z,t,u⟩
  have pos := integral_pos_of_integrable_nonneg_nonzero x.continuous (Test.integrable x) hx p.ne'
  obtain ⟨B,hB⟩ := h.bound
  simp only [eventually_map] at hB
  have m : Tendsto (fun i => B * (v i).law.real (Z i)) U.f (𝓝 0) := by
    simpa [Measure.real] using ((ENNReal.tendsto_toReal (by simp)).comp t).const_mul B
  refine pos.not_ge (le_of_tendsto_of_tendsto h.average m ?_)
  filter_upwards [hB,u] with i b k
  have van : ∀ z, z ∉ Z i → f i z = 0 := fun z hz => by_contra (k z hz)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero van]
  exact (le_abs_self _).trans (norm_setIntegral_le_of_norm_le_const (measure_lt_top ..)
    (fun z _ => ((f i).norm_coe_le_norm z).trans b))

private theorem converges {f : ∀ i, C((v i).Eval, ℝ)} {x : C(w.Eval, ℝ)}
    (h : Test br f x) :
    Tendsto (fun z => f z.1 z.2) (F br e) (𝓝 (x e)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε

  let φ : C(ℝ,ℝ) := ⟨fun t => max (ε - dist t (x e)) 0,by fun_prop⟩
  refine ⟨_,_,h.comp φ,fun _ => le_max_right ..,?_,fun _ => ∅,by simp,
    .of_forall fun i z _ hz => ?_⟩
  · exact lt_of_lt_of_le (by simpa) (le_max_left ..)
  · change dist (f i z) (x e) < ε
    exact lt_of_not_ge fun k => hz (max_eq_right (sub_nonpos.mpr k))

theorem has_sample : Nonempty (br.Sample e) := by
  have := neBot br e
  have le := Ultrafilter.of_le (F br e)
  exact ⟨{
    V := ⟨Ultrafilter.of (F br e)⟩
    proj := fun _ hs => le ⟨_,_,Test.one _,fun _ => zero_le_one,one_pos,fun _ => ∅,by simp,
      mem_of_superset hs (fun _ hi _ _ _ => hi)⟩
    len := fun q a b X => (converges br e (test_window br q a b X)).mono_left le
    ignore := fun Z t => le ⟨_,_,Test.one _,fun _ => zero_le_one,one_pos,Z,t,
      .of_forall fun _ _ h _ => h⟩
  }⟩

end PlaceBridge.Calibration
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
