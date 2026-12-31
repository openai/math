module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.ComponentPrimeDensity
public import OAI.NumberTheory.Langlands.FundamentalCurve.Restored
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Densities.BinDensity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonBin
import OAI.MeasureTheory.Langlands.FiniteHaarProbability
import Mathlib.Analysis.Convex.Measure

/-! Finite-level splitting law. -/
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open MeasureTheory.Langlands
open ArithmeticIntersections _root_.Filter _root_.Topology Set TimeGroup _root_.MeasureTheory Multiplicative

private lemma high {J : Set ℝ} (lo : BddBelow J)
    {P : Set Nat.Primes} (h : P ∈ cofinite) :
    ∀ᶠ H in atTop, ∀ p, logPrime p - H ∈ J → p ∈ P := by
  obtain ⟨b,hb⟩ := lo
  obtain ⟨c,hc⟩ := ((show Pᶜ.Finite from h).image logPrime).bddAbove
  filter_upwards [eventually_gt_atTop (c-b)] with H l p m
  by_contra hp
  linarith [hb m,hc (show logPrime p ∈ logPrime '' Pᶜ from ⟨_,hp,rfl⟩)]

variable [HaveRestoration]
  {B : Base} [B.Valid] {T : Tower B} [T.Valid] (q : LieQuotient T.K)

private lemma conjugacy p (hp : p ∈ (T.motion q).retained) (e e') :
    IsConj ((T.motion q).h p e) ((T.motion q).h p e') := by
  have hg := (T.mem_restored q p).mp (T.motion_retained_subset q hp)
  obtain ⟨z,hz⟩ := ((T.primePt p e).rational_eq (T.primePt p e')).mp (by simp)
  rw [T.motion_h_eq q hp,T.motion_h_eq q hp,←hz,hg.displacement_smul (T.rational_primePt p _)]
  exact isConj_iff.mpr ⟨_,rfl⟩
  all_goals infer_instance

variable [Finite q.G]

omit [HaveRestoration] [B.Valid] in
private lemma weighted (C : Set q.G) (P : Set Nat.Primes) (hp : P ∈ cofinite)
    (J : Set ℝ) (hJ : J.OrdConnected) (lo : BddBelow J) (hi : BddAbove J) :
    Tendsto (fun H =>
      ∑' p : {p | p ∈ P ∧ logPrime p - H ∈ J},
        deltaPrime p * (B.P.law p).real ((T.motion q).h p ⁻¹' C))
      atTop (𝓝 (volume.real J * ((C.ncard : ℝ) / Nat.card q.G))) := by
  let I : Set (Multiplicative ℝ) := toAdd ⁻¹' J
  have hj : volume (frontier J) = 0 := hJ.convex.addHaar_frontier _
  have c : IsClopen C := isClopen_discrete _
  have m : MeasurableSet (I ×ˢ C) :=
    (show MeasurableSet I from hJ.measurableSet).prod c.isClosed.measurableSet
  have k : IsCompact (closure (I ×ˢ C)) := by
    rw [closure_prod_eq]
    have i : IsCompact (closure I) := by
      obtain ⟨a,ha⟩ := lo
      obtain ⟨b,hb⟩ := hi
      change IsCompact (closure J)
      exact (isCompact_Icc (a := a) (b := b)).closure_of_subset (fun _ m => ⟨ha m,hb m⟩)
    exact i.prod isClosed_closure.isCompact
  have z : kappa q.G (frontier (I ×ˢ C)) = 0 := by
    rw [frontier_prod_eq,c.frontier_eq,prod_empty,empty_union,kappa,Measure.prod_prod]
    exact mul_eq_zero_of_left hj _
  have l := Tower.Valid.level q
  have h := HorizonLaw.bin l.horizon m k z
  rw [kappa, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, haarProb_real] at h
  refine h.congr' ?_
  filter_upwards [high lo hp,high lo (Tower.Valid.retained_cofinite q)] with H a b
  rw [tsum_subtype _ (fun p => deltaPrime p * (B.P.law p).real ((T.motion q).h p ⁻¹' C))]
  refine tsum_congr ?_
  intro p
  by_cases v : logPrime p-H ∈ J
  · simp [I,v,a p v]
    rw [(T.motion q).measure_of_mem (b p v), (T.motion q).law_eq_map p (l.measurable_h p).aemeasurable,
      measureReal_def, Measure.map_apply (l.measurable_h _) c.isClosed.measurableSet]
    exact Or.inl rfl
  · simp [I,v]

private lemma rate (C : Set q.G) (hc : ∀ a ∈ C, ∀ b, IsConj a b → b ∈ C)
    (P : Set Nat.Primes) (hp : P ∈ cofinite) :
    Densities.Rate {p | p ∈ P ∧ ∀ e, (T.motion q).h p e ∈ C}
      ((C.ncard : ℝ) / Nat.card q.G) := by
  intro τ t
  have h := weighted q C P hp (Ioc 0 τ) ordConnected_Ioc bddBelow_Ioc bddAbove_Ioc
  rw [Real.volume_real_Ioc_of_le t.le,sub_zero,mul_comm τ] at h
  refine h.congr' ?_
  filter_upwards [high (J := Ioc 0 τ) bddBelow_Ioc (Tower.Valid.retained_cofinite q)] with H b
  rw [tsum_subtype _ (fun p => deltaPrime p * (B.P.law p).real ((T.motion q).h p ⁻¹' C))]
  have m p : logPrime p-H ∈ Ioc 0 τ ↔ logPrime p ∈ Ioc H (H+τ) := by
    simp only [mem_Ioc]; constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  refine Eq.trans (tsum_eq_sum (s := Densities.bin _ H τ) ?_) (Finset.sum_congr rfl ?_)
  · intro p h
    rw [indicator]
    split
    · rename_i g
      obtain ⟨pp,w⟩ := g
      have f : (T.motion q).h p ⁻¹' C = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e k
        exact h ((Densities.mem_bin ..).mpr
          ⟨⟨pp,fun e' => hc _ k _ (conjugacy q p (b p w) e e')⟩,(m p).mp w⟩)
      simp [f]
    · rfl
  · intro p h
    obtain ⟨⟨pp,k⟩,w⟩ := (Densities.mem_bin ..).mp h
    have f : (T.motion q).h p ⁻¹' C = univ := eq_univ_of_forall k
    rw [indicator_of_mem]
    · simp [f]
    · exact ⟨pp,(m p).mpr w⟩

public theorem primeDensity : PrimeDensity := by
  intro B _ T _ q _
  refine ⟨conjugacy q, weighted q, fun C hc P hp => ?_⟩
  apply Densities.of_rate (rate q C hc P hp) _ (by positivity)
  have k : 0 < (Nat.card q.G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  simpa [k.ne'] using rate q univ (fun _ _ _ _ => trivial) univ univ_mem

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
