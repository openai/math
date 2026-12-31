module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shuttle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Multiscale

/-! Graph match billing -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections
open Arith (Coherent)
open Audit
open scoped Ac
variable {R : Arith} {A B : R.Bundle} [Coherent R]
open Filter _root_.Topology

attribute [local instance] RankMetric.supConvergenceClass

lemma select {C : ℝ → A.Cut} {V : ℝ → B.Cut} (d : Debit A) (e : Debit B)
    (m : Monotone C) (v : Monotone V) (openV : ∀ t, V t ≤ ⨆ a<t, V a)
    {u b M : ℝ} (hb : 0 < b) (hM : 0 < M) (cost : ∀ t ≤ u+b, Bill A (C t) M)
    (plan : ∀ n : ℕ, ∃ s : Shuttle A B, charge (A.bip B) s.graph ≤ 2^n * M ∧
      ∀ t ≤ u+b, V (t - b * Scan.s n / 64) ≤ s.run (C t) ∧
        s.run (C t) ≤ V (t + b * Scan.s n / 64)) :
    ∃ t ∈ Set.Ioc u (u+b), Bill B (V t) (14*M) := by
  choose s budget lap using plan
  let T t := u+b*t
  have tm : StrictMono T := fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h hb) _
  let X (t : ℝ) : {x // A.Rational x} :=
    ⟨C (min (T t) (u+b)),(cost _ (min_le_right ..)).rat⟩
  let D : Multiscale X (V ∘ T) (fun x => charge A x.val) (charge B) B.Rational M := {
    monoC := fun _ _ h => m (min_le_min (tm.monotone h) le_rfl)
    monoV := v.comp tm.monotone
    nonneg := fun _ => d.nn _
    bound := fun _ => (cost _ (min_le_right ..)).bound
    pos := hM
    push := fun n x => (s n).run x.val
    pole := fun n x => (s n).pole x.val
    map_mono := fun n _ _ h => (s n).gc.monotone_l h
    interleave := by
      intro n t ht
      have l : T t ≤ u+b := by simpa [T] using tm.monotone ht
      dsimp only [X,Function.comp_apply]
      rw [min_eq_left l,show T (t-_) = T t - b * Scan.s n / 64 by unfold T; ring,
        show T (t+_) = T t + b * Scan.s n / 64 by unfold T; ring]
      exact lap n _ l
    pole_mono := fun n x y => (s n).pole_mono x.property y.property
    pole_nn := fun n x => (s n).pole_nn x.property
    pole_bound := fun n x => ((s n).upper d x.property).trans (budget n)
    map_bound := fun n x => ⟨((s n).price d e x.property).rat, ((s n).price d e x.property).bound⟩
    graph := by
      intro n x z w r l h
      obtain ⟨y,k,a,g,c⟩ := (s n).leak x.property r (show z.val ≤ x.val from l) h
      exact ⟨r.sup ((s n).price d e x.property).rat,⟨y,k⟩,a,g,c⟩ }
  obtain ⟨t,ht,r⟩ := D.exists_cheap
  choose Y rat lo hi cheap using r
  refine ⟨T t,⟨by simpa [T] using tm ht.1,by simpa [T] using tm.monotone ht.2⟩,?_⟩
  suffices Tendsto Y atTop (𝓝 (V (T t))) from
    (closed_bill _ _).mem_of_tendsto this (.of_forall fun n => (bill (rat n)).weaken (cheap n))
  let a n := T (t - Scan.s n)
  have ma : Monotone a := fun _ _ l => tm.monotone (sub_le_sub_left
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) l) _)
  have lim : Tendsto a atTop (𝓝 (T t)) := by
    have z : Tendsto Scan.s atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h := (tendsto_const_nhds (x:=t)).sub z
    rw [sub_zero] at h
    exact tendsto_const_nhds.add (h.const_mul _)
  have eq : (⨆ n, V (a n)) = V (T t) := by
    refine le_antisymm (iSup_le fun n => (lo n).trans (hi n))
      ((openV _).trans (iSup₂_le fun x l => ?_))
    obtain ⟨n,h⟩ := (lim.eventually (lt_mem_nhds l)).exists
    exact (v h.le).trans (le_iSup (V ∘ a) n)
  have l := tendsto_atTop_iSup (v.comp ma)
  simp only [Function.comp_apply, eq] at l
  change ∀ n, (V ∘ a) n ≤ Y n at lo
  change ∀ n, Y n ≤ V (T t) at hi
  refine Metric.tendsto_nhds.mpr fun ε p => (Metric.tendsto_nhds.mp l ε p).mono ?_
  intro n h
  rw [dist_eq_rdist, rdist_of_le ((lo n).trans (hi n))] at h
  rw [dist_eq_rdist, rdist_of_le (hi n)]
  exact (sub_le_sub_left (rk_mono (lo n)) _).trans_lt h

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
