module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon.SeedPaste
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.LMS.Sequence
import OAI.MeasureTheory.Langlands.Dense

/-! # Pasting on measurable partitions and onto evaluated states

For the extra pasting available at the initial geometry (before
persistence). Compare `realization:En:selected`.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Arith EN _root_.MeasureTheory Filter _root_.Topology

variable {K : LabelKit} {R : Arith} [HaveSys] {v : R.Place} {F : Regs K.groupoid R}
  {A : Lab K} {J : Type} [Finite J]

structure Sewn (D : Horizon v F) : Prop extends Horizon.Valid D where
  patch {ι : Type} [Finite ι] {u : v.Eval → ι} :
    (∀ j, IsOpen {e | u e = j}) → D.Patch u
  clopen (s : Set v.Eval) (hs : NullMeasurableSet s v.law) :
    ∃ U, IsClopen U ∧ s =ᵐ[v.law] U

namespace Sewn

open MeasureTheory.Langlands

variable {D : Horizon v F} (h : Sewn D)
include h

lemma representative (u : v.Eval → J) (hu : ∀ j, NullMeasurableSet {e | u e = j} v.law) :
    ∃ f, u =ᵐ[v.law] f ∧ ∀ j, IsOpen {e | f e = j} := by
  choose U hc ae using fun j => h.clopen _ (hu j)
  have ac : ∀ᵐ e ∂v.law, ∀ j, u e = j ↔ e ∈ U j :=
    eventually_all.mpr fun j => (ae j).mono fun _ h => iff_of_eq h
  have a (e : v.Eval) : ∃ j, e ∈ U j := by
    refine Set.mem_iUnion.mp (by_ae v.law
      (isClosed_iUnion_of_finite fun j => (hc j).isClosed) ?_ e)
    filter_upwards [ac] with e he using Set.mem_iUnion.mpr ⟨_,(he _).mp rfl⟩
  choose f hf using a
  refine ⟨f,ac.mono fun e he => (he _).mpr (hf e),fun j => ?_⟩
  convert (hc j).isOpen
  ext e
  change f e = j ↔ _
  constructor
  · rintro rfl; exact hf e
  · intro he
    by_contra ne
    let b := f e
    have : e ∉ U b ∩ U j :=
      by_ae v.law ((hc (f e)).isOpen.inter (hc j).isOpen).isClosed_compl
        (ac.mono fun _ k h => ne (((k _).mpr h.1).symm.trans ((k _).mpr h.2))) e
    exact this ⟨hf e,he⟩

private lemma trim (e : v.Eval) {x y : State D.loc A}
    (hx : D.reg x) (hy : D.reg y) {r : ℝ} (he : dist (D.eval e x) (D.eval e y) < r) :
    ∃ z, D.reg z ∧ D.eval e z = D.eval e y ∧
      ∀ e', dist (D.eval e' x) (D.eval e' z) ≤ r := by
  classical
  let d e := dist (D.eval e x) (D.eval e y)
  have ho : IsOpen {e | d e < r} := isOpen_lt (h.good.dist_continuous hx hy) continuous_const
  obtain ⟨U,hc,ae⟩ := h.clopen _ ho.measurableSet.nullMeasurableSet
  have k : ∀ᵐ e ∂v.law, d e < r ↔ e ∈ U := ae.mono fun _ he => iff_of_eq he
  let f e := decide (e ∈ U)
  have hf : ∀ j, IsOpen {e | f e = j} := by
    rintro (_ | _) <;> simp only [f,decide_eq_false_iff_not,decide_eq_true_eq]
    · exact hc.isClosed.isOpen_compl
    · exact hc.isOpen
  obtain ⟨z,hz,eq⟩ := h.patch hf (fun b => if b then y else x)
    (by intro _; split <;> assumption)
  refine ⟨z,hz,?_,?_⟩
  · have hu : ¬ d e < r ∨ e ∈ U := by_ae v.law (ho.isClosed_compl.union hc.isClosed)
      (k.mono fun _ e => imp_iff_not_or.mp e.mp) e
    simp [eq,f,hu.resolve_left (fun h => h he)]
  · refine by_ae v.law (isClosed_le (h.good.dist_continuous hx hz) continuous_const) ?_
    filter_upwards [k] with e he'
    rw [eq]
    split
    · rename_i g; exact (he'.mpr (of_decide_eq_true g)).le
    · rw [dist_self]; exact dist_nonneg.trans he.le

private theorem limit {x : ℕ → State D.loc A} (hx : ∀ n, D.reg (x n))
    (ht : ∀ e n, dist (D.eval e (x n)) (D.eval e (x (n+1))) ≤ 2 * (1/2 : ℝ) ^ n) :
    ∃ y, D.reg y ∧ ∀ e, Tendsto (fun n => D.eval e (x n)) atTop (𝓝 (D.eval e y)) := by
  have eq {x : State D.loc A} (hx : D.reg x) {y} (hy : D.reg y) e :
      dist (v.sections.rep (D.rep x) e) (v.sections.rep (D.rep y) e) =
        dist (D.eval e x) (D.eval e y) := by
    rw [h.eval _ _ hx,h.eval _ _ hy,(D.image e).dist_eq]
    simp
  have lt : (1/2 : ℝ) < 1 := by norm_num
  have hc : CauchySeq x := by
    refine cauchySeq_of_le_geometric _ 2 lt fun n => ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [← h.good.integral_dist_sq (hx n) (hx _)]
    refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (integrable_const _) (.of_forall fun e => pow_le_pow_left₀ dist_nonneg (ht e n) _)).trans ?_
    simp
  obtain ⟨y,l⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨k,hk,ae⟩ := v.sections.subseq_tendsto
    ((D.rep.continuous _).continuousAt.tendsto.comp l)
  let b n := 2 * (1/2 : ℝ) ^ n / (1 - 1/2)
  have a (n) : ∀ᵐ e ∂v.law,
      dist (v.sections.rep (D.rep (x n)) e) (v.sections.rep (D.rep y) e) ≤ b n := by
    filter_upwards [ae] with e he
    let z m := v.sections.rep (D.rep (x m)) e
    have hz m : dist (z m) (z (m+1)) ≤ 2 * (1/2 : ℝ) ^ m :=
      (eq (hx m) (hx _) _).trans_le (ht e m)
    exact dist_le_of_le_geometric_of_tendsto _ 2 lt hz
      (tendsto_nhds_of_cauchySeq_of_subseq (cauchySeq_of_le_geometric _ 2 lt hz)
        hk.tendsto_atTop he) n
  have hy : D.reg y := by
    obtain ⟨M,hM⟩ := (h.regular _).mp (hx 0)
    exact (h.regular y).mpr ⟨_, ((a 0).and hM).mono fun _ k =>
      (dist_triangle _ _ _).trans (add_le_add ((dist_comm _ _).trans_le k.1) k.2)⟩
  refine ⟨_,hy,fun e => tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (g := b) (fun n =>
      by_ae v.law (isClosed_le (h.good.dist_continuous (hx n) hy) continuous_const)
        ((a n).mono fun i k => (eq (hx n) hy _).symm.trans_le k) e) ?_)⟩
  simpa only [mul_zero,zero_div] using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) lt).const_mul 2).div_const (1-1/2)

theorem onto (e : v.Eval) (x : State (D.fiber e) A) : ∃ y, D.reg y ∧ D.eval e y = x := by
  let r (n : ℕ) := (1/2 : ℝ)^n
  have hr n : 0 < r n := by unfold r; positivity
  let Y n := {y // D.reg y ∧ dist x (D.eval e y) < r n}
  have approx n : Nonempty (Y n) := by
    obtain ⟨_,⟨y,hy,rfl⟩,k⟩ := Metric.mem_closure_iff.mp (h.good.dense_eval e A x) _ (hr n)
    exact ⟨y,hy,k⟩
  have step n (y : Y n) : ∃ z : Y (n+1),
      ∀ e', dist (D.eval e' y.val) (D.eval e' z.val) ≤ 2 * r n := by
    obtain ⟨⟨z,hz,az⟩⟩ := approx (n+1)
    have lt : dist (D.eval e y.val) (D.eval e z) < 2 * r n := by
      rw [two_mul]
      apply (dist_triangle _ x _).trans_lt
      rw [dist_comm _ x]
      exact add_lt_add y.prop.2 (az.trans_le
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)))
    obtain ⟨w,hw,eq,t⟩ := h.trim e y.prop.1 hz lt
    exact ⟨⟨w,hw,eq.symm ▸ az⟩,t⟩
  choose s hs using step
  let u (n) := Nat.rec (motive := Y) (approx 0).some s n
  obtain ⟨y,hy,l⟩ := h.limit (fun n => (u n).prop.1) (fun e n => hs n _ e)
  refine ⟨_,hy,tendsto_nhds_unique (l e) (tendsto_iff_dist_tendsto_zero.mpr ?_)⟩
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => (dist_comm _ x).trans_le (u n).prop.2.le)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end Sewn
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
