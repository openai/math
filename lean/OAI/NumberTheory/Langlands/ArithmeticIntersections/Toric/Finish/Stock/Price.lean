module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Finish.Stock
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Cyclo
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Rank and quote for packets

The crop bid at broad width extrapolates exactly by slot slope
thanks to subband uniformity. Then use semicontinuity.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Finish.Stock
open Mixed Filter
open scoped Ac
open scoped Topology RankMetric
variable {B : Base} [B.Valid] (s : Stock B)
variable {a b : Shape} {I K : Box 0.54} {i : ℕ} {P Q : Site} {k d u w : ℝ}

lemma sites {α : Type} (f : Finset α) (p : α → Site) :
    ∃ n, ∀ i ∈ f, (p i).Over (DyadRoot.cyclo n).toLField := by
  choose m hm using fun i => DyadRoot.site_cyclo (p i)
  exact ⟨f.sup m,fun i hi => (hm i).mono (DyadRoot.cyclo_mono (Finset.le_sup hi))⟩

section
variable (a : Shape) (I : Box 0.54) (f : Finset ℕ) (p : ℕ → Site)
  (k : ℝ) (d : ℕ → ℝ)

/-- Rectangle approximant. -/
def row : (s.tape a).CutFam I :=
  fun w => f.inf fun i => s.E a I i (p i) k (d i) w

variable {k}

lemma row_inv (hk : 0 < k) : (s.row a I f p k d).Invariant := by
  classical
  intro q u w huw
  have iso := (s.laws a).radSG_iso q I huw
  induction f using Finset.induction_on with
  | empty => simp [row,Mor.push_top,iso.epic.range]
  | @insert i f _ ih =>
    simp only [row,Finset.inf_insert] at *
    rw [iso.monic.push_inf, ih, s.invariant a I i (p i) hk (d i) q huw]

lemma row_ev (hk : 0 < k) : ∀ᶠ w in atTop,
    (s.ev a I w).push (s.row a I f p k d w) =
    Tri.crop ((s.spindle a).hub w) (s.T a w) I f p k d := by
  have h : ∀ᶠ w in atTop,
      s.row a I f p k d w =
      (s.ev a I w).pull (f.inf fun i => s.T a w I.band i (p i) k (d i)) := by
    classical
    induction f using Finset.induction_on with
    | empty => simp [row,Mor.pull_top]
    | @insert i f _ ih =>
      filter_upwards [ih,s.eq_pull a I i (p i) hk (d i)] with w ih eq
      simp only [row,Finset.inf_insert] at *
      rw [Mor.pull_inf,eq,ih]
  filter_upwards [h,eventually_ge_atTop 0] with w eq hw
  rw [eq,Mor.push_pull,s.range a I hw,inf_comm]
  rfl

open Arith.Bundle

lemma row_broad (hk : 0 < k) {F : GField} (hp : ∀ i ∈ f, (p i).Over F.toLField) :
    ∀ᶠ w in atTop,
      rk (s.row a I f p k d w) = a.mult * I.mass * Tri.density a I.age f k d ∧
      (↑(-Tri.bid F a I w f p k d) : EReal) ≤
        (s.S a I w).d (s.row a I f p k d w) := by
  filter_upwards [s.row_ev a I f p d hk,eventually_gt_atTop I.mass,broad a I f p k d,
    (eventually_all_finset f).mpr (fun i hi => fits a I.band i (hp i hi) hk (d i))]
    with w ev hw b g
  obtain ⟨r,c⟩ := (s.has.triangles F a (I.mass_pos.trans hw).le).rank_cost hk
    (fun i hi => ⟨trivial,g i hi⟩) b
  rw [← ev] at r c
  refine ⟨((len _).sb_push_monic ((s.laws a).evG_monic hw) _).symm.trans r, ?_⟩
  exact c.trans_eq (d_push _ _ ((s.laws a).ev_sat hw) _)

lemma row_rank (hk : 0 < k) (w) :
    rk (s.row a I f p k d w) = a.mult * I.mass * Tri.density a I.age f k d := by
  obtain ⟨n,hp⟩ := sites f p
  obtain ⟨v,hv,r,_⟩ := ((eventually_ge_atTop w).and (s.row_broad a I f p d hk hp)).exists
  rw [← s.row_inv a I f p d hk default hv]
  exact ((len _).sb_push_monic ((s.laws a).radSG_iso _ I hv).monic _).trans r

lemma row_rat (hk : 0 < k) : (s.row a I f p k d).Rational := by
  intro w
  obtain ⟨n,hp⟩ := sites f p
  obtain ⟨v,hv,_,c⟩ := ((eventually_ge_atTop w).and (s.row_broad a I f p d hk hp)).exists
  rw [← s.row_inv a I f p d hk default hv]
  exact (d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le c).ne').push _ _

lemma row_runs [ETape.StructureAPI] (hk : 0 < k) :
    RunsAt (s.row a I f p k d).deg (-(a.mult * Tri.density a I.age f k d * I.moment)) := by
  apply (s.valid a).structured.runs_uniform I
    (fun J => s.row a (I.withBand J) f p k d)
    (a.mult * Tri.density a I.age f k d)
    (fun _ _ => s.row_inv _ _ _ _ _ hk)
    (fun _ _ => s.row_rat _ _ _ _ _ hk)
  · intro J _
    change rk (s.row _ _ _ _ _ _ _) = _
    rw [s.row_rank _ _ _ _ _ hk, mul_right_comm]
    rfl
  · intro J le
    have h : I.withBand J ≤ I := ⟨le,le_rfl⟩
    change _ ≤ s.row a I f p k d 0
    refine Finset.le_inf ?_
    intro i hi
    refine le_trans (Mor.push_mono _ ?_) (s.E_res _ i _ hk _ h 0)
    exact Finset.inf_le hi

lemma frac_clip (i) : a.frac i (Tri.clip a d i) = a.frac i (d i) := by
  unfold Shape.frac Tri.clip
  rcases le_total (a i : ℝ) (d i) with h|h
  · rw [min_eq_left h,div_self (a.cast_pos _).ne',min_self,
      min_eq_left ((one_le_div (a.cast_pos _)).mpr h)]
  · rw [min_eq_right h]

lemma bid_runs (F : GField) (k) :
    RunsAt (fun w => -Tri.bid F a I w f p k d)
      (-(a.mult * Tri.density a I.age f k d * I.moment)) := by
  intro w
  simp only [Tri.bid,Jets.rectQuote,frac_clip]; ring

lemma row_cost [ETape.StructureAPI] (hk : 0 < k) {F : GField}
    (hp : ∀ i ∈ f, (p i).Over F.toLField) (w) :
    (↑(-Tri.bid F a I w f p k d) : EReal) ≤ (s.S a I w).d (s.row a I f p k d w) := by
  have deg (u) : (s.S a I u).d (s.row a I f p k d u) = ↑((s.row a I f p k d).deg u) :=
    (EReal.coe_toReal (d_ne_top _ _) (d_ne_bot.mpr (s.row_rat a I f p d hk u))).symm
  obtain ⟨v,_,c⟩ := (s.row_broad a I f p d hk hp).exists
  rw [deg,EReal.coe_le_coe_iff] at c ⊢
  exact (sub_le_sub_iff_right _).mp (by
    rw [(bid_runs a I f p d F k).diff w v, ← (s.row_runs a I f p d hk).diff]
    exact sub_le_sub_left c _)


abbrev rect (w : ℝ) : (s.S a I w).Cut :=
  f.inf fun i => s.M a I i (p i) (d i) w

lemma tendsto_M (i P t w) :
    Tendsto (fun n : ℕ => s.E a I i P (n+1) t w) atTop (𝓝 (s.M a I i P t w)) :=
  tendsto_atTop_iSup (s.E_steps ..)

lemma tendsto_rect (w) :
    Tendsto (fun n : ℕ => s.row a I f p (n+1) d w) atTop (𝓝 (s.rect a I f p d w)) := by
  classical
  induction f using Finset.induction_on with
  | empty => simp [row,rect]
  | @insert i f _ ih =>
    simp only [row,rect,Finset.inf_insert]
    exact (s.tendsto_M ..).inf_nhds ih

lemma tendsto_density :
    Tendsto (fun n : ℕ => Tri.density a I.age f (n+1) d) atTop
      (𝓝 (∏ i ∈ f, a.frac i (d i))) := by
  let F (x u : ℝ) := ∏ i ∈ f, a.frac i (d i - u * x)
  have hc : Continuous (Function.uncurry F) := by
    unfold F Shape.frac Function.uncurry
    fun_prop
  have ht := ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) hc 0 I.age).tendsto 0).comp
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  simp only [Tri.density, div_eq_mul_inv]
  simpa [F, intervalIntegral.integral_const, mul_comm I.age _,mul_assoc,I.pos.ne',
    Function.comp_def] using (ht.mul_const I.age⁻¹)

lemma tendsto_bid (F : GField) (w) :
    Tendsto (fun n : ℕ => Tri.bid F a I w f p (n+1) d) atTop
      (𝓝 (Jets.rectQuote F a I w f p (Tri.clip a d))) := by
  unfold Tri.bid
  have h := (tendsto_density a I f d).const_sub (∏ i ∈ f, a.frac i (d i))
  have g := ((h.const_mul (a.mult * I.moment)).mul_const
    (w - ∑ i ∈ f, Tri.overhead a i (p i) - 2 * I.mass)).const_sub
      (Jets.rectQuote F a I w f p (Tri.clip a d))
  simpa using g

lemma rank (w) :
    rk (s.rect a I f p d w) = (s.S a I w).rank * ∏ i ∈ f, a.frac i (d i) := by
  rw [(s.laws a).rankS]
  refine tendsto_nhds_unique ((continuous_rk.tendsto _).comp (s.tendsto_rect ..)) ?_
  exact ((tendsto_density a I f d).const_mul _).congr fun n =>
    (s.row_rank _ _ _ _ _ (by positivity) _).symm

lemma rank_M (w i P t) :
    rk (s.M a I i P t w) = (s.S a I w).rank * a.frac i t := by
  simpa [rect] using s.rank a I {i} (fun _ => P) (fun _ => t) w

lemma cost [ETape.StructureAPI] {F : GField} (hp : ∀ i ∈ f, (p i).Over F.toLField) (w) :
    (↑(-Jets.rectQuote F a I w f p (Tri.clip a d)) : EReal) ≤
      (s.S a I w).d (s.rect a I f p d w) := by
  by_contra! lt
  obtain ⟨b,hb,h⟩ := exists_between lt
  have low := (EReal.tendsto_coe.mpr (tendsto_bid a I f p d F w).neg).eventually
    (lt_mem_nhds h)
  have up := (s.tendsto_rect a I f p d w).eventually (Arith.Coherent.usc _ _ _ hb)
  obtain ⟨n,lo,hi⟩ := (low.and up).exists
  exact (lo.trans_le (s.row_cost _ _ _ _ _ (by positivity) hp _)).not_gt hi

lemma rect_rational [ETape.StructureAPI] (w) : (s.S a I w).Rational (s.rect a I f p d w) := by
  obtain ⟨_,hp⟩ := sites f p
  exact d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le (s.cost _ _ _ _ _ hp w)).ne'

lemma rational [ETape.StructureAPI] (w i P t) : (s.S a I w).Rational (s.M a I i P t w) := by
  simpa [rect] using s.rect_rational a I {i} (fun _ => P) (fun _ => t) w

lemma cheap [ETape.StructureAPI] {F : GField}
    (hp : ∀ i ∈ f, (p i).Over F.toLField ∧ d i ∈ Set.Ioc 0 (a i : ℝ)) (w) :
    -((s.S a I w).d (s.rect a I f p d w)).toReal ≤ Jets.rectQuote F a I w f p d := by
  have eq (i) (hi : i ∈ f) : Tri.clip a d i = d i := min_eq_right (hp i hi).2.2
  rw [neg_le, ← EReal.coe_le_coe_iff, EReal.coe_toReal (d_ne_top _ _)
    (d_ne_bot.mpr (s.rect_rational ..))]
  refine le_trans (le_of_eq ?_) (s.cost _ _ _ _ _ (fun i hi => (hp i hi).1) _)
  simp +contextual [Jets.rectQuote,eq]

end

/-! ## Comparing to finite slope -/

lemma right (a I i P d w) :
    Tendsto (fun x => s.M a I i P x w) (𝓝[>] d) (𝓝 (s.M a I i P d w)) := by
  have c : Continuous fun x => rk (s.M a I i P x w) := by simp only [s.rank_M, Shape.frac]; fun_prop
  rw [tendsto_iff_dist_tendsto_zero]
  have t := (c.tendsto d).mono_left (nhdsWithin_le_nhds (s := Set.Ioi d))
  have l := t.sub_const (rk (s.M a I i P d w))
  rw [sub_self] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [dist_comm, dist_eq_rdist, rdist_of_le (s.mono _ _ _ _ (show d < x from hx).le _)]

lemma incline (a) (I : Box 0.54) (i P d) (hk : 0 < k) (w) :
    s.M a I i P d w ≤ s.E a I i P k (d + I.age / k) w := by
  rw [M_def]
  refine iSup_le fun n => s.region' _ _ _ _ (by positivity) hk ?_ _
  intro u y hu h _ e
  rw [add_sub_right_comm, mul_add, mul_div_cancel₀ _ hk.ne']
  exact h.trans (lt_add_of_pos_left _ (mul_pos hk (pos_of_mul_pos_right (hu.trans e) (by positivity))))

lemma decline (a) (I : Box 0.54) (i P d) (hk : 0 < k) {h} (le : h ≤ I.age) (w) :
    s.E a I i P k (d + h/k) w ≤ s.M a I i P d w ⊔ s.age a I h w := by
  refine ge_of_tendsto ((s.right a I i P d w).sup_nhds tendsto_const_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : d < x)
  have p := div_pos I.pos (sub_pos.mpr hx)
  refine le_trans (s.region _ _ _ _ hk p le ?_ _) (sup_le_sup (s.E_le_M _ _ _ _ p x w) le_rfl)
  intro u y _ hu _ g
  rw [add_sub_right_comm, mul_add, mul_div_cancel₀ _ hk.ne'] at g
  rcases lt_or_ge u h with z|z
  · exact .inl z
  right
  rw [← sub_add_sub_cancel x d y, mul_add,div_mul_cancel₀ _ (sub_ne_zero.mpr hx.ne')]
  exact hu.trans (lt_add_of_pos_right _ (mul_pos p (pos_of_mul_pos_right (show 0 < k * (d-y) by linarith) hk.le)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Finish.Stock
