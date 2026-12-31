module

public import OAI.NumberTheory.Langlands.BTSmoothing
public import OAI.NumberTheory.Langlands.BT.AptAPI
public import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.BTEnergy
import OAI.Probability.Langlands.CallSquare
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.RankLip.RankLipMetric
import OAI.NumberTheory.Langlands.RadialEnd
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Smoothed metric

Assuming existence of flags (cuts correct) and the mean identity. The
smoothed map preserves mean, is monotone and commutes with shifts,
so contracted calls follow immediately from the lattice formula.
On any two-point apartment through the center, joins with shifts are
preserved by smoothing, so calls and distances are preserved exactly.
As the width tends to infinity, calls are preserved in the limit by
the long-interval argument.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Langlands OAI.Probability.Langlands

namespace OAI.Geometry.Langlands

open _root_.MeasureTheory Set _root_.Filter
open scoped Topology

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [RankCC X]

structure SmthLaw (o : X) : Prop where
  cut (w : PosReal) (x : X) (t : ℝ) :
    (smth o w x).ge t = BTWin.clip o w (shift x (w.val / 2 - t))
  mean (w : PosReal) (x : X) :
    (smth o w x).toScore.mean = rk x - rk o

namespace SmthLaw

variable {o : X} (h : SmthLaw o) (w : PosReal) (x y : X)


variable (o) in
def calls : ℝ → ℝ :=
  callPayoff ((smth o w x).toScore.diffLaw (smth o w y))

lemma dist_sq :
    dist (smth o w x) (smth o w y) ^ 2 =
      2 * (∫ s in Ioi 0, calls o w x y s) + 2 * ∫ s in Ioi 0, calls o w y x s := by
  have hf := (smth o w x).l2
  have hg := (smth o w y).l2
  change Score.d2 _ _ ^ 2 = _
  rw [Score.d2_sq_eq_diffLaw, integral_sq_eq_callPayoff (Score.memLp_diffLaw hf hg),
      Score.map_neg_diffLaw, mul_add]
  rfl

include h

lemma mono : Monotone (smth o w) := by
  intro x y hxy t
  rw [h.cut, h.cut]
  exact BTWin.monotone_clip _ _ (shift_mono hxy le_rfl)

lemma shift_eq (s : ℝ) :
    (smth o w x).toScore.addConst s = (smth o w (shift x s)).toScore := by
  refine Score.ext (funext fun t => ?_)
  rw [Score.ge_addConst, h.cut, h.cut, shift_shift]
  congr 2
  ring

lemma slack (s : ℝ) :
    gap x (shift y s) - calls o w x y s =
      (smth o w (x ⊔ shift y s)).toScore.mean -
        ((smth o w x).toScore ⊔ (smth o w (shift y s)).toScore).mean := by
  rw [calls, Score.callPayoff_diffLaw (smth o w x).l2.l1 (smth o w y).l2.l1,
      h.shift_eq, gap_eq, h.mean, h.mean]
  ring


lemma calls_le (s : ℝ) : calls o w x y s ≤ gap x (shift y s) := by
  rw [← sub_nonneg, h.slack, sub_nonneg]
  exact Score.mean_monotone ((smth o w x).l2.l1.sup (smth o w _).l2.l1)
    (smth o w _).l2.l1 (sup_le (h.mono w le_sup_left) (h.mono w le_sup_right))

lemma contraction :
    dist (smth o w x) (smth o w y) ≤ d₂ x y := by
  apply le_of_sq_le_sq _ (d₂_nonneg ..)
  have sub (x y : X) : (2 * ∫ s in Ioi 0, calls o w x y s) ≤ sqGap x y := by
    refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ (h.calls_le w x y)) (by norm_num)
    · exact integrableOn_callPayoff
        (Score.memLp_diffLaw (smth o w x).l2 (smth o w y).l2) 0
    · exact (BT.integrable_gap y x).mono_set Ioi_subset_Ici_self
  rw [dist_sq, d₂_sq]
  exact add_le_add (sub x y) (sub y x)


section Apartment

open BT

variable [Charted X]

lemma calls_apt (a b : X) (u v r : Ramp) (ho : apt a b r = o) (s : ℝ) :
    calls o w (apt a b u) (apt a b v) s = gap (apt a b u) (shift (apt a b v) s) := by
  symm
  rw [← sub_eq_zero, h.slack, sub_eq_zero]
  apply congrArg
  refine Score.ext (funext fun t => ?_)
  rw [Score.ge_sup, h.cut, h.cut, h.cut]
  apply BTWin.ext
  rw [Weight.val_sup, RankIcc.val_sup]
  simp only [BTWin.val_val_clip, shift_sup]
  simp only [← ho, ← apt_add, ← apt_inf, ← apt_sup]
  rw [inf_sup_right, sup_sup_sup_comm _ r, sup_idem]

lemma dist_apt (a b : X) (u v r : Ramp) (ho : apt a b r = o) :
    dist (smth o w (apt a b u)) (smth o w (apt a b v)) =
      d₂ (apt a b u) (apt a b v) := by
  apply (sq_eq_sq₀ dist_nonneg (d₂_nonneg ..)).1
  simp_rw [d₂_sq, dist_sq, h.calls_apt w _ _ _ _ _ ho]
  rfl

end Apartment


omit [RankCC X] h in
private lemma clip_error (o : X) :
    gap x y ≤ gap x (shift o w.val) +
      w.val * gap (BTWin.clip o w x) (BTWin.clip o w y) + gap o y := by
  let u := BTWin.clip o w x
  let v := BTWin.clip o w y
  have hm : w.val * gap u v = gap u.val.val v.val.val := by
    rw [gap, mul_sub, BTWin.len_eq, BTWin.len_eq, Weight.val_inf, RankIcc.val_inf,
      sub_sub_sub_cancel_right]
    rfl
  have hl : gap x u.val.val ≤ gap x (shift o w.val) := by
    simpa [gap, ← inf_assoc] using
      gap_anti_right (show x ⊓ shift o w.val ≤ u.val.val from le_sup_left) x
  have hr : gap v.val.val y ≤ gap o y := by
    simpa [gap_eq, sup_assoc] using gap_mono_left
      (show v.val.val ≤ o ⊔ y from sup_le (inf_le_left.trans le_sup_right) le_sup_left) y
  exact (gap_triangle _ v.val.val _).trans <| add_le_add
    ((gap_triangle _ u.val.val _).trans (hm ▸ add_le_add_left hl _)) hr

lemma error (s t : ℝ) :
    gap x (shift y s) ≤
      gap (shift x (-s)) (shift o (w.val/2+t)) +
      w.val * gap ((smth o w x).ge (t+s)) ((smth o w y).ge t) +
      gap o (shift y (w.val/2-t)) := by
  rw [h.cut, h.cut]
  have h0 := clip_error w (shift x (w.val/2-(t+s))) (shift y (w.val/2-t)) o
  rw [gap_shift_left, shift_shift, show w.val/2-t+-(w.val/2-(t+s)) = s by ring,
      gap_shift_left, shift_shift] at h0
  rw [gap_shift_left, shift_shift]
  ring_nf at *
  exact h0


private lemma error_integrated (s : ℝ) :
    w.val * gap x (shift y s) ≤
      sqGap (shift x (-s)) o / 2 + w.val * calls o w x y s + sqGap o y / 2 := by
  let l := -(w.val / 2)
  let r := w.val / 2
  have hl : l ≤ r := by unfold l r; linarith [w.2]
  have ia : IntegrableOn (fun t => gap (shift x (-s)) (shift o (w.val/2+t))) (Ioc l r) :=
    ((continuous_gap_shift _ _).comp' (continuous_const.add continuous_id)).integrableOn_Ioc
  have ib := Score.integrable_gap_ge (smth o w x).l2.l1 (smth o w y).l2.l1 s
  have ib' := ((ib.const_mul w.val).integrableOn (s := Ioc l r))
  have ic : IntegrableOn (fun t => gap o (shift y (w.val/2-t))) (Ioc l r) :=
    ((continuous_gap_shift _ _).comp' (continuous_const.sub continuous_id)).integrableOn_Ioc
  have h0 := integral_mono (integrable_const (μ := volume.restrict (Ioc l r)) _) ((ia.add ib').add ic)
    (h.error w x y s)
  rw [integral_add' (ia.add ib') ic, integral_add' ia ib', setIntegral_const, integral_const_mul,
      smul_eq_mul, Real.volume_real_Ioc_of_le hl, show r-l=w.val by unfold r l; ring] at h0
  have sub (x y : X) :
      (∫ t in (0:ℝ)..w.val, gap x (shift y t)) ≤ sqGap x y / 2 := by
    rw [sqGap, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
        intervalIntegral.integral_of_le w.2.le]
    exact setIntegral_mono_set ((BT.integrable_gap y x).mono_set Ioi_subset_Ici_self)
      (.of_forall fun _ => gap_nonneg ..) (ae_of_all _ fun _ t => t.1)
  refine h0.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [← intervalIntegral.integral_of_le hl, intervalIntegral.integral_comp_add_left
        (fun t => gap (shift x (-s)) (shift o t)), show w.val / 2 + l = 0 by unfold l; ring,
        show w.val / 2 + r = w.val by unfold r; ring]
    exact sub ..
  · apply mul_le_mul_of_nonneg_left _ w.2.le
    rw [calls, ← Score.integral_gap_ge]
    exact setIntegral_le_integral ib (.of_forall fun _ => gap_nonneg ..)
  · rw [← intervalIntegral.integral_of_le hl, intervalIntegral.integral_comp_sub_left
        (fun t => gap o (shift y t)), show w.val / 2 - r = 0 by unfold r; ring,
        show w.val / 2 - l = w.val by unfold l; ring]
    exact sub ..


lemma calls_lim (s : ℝ) :
    Tendsto (fun w => calls o w x y s) atTop (𝓝 (gap x (shift y s))) := by
  have htop : Tendsto (fun w : PosReal => w.val) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    let u : PosReal := ⟨max 1 b, by positivity⟩
    exact (eventually_ge_atTop u).mono fun _ hw => le_trans (le_max_right ..) hw
  let c := sqGap (shift x (-s)) o / 2 + sqGap o y / 2
  have l := ((tendsto_const_nhds (x := c)).div_atTop htop).const_sub (gap x (shift y s))
  rw [sub_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
    (fun w => ?_) (fun w => h.calls_le w x y s)
  rw [sub_le_comm, le_div_iff₀ w.2]
  dsimp [c]
  linarith [h.error_integrated w x y s]

lemma tendsto_dist :
    Tendsto (fun w => dist (smth o w x) (smth o w y)) atTop (𝓝 (d₂ x y)) := by
  have : IsCountablyGenerated (atTop (α := PosReal)) := by
    rw [← comap_embedding_atTop (e := fun w : PosReal => w.val) (fun _ _ => Iff.rfl)
      (fun c => ⟨⟨max 1 c, by positivity⟩, le_max_right ..⟩)]
    infer_instance
  have L (x y : X) : Tendsto (fun w => 2 * (∫ s in Ioi 0, calls o w x y s))
      atTop (𝓝 (sqGap x y)) := by
    refine Tendsto.const_mul 2 (tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun w => ?_) (.of_forall fun w => .of_forall fun s => ?_)
      ((BT.integrable_gap y x).mono_set Ioi_subset_Ici_self)
      (.of_forall fun s => h.calls_lim x y s))
    · exact (integrableOn_callPayoff
        (Score.memLp_diffLaw (smth o w x).l2 (smth o w y).l2) 0).aestronglyMeasurable
    · have hc : 0 ≤ calls o w x y s := callPayoff_nonneg _ _
      simpa [abs_of_nonneg hc] using h.calls_le w x y s
  have t := ((L x y).add (L y x)).sqrt
  simpa only [← dist_sq, ← d₂_sq, Real.sqrt_sq dist_nonneg,
    Real.sqrt_sq (d₂_nonneg ..)] using t

end OAI.Geometry.Langlands.SmthLaw

/-!
# Smoothed rays in the score cone
-/

namespace OAI.Geometry.Langlands.SmthLaw
open BT _root_.Filter
open scoped Topology

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [RankCC X] [Charted X]
  {o : X} (h : SmthLaw o) {r : ℝ → X}

include h

theorem base_dist (w) (x : X) :
    dist (smth o w o) (smth o w x) = d₂ o x := by
  simpa using h.dist_apt w o x 0 .id 0 (apt_zero ..)


private theorem ray (w) (hr : IsBTRay o r) :
    IsGeoRay (fun t => smth o w (r t)) := by
  have rad {t} (ht : 0 ≤ t) :
      dist (smth o w o) (smth o w (r t)) = t * d₂ o (r 1) := by
    rw [h.base_dist]
    simpa [hr.start, abs_of_nonneg ht] using hr.dist le_rfl ht
  refine IsGeoRay.of_dist (d₂ o (r 1)) (fun s t hs ht => le_antisymm
    ((h.contraction w _ _).trans (hr.dist hs ht).le) ?_)
  have hd := abs_dist_sub_le (smth o w (r s)) (smth o w (r t)) (smth o w o)
  rw [dist_comm _ (smth o w o), rad hs, dist_comm _ (smth o w o), rad ht,
      ← sub_mul, abs_mul, abs_of_nonneg (d₂_nonneg ..)] at hd
  exact hd

theorem ray_limit (w) [CompleteSpace (Score2 (BTWin o w))] (hr : IsBTRay o r) :
    Tendsto (fun t => (smth o w (r t)).scale t⁻¹) atTop (𝓝 (rayFlag o w r)) ∧
    ∀ {t : ℝ}, 0 ≤ t → smth o w (r t) = smth o w o + (rayFlag o w r).scale t := by
  let b := (titsEnd fun t => smth o w (r t)).ray 0 1
  have ray {t} (ht : 0 ≤ t) : smth o w (r t) = coneAdd (smth o w o) (dilate t b) := by
    have hn := (h.ray w hr).titsEnd_ray ht
    rw [Tits.ray_to_base] at hn
    rw [hr.start] at hn
    exact hn.symm
  have tb : Tendsto (fun t => (smth o w (r t)).scale t⁻¹) atTop (𝓝 b) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    have hm := tendsto_inv_atTop_zero.mul_const (dist (smth o w o) 0)
    rw [zero_mul] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hd := dist_dilate (smth o w (r t)) (dilate t b) (inv_nonneg.mpr ht.le)
    rw [dilate_dilate _ (inv_nonneg.mpr ht.le) ht.le, inv_mul_cancel₀ ht.ne',
        one_dilate, ray ht.le, dist_coneAdd_right, ← ray ht.le, Score2.dilate_eq] at hd
    exact hd.symm
  rw [show rayFlag o w r = b from tb.limUnder_eq]
  exact ⟨tb, fun ht => by rw [ray ht, Score2.coneAdd_eq, Score2.dilate_eq]⟩


theorem layer {w a v} [CompleteSpace (Score2 (BTWin o w))]
    [CompleteSpace (Score2 (BTWin o v))] (hw : Fits w a v) (hr : IsBTRay o r) (t) :
    BTWin.layer a v ((rayFlag o w r).ge t) = (rayFlag o v r).ge t := by
  let f : RankLip (BTWin o w) (BTWin o v) :=
    { toFun := BTWin.layer a v
      monotone := (BTWin.system o).layer_mono hw
      map_bot := (BTWin.system o).layer_bot hw
      map_top := (BTWin.system o).layer_top hw
      bound := ⟨v.val⁻¹ * w.val, mul_nonneg (inv_nonneg.mpr v.2.le) w.2.le, fun _ _ hx => by
        rw [mul_assoc, le_inv_mul_iff₀ v.2]
        exact (BTWin.system o).len_layer_sub_le hw hx⟩ }
  let k := w.val/2-v.val/2-a
  have entry (x : X) {u : ℝ} (hu : 0 < u) :
      f.mapScore2 ((smth o w x).scale u) = (smth o v (shift x k)).scale u := by
    refine Score2.ext (funext fun s => ?_)
    rw [RankLip.toScore_mapScore2, RankLip.ge_mapScore,
        Score2.toScore_scale, Score.ge_scale _ hu, Score2.toScore_scale, Score.ge_scale _ hu,
        h.cut, h.cut]
    change BTWin.layer _ _ _ = _
    rw [BTWin.layer_clip hw, shift_shift, shift_shift]
    congr 2
    unfold k
    ring
  suffices eq : f.mapScore2 (rayFlag o w r) = rayFlag o v r from
    congrArg (fun x => x.ge t) eq
  refine tendsto_nhds_unique ((f.continuous_mapScore2.tendsto _).comp (h.ray_limit w hr).1)
    ((h.ray_limit v hr).1.congr_dist ?_)

  have hm := tendsto_inv_atTop_zero.mul_const (Real.sqrt (BT.mass X) * |k|)
  rw [zero_mul] at hm
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hm
  filter_upwards [eventually_gt_atTop 0] with u hu
  have hu' := inv_pos.mpr hu
  dsimp only [Function.comp_apply]
  rw [entry _ hu', ← Score2.dilate_eq, ← Score2.dilate_eq, dist_comm,
      dist_dilate _ _ hu'.le, ← d₂_shift_self (r u)]
  exact mul_le_mul_of_nonneg_left (h.contraction v _ _) hu'.le


theorem ray_call (w) [CompleteSpace (Score2 (BTWin o w))] (hr : IsBTRay o r) (s) :
    callPayoff (rayFlag o w r).law s = gap (r 1) (shift o s) := by
  have sub (F G : Score (BTWin o w)) : (F+G).diffLaw F = G.law := by
    have f := F.realizes_fst G
    have g := F.realizes_snd G
    rw [(f.add g).diffLaw f, g.law]
    simp
  have hc : calls o w (r 1) o s = gap (r 1) (shift o s) := by
    simpa using h.calls_apt w o (r 1) .id 0 0 (apt_zero ..) s
  rw [← hc, calls, (h.ray_limit w hr).2 zero_le_one, ← Score2.dilate_eq, one_dilate,
      Score2.toScore_add, sub]

end OAI.Geometry.Langlands.SmthLaw
