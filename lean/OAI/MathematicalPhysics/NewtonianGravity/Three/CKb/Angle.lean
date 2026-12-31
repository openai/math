module

public import OAI.MathematicalPhysics.NewtonianGravity.Orthogonal
public import OAI.MathematicalPhysics.NewtonianGravity.CoreNC
public import OAI.MathematicalPhysics.NewtonianGravity.Three.TerminalSpec
import OAI.MathematicalPhysics.NewtonianGravity.SpinorCalculus
import OAI.MathematicalPhysics.NewtonianGravity.NC.Angular

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CKb

open Spinor NC Filter Terminal
open scoped Real Topology FastNormed FastBox FastBoxCLM FastCoord

variable {D : Dim} {b v : D.Base}

def signal (b v : D.Base) : ℝ :=
  -2 * dot b.2 v.2 * Symp.canon _ b.2 v.2 / (dot b.2 b.2) ^ 2

def orient (b v : D.Base) : D.Base :=
  if 0 < dot b.2 v.2 then v else D.deckBase v

lemma ncAt_signal (hb : b.2 ≠ 0) (v : D.Base) :
    NCAt (fun z : D.Base × D.Base => signal z.1 z.2) (b, v) := by
  unfold signal
  simp only [canon_eq]
  nc [pow_ne_zero 2 (dot_self_pos hb).ne']

lemma ncAt_orient (h : dot b.2 v.2 ≠ 0) :
    NCAt (fun z : D.Base × D.Base => orient z.1 z.2) (b, v) := by
  have hc : ContinuousAt (fun z : D.Base × D.Base => dot z.1.2 z.2.2) (b, v) :=
    ((dot.continuous.comp continuous_fst.snd).clm_apply continuous_snd.snd).continuousAt
  unfold orient
  rcases h.lt_or_gt with h | h
  · refine NCAt.congr (f := fun z => D.deckBase z.2) ?_ ?_
    · change NCAt (fun z : D.Base × D.Base => (z.2.1, -z.2.2)) _
      nc
    · exact (hc.eventually (gt_mem_nhds h)).mono fun _ he => (ite_eq_right (not_lt_of_gt he)).symm
  · exact NCAt.congr (f := Prod.snd) (by nc)
      ((hc.eventually (lt_mem_nhds h)).mono fun _ he => (ite_eq_left he).symm)

open ContinuousLinearMap
local notation "Ω" => Symp.canon _
variable {d : ℕ}

private lemma canon_yaw {w v : Spinor d} (t : ℝ) (h : Ω w v = 0) :
    Ω (yaw t w) v = Real.sin (t / 2) * dot w v := by
  rw [yaw_apply, ContinuousLinearMap.map_add, add_apply, ContinuousLinearMap.map_smul,
    smul_apply, ContinuousLinearMap.map_smul, smul_apply, h, canon_halfTurnGen, smul_zero,
    zero_add, smul_eq_mul]

private lemma dot_yaw_one (w : Spinor d) (t : ℝ) :
    dot w (yaw t w) = Real.cos (t / 2) * dot w w := by
  rw [yaw_apply, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
    ContinuousLinearMap.map_smul, ← canon_eq, (Symp.isSymp_canon _).self, smul_zero, add_zero]
  rfl

lemma signal_yaw (hb : b.2 ≠ 0) (t : ℝ) :
    signal b (D.yaw t b) = Real.sin t := by
  have hy : Ω b.2 (yaw t b.2) = -(Real.sin (t / 2) * dot b.2 b.2) := by
    rw [(Symp.isSymp_canon _).skew, canon_yaw t ((Symp.isSymp_canon _).self _)]
  rw [signal, show (D.yaw t b).2 = yaw t b.2 from rfl, hy, dot_yaw_one]
  have ht := Real.sin_two_mul (t / 2)
  rw [show 2 * (t / 2) = t by ring] at ht
  rw [ht, div_eq_iff (pow_ne_zero _ (dot_self_pos hb).ne')]
  ring

lemma dot_yaw_yaw (b : D.Base) (θ t : ℝ) :
    dot (D.yaw θ b).2 (D.yaw t b).2 = Real.cos ((t - θ) / 2) * dot b.2 b.2 := by
  change dot (yaw θ b.2) (yaw t b.2) = _
  conv_lhs => rw [show t = θ + (t - θ) by ring, yaw_add D.hd]
  rw [dot_yaw D.hd, dot_yaw_one]

lemma signal_yaw_yaw (hb : b.2 ≠ 0) (θ t : ℝ) :
    signal (D.yaw θ b) (D.yaw t b) = Real.sin (t - θ) := by
  have hn : (D.yaw θ b).2 ≠ 0 := by
    have hd := dot_yaw D.hd θ b.2 b.2
    exact ne_zero_left_of_dot (hd.trans_ne (dot_self_pos hb).ne')
  rw [← signal_yaw hn, ← D.yaw_add, sub_add_cancel]

private lemma horizontal (h : dot b.2 v.2 ≠ 0) (hz : signal b v = 0) :
    Ω b.2 v.2 = 0 := by
  have hd := (dot_self_pos (ne_zero_left_of_dot h)).ne'
  simpa [signal, div_eq_zero_iff, hd, h] using hz

private lemma deck (b : D.Base) : (D.deckBase b).2 = -b.2 := rfl

lemma aligned_orient {θ : ℝ} (h : dot (D.yaw θ b).2 v.2 ≠ 0)
    (hz : signal (D.yaw θ b) v = 0) :
    Aligned b θ (orient (D.yaw θ b) v) := by
  change 0 < dot (D.yaw θ b).2 _ ∧ Ω (D.yaw θ b).2 _ = 0
  have ha := horizontal h hz
  rcases h.lt_or_gt with ht | ht
  · rw [orient, ite_eq_right (not_lt_of_gt ht), deck, ContinuousLinearMap.map_neg,
      ContinuousLinearMap.map_neg, ha]
    exact ⟨neg_pos.mpr ht, neg_zero⟩
  · rw [orient, ite_eq_left ht]
    exact ⟨ht, ha⟩

lemma laps_of_aligned {θ ψ : ℝ}
    (h : dot (D.yaw θ b).2 v.2 ≠ 0) (hz : signal (D.yaw θ b) v = 0)
    (h' : dot (D.yaw ψ b).2 v.2 ≠ 0) (hz' : signal (D.yaw ψ b) v = 0) :
    ∃ m, ψ = θ + laps m := by
  have hs : Real.sin ((ψ - θ) / 2) = 0 := by
    have he : (D.yaw ψ b).2 = yaw (ψ - θ) (D.yaw θ b).2 := by
      change yaw ψ b.2 = yaw _ (yaw θ b.2)
      rw [← yaw_add D.hd, sub_add_cancel]
    have ha := horizontal h' hz'
    rw [he, canon_yaw _ (horizontal h hz)] at ha
    exact (mul_eq_zero.mp ha).resolve_right h
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hs
  refine ⟨m, ?_⟩
  unfold laps
  linarith only [hm]

lemma dot_base (g : D.Symmetry) (b v : D.Base) :
    dot (g.base b).2 (g.base v).2 = g.factor ^ 2 * dot b.2 v.2 := by
  change dot (g.factor • Spinor.mul g.intF b.2) (g.factor • Spinor.mul g.intF v.2) = _
  rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, smul_apply,
    dot_mul_mul_left D.hd, g.unit, _root_.one_mul, smul_eq_mul, smul_eq_mul]
  ring

lemma signal_base (g : D.Symmetry) (b v : D.Base) :
    signal (g.base b) (g.base v) = signal b v := by
  have h : Ω (g.base b).2 (g.base v).2 = g.factor ^ 2 * Ω b.2 v.2 :=
    g.spinor_preserves b.2 v.2
  rw [signal, signal, h, dot_base, dot_base, mul_pow]
  conv_rhs => rw [← mul_div_mul_left _ _ (pow_ne_zero 2 (pow_ne_zero 2 g.pos.ne'))]
  ring

lemma orient_base (g : D.Symmetry) (b v : D.Base) :
    orient (g.base b) (g.base v) = g.base (orient b v) := by
  simp only [orient, dot_base, mul_pos_iff_of_pos_left (pow_pos g.pos 2)]
  split
  · rfl
  · rw [← D.yaw_two_pi, g.base_yaw]

lemma signal_laps (m : ℤ) (b v : D.Base) :
    signal (D.yaw (laps m) b) v = signal b v := by
  unfold laps
  rcases D.yaw_two_pi_mul_int m with h | h <;> rw [h]
  · rfl
  · simp only [signal, deck, ContinuousLinearMap.map_neg, neg_apply]
    ring

lemma orient_laps (m : ℤ) (h : dot b.2 v.2 ≠ 0) :
    orient (D.yaw (laps m) b) v = D.yaw (laps m) (orient b v) := by
  unfold laps
  rcases D.yaw_two_pi_mul_int m with e | e <;> rw [e]
  · rfl
  · simp only [orient, deck, ContinuousLinearMap.map_neg, neg_apply, neg_pos]
    rcases h.lt_or_gt with ht | ht
    · rw [ite_eq_left ht, ite_eq_right (not_lt_of_gt ht), D.deckBase_involutive]
    · rw [ite_eq_right (not_lt_of_gt ht), ite_eq_left ht]

lemma signal_deck (b v : D.Base) :
    signal b (D.deckBase v) = signal b v := by
  simp only [signal, deck, ContinuousLinearMap.map_neg]
  ring

lemma orient_deck (h : dot b.2 v.2 ≠ 0) :
    orient b (D.deckBase v) = orient b v := by
  simp only [orient, deck, ContinuousLinearMap.map_neg, neg_pos]
  rcases h.lt_or_gt with ht | ht
  · rw [ite_eq_left ht, ite_eq_right (not_lt_of_gt ht)]
  · rw [ite_eq_right (not_lt_of_gt ht), ite_eq_left ht, D.deckBase_involutive]

open scoped RealInnerProductSpace

/-- Shortest transport between poles (identity in the planar case). -/
def poleRot {d : ℕ} : Biv d → Biv d → (V d →L[ℝ] V d) := match d with
  | 3 => @shortestRot 3
  | _ => fun _ _ => 1

private lemma poleRot_frame (hd : d = 2 ∨ d = 3) {x y : Spinor d} (h : dot x y ≠ 0)
    (h₀ : Ω x y = 0) :
    0 < 1 + ⟪x.pole, y.pole⟫ ∧ y.frame = poleRot x.pole y.pole * x.frame := by
  have hh : dot (halfTurnGen x) y = 0 := by
    rw [dot_comm, ← canon_eq, (Symp.isSymp_canon _).skew, h₀, neg_zero]
  rcases hd with rfl | rfl
  · rw [pole_two (ne_zero_left_of_dot h), pole_two (ne_zero_right_of_dot h),
      real_inner_self_eq_norm_sq, frame_horizontal_two h hh]
    exact ⟨by positivity, (_root_.one_mul _).symm⟩
  · exact frame_horizontal_three h hh

lemma frame_aligned {θ : ℝ} (h : Aligned b θ v) :
    0 < 1 + ⟪(yaw θ b.2).pole, v.2.pole⟫ ∧
    v.2.frame = poleRot (yaw θ b.2).pole v.2.pole * (yaw θ b.2).frame := by
  exact poleRot_frame D.hd h.1.ne' h.2

private lemma action_obs (b : D.Base) :
    ‖(D.slowData b).2‖ = b.2.I := norm_J D.hd _

private lemma pole_obs (hb : b.2 ≠ 0) :
    ‖(D.slowData b).2‖⁻¹ • (D.slowData b).2 = b.2.pole := by
  rw [action_obs]
  exact inv_smul_smul₀ (I_pos hb).ne' _

private lemma analyticAt_poleRot (hd : d = 2 ∨ d = 3) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Biv d} {x} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (h : f x = g x) :
    AnalyticAt ℝ (fun z => poleRot (f z) (g z)) x := by
  rcases hd with rfl | rfl
  · exact analyticAt_const
  · exact AnalyticAt.ngShortestRot hf hg (by rw [h, real_inner_self_eq_norm_sq]; positivity)

/-- Local reconstruction (in fact we need no nearness for its value). -/
def restore (b : D.Base) (o : D.Slow) : D.Base :=
  (o.1, Spinor.read b.2 (poleRot b.2.pole (‖o.2‖⁻¹ • o.2) * b.2.frame) ‖o.2‖)

lemma analyticAt_restore (hb : b.2 ≠ 0) :
    AnalyticAt ℝ (Function.uncurry restore) (b, D.slowData b) := by
  have hi : 0 < ‖(D.slowData b).2‖ := by rw [action_obs]; exact I_pos hb
  have hn : AnalyticAt ℝ (fun z : D.Base × D.Slow => ‖z.2.2‖) (b, D.slowData b) :=
    AnalyticAt.ngNorm (AnalyticAt.ngSnd analyticAt_snd) (norm_pos_iff.mp hi)
  unfold Function.uncurry restore
  refine (AnalyticAt.ngFst analyticAt_snd).prod (AnalyticAt.ngSpinorRead D.hd
    (AnalyticAt.ngSnd analyticAt_fst) ?_
    hn hb ?_ hi)
  · apply AnalyticAt.fun_mul (analyticAt_poleRot D.hd ?_ ?_ ?_)
    · exact AnalyticAt.fun_comp (analyticAt_frame D.hd hb) (AnalyticAt.ngSnd analyticAt_fst)
    · exact AnalyticAt.fun_comp (analyticAt_pole D.hd hb) (AnalyticAt.ngSnd analyticAt_fst)
    · exact AnalyticAt.fun_smul (AnalyticAt.fun_inv hn hi.ne')
        (AnalyticAt.ngSnd analyticAt_snd)
    · exact (pole_obs hb).symm
  · have h := (dot_self_pos hb).ne'
    rw [pole_obs hb, ← (poleRot_frame D.hd h ((Symp.isSymp_canon _).self _)).2]
    exact (cayleyDen_frame_rel_ne_iff D.hd hb hb).mpr h

private lemma restore_exact (h : 0 < dot b.2 v.2) (hh : Ω b.2 v.2 = 0) :
    restore b (D.slowData v) = v := by
  rw [restore, pole_obs (ne_zero_right_of_dot h.ne'), ← (poleRot_frame D.hd h.ne' hh).2, action_obs]
  exact Prod.ext rfl (read_frame D.hd h)

lemma restore_obs (h : dot b.2 v.2 ≠ 0) (hz : signal b v = 0) :
    restore b (D.slowData v) = orient b v := by
  have ho : D.slowData (orient b v) = D.slowData v := by
    unfold orient
    split
    · rfl
    · rw [← D.yaw_two_pi, D.slowData_yaw]
  have ha := @aligned_orient D b v 0
  rw [D.yaw_zero] at ha
  have hx := ha h hz
  rw [Aligned, yaw_zero] at hx
  rw [← ho]
  exact restore_exact hx.1 hx.2

lemma restore_self (hb : b.2 ≠ 0) : restore b (D.slowData b) = b := by
  exact restore_exact (dot_self_pos hb) ((Symp.isSymp_canon _).self _)

end OAI.MathematicalPhysics.NewtonianGravity.Three.CKb
