module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.MassImpl.Ticket.Disk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.P6Budget
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Soft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.Depth BSD.P3.Vol BSD.P3.Det BSD.P3.Jensen BSD.P3.Potential
open BSD.Bound Set Filter Metric MeasureTheory
open scoped ENNReal Topology

namespace BSD.P6.MassImpl

universe u₀

variable {P : Probe.{u₀}} [P.Saturated] {X Y : RList} {I : Type*}

private def base (Y b : ℝ) : ℂ := ⟨-b - 30, Y⟩
private def point (m n : ℤ) : ℂ := ⟨m,n⟩
private def good (g : ℝ) (ξ : ℂ) :=
  20 + g ≤ ξ.re ∧ ‖ξ‖ ≤ 1000 * ξ.re^2

private def cover (Y b g : ℝ) (m n : ℤ) : Set ℂ :=
  { _z | good g (point m n) } ∩ closedBall (base Y b + point m n) 2

private lemma cover_sub (Y b : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    Blue.wall Y b g ⊆ ⋃ m, ⋃ n, cover Y b g m n := by
  intro z hz
  let w := z-base Y b
  let ξ := point ⌊w.re⌋ ⌊w.im⌋
  have hw : g + 30 + √|w.im| / 20 ≤ w.re := by
    change _ ≤ z.re - (-b - 30)
    change g - b + √|w.im| / 20 ≤ z.re at hz
    linarith
  have hx : w.re < ξ.re + 1 := Int.lt_floor_add_one _
  have hp := Real.sqrt_nonneg |w.im|
  have hr : 20 + g ≤ ξ.re := by linarith
  have hr' : 20 ≤ ξ.re := by linarith
  have hn : ‖ξ‖ ≤ 1000 * ξ.re^2 := by
    have hy : |w.im| ≤ (20*ξ.re)^2 :=
      (Real.sq_sqrt (abs_nonneg _)).ge.trans (pow_le_pow_left₀ hp (by linarith) _)
    have hi : |ξ.im| ≤ |w.im| + 1 := by
      have h : ξ.im ≤ w.im := Int.floor_le _
      have h' : w.im < ξ.im+1 := Int.lt_floor_add_one _
      exact abs_le.mpr ⟨by linarith [neg_le_abs w.im], by linarith [le_abs_self w.im]⟩
    refine (Complex.norm_le_abs_re_add_abs_im ξ).trans ?_
    rw [abs_of_nonneg (by linarith)]
    nlinarith only [hi,hy,hr']
  refine mem_iUnion_of_mem ⌊w.re⌋ (mem_iUnion_of_mem ⌊w.im⌋ ⟨⟨hr,hn⟩, ?_⟩)
  rw [mem_closedBall,dist_eq_norm_sub, ← sub_sub]
  refine (Complex.norm_le_abs_re_add_abs_im (w-ξ)).trans ?_
  rw [Complex.sub_re, Complex.sub_im, show (2:ℝ) = 1+1 by norm_num]
  have h' (x : ℝ) : |x - ⌊x⌋| ≤ (1:ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith [Int.lt_floor_add_one x]
  exact add_le_add (h' _) (h' _)

private def R : Growth :=
  (1+Growth.id)^5 * ((intFee.comp (Growth.const 1000 * Growth.id^2))^2)

private lemma R_pos (x : ℝ) : 0 < R x := by
  simp only [R, Growth.mul_apply, Growth.pow_apply, Growth.add_apply,
    Growth.one_apply, Growth.comp_apply]
  exact mul_pos (by positivity) (pow_pos (intFee_pos _) 2)

private lemma sum_wall (μ : Measure ℂ) (Y b : ℝ)
    {g d K : ℝ} (hg : 0 ≤ g) (hd : 0 ≤ d) (hk : 0 ≤ K)
    (h : ∀ ξ, good g ξ →
      μ (closedBall (base Y b + ξ) 2) ≤ ENNReal.ofReal (K / R (d+ξ.re))) :
    μ (Blue.wall Y b g) ≤ ENNReal.ofReal (K / ((1+d)*(1+g)^4)) := by
  have hb : μ (Blue.wall Y b g) ≤ ∑' m, ∑' n, μ (cover Y b g m n) :=
    ((measure_mono (cover_sub _ _ hg)).trans (measure_iUnion_le _)).trans
      (ENNReal.tsum_le_tsum (fun _ => measure_iUnion_le _))
  refine hb.trans (tsum_le_of_intFee fun m => ?_)
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_of_intFee fun n => ?_
  let ξ := point m n
  by_cases he : good g (point m n)
  swap
  · simp [cover, he]
  have hc := (measure_mono (show cover Y b g m n ⊆ _ from inter_subset_right)).trans
    (h ξ he)
  rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul_left hc _).trans ?_
  rw [← ENNReal.ofReal_mul (div_nonneg hk (R_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity), mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (R_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ hk
  have hr : 20 + g ≤ ξ.re := he.1
  have hp : 0 ≤ ξ.re := by linarith
  simp only [R, Growth.mul_apply, Growth.add_apply, Growth.pow_apply,
    Growth.one_apply, Growth.comp_apply, Growth.id_apply,
    max_eq_right (add_nonneg hd hp), Growth.const_apply, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1000)]
  rw [mul_comm]
  have hn : ‖ξ‖ ≤ 1000*(d+ξ.re)^2 :=
    he.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp (le_add_of_nonneg_left hd) 2) (by norm_num))
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · rw [pow_succ' _ 4]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) 4)
      (by positivity) (by positivity)
  · rw [pow_two (intFee _)]
    exact mul_le_mul (intFee.mono ((Complex.abs_re_le_norm ξ).trans hn))
      (intFee.mono ((Complex.abs_im_le_norm ξ).trans hn)) (by positivity) (by positivity)

/-- Wall bound with auxiliary gain. -/
def Tested {A : I → Entire (Ban ℂ P)} (s : I → ℝ) (g : ∀ i, A i ⟶ A i) : Prop :=
  ∃ Q : Growth, ∀ i,
    (∃ w, ld (g i) w ≠ ⊥) ∧
    ∀ Y b k : ℝ, 0 ≤ b → 0 ≤ k →
      riesz (ld (g i)) (Blue.wall Y b k) ≤
        ENNReal.ofReal (Q (b + ell Y) / ((1+|s i|)*(1+k)^4))

lemma tested {W : I → Ban ℂ P}
    {f : ∀ i, RM (W i) X X} {s : I → ℝ} {a b c r : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hr : ∀ i, (W i).rank ≤ ENNReal.ofReal r)
    (hf : PMWeight (fun e : I × X × X => ell (s e.1) + RMat.size X X e.2)
      (fun _ => a) (fun _ => b)
      (fun e => -c * (|s e.1| + RMat.gain X X e.2.1 e.2.2))
      (fun e => f e.1 e.2.1 e.2.2)) :
    Tested s (fun i => 𝟙 _ - (f i).operator) := by
  have hflat (i) : (f i).Flat := by
    refine ⟨a, ha, Decays.of_pm (b := b) (fun _ => RMat.gain_nonneg ..) hc
      (((hf.reindex (fun e => (i,e))).mono ?_).of_le ?_)⟩
    · exact (Poly.const _ (ell (s i))).add (.refl _)
    · exact fun _ => mul_le_mul_of_nonpos_left (le_add_of_nonneg_left (abs_nonneg _))
        (neg_nonpos.mpr hc.le)
  let J := I × ℝ × Ici (0:ℝ)
  let Y (j : J) := j.2.1
  let B (j : J) := j.2.2.val
  have hB (j : J) : 0 ≤ B j := j.2.2.2
  let u (j : J) := B j + ell (Y j)
  let d (j : J) := |s j.1|
  have hu (j) : |u j| = u j := abs_of_nonneg (add_nonneg (hB j) (ell_nonneg _))
  suffices ht : Nonempty (Ticket (fun j : J => f j.1) (fun j => base (Y j) (B j)) u d
      (fun _ => 0) (fun _ => 0)) by
    obtain ⟨ht⟩ := ht
    obtain ⟨Q,C,_,hd⟩ := ht.disk R_pos (le_refl 0)
    simp only [hu,mul_zero,add_zero] at hd
    refine ⟨Q,fun i => ⟨(hd (i,0,⟨0,by simp⟩) (ξ := 20) (le_refl 2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).1, fun y b k hb hk => ?_⟩⟩
    exact sum_wall _ y b hk (abs_nonneg _) (Q.nonneg _) (fun ξ he =>
      (hd (i,y,⟨b,hb⟩) (le_refl 2) (by norm_num) (by norm_num)
        (show 10*2 ≤ ξ.re by linarith only [he.1,hk]) he.2).2)
  refine ⟨{
    d_nonneg := fun _ => abs_nonneg _
    x_mod := ?_
    rank := ⟨r,fun j => hr j.1⟩
    rapid := fun j => (hflat j.1).rapid
    a := a
    b := b
    w := fun e => -c * (d e.i + RMat.gain X X e.y e.x)
    pm := ?_
    α := min c (a/8)
    pos := by positivity
    small := by linarith only [min_le_right c (a/8)]
    p := fun _ _ => 0
    q := fun _ _ => 0
    L := Growth.const b * (Growth.id + Growth.const 30)
    shift := ?_
    bounded := fun _ => ⟨0, by simp⟩
    restore := by simp
    nonneg := by simp
    fee := by simp [ocost_id _ le_rfl]
  }⟩
  · let v j := |u j| + ell (d j)
    have hp : Poly v u := (Poly.refl _).of_le' fun j =>
      le_add_of_nonneg_right (ell_nonneg _)
    have hb : Poly v B := hp.of_le' fun j => by
      rw [abs_of_nonneg (hB j)]
      exact le_add_of_nonneg_right (ell_nonneg _)
    have hy : Poly v (fun j => ell (Y j)) := hp.of_le' fun j => by
      rw [abs_of_nonneg (ell_nonneg _)]
      exact le_add_of_nonneg_left (hB j)
    have : Moderate v Y := hy
    have hm : Moderate v (fun j => |-B j - 30| + |Y j|) := by growth_bound
    exact hm.of_le' fun j => by rw [abs_norm]; exact Complex.norm_le_abs_re_add_abs_im _
  · refine (hf.reindex (fun e : RList.Pack X X J => (e.i.1,e.y,e.x))).mono
      ((Poly.refl _).of_le' fun e => ?_)
    rw [RList.param_eq, abs_of_nonneg (add_nonneg (ell_nonneg _) (RMat.size_nonneg _))]
    simp only [d, ell_abs]
    exact add_le_add ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _)) le_rfl
  · intro e t ht
    rw [sub_zero, add_zero, Growth.mul_apply, Growth.add_apply, Growth.const_apply,
      Growth.const_apply, Growth.id_apply,
      show -t * (base (Y e.i) (B e.i)).re = t*(B e.i+30) by unfold base; dsimp; ring,
      add_comm (t * _)]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..))
        (add_nonneg (abs_nonneg _) (RMat.gain_nonneg ..)))
      (mul_le_mul (ht.2.trans (le_abs_self _))
        (add_le_add (le_max_of_le_right ((le_add_of_nonneg_right (ell_nonneg _)).trans
          (le_abs_self _))) (le_abs_self _))
        (add_nonneg (hB _) (by norm_num)) (abs_nonneg _))

variable {W : Ban ℂ P} {f : RM W X X}

lemma singleton (hf : f.Flat) (hr : W.rank ≠ ⊤) :
    Tested (fun _ : Unit => 0) (fun _ => 𝟙 _ - f.operator) := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨b,c,_,hc,hpm⟩ := Decays.pm h
  refine tested (f := fun _ => f) (b := b) ha hc (fun _ => (ENNReal.ofReal_toReal hr).ge) ?_
  simpa [ell] using hpm.reindex (@Prod.snd Unit _)

lemma flat_wall (hf : f.Flat) (hr : W.rank ≠ ⊤) :
    Blue.Wall (riesz (ld (𝟙 _ - f.operator))) := by
  obtain ⟨Q,h⟩ := singleton hf hr
  exact ⟨Q,by simpa using (h ()).2⟩

namespace Tested

variable {A : I → Entire (Ban ℂ P)} {g : ∀ i, A i ⟶ A i} {s : I → ℝ}

lemma exists_ld_ne_bot (hg : Tested s g) (i : I) : ∃ z, ld (g i) z ≠ ⊥ := by
  obtain ⟨_,h⟩ := hg
  exact (h i).1

lemma tendsto_riesz_zero (hg : Tested s g) {l : Filter I} (hs : Tendsto s l atTop)
    {K : Set ℂ} (hk : IsCompact K) :
    Tendsto (fun i => riesz (ld (g i)) K) l (𝓝 0) := by
  obtain ⟨D,hD⟩ := hk.bddAbove_image (f := fun z => -z.re + √|z.im-0|/20) (by fun_prop)
  let b := max 0 D
  have hk : K ⊆ Blue.wall 0 b 0 := fun z hz => by
    have : -z.re + √|z.im-0|/20 ≤ b := (hD (mem_image_of_mem _ hz)).trans (le_max_right ..)
    change 0 - b + √|z.im-0|/20 ≤ z.re
    linarith
  obtain ⟨Q,h⟩ := hg
  have hd : Tendsto (fun i => (1+|s i|)*(1+0)^4) l atTop := by
    simp only [add_zero, one_pow, mul_one]
    exact tendsto_atTop_mono (fun i => le_add_of_nonneg_left zero_le_one)
      (tendsto_abs_atTop_atTop.comp hs)
  have ht := ENNReal.tendsto_ofReal (hd.const_div_atTop (Q (b+ell 0)))
  rw [ENNReal.ofReal_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun i => (measure_mono hk).trans ((h i).2 0 b 0 (le_max_left ..) le_rfl))

end Tested
end BSD.P6.MassImpl

end OAI.NumberTheory.BirchSwinnertonDyer
