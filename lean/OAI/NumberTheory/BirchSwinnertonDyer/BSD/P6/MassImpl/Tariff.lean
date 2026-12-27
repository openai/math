module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Redepth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BanTower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart.Eval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentCenter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMWeight.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GermCenter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Price evaluation throughout a translated parabolic region
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.Depth BSD.P3.Vol BSD.P3.Det BSD.P3.Jensen BSD.P3.Potential
open BSD.Bound Set Filter Metric MeasureTheory
open scoped ENNReal Topology

namespace BSD.P6.MassImpl

universe u₀

variable {P : Probe.{u₀}} [P.Saturated] {X Y : RList} {I : Type*}

def span : Set ℂ := {z | 1 ≤ z.re ∧ ‖z‖ ≤ 10000*z.re^2}

private lemma span_cover (z : ℂ) (hz : z ∈ span) :
    ∃ w : ℂ, ‖w‖ < 1 ∧ Chart.g (1/100000) w = z := by
  let t := 100000 * z
  have ht : 100000 ≤ t.re := by simp [t]; linarith [hz.1]
  have h : t ∈ Chart.region 0 := by
    refine Chart.ball_phi_subset le_rfl (show 0 < t.re by linarith) ?_
    rw [mem_ball,dist_comm,sub_zero]
    refine (Chart.dist_phi_self t).trans_lt ?_
    rw [← lt_sub_iff_add_lt', Real.sqrt_lt (by positivity) (by linarith)]
    norm_num [t]
    nlinarith [hz.1,hz.2]
  obtain ⟨u, hu : 0 < u.re, he⟩ := h
  have hu' := Complex.ne_zero_of_re_pos (show 0 < (u+1).re by simpa using add_pos hu zero_lt_one)
  refine ⟨(u-1)/(u+1), ?_, ?_⟩
  · rw [norm_div, div_lt_one (by positivity)]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linarith
  · rw [Chart.g,show (1+(u-1)/(u+1))/(1-(u-1)/(u+1)) = u by field_simp; ring, he]
    dsimp [t]; push_cast; ring

lemma tariff {W : I → Ban ℂ P} {F : ∀ i, Series (W i) (W i)}
    {u w v : I → ℝ} {x z : I → ℂ} {a b : ℝ}
    (hf : PMWeight u (fun _ => a) (fun _ => b) w F) (ha : 0 < a)
    (hx : Moderate u (fun i => ‖x i‖)) (hz : ∀ i, z i ∈ span)
    (hp : ∀ i t, t ∈ Icc a b → -t * (x i).re + w i - a/2 * (z i).re ≤ v i) :
    Weight u v (fun i => Formal.eval (F i) (x i + z i)) := by
  choose y hy ey using fun i => span_cover (z i) (hz i)
  have hc := hf.center_le (by growth_bound) (by growth_bound) hx
    (v := fun i => v i + a/2 * (z i).re) (fun i t ht => by linarith [hp i t ht])
  have ht := PMWeight.time (u := u) (A := W) (fun _ => -(a/2))
  have hg := Chart.pm_subst (hc.comp ht) (a/2) (1/100000)
    (half_pos ha) (by norm_num) (fun _ => by linarith) (by growth_bound)
  have he : Weight u (fun i => v i + a/2 * (z i).re + 0)
      (fun i => Formal.eval (Formal.center (F i) (x i) 1 ≫ Formal.time _ (-(a/2))) (z i)) := by
    exact (hg.eval Chart.sixth_room (z := y) (fun i => by simpa using (hy i).le)).congr
      (fun i => (Chart.hasSum_subst _ ((hc.comp ht).isEntire i) (hy i)).tsum_eq.trans
        (by rw [ey i]))
  have hs : ∀ i, ‖Complex.exp ((-(a/2) : ℝ) * z i)‖ ≤ Real.exp (-(a/2) * (z i).re) := by
    simp only [Complex.norm_exp, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,le_refl,implies_true]
  refine ((he.smul hs).of_le (fun i => by linarith)).congr fun i => ?_
  rw [(hc.isEntire i).eval_comp (ht.isEntire i), (hf.isEntire i).eval_center, one_mul,
    Formal.eval_time, Linear.comp_smul,Category.comp_id,smul_smul,
    ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_smul]

end BSD.P6.MassImpl

end OAI.NumberTheory.BirchSwinnertonDyer
