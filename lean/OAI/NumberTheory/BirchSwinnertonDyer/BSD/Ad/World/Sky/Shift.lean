module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.CapsDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.SU
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Listen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Temperature

/-!
F.3 Shifting a reading. Cost decreases along a reading flow, with
optional simultaneous raising of the quantum ghost. Thus obtain
test bounds at states with a lower cap, depending on Shannon
entropy; or, after flowing, independent of entropy.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CAT Info _root_.Filter Filter Topology

variable {S : World} {X G A : Type} [Finite X] [Nonempty X] [Finite G] [Nonempty G]
variable {t : ℝ}


theorem cost_blend (x y : S.Sky X) (a b : ℝ) (g : X → MatU G)
    (ht : t ∈ Set.Icc 0 1) :
    (mix t x y).cost ((1-t)*a+t*b) g ≤ (1-t)*x.cost a g + t*y.cost b g := by
  unfold cost
  rw [← mix_fog _ _ ht, (Neb.isometry_wave g).catMix]
  exact dist_mix_mix_le ht ..

private theorem drift (x : S.Sky X) (f : X → A) (g : X → MatU G)
    (a m c : ℝ) (h : ∀ s, 0 ≤ s → (S.read f a (a+s)).cost (a+m*s) g ≤ c)
    (ht : 0 ≤ t) :
    ((S.lamp f).flow x t).cost (a+m*t) g ≤ x.cost a g := by
  have l : Tendsto (fun s => t/s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have b := ((tendsto_const_nhds (x:=1)).sub l).mul_const (x.cost a g) |>.add (l.mul_const c)
  rw [sub_zero, one_mul, zero_mul, add_zero] at b
  apply le_of_tendsto_of_tendsto
    (((lipschitz_cost _ _).continuous.tendsto _).comp
      ((S.lamp f).project x (S.beacon X a) ht)) b
  filter_upwards [eventually_gt_atTop t] with s hs
  have he := cost_blend x (S.read f a (a+s)) a (a+m*s) g (in_div ht hs.le)
  have hp := ht.trans_lt hs
  rw [show (1-t/s)*a+t/s*(a+m*s) = a+m*t by field_simp; ring] at he
  dsimp
  rw [S.flow_lamp _ _ hp.le]
  exact he.trans (by gcongr; exact h s hp.le)


theorem cost_flow (x : S.Sky X) (f : X → A) (a : ℝ) (g : X → MatU G) (ht : 0 ≤ t) :
    ((S.lamp f).flow x t).cost a g ≤ x.cost a g := by
  simpa using drift x f g a 0 _ (fun s hs =>
    cost_read_cold f (le_add_of_nonneg_right hs) (by simp) g) ht

theorem cost_flow_raise (x : S.Sky X) {f : X → A} (a : ℝ)
    {g : X → MatU G} (h : Determines f g) (ht : 0 ≤ t) :
    ((S.lamp f).flow x t).cost (a+t) g ≤ x.cost a g := by
  simpa using drift x f g a 1 _ (fun s hs =>
    cost_read_hot (le_add_of_nonneg_right hs) (by simp) h) ht

theorem test_flow (x : S.Sky X) (f : X → A) (q : X → ℂ) (ht : 0 ≤ t) :
    ((S.lamp f).flow x t).test q ≤ x.test q :=
  test_le_of fun _ _ _ w hw => (cost_flow x f 1 _ ht).trans (x.phase_le_test q w hw)


theorem Lower.test_flow {x : S.Sky X} (hx : x.Lower 0)
    {f : X → A} {q : X → ℂ} (h : Determines f q)
    {B : ℝ} (hb : 1 ≤ B) (hq : ∀ a, ‖q a‖ ≤ B) (ht₀ : 1 ≤ t) :
    ((S.lamp f).flow x t).test q ≤ 9 * B := by
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le ht₀
  rw [Direction.flow_add _ _ zero_le_one ht]
  refine (Sky.test_flow _ _ q ht).trans (test_le_of fun G _ _ w hw => ?_)
  have hg : Determines f (S.tone (modulate q w)) := by
    intro a b hab
    simp [tone, modulate, h hab]
  refine (show _ ≤ x.cost 0 (S.tone (modulate q w)) from by
    simpa [phase] using x.cost_flow_raise 0 hg zero_le_one).trans ?_
  have hk : (1:ℝ) ≤ S.k := by exact_mod_cast (show 0 < S.k from by exact_mod_cast S.k_pos)
  have e : S.tone (modulate q w) = fun a =>
      MatU.block fun g => MatU.spin (expU (S.k * (w g * q a))) := by
    funext a
    simp [tone, modulate, MatU.spin_expU, MatU.block_diag, mul_assoc]
  rw [e]
  refine (hx.cost_spin (one_le_mul_of_one_le_of_one_le hk hb) ?_).trans ?_
  · intro a g
    simp only [expU,Units.val_mk0,Complex.norm_exp,Real.log_exp]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_natCast]
    gcongr
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans (hq _)
  · rw [μ,← mul_assoc _ (S.k:ℝ), div_mul_cancel₀ _ S.k_pos.ne']
    rw [← mul_assoc]; gcongr; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]


theorem Lower.test {x : S.Sky X} (hx : x.Lower 0)
    {f : X → A} {q : X → ℂ} (h : Determines f q)
    {B : ℝ} (hb : 1 ≤ B) (hq : ∀ a, ‖q a‖ ≤ B) :
    x.test q ≤ 9 * B + 2 * √(shannon f) := by
  refine (x.test_le q _).trans (add_le_add (hx.test_flow h hb hq le_rfl) ?_)
  rw [Direction.dist_flow _ _ zero_le_one, speed_lamp, one_mul]

theorem Lower.flow_lamp {x : S.Sky X} {l : ℝ} (hx : x.Lower l)
    (f : X → A) (ht : 0 ≤ t) :
    ((S.lamp f).flow x t).Lower l := by
  apply (isClosed_lower _).mem_of_tendsto ((S.lamp f).project x (S.beacon X l) ht)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  rw [S.flow_lamp _ _ hs]
  exact hx.mix (read_lower f (le_add_of_nonneg_right hs)) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
