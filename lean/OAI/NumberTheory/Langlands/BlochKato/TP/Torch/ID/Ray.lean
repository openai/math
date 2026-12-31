module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Solar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Identify
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-! Cheap lenses on displaced solar tests -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections FundamentalCurve Tower Arith TimeGroup Filter
open scoped Ac Topology

variable {B : Base} {T : Tower B} {q : LieQuotient T.K}
  {r : ℝ} {t : Tape B.P r} {l : t.Label q.G} {w : ℝ}

variable (hl : (Level.lie q).IsTape l) (hw : 0 < w) (z : TimeGroup q.G)

open Classical in
def ray (hl : (Level.lie q).IsTape l) (hw : 0 < w) (z : TimeGroup q.G)
    (f : Profile q.G) : Lens (t.T w) :=
  if h : (t.T w).Rational (l.kernel w (f.right z)) then
    ⟨_, h, hl.tape.neutral hw.le⟩
  else ⟨⊥, (t.T w).rational_bot, hl.tape.neutral hw.le⟩

def rays (hl : (Level.lie q).IsTape l) (hw : 0 < w) (z : TimeGroup q.G) :
    Filter (Lens (t.T w)) :=
  (solar l).map (ray hl hw z)

variable [LevelSourceAPI] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

instance : (rays hl hw z).NeBot := (solar_neBot hl).map _

variable [B.R.Ambient] [KernelAPI]

lemma ray_K :
    ∀ᶠ f in solar l, (ray hl hw z f).K = l.kernel w (f.right z) := by
  have g := hl.source_good
  filter_upwards [(solar_aims hl hw).height_ne_top] with f h
  have r : (t.T w).Rational (l.kernel w (f.right z)) := by
    apply (g.toRankLaws.rational_iff hw.le).mpr
    rw [g.regular.height_right]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h
  rw [ray,dite_eq_left r]


private lemma formulas :
    ∀ᶠ f in solar l,
      let S := (ray hl hw z f).S
      S.obj = (l.source.residue w (f.right z)).obj ∧ S.rank = t.mult*f.mass ∧
        S.deg = t.mult * (scale z * (l.source.height w f).toReal) := by
  have g := hl.source_good
  filter_upwards [ray_K hl hw z,(solar_aims hl hw).mass_lt tendsto_const_nhds hw] with f k m
  have fit : (f.right z).mass ≤ w := by rw [Profile.mass_right]; exact m.le
  have r : (l.source.T w).Rational (l.source.ker w (f.right z)) := by
    change (t.T w).Rational (l.kernel _ _)
    rw [←k]
    exact Lens.rational _
  have s : (ray hl hw z f).S.obj = (l.source.residue w (f.right z)).obj := by
    rw [KernelSource.residue_eq r,Lens.S,k]
    rfl
  refine ⟨s, ?_, ?_⟩
  · rw [Bundle.rank_eq_rk,s,←Bundle.rank_eq_rk,g.toRankLaws.rank_residue fit r,Profile.mass_right]
  · rw [Bundle.deg,s,←Bundle.deg,g.toRankLaws.deg_residue hw.le r,g.regular.height_right,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (scale_pos z).le]

lemma ray_rank :
    ∀ᶠ f in solar l, (ray hl hw z f).S.rank = t.mult*f.mass :=
  (formulas hl hw z).mono fun _ h => h.2.1


lemma ray_cheap (a : ℝ) (ha : scale z * w < a) :
    ∀ᶠ f in solar l, (ray hl hw z f).S.deg ≤ a * (ray hl hw z f).S.rank := by
  obtain ⟨c,hc,hc'⟩ : ∃ c : ℝ, 0 < c ∧ scale z * (w+c) < a := by
    have hz := scale_pos z
    rw [mul_comm,←lt_div_iff₀ hz] at ha
    obtain ⟨b,h1,h2⟩ := exists_between ha
    exact ⟨b-w,by linarith,by rwa [add_sub_cancel,mul_comm,←lt_div_iff₀ hz]⟩
  have aim := solar_aims hl hw
  have tnd := (((aim.moment_div_mass.const_mul w).add_const c).const_mul (scale z))
  rw [scale_one,mul_one] at tnd
  filter_upwards [aim.mass_pos,aim.cheap hc,formulas hl hw z,
    tnd.eventually (gt_mem_nhds hc')] with f m cheap eq small
  have h : (l.source.height w f).toReal ≤ w * f.moment + c*f.mass :=
    (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top cheap)
      ENNReal.ofReal_ne_top).mpr cheap |>.trans_eq
        (ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hw.le f.moment_nonneg)
          (mul_nonneg hc.le m.le)))
  rw [eq.2.1,eq.2.2,mul_left_comm a]
  apply mul_le_mul_of_nonneg_left _ hl.tape.mult_pos.le
  apply (mul_le_mul_of_nonneg_left h (scale_pos z).le).trans
  change 0 < f.mass at m
  rw [←div_le_iff₀ m,mul_div_assoc,add_div,mul_div_assoc,mul_div_cancel_right₀ _ m.ne']
  exact small.le


lemma ray_small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ f in solar l, (ray hl hw z f).S.rank < a := by
  have lim := (solar_aims hl hw).mass.const_mul t.mult
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds ha),ray_rank hl hw z] with f h r
  rw [r]; exact h

lemma rays_tests {χ : Pin → (t.T w).Cut} {anchor : (t.T w).Cut → ℝ → Prop}
    (wick : Wick w χ (t.T w).Clear anchor)
    (h : ∀ f, f.mass < w → anchor (l.kernel w f) (t.mult*f.mass)) :
    Tests w χ anchor (scale z) (rays hl hw z) := by
  have a := solar_aims hl hw
  refine ⟨wick,scale_pos _,?_,fun _ ha => eventually_map.mpr (ray_small hl hw z ha),
    fun _ ha => eventually_map.mpr (ray_cheap hl hw z _ ha),?_⟩
  · apply eventually_map.mpr
    filter_upwards [a.mass_pos,ray_rank hl hw z] with f p r
    rw [r]; exact mul_pos hl.tape.mult_pos p
  · apply eventually_map.mpr
    filter_upwards [a.mass_lt tendsto_const_nhds hw,ray_rank hl hw z,ray_K hl hw z] with f p r k
    rw [k,r,← Profile.mass_right f z]
    exact h _ (by rwa [Profile.mass_right])

lemma ray_K_one :
    ∀ᶠ f in solar l, (ray hl hw 1 f).K = l.kernel w f := by
  simpa using ray_K hl hw 1

variable [FocusSlopeAPI]


lemma ray_low {a : ℝ} (ha : a < w) :
    ∀ᶠ f in solar l, ∀ (X : B.R.C) (g : Mor (ray hl hw 1 f).S.obj X),
      g.Epic → a * B.R.rk X ≤ B.R.deg X := by
  filter_upwards [formulas hl hw 1,
    (FocusSlopeAPI.focusSlope hl.source_good).lower (solar_aims hl hw) hw tendsto_const_nhds
      (x := a) (by simpa using ha)] with f form low X
  rw [form.1,Profile.right_one]
  intro g ep
  exact sub_nonpos.mp (((l.source.residue w f).epic_le_dNeg ep a).trans_eq low)

lemma ray_slope :
    ∀ᶠ f in solar l, ∀ X ≤ (ray hl hw 1 f).K, (t.T w).d X ≤ ((-f.mass * rk X : ℝ) : EReal) := by
  filter_upwards [ray_K_one hl hw,(solar_aims_one l).lsc,solar_moment l] with f k lsc mass X hx
  rw [k] at hx
  have c : (t.T w).degree.capacity (l.kernel w f) f.moment = 0 :=
    (FocusSlopeAPI.focusSlope hl.source_good).slope lsc hw.le
  have e := (t.T w).degree.reward_le_capacity f.moment hx
  rw [c,EReal.coe_zero] at e
  refine le_trans (b := ((-f.moment * rk X : ℝ) : EReal)) ?_
    (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_right (neg_le_neg mass) (rk_nonneg X)))
  rw [neg_mul,EReal.coe_neg,←zero_sub]
  exact (EReal.le_sub_iff_add_le (by simp) (by simp)).mpr e

lemma rays_bright (hm : t.mult = 1) : Bright (rays hl hw 1) := by
  apply eventually_map.mpr
  filter_upwards [ray_rank hl hw 1,ray_slope hl hw] with f r slope
  rw [r,hm,one_mul]; exact slope

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
