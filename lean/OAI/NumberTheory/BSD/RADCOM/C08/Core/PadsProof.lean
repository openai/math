module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Pads
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleSplit
import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts
import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Basic

/-!
# Pad supply from focused kernels
-/

set_option maxHeartbeats 60000
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Core] {G : QGroup}

private lemma prefix_bound {A X} {b ε : ℝ} (hx : W.Reg A X)
    (hn : ∀ Y, W.Reg A Y → Y ≤ X → W.deg A Y + b * len Y ≤ 0)
    (hp : -ε ≤ W.deg A X + b * len X) :
    (W.slope (W.pre A X)).call (-b) + (W.slope (W.pre A X)).put (-b) ≤ ε := by
  rw [hx.slope_pre, hx.leftSeg.call, hx.leftSeg.put]
  have t : ((W.D A).onSeg ⊥ X).H (-b) ≤ 0 := by
    rw [hx.leftSeg.H_le_iff]
    intro Y hy
    change W.deg A Y - -b * len Y ≤ 0
    simpa using hn Y hy.1 hy.2.2
  have bot : (W.D A).score (-b) ⊥ = 0 := by
    change W.deg A ⊥ - -b * len (⊥ : W.G.Cut) = 0
    rw [hx.bundle.deg_bot, Cut.len_bot, mul_zero, sub_zero]
  rw [bot, show (W.D A).score (-b) X = W.deg A X - -b * len X from rfl]
  linarith only [t, hp]

private lemma pad [C08.CoreTheory] {R : Rotor W G} [R.Law] [R.action.Scaling]
    {T : Kernel W G} (h : T.Normal R) (w : T.width = 1) : R.action.PadSupply := by
  have r := h.rank_eq.trans w
  refine ⟨T.obj, h.neutral, r, fun b hb ε hε => ?_⟩
  rcases hb.eq_or_lt with he|hb
  · subst b
    refine ⟨_, h.neutral.clear_full.code _, (sub_lt_self 1 hε).trans_eq r.symm,
      prefix_bound h.neutral.bundle.reg_full (fun _ hy _ => by simpa using h.neutral.le hy) ?_⟩
    simpa [h.neutral.eq] using hε.le
  obtain ⟨δ,hd,hd1,hde,hdb⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ δ < ε ∧ δ * (2 * b) ≤ ε := by
    obtain ⟨δ,hd,hd'⟩ := exists_between (lt_min (lt_min (half_pos zero_lt_one) hε)
      (div_pos hε (mul_pos zero_lt_two hb)))
    rw [lt_min_iff, lt_min_iff] at hd'
    exact ⟨_, hd, hd'.1.1.le, hd'.1.2, (lt_div_iff₀ (mul_pos zero_lt_two hb)).mp hd'.2 |>.le⟩
  obtain ⟨F,hF⟩ := h.exists_focus (by rw [w]; norm_num) 1 δ hd
  have K : R.action.Code T.obj (T.ker F) := ⟨h.core F, hF.reg⟩
  let z : Z G := Z.tau (Real.log (b / F.comass))
  have zb : z.R * F.comass = b := by
    rw [Z.R_tau, Real.exp_log (div_pos hb hF.comass_pos), div_mul_cancel₀ _ hF.comass_pos.ne']
  refine ⟨_, K.tr z, ?_, prefix_bound (K.tr z).reg ?_ ?_⟩
  · rw [K.core.len_tr, h.len_eq, w]
    exact (sub_lt_sub_left (hF.mass_le.trans_lt hde) 1).trans_le (le_max_left ..)
  · rw [h.tr_ker, ← zb, ← F.comass_rt z]
    exact fun _ => h.nonpos (hF.lsc.rt z)
  · have m : F.mass ≤ 2 * F.comass := by
      have t := hF.comass_close
      rw [Z.R_one] at t
      linarith only [(abs_le.mp t).1,
        mul_le_mul_of_nonneg_right hd1 hF.mass_pos.le]
    have t := hF.objective
    rw [inf_eq_right.mpr hF.reg.le, Z.R_one, mul_one] at t
    rw [K.deg_tr, K.core.len_tr, ← zb, mul_assoc, ← mul_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left t z.R_pos.le)
    rw [mul_neg, neg_le_neg_iff]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m hd.le) z.R_pos.le).trans
      ((show _ = δ * (2*b) by rw [← zb]; ring).trans_le hdb)

public theorem padTheory [C08.CoreTheory] : C08.PadTheory where
  padSupply R := pad (R.tape_normal 1) (by simp)

end OAI.NumberTheory.BSD.RADCOM
