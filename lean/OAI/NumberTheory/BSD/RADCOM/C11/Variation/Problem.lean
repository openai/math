module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Plan
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.CellEnergy
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.SystemClosed
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Perturb
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Grid

/-! Positive definite vertical optimization problem for the variation argument. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C10 C10.DualVar Filter
open scoped RealInnerProductSpace Topology

variable {L : Type*} [RankLat L] {D : Type}

namespace Cell

abbrev vertical (c : Cell L D) (Y : HMat D) (T : F L) :=
  (c.test Y).charge T 1

abbrev winner (c : Cell L D) (Y : HMat D) (T : F L) :=
  (c.vertical Y T).opt

structure Problem (c : Cell L D) (β : Beta) (e : QEuler D) (Y : HMat D)
    (T : F L) : Prop where
  base : c.Base
  fit : c.Fit β
  dual : c.Dual β e
  charge : c.d.FinReg T
  pd : Y.PosDef
  test : (c.test Y).EGood
  adm : c.d.Adm (c.winner Y T)

variable {c : Cell L D} {β : Beta} {e : QEuler D}

variable {T : F L}

lemma Base.problem [Fintype D] [DecidableEq D] (h : c.Base) (hf : c.Fit β)
    (hd : c.Dual β e) (ht : c.d.FinReg T)
    {X : β.Form (D × Fin 4)} (hx : X.PD) : c.Problem β e (β.ease X) T := by
  have hg := h.system hf
  have hg' : (c.test (β.ease X)).EGood := by
    rw [← realify_test]
    exact hg.testPD hx
  refine ⟨h, hf, hd, ht, ?_, hg', ?_⟩
  · obtain ⟨ε, hε, hε'⟩ := hx.boundary
    have b := β.ease_monotone hε'
    rw [map_smul, β.ease_one, smul_smul] at b
    exact (HMat.posDef_one.smul (by positivity)).of_le b
  · rw [← adm_realify β, ← hg.adm_testPD hx, realify_test, ← Deg.adm_charge T 1]
    exact (hg'.charge T zero_le_one).adm_opt

namespace Problem
variable {Y : HMat D} (h : c.Problem β e Y T)
include h

lemma good : (c.vertical Y T).EGood := h.test.charge T zero_le_one

lemma reg (r) : c.d.Reg (cut (c.winner Y T) r) :=
  (h.good.opt_cut r).1

lemma best (r) {U} (hu : c.d.Reg U) :
    (c.vertical Y T).score r U ≤
      (c.vertical Y T).score r (cut (c.winner Y T) r) :=
  (h.good.score_le_H r hu).trans (h.good.opt_cut r).2.ge

lemma ends [Finite D] :
    ∃ l r, (∀ s < l, cut (c.winner Y T) s = ⊤) ∧
      (∀ s > r, cut (c.winner Y T) s = ⊥) := by
  obtain ⟨g, hg⟩ := h.charge.simple.levels
  let b := β.val⁻¹ * Y.tr
  have hb : 0 ≤ b := mul_nonneg (inv_nonneg.mpr β.pos.le) (HMat.tr_nonneg h.pd.nonneg)
  refine ⟨g.lo - b, g.hi + b, ?_, ?_⟩
  all_goals
    intro s hs
    let U := cut (c.winner Y T) s
    change U = _
    by_contra hne
    have best {V : L} (hv : c.d.Reg V) :
        (c.test Y).deg V + pair T (indic V) - s * len V ≤
        b * min (len U) (total L - len U) + pair T (indic U) - s * len U := by
      have k := h.best s hv
      simp only [vertical, Deg.score, Deg.deg_charge, smul_eq_mul, mul_one] at k
      exact k.trans (by gcongr; exact h.base.test_le h.fit h.pd.nonneg (h.reg s))
  · have pos := dist_pos.mpr hne
    rw [dist_eq_d1, d1_of_le le_top] at pos
    have z : (c.test Y).deg ⊤ = 0 := by simp [h.fit.top]
    have k := best h.base.ebase.top
    rw [z, hg.pair_ind_eq, hg.pair_ind_eq] at k
    have le := mul_le_mul_of_nonneg_left (min_le_right (len U) (len (⊤ : L) - len U)) hb
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin g.n) _ =>
      mul_le_mul_of_nonneg_left
        (len_mono (inf_le_inf_left (cut T (g i.succ)) (le_top (a := U)))) (g.jump_pos i).le)
    unfold total at k
    linarith [mul_lt_mul_of_pos_right hs pos]
  · have pos := dist_pos.mpr (Ne.symm hne)
    rw [dist_eq_d1, d1_of_le bot_le, len_bot, sub_zero] at pos
    have k := best h.base.ebase.bot
    rw [h.test.deg_bot, indic_bot, pair_zero_right, len_bot, hg.pair_ind_eq] at k
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin g.n) _ =>
      mul_le_mul_of_nonneg_left
        (len_mono (show cut T (g i.succ) ⊓ U ≤ U from inf_le_right)) (g.jump_pos i).le)
    rw [← Finset.sum_mul, jumps] at sum
    linarith [mul_lt_mul_of_pos_right hs pos, mul_le_mul_of_nonneg_left
      (min_le_left (len U) (total L - len U)) hb]

lemma solve [Finite D] (x : QCol D) : ∃ u : QCol D, Y.mat * u = x := by
  let f : QCol D →ₗ[ℝ] QCol D := (QMat.mulL Y.mat).toLinearMap
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero f]
    intro u hu
    by_contra hn
    have hp := h.pd hn
    rw [HMat.quad_eq_inner, show Y.mat * u = 0 from hu, inner_zero_right] at hp
    exact lt_irrefl _ hp
  exact LinearMap.injective_iff_surjective.mp hi x

omit [RankLat L] h in
lemma cost {y u : QCol D} {t s : ℝ} (ht : 0 < t) (hy : t • y.cov ≤ Y)
    (hu : Y.mat * u = s • y) : Y.quad u ≤ s^2 / t := by
  have h₁ : ⟪u, y⟫^2 ≤ ‖y.adj * u‖^2 := by
    have eq : ⟪u, y⟫ = ⟪y.adj * u, 1⟫ := by
      rw [QMat.inner_mul_left, QMat.adj_adj, QMat.mul_one]
    rw [eq]
    apply sq_le_sq.mpr
    rw [abs_norm]
    simpa [QMat.norm_one] using abs_real_inner_le_norm (y.adj * u) 1
  have h₂ := HMat.quad_le hy u
  rw [HMat.smul_quad, QMat.cov_quad] at h₂
  have h₃ : Y.quad u = s * ⟪u, y⟫ := by rw [HMat.quad_eq_inner, hu, real_inner_smul_right]
  rw [le_div_iff₀ ht, h₃]
  have le := (mul_le_mul_of_nonneg_left h₁ ht.le).trans h₂
  rw [h₃] at le
  linarith [mul_le_mul_of_nonneg_left le ht.le, sq_nonneg (s - t * ⟪u, y⟫)]

end Problem
end Cell
end OAI.NumberTheory.BSD.RADCOM.Variation
