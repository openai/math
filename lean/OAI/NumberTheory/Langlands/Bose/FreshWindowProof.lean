module

public import OAI.NumberTheory.Langlands.Bose.FreshWindowAPI.FreshWindow
public import OAI.NumberTheory.Langlands.Bose.Chord
public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
public import OAI.NumberTheory.Langlands.Tensor.WidthAPI
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
import OAI.NumberTheory.Langlands.Bose.Tray.ReduceTray
import OAI.NumberTheory.Langlands.Bose.UpgradePair

/-! # Fresh price of matched sensors -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor _root_.MeasureTheory Analysis.Langlands.Square Layer Tray Filter Topology

private def d (z : Space) := D z.snd

private theorem dconv : IsAffSup d := by
  let B := Body.square 1
  refine (supp_affSup (show B.base.Nonempty from ⟨_, B.zero_mem_base⟩)).congr ?_
  intro z
  rw [B.supp_base]
  exact (Body.square_apply _ zero_le_one).trans (one_mul _)

private theorem wall {f : Space → ℝ} (pl : IsPL f) {a} (ha : 0 < a)
    (off : ∀ z, d z ≤ a → f z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, f z ≤ C * max (d z - a) 0 := by
  obtain ⟨K, h⟩ := pl.exists_lipschitz
  refine ⟨K*2, by positivity, fun z => ?_⟩
  rcases le_or_gt (d z) a with l|l
  · rw [off z l]
    exact mul_nonneg (by positivity) (le_max_right ..)
  obtain ⟨e, he, x⟩ := exists_smul_dir z.snd
  have k := D_dir he
  let w := pt z.fst (a • dir e)
  have ew : d w = a := by simp only [d, w, pt_snd, mul_one, D_smul_of_nonneg _ ha.le, k]
  have dz : dist z w ≤ 2*(d z-a) := by
    have v : z-w = pt 0 ((d z-a) • dir e) := by
      rw [sub_smul, d, x]
      conv_lhs => rw [← pt_eta (z-w)]
      change pt (z.fst-z.fst) _ = _; rw [sub_self];rfl
    rw [dist_eq_norm_sub, v]
    rw [WithLp.prod_norm_eq_of_L2]
    have bd := norm_le (dir e)
    rw [k, mul_one] at bd
    have nn := sub_nonneg.mpr l.le
    rw [mul_comm]
    rw [pt_fst, pt_snd, norm_zero, zero_pow (by decide), zero_add, Real.sqrt_sq (norm_nonneg _),
      norm_smul, Real.norm_of_nonneg nn]
    exact mul_le_mul_of_nonneg_left bd nn
  rw [max_eq_left (sub_nonneg.mpr l.le), mul_assoc]
  have lip := (h.dist_le_mul z w).trans
    (mul_le_mul_of_nonneg_left dz (by positivity))
  rw [off _ ew.le, Real.dist_0_eq_abs] at lip
  exact (le_abs_self _).trans lip

private theorem make_band {f : Space → ℝ} {t} (ht : 0 ∈ t)
    {q a : ℝ} (hq : 1 < q) (ha : 0 < a)
    (pf : IsPL f) (ge : suppFun t ≤ f)
    (mem : ∀ z, suppFun t z < f z → a < d z ∧ d z < q*a) :
    FreshBand q t f := by
  have sc := supp_affSup (show t.Nonempty from ⟨_, ht⟩)
  obtain ⟨C, hc, w⟩ := wall (pf.sub sc.isPL) ha (fun z h =>
    sub_eq_zero.mpr ((ge z).eq_or_lt.resolve_right (fun l => h.not_gt (mem z l).1)).symm)
  have cv : IsAffSup (fun z => suppFun t z + C * max (d z-a) 0) :=
    sc.add (((dconv.add (.const (-a))).max (.const 0)).const_mul hc)
  obtain ⟨F, p⟩ := Fan.exists_prof cv
  have le : f ≤ F.prof := by
    rw [← p]
    exact (fun z => sub_le_iff_le_add'.mp (w z))
  have near : F.prof =ᶠ[𝓝 0] suppFun t := by
    have ct : Continuous d := by unfold d; fun_prop
    rw [← p]
    filter_upwards [(ct.tendsto 0).eventually (gt_mem_nhds (by simpa [d] using ha : d 0 < a))]
      with z hz
    rw [max_eq_right (sub_nonpos.mpr hz.le), mul_zero, add_zero]
  have pos : 0 < q := by linarith
  have eq (z) : dilation q F.prof z =
      suppFun t z + C * max (d z - q*a) 0 := by
    have ed : d (q⁻¹ • z) = q⁻¹ * d z := D_smul_of_nonneg _ (by positivity)
    rw [dilation, ← p]
    beta_reduce
    rw [suppFun_smul _ (by positivity), ed, mul_add, mul_inv_cancel_left₀ pos.ne',
      mul_left_comm q C, mul_max_of_nonneg _ _ pos.le, mul_sub, mul_inv_cancel_left₀ pos.ne', mul_zero]
  have dil : dilation q F.prof ≤ F.prof := by
    intro z
    rw [eq, ← p]
    beta_reduce
    gcongr
    exact le_mul_of_one_le_left ha.le hq.le
  let S : Layer q t := ⟨hq, ht, F, ge.trans le, near, dil⟩
  refine ⟨S, ⟨pf, ge, le⟩, le_antisymm ?_ (le_inf ge S.win.ge)⟩
  intro z
  rcases (ge z).eq_or_lt with e|e
  · exact (min_le_left ..).trans_eq e.symm
  · refine (min_le_right ..).trans ?_
    change dilation q F.prof z ≤ _
    rw [eq, max_eq_right (sub_nonpos.mpr (mem z e).2.le), mul_zero, add_zero]

public theorem freshWindow_of [ChordAPI] [SheetAPI] [WidthAPI] [ScoreAPI] :
    FreshWindowAPI where
  join := by
    intro K _ p τ hp na b hb ι L _ _ _ q y h B C f g hw T
    classical
    let σ := stage hp na hb
    let t := B.bridge C T
    have ht : 0 ∈ t := B.zero_mem_bridge C T
    have nes : t.Nonempty := ⟨_, ht⟩
    let l (i) := (windowLens B (f i)).append ((windowLens C (g i)).translate (pt T 0))
    let z (i) (v : Space) := max (f i v.snd) (T * v.fst + g i v.snd)
    have supp : suppFun t = fun v => max (B v.snd) (T * v.fst + C v.snd) :=
      funext (B.supp_bridge C T)
    have up (i) : (l i).Upgrade (suppFun t) (z i) := by
      obtain ⟨a, hf, hg⟩ := hw i
      have := hf.upgrade.pair (hg.upgrade.translate (pt T 0))
      simp only [inner_jump] at this
      rw [supp]
      exact this
    have band (hq : 1 < q) (i) : FreshBand (q : ℝ) t (z i) := by
      obtain ⟨a, hf, hg⟩ := hw i
      have pl : IsPL (z i) := by
        rw [← (up i).2]
        exact (l i).pl (supp_affSup nes).isPL
      refine make_band ht (by exact_mod_cast hq) hf.pos pl (up i).le ?_
      rw [supp]
      intro v h
      rcases lt_max_iff.mp h with h|h
      · exact hf.mem _ ((le_max_left ..).trans_lt h)
      · exact hg.mem _ ((add_lt_add_iff_left _).mp ((le_max_right ..).trans_lt h))
    have sale := exact_sale (σ := σ) (calibrate hp na hb) nes h up band
    unfold layout gain at sale
    rw [supp] at sale
    rw [← sale_eq σ, Sheet.place_mul, jump_labels, Sheet.place_prod,
      mul_mul_mul_comm (labels B.base _), sale_union (euclidean hp na hb)]
    simp only [l, Lens.sheet_append, Lens.sheet_translate, Finset.prod_mul_distrib] at sale
    exact sale

end OAI.NumberTheory.Langlands.Bose
