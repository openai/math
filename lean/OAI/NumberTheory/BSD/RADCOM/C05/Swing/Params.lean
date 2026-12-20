module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Pulse
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

/-! Valid pulse parameters, probe normalization. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open Energy Filter
open scoped Topology

variable {B : Blocks} {v : Dims B} {b : B}

lemma quad_nonneg (k : Params v b) : 0 ≤ quad k := Form.sq_nonneg _ _

lemma norm_quad (k : Params v b) : ‖quad k‖ = (quad k).dot 1 :=
  Form.norm_sq_eq_dot ..

@[fun_prop]
lemma continuous_quad : Continuous (quad : Params v b → _) :=
  (Form.continuous_sq v b).comp continuous_fst

lemma continuousAt_bend {k : Params v b} (hk : k.2 ≠ 0) :
    ContinuousAt bend k :=
  (continuous_snd.continuousAt.inv₀ hk).smul continuous_quad.continuousAt

lemma tilt_zero (D : Form v) (s : ℝ) (k : Params v b) : tilt D s k 0 = k := by
  simp [tilt]

namespace Valid

variable {D : Form v} {k : Params v b}

lemma pos (h : Valid D k) : 0 < k.2 := lt_of_lt_of_le (by norm_num) h.range.1

lemma half (h : Valid D k) : k.2 ≤ 1/2 := h.range.2

lemma one (h : Valid D k) : k.2 ≤ 1 := h.half.trans (by norm_num)

lemma scale (h : Valid D k) : k.2 • bend k = quad k :=
  smul_inv_smul₀ h.pos.ne' _

lemma scale_dot (h : Valid D k) (X : Form v) : k.2 * (bend k).dot X = (quad k).dot X := by
  rw [← h.scale, map_smul]
  rfl

lemma bend_nonneg (h : Valid D k) : 0 ≤ bend k :=
  smul_nonneg (inv_nonneg.mpr h.pos.le) (quad_nonneg k)

lemma sub_ge (h : Valid D k) : (2:ℝ)⁻¹ • D ≤ D - bend k := by
  rw [le_sub_iff_add_le]
  apply (add_le_add le_rfl h.le).trans_eq
  rw [← add_smul]
  norm_num

lemma add_pd (h : Valid D k) (hD : D.PD) : (D + bend k).PD :=
  hD.add h.bend_nonneg

lemma sub_pd (h : Valid D k) (hD : D.PD) : (D - bend k).PD :=
  (hD.smul (by norm_num : 0 < (2:ℝ)⁻¹)).mono h.sub_ge

lemma bend_le (h : Valid D k) : bend k ≤ D :=
  sub_nonneg.mp (le_trans (h.bend_nonneg.trans h.le) h.sub_ge)

lemma quad_le (h : Valid D k) : quad k ≤ D := by
  rw [← h.scale]
  exact (smul_le_smul_of_nonneg_right h.one h.bend_nonneg).trans
    ((one_smul ℝ _).trans_le h.bend_le)

lemma compact (D : Form v) (b : B) : IsCompact {k : Params v b | Valid D k} := by
  refine ((isCompact_closedBall (0 : v b → ℝ) 1).prod
    (isCompact_Icc (a := (1:ℝ)/4) (b := 1/2))).of_isClosed_subset ?_ ?_
  · apply IsSeqClosed.isClosed
    intro k a hk ht
    change ∀ n, Valid D (k n) at hk
    have ha := isClosed_Icc.mem_of_tendsto ht.snd_nhds
      (Eventually.of_forall (fun n => (hk n).range))
    have hp : 0 < a.2 := lt_of_lt_of_le (by norm_num) ha.1
    exact ⟨le_of_tendsto' ht.fst_nhds.norm (fun n => (hk n).small), ha,
      le_of_tendsto' ((continuousAt_bend hp.ne').tendsto.comp ht) (fun n => (hk n).le)⟩
  · intro k hk
    change Valid D k at hk
    exact ⟨Metric.mem_closedBall.mpr (by simpa using hk.small), hk.range⟩

lemma near (hD : D.PD) (b : B) :
    ∀ᶠ k in 𝓝 ((0, 1/3) : Params v b), Valid D k := by
  let a : Params v b := (0, 1/3)
  have hp : ((2:ℝ)⁻¹ • D - bend a).PD := by
    simpa [bend, quad, a] using hD.smul (by norm_num : 0 < (2:ℝ)⁻¹)
  have he := (tendsto_const_nhds.sub (continuousAt_bend (k := a)
    (by norm_num [a])).tendsto).eventually (Form.isOpen_pd.mem_nhds hp)
  filter_upwards [he, (continuous_fst.norm.tendsto a).eventually (ge_mem_nhds
      (by simp [a] : ‖a.1‖ < 1)), (continuous_snd.tendsto a).eventually
      (Icc_mem_nhds (by norm_num [a] : 1/4 < a.2) (by norm_num [a] : a.2 < 1/2))]
    with k h h1 h2
  exact ⟨h1, h2, sub_nonneg.mp (Form.PD.nonneg h)⟩

end Valid

/-- A normalized probe for testing form order. -/
structure Normal (k : Params v b) : Prop where
  snd : k.2 = 1/2
  norm : ‖quad k‖ = 1/16

/-- Take D so that D plus the bend for a normalized probe is the identity. -/
def residual (X : Form v) : Form v := 1 - (2:ℝ) • X

@[fun_prop]
lemma continuous_residual : Continuous (residual : Form v → _) :=
  by unfold residual; fun_prop

namespace Normal

variable {k : Params v b} (h : Normal k)
include h

lemma tr : (quad k).dot 1 = 1/16 := (norm_quad k).symm.trans h.norm

lemma small : ‖k.1‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hz : k.1 i * k.1 i ≤ 1/16 := by
    rw [← h.norm, quad, Form.norm_sq]
    exact Finset.single_le_sum (f := fun j => k.1 j * k.1 j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

lemma quad_le : quad k ≤ (1/16:ℝ) • (1 : Form v) := by
  rw [← h.norm]
  exact Form.le_norm_one _

lemma quad_one : quad k ≤ 1 :=
  h.quad_le.trans ((smul_le_smul_of_nonneg_right (by norm_num : (1/16:ℝ) ≤ 1)
    zero_le_one).trans_eq (one_smul ..))

lemma bend_eq : bend k = (2:ℝ) • quad k := by rw [bend, h.snd]; norm_num

lemma two_le : (2:ℝ) • quad k ≤ (1/8:ℝ) • (1 : Form v) := by
  apply (smul_le_smul_of_nonneg_left h.quad_le (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  rw [smul_smul]
  norm_num

lemma residual_add : residual (quad k) + bend k = 1 := by
  rw [residual, h.bend_eq, sub_add_cancel]

lemma residual_ge : (7/8:ℝ) • (1 : Form v) ≤ residual (quad k) := by
  rw [residual, le_sub_iff_add_le]
  apply (add_le_add le_rfl h.two_le).trans_eq
  rw [← add_smul]
  norm_num

lemma pd : (residual (quad k)).PD :=
  (Form.pd_one.smul (by norm_num : (0:ℝ) < 7/8)).mono h.residual_ge

lemma valid : Valid (residual (quad k)) k := by
  refine ⟨h.small, ?_, ?_⟩
  · rw [h.snd]; constructor <;> norm_num
  · rw [h.bend_eq]
    refine h.two_le.trans (le_trans ?_
      (smul_le_smul_of_nonneg_left h.residual_ge (by norm_num)))
    rw [smul_smul]
    exact smul_le_smul_of_nonneg_right (by norm_num) zero_le_one

lemma residual_le : residual (quad k) ≤ 1 := by
  nth_rw 1 [show (1:Form v) = _ from h.residual_add.symm]
  exact le_add_of_nonneg_right h.valid.bend_nonneg

end Normal

lemma test_normal {x y : Form v}
    (h : ∀ (b : B) (k : Params v b), Normal k → (quad k).dot x ≤ (quad k).dot y) :
    x ≤ y := by
  apply Form.le_iff_probe.mpr
  intro p
  rcases eq_or_ne p.sq 0 with he | he
  · simp [he]
  have hp := norm_pos_iff.mpr he
  let c := (1/16) / ‖p.sq‖
  have hc : 0 < c := div_pos (by norm_num) hp
  let k : Params v p.idx := (Real.sqrt c • p.vec, 1/2)
  have e : quad k = c • p.sq := by
    simp [k, quad, Probe.sq, Form.sq, -Form.xy_self, smul_smul, Real.mul_self_sqrt hc.le]
  have hn : Normal k := by
    refine ⟨rfl, ?_⟩
    rw [e, norm_smul, Real.norm_of_nonneg hc.le]
    exact div_mul_cancel₀ _ hp.ne'
  apply le_of_mul_le_mul_left _ hc
  simpa only [e, map_smul, LinearMap.smul_apply, smul_eq_mul] using h _ k hn

lemma Covers.lt {K l h : ℝ} {D : Form v} {w : Weights} (hc : Covers K w D l h) :
    l < h := hc.neg.trans hc.pos

end OAI.NumberTheory.BSD.RADCOM.Orchard
