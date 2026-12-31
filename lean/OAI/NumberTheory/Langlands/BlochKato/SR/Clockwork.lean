module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Timing
import OAI.NumberTheory.Langlands.MatLie.Graph

/-! # Uniform vector bounds for clocks -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open scoped _root_.Matrix _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius Topology
open Multiplicative _root_.MeasureTheory Filter Ink Age TimeGroup

variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : Spectrum ι)

lemma Spectrum.continuous_hue : Continuous R.hue :=
  continuous_fst.prodMk (R.continuous_U.comp continuous_snd)

lemma Spectrum.U_one : R.U 1 = 1 := by
  have e : R.U 1 * R.U 1 = R.U 1 := (R.reverse 1 1).symm.trans (by rw [one_mul])
  simpa only [← mul_assoc, R.unitary, one_mul] using
    congrArg ((R.U 1)ᴴ * ·) e

private lemma motion (P : Age.Path R.G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ a b : R.G,
      dist (R.U (a * (P (ofAdd t)).2 * b)) (R.U (a*b)) ≤ C * |t| := by
  let A : Multiplicative ℝ →ₜ* Mat ι := {
    toFun t := R.U (P t).2
    continuous_toFun := R.continuous_U.comp P.continuous.snd
    map_one' := by simpa using R.U_one
    map_mul' t s := by rw [mul_comm t, map_mul]; exact R.reverse _ _ }
  obtain ⟨X,hX⟩ := MatLie.one_parameter A
  have ac : ContDiff ℝ 1 (fun t : ℝ => A (ofAdd t)) := by
    have e : (fun t : ℝ => A (ofAdd t)) = fun t : ℝ => NormedSpace.exp (t • X) := funext hX
    rw [e]
    exact (MatLie.contDiff_exp.of_le le_top).comp (contDiff_id.smul contDiff_const)
  obtain ⟨L,hL⟩ := ac.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_Icc (-1) 1) isCompact_Icc
  obtain ⟨B,hB⟩ := (isCompact_range R.continuous_U.norm).bddAbove
  have UB (a) : ‖R.U a‖ ≤ B := hB (Set.mem_range_self a)
  have : 0 ≤ B := (norm_nonneg _).trans (UB 1)
  refine ⟨B*L*B, by positivity, fun t ht a b => ?_⟩
  have dt : ‖R.U (P (ofAdd t)).2 - 1‖ ≤ (L : ℝ) * |t| := by
    have d := hL.dist_le_mul t (abs_le.mp ht) 0 (by constructor <;> norm_num)
    rwa [ofAdd_zero, map_one, dist_eq_norm, Real.dist_eq, sub_zero] at d
  calc
    _ = ‖R.U b * ((R.U (P (ofAdd t)).2 - 1) * R.U a)‖ := by
      rw [dist_eq_norm, sub_mul, one_mul, mul_sub, R.reverse, R.reverse, R.reverse]
    _ ≤ B * (((L : ℝ) * |t|) * B) := by
      refine (norm_mul_le ..).trans ?_
      gcongr
      · exact UB b
      · refine (norm_mul_le ..).trans ?_
        gcongr
        exact UB a
    _ = _ := by ring

lemma motion_hue (P : Age.Path R.G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ a b z,
      dist (R.hue (shift P t a b z)) (R.hue z) ≤ C * |t| := by
  obtain ⟨D,hD,m⟩ := motion R P
  refine ⟨max |speed P| D, by positivity, fun t ht a b z => ?_⟩
  unfold Spectrum.hue
  simp only [Prod.dist_eq]
  apply max_le
  · rw [pitch_shift, Real.dist_eq, add_sub_cancel_left, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _)
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))
    cases b
    · simpa [shift, mul_assoc] using m t ht a.2 (a.2⁻¹*z.2)
    · simpa [shift, mul_assoc] using m t ht (z.2*a.2) a.2⁻¹

/-- If combined domination and per-path moduli are uniform, so is spectral norm. -/
lemma drum_bound {I : Sort*} (f : I → Age R.G)
    (bd : ∃ a, ∀ i, |f i| ≤ a)
    (md : ∀ P, ∃ B : ℝ, ∀ i, Modulus (f i).sig P B) :
    ∃ C : ℝ, ∀ i, ‖R.M.vec (f i)‖ ≤ C := by
  by_contra! hn
  choose i hi using fun n : ℕ => hn ((n : ℝ) + 1)
  obtain ⟨a,ha⟩ := bd
  let c (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have cp (n) : 0 < c n := by unfold c; positivity
  have cl (n) : c n ≤ 1 := by
    have := Nat.cast_nonneg (α := ℝ) n
    exact (div_le_iff₀ (by linarith : 0 < (n : ℝ)+1)).mpr (by linarith)
  let g n := c n • f (i n)
  have gb (n) : |g n| ≤ c n • a := by
    rw [Age.le_iff]
    intro z
    rw [abs_apply, Age.smul_apply, Age.smul_apply, abs_mul, abs_of_pos (cp n)]
    exact mul_le_mul_of_nonneg_left (ha _ z) (cp n).le
  have z : R.M.Converges g 0 := by
    apply R.valid.converges_of_H
    · refine ⟨a, fun n => (gb n).trans ?_⟩
      intro z
      have : 0 ≤ a z := (abs_nonneg _).trans (ha (i n) z)
      exact mul_le_of_le_one_left this (cl n)
    · intro P
      obtain ⟨B,hB⟩ := md P
      refine ⟨max 0 B, fun n => ?_⟩
      rw [sig_smul]
      have bm := (hB (i n)).mono (le_max_right 0 B)
      exact (bm.smul (f _).regular.integrable _).mono
        (mul_le_of_le_one_left (le_max_left ..) (by rw [abs_of_pos (cp n)]; exact cl n))
    · simp only [sub_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h := fun n => c n * H a) ?_ ?_ ?_
      · simpa only [zero_mul] using
          tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (H a)
      · exact Eventually.of_forall fun n => H_nonneg (abs_nonneg _)
      · exact Eventually.of_forall fun n => (H_mono (gb n)).trans_eq (map_smul H _ _)
  have hm := z.vec.norm
  rw [map_zero, norm_zero] at hm
  obtain ⟨n,hn⟩ := (hm.eventually (gt_mem_nhds zero_lt_one)).exists
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (cp n)] at hn
  have e : c n * ((n : ℝ) + 1) = 1 := by unfold c; field_simp
  exact lt_irrefl _ ((e.symm.trans_lt (mul_lt_mul_of_pos_left (hi n) (cp n))).trans hn)

lemma glaze {I : Type*} (f : Age R.G) (m : I → R.Time → ℝ)
    (mc : ∀ i, Continuous (m i))
    (bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ i z, |m i z| ≤ B)
    (mo : ∀ P, ∃ C : ℝ, 0 ≤ C ∧
      ∀ i t, |t| ≤ 1 → ∀ a b z, dist (m i (shift P t a b z)) (m i z) ≤ C * |t|) :
    ∃ C : ℝ, ∀ i, ∃ g : Age R.G, (∀ z, g z = m i z * f z) ∧ ‖R.M.vec g‖ ≤ C := by
  obtain ⟨B,hB,bm⟩ := bd
  let F := f.sig
  let G i z := m i z * F z
  have hf : Regular F := f.regular
  have modG (P) : ∃ D : ℝ, 0 ≤ D ∧ ∀ i, Modulus (G i) P D := by
    obtain ⟨C,hC,cm⟩ := mo P
    obtain ⟨A,hA,am⟩ := hf.modulus P
    refine ⟨B*A + C * (∫ z, ‖F z‖ ∂kappa R.G), by positivity, fun i t a b ht => ?_⟩
    let s := shift P t a b
    calc
      _ ≤ ∫ z, B * ‖F (s z) - F z‖ + C * |t| * ‖F z‖ ∂kappa R.G := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (((int_delta hf.integrable ..).const_mul B).add (hf.integrable.norm.const_mul _))
        refine Eventually.of_forall fun z => ?_
        change ‖G i (s z) - G i z‖ ≤ _
        have e : G i (s z) - G i z =
            m i (s z) * (F (s z) - F z) + (m i (s z) - m i z) * F z := by dsimp [G]; ring
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (bm i _) (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_right (cm i t ht a b z) (norm_nonneg _)
      _ ≤ _ := by
        rw [integral_add ((int_delta hf.integrable ..).const_mul B)
            (hf.integrable.norm.const_mul _), integral_const_mul, integral_const_mul]
        refine (add_le_add_left (mul_le_mul_of_nonneg_left (am t a b ht) hB) _).trans_eq ?_
        ring
  have rg (i) : Regular (G i) := by
    refine ⟨(mc i).measurable.mul hf.measurable,
      hf.ae_cont.mono (fun _ hz => (mc i).continuousAt.mul hz), ?_, ?_⟩
    · obtain ⟨C,hC,cf⟩ := hf.bound
      refine ⟨B*C, by positivity, fun z => ?_⟩
      unfold G
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (bm i z) (cf z) (abs_nonneg _) hB
    · intro P
      obtain ⟨D,hD,d⟩ := modG P
      exact ⟨D,hD,d i⟩
  let g i := ofSig (G i) (rg i)
  have eg (i z) : g i z = m i z * f z := by
    change (rt z)⁻¹ * (m i z * f.sig z) = _
    rw [mul_left_comm, ← f.apply_eq]
  have gb (i) : |g i| ≤ B • |f| := by
    refine Age.le_iff.mpr fun z => ?_
    rw [abs_apply, eg, abs_mul]
    exact mul_le_mul_of_nonneg_right (bm i z) (abs_nonneg _)
  obtain ⟨C,hC⟩ := drum_bound R g ⟨_,gb⟩ (fun P => by
    obtain ⟨D,_,d⟩ := modG P
    exact ⟨D,fun i => by rw [sig_ofSig]; exact d i⟩)
  exact ⟨C, fun i => ⟨g i, eg i, hC i⟩⟩

private lemma stretch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : E → ℝ} {x} (ct : Cg x t) (pos : 0 < t x) :
    ∃ (L : NNReal) (d : E → ℝ), LipschitzWith L d ∧
      (∀ y, d y ∈ Set.Icc 0 (t x + 1)) ∧ ∀ᶠ y in 𝓝 x, d y = t y := by
  obtain ⟨K,V,hV,hK⟩ := ct.exists_lipschitzOnWith
  obtain ⟨u,lu,eq⟩ := hK.extend_real
  refine ⟨_,_, (lu.max (LipschitzWith.const 0)).min (LipschitzWith.const (t x + 1)),
    fun y => ⟨le_min (le_max_right ..) (by linarith), min_le_right ..⟩, ?_⟩
  filter_upwards [hV, ct.continuousAt (Icc_mem_nhds pos (lt_add_one _))] with y yV hy
  rw [← eq yV, max_eq_left hy.1, min_eq_left hy.2]

lemma clockwork : Timing R := by
  intro E _ _ t x ct pos
  obtain ⟨L,d,ld,bd,ed⟩ := stretch ct pos
  refine ⟨_, ed, fun f _ => ?_⟩
  let m p z := d (p,R.hue z)
  have cm (p) : Continuous (m p) :=
    ld.continuous.comp (continuous_const.prodMk R.continuous_hue)
  have bm (p z) : |m p z| ≤ t x + 1 := by
    rw [abs_of_nonneg (bd _).1]
    exact (bd _).2
  obtain ⟨C,ch⟩ := glaze R f m cm ⟨_,by linarith, bm⟩ (fun P => by
    obtain ⟨D,hD,mo⟩ := motion_hue R P
    refine ⟨L*D, by positivity, fun p r hr a b z => (ld.dist_le_mul ..).trans ?_⟩
    rw [Prod.dist_eq, show dist p p = 0 from dist_self _, max_eq_right dist_nonneg, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mo r hr a b z) L.coe_nonneg)
  refine ⟨max (t x + 1) C, le_max_of_le_left (by linarith), fun p u => ?_⟩
  obtain ⟨g,eg,hg⟩ := ch p
  refine ⟨fun z => m p ((R.shift u)⁻¹ * z), g.slide u,
    (cm p).comp (continuous_const.mul continuous_id), fun z => (bd _).1,
    fun z => le_max_of_le_left (bd _).2, fun _ hz => hz, fun z => ?_, ?_⟩
  · rw [slide_apply, eg, slide_apply, mul_left_comm]
  · rw [slide_norm]
    exact le_max_of_le_right hg

end OAI.NumberTheory.Langlands.BlochKato.SR
