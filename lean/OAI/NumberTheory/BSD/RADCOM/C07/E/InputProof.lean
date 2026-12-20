module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Input
public import OAI.NumberTheory.BSD.RADCOM.ST.Services
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Local
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
import OAI.NumberTheory.BSD.RADCOM.C07.E.Hermite
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Dense
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cost
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Sum
import OAI.NumberTheory.BSD.RADCOM.ST.Germ
import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts
import OAI.NumberTheory.BSD.RADCOM.ST.Vague

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open MeasureTheory Filter Topology Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Rotation

variable {B : EvalBase} {G : QGroup} {R : Rotation B G}


lemma Haar.mass_band (h : R.Haar) (a b : ℝ) :
    ∃ C, ∀ᶠ n in atTop,
      ∑ p ∈ B.bandPrimes n a b, pWeight p ≤ C := by
  let K : Set (Z G) := Z.t ⁻¹' Set.Icc a b
  have hK : IsCompact K := Z.isProperMap_t.isCompact_preimage isCompact_Icc
  obtain ⟨c, hc, hfin⟩ := exists_between (hK.measure_lt_top (μ := kappa G))
  refine ⟨c.toReal, ?_⟩
  filter_upwards [VagueTendsto.compact_upper h hK hc] with n hn
  rw [window, Measure.map_apply (R.measurable_θ _) hK.measurableSet] at hn
  change B.β (B.band n a b) < c at hn
  rw [B.β_band, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (pWeight_pos _).le)] at hn
  exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hn.le


lemma Germ.tendsto_zero_of_log_bound (g : R.Germ) (h : R.Haar)
    {obs : B.Site → ℝ} (hn : ∀ x, 0 ≤ obs x)
    (hi : ∀ p, Integrable (fun ω => obs ⟨p, ω⟩) (B.μ p))
    {K : ℝ} (hb : ∀ p, ∫ ω, obs ⟨p, ω⟩ ∂B.μ p ≤ K / logPrime p) :
    Tendsto (fun i => obs i.2) g.u.toFilter (𝓝 0) := by
  obtain ⟨a, ha⟩ := exists_lt g.z.t
  obtain ⟨b, hb'⟩ := exists_gt g.z.t
  obtain ⟨C, hC⟩ := h.mass_band a b
  have hband n : IntegrableOn obs (B.band n a b) B.β :=
    B.integrableOn_band fun p _ => hi p
  refine g.tendsto_zero (a := a) (b := b) ⟨ha, hb'⟩ (.of_forall hband) ?_
  simp only [abs_of_nonneg (hn _)]
  refine Tendsto.mono_left ?_ g.U_le
  have t : Tendsto (fun n => C * (|K| / (n+a))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ a tendsto_id) (a := |K|)).const_mul C
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg hn) ?_ t
  filter_upwards [hC, eventually_gt_atTop (-a)] with n hn' hn''
  have hp : 0 < n+a := by linarith only [hn'']
  rw [B.integral_band (hband n)]

  apply le_trans _ (mul_le_mul_of_nonneg_right hn' (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p hmem => mul_le_mul_of_nonneg_left ((hb p).trans ?_) (pWeight_pos _).le
  have hl := ((B.mem_bandPrimes).mp hmem).1
  gcongr
  · exact le_abs_self K
  · linarith only [hl]

end Rotation

namespace PhaseRF

variable [EvalTheory] {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  {F : PhaseRF W S G}

lemma integrable_len (p : S) (X : W.C.Cut) :
    Integrable (fun ω => ω.len X) (W.place p.val).law :=
  ((W.place p.val).continuous_len X).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma integrable_shortfall (p : S) (w d : ℝ) (B : Box) :
    Integrable (fun ω => F.shortfall p ω w d B) ((W.evalBase S).μ p) :=
  (integrable_len p _).sub (integrable_len p _)

namespace Valid

variable [SlotTheory] (h : F.Valid)
include h


lemma integral_shortfall (p : S) {w : ℝ} {B : Box} (hw : B.mass ≤ w)
    {d} (hd : 0 ≤ d) :
    ∫ ω, F.shortfall p ω w d B ∂(W.evalBase S).μ p =
      (W.place p.val).defect d (F.fam.eval B w) := by
  have he : len (W.η.arr (F.fam.eval B w)) = F.fam.ρ * B.mass := by
    change len (W.η.arr _).im = _
    rw [(h.rf.maxEval.eval_epi hw).im, W.η.tgt_arr, (h.rf.valid.eval ..).2]
    exact h.rf.rank_S ..
  let v := W.place p.val
  have hl := v.local_red hd (F.fam.S B w)
  have hi : (F.eva p w d B).im ≤ (v.red d (F.fam.S B w)).full :=
    ((F.eva p w d B).im_le_full.trans (by rw [(h.eva_on ..).2]))
  simp only [shortfall, h.len_LS _ _ hd]
  change ∫ ω : v.Ev, _ ∂v.law = v.defect _ _
  rw [integral_sub (integrable_const _) (integrable_len p _), integral_const,
    probReal_univ, one_smul, v.integral_len hl hi, Coh.Place.defect, he,
    show v.weight = _ from W.place_weight _, div_one, one_mul]


variable {R : Rotation (W.evalBase S) G}

/-- Fixed box: shortfall vanishes on the scaled germ. -/
lemma tendsto_shortfall (g : R.Germ) {w : ℝ} {B : Box} (hw : B.mass ≤ w)
    {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun i => F.shortfall i.2.1 i.2.2 w (b * pWeight i.2.1.val) B /
      pWeight i.2.1.val) g.u.toFilter (𝓝 0) := by
  apply g.tendsto_zero_fixed (obs := fun x =>
    F.shortfall x.1 x.2 w (b * pWeight x.1.val) B / pWeight x.1.val)
  apply (W.evalBase S).integrable
  · intro p
    exact (integrable_shortfall (F := F) p w (b * pWeight p.val) B).div_const (pWeight p.val)
  refine summable_of_sum_le (c := W.loss (F.fam.eval B w))
    (fun p => mul_nonneg (pWeight_pos _).le (integral_nonneg fun _ => norm_nonneg _)) fun s => ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_))
    (Coh.sum_defect_le s (fun p => W.place p.val) (fun p => b * pWeight p.val)
      (fun _ _ _ _ hn => W.coprime (fun e => hn (Subtype.ext (Option.some.inj e))))
      (fun _ _ => mul_nonneg hb (pWeight_pos _).le)
      (h.rf.valid.eval ..).2 (h.rf.bundle_S ..))
  intro p _
  have hd := mul_nonneg hb (pWeight_pos p.val).le
  simp only [Real.norm_of_nonneg (div_nonneg (h.shortfall_nonneg _ _ hd B) (pWeight_pos p.val).le)]
  rw [integral_div, mul_div_cancel₀ _ (pWeight_pos _).ne', h.integral_shortfall p hw hd]

/-- Translated-down box: even a crude loss bound suffices. -/
lemma tendsto_shortfall_low (g : R.Germ) (hR : R.Haar)
    {w : ℝ} {B : Box} (hw : B.mass ≤ w) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun i => F.shortfall i.2.1 i.2.2 w (b * pWeight i.2.1.val)
      (B.translate (-logPrime i.2.1.val)) / pWeight i.2.1.val) g.u.toFilter (𝓝 0) := by
  obtain ⟨K, hK⟩ := h.rf.bound
  apply g.tendsto_zero_of_log_bound hR
    (obs := fun x => F.shortfall x.1 x.2 w (b * pWeight x.1.val)
      (B.translate (-logPrime x.1.val)) / pWeight x.1.val)
    (K := F.fam.ρ * B.vol * (w + K * B.allowance))
  · intro x
    exact div_nonneg (h.shortfall_nonneg _ _ (mul_nonneg hb (pWeight_pos _).le) _) (pWeight_pos _).le
  · intro p
    exact (integrable_shortfall (F := F) p w (b * pWeight p.val)
      (B.translate (-logPrime p.val))).div_const (pWeight p.val)
  · intro p
    have hd := mul_nonneg hb (pWeight_pos p.val).le
    have hw' := (B.mass_translate (-logPrime p.val)).trans_le hw
    dsimp only
    rw [integral_div, h.integral_shortfall p hw' hd]
    apply (div_le_iff₀ (pWeight_pos _)).mpr
    apply le_trans ((W.place p.val).defect_le_loss hd (h.rf.valid.eval ..).2 (h.rf.bundle_S ..))

    rw [← h.rf.defect_eq_loss (h.rf.maxEval.eval_epi hw')]
    apply le_trans (h.rf.defect_le ..)
    apply le_trans (hK ..)
    rw [Box.vol_translate, Real.exp_neg, exp_logPrime, Box.allowance_translate,
      pWeight, ← mul_div_assoc _ (logPrime _), div_mul_cancel₀ _ (logPrime_pos _).ne']
    exact le_of_eq (by ring)

end Valid


/-! ## Fusion -/

namespace Prefull

variable {R : Rotation (W.evalBase S) G}

lemma fusion_iff (g : R.Germ) (w : ℝ) (P Q D : Profile G) (B b : ℝ) :
    (F.kernel w).Fusion R.rotor g P Q D B b ↔
      Tendsto (fun i => F.twoGap i.2.1 i.2.2 w
          (B * pWeight i.2.1.val) (b * pWeight i.2.1.val)
          P (Q.rt (g.z⁻¹ * Z.tau (-i.1))) D (D.rt (g.z⁻¹ * Z.tau (-i.1))) /
          pWeight i.2.1.val)
        g.u.toFilter (𝓝 0) :=
  .rfl

lemma tendsto_shift_dist (g : R.Germ) (Q : Profile G) :
    Tendsto (fun i => dist (Q.rt (g.z⁻¹ * Z.tau (-i.1))) (Q.rt (R.α i.2)⁻¹))
      g.u.toFilter (𝓝 0) := by
  have hc : Continuous (fun z => Q.rt z⁻¹) := Profile.continuous_rt continuous_const
    continuous_id'.inv
  have ht := (tendsto_const_nhds (x := Q.rt g.z⁻¹)).dist ((hc.tendsto g.z).comp g.tendsto)
  rw [dist_self] at ht
  refine ht.congr fun i => ?_
  have e : (R.α i.2)⁻¹ = (R.θ i.1 i.2)⁻¹ * Z.tau (-i.1) := by
    apply Z.ext <;> simp
    ring
  rw [e, ← Profile.rt_rt, ← Profile.rt_rt, Profile.dist_rt]
  rfl


variable [KernelTheory] (h : F.Prefull R)
include h

lemma fusion_of_nonpos (g : R.Germ) (w : ℝ) (hw : w ≤ 0)
    (P Q D : Profile G) {B} (hB : 0 ≤ B) (b) :
    (F.kernel w).Fusion R.rotor g P Q D B b := by
  rw [fusion_iff]
  refine tendsto_const_nhds.congr fun i => ?_
  rw [h.toValid.twoGap_zero _ _ (mul_nonneg hB (pWeight_pos _).le) hw, zero_div]

variable [LocalTheory] [W.TorComplete] [SlotTheory]

lemma fusion (g : R.Germ) (w : ℝ) (I : Band) {U : Set (Z G)} (hU : MeasurableSet U)
    {a t r B b : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hb : 0 ≤ b) (hB : b ≤ B) (hD : I.nuHi * (a + t) ≤ B)
    (hd : r + b / I.nuLo ≤ a + t)
    (hw : (I.box r).mass ≤ w) :
    (F.kernel w).Fusion R.rotor g (slice I U a) (slice I U t) (slice I U r) B b := by
  rw [fusion_iff]
  have hi := h.toValid.tendsto_shortfall g hw hb
  have lo := h.toValid.tendsto_shortfall_low g h.rotation_haar hw hb
  have e1 := ((tendsto_shift_dist g (slice I U t)).const_mul F.fam.ρ).const_mul B
  have e2 := ((tendsto_shift_dist g (slice I U r)).const_mul F.fam.ρ).const_mul b
  have tnd := e1.add ((hi.add lo).add e2)
  simp only [mul_zero, add_zero] at tnd
  refine squeeze_zero ?_ ?_ tnd

  · intro i
    exact div_nonneg (h.toValid.twoGap_nonneg _ _
      (mul_nonneg (hb.trans hB) (pWeight_pos _).le) ..) (pWeight_pos _).le
  · rintro ⟨n, p, ω⟩
    dsimp only
    have hp := pWeight_pos p.val
    rw [div_le_iff₀ hp, add_mul, add_mul, ← add_div, div_mul_cancel₀ _ hp.ne',
      mul_right_comm B _ (pWeight p.val), mul_right_comm b _ (pWeight p.val)]
    exact (h.twoGap_le ω w (mul_nonneg (hb.trans hB) hp.le)
      (mul_nonneg hb hp.le) _ _ _ _ _ _).trans (add_le_add le_rfl (add_le_add
        (h.toSeeded.hermite ω w I hU ha ht hr hb hB hD hd hw) le_rfl))


lemma interpolation (w : ℝ) : (F.kernel w).Interpolation R.rotor := by
  intro g M hM
  rcases le_or_gt w 0 with hw | hw
  · refine ⟨1, zero_lt_one, ?_⟩
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb hB _ _
    exact h.fusion_of_nonpos g w hw _ _ _ (hb.le.trans hB) _
  refine ⟨min 0.54 (w / M), by positivity, ?_⟩
  intro l u hlu hlen U hU hs a t r B b ha ht hr hb hB hD hd
  let I : Band := ⟨l, u, hlu, hlen.le.trans (min_le_left ..)⟩
  have hi : U ⊆ I.strip := fun _ hz => hs _ hz
  rw [← slice_eq_step I hU hi, ← slice_eq_step I hU hi, ← slice_eq_step I hU hi]
  apply h.fusion g w I hU ha.1 ht.1 hr.1 hb.le hB hD hd
  rw [Box.mass, I.h_box_of_nonneg hr.1]
  exact (mul_le_mul_of_nonneg_right hr.2 I.ell_pos.le).trans
    ((le_div_iff₀' hM).mp (hlen.le.trans (min_le_right ..)))


lemma supply [ST.UpgradeService] (w : ℝ) : (F.kernel w).Input R.rotor where
  neutral := h.rf.neutral_T w
  width_nonneg := le_max_right ..
  ρ_pos := h.ρ_pos
  rank := h.rf.rank_T w
  visible := h.st.visible w
  ker_sup := h.toValid.k.ker_sup w
  len_ker P := by
    change len (F.ker w P) = F.fam.ρ * max (max w 0 - P.mass) 0
    rw [h.interpolates, ← max_sub_sub_right, max_assoc,
      max_eq_right (sub_nonpos.mpr P.mass_nonneg)]
  interpolation := h.interpolation w
  cheap := h.st.low w
  dense := h.st.dense.mono (fun _ hP =>
    ⟨hP.lsc, h.toValid.k.reg_ker hP.regular _⟩)
  focus hw z ε hε := by
    have pos : 0 < w := (lt_max_iff.mp hw).resolve_right (lt_irrefl 0)
    obtain ⟨P, hP, thin, plus, bd⟩ := h.st.focus pos z hε
    have hr := h.toValid.k.reg_ker hP.regular w
    refine ⟨P, hP.lsc, thin, plus, hr, ?_⟩
    rw [h.toValid.k.h_eq hr, EReal.coe_le_coe_iff, div_le_iff₀' h.ρ_pos] at bd
    rw [kernel_width, max_eq_left pos.le]
    exact bd

end Prefull


public theorem inputThm [KernelTheory] [LocalTheory] [SlotTheory] [ST.UpgradeService] :
    InputThm where
  input h := h.supply

end PhaseRF
end OAI.NumberTheory.BSD.RADCOM
