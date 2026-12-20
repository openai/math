module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Density
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment

/-!
# Closedness and attainment for scalar flag degrees

Lower semicontinuity of the objective gap (including infinite values)
by integrating nonnegative cut gaps and applying Fatou. Thus `FClosed`
and attainment by the optimizer. Cut optimality at all levels.

Also concavity along general chords.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {L V : Type*} [RankLat L]

section

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [LE V]

/-- Closed hypograph on flags. -/
def FClosed (d : Deg L V) : Prop := IsClosed {p : F L × V | d.Adm p.1 ∧ p.2 ≤ d.fd p.1}

lemma FClosed.limit {d : Deg L V} (h : d.FClosed) {ι : Type*} {l : Filter ι} [l.NeBot]
    {X : ι → F L} {x} {B : ι → V} {b} (hx : Tendsto X l (𝓝 x)) (hb : Tendsto B l (𝓝 b))
    (he : ∀ᶠ i in l, d.Adm (X i) ∧ B i ≤ d.fd (X i)) :
    d.Adm x ∧ b ≤ d.fd x :=
  h.mem_of_tendsto (hx.prodMk_nhds hb) he

end

open scoped Classical

def cutCost (d : Deg L ℝ) (p : ℝ × L) : ℝ≥0∞ :=
  if d.Reg p.2 then ENNReal.ofReal (d.H p.1 - d.score p.1 p.2) else ∞

def gapCost (d : Deg L ℝ) (x : F L) : ℝ≥0∞ :=
  ∫⁻ t, cutCost d (t, cut x t)

variable {d : Deg L ℝ} {x y : F L}

namespace EGood

variable (h : d.EGood)
include h

lemma lower_cutCost : LowerSemicontinuous (cutCost d) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  by_cases hc : c = ∞
  · simp [hc]
  let f (p : ℝ × L) := (p.2, d.H p.1 + p.1 * len p.2 - c.toReal)
  have hf : Continuous f := continuous_snd.prodMk
    (((h.feasible.continuous_H.comp continuous_fst).add
      (continuous_fst.mul (by fun_prop))).sub continuous_const)
  have he : cutCost d ⁻¹' Iic c = f ⁻¹' {p | d.Reg p.1 ∧ p.2 ≤ d.deg p.1} := by
    ext p
    simp only [mem_preimage, mem_Iic, mem_ofPred, cutCost, f]
    split
    next hr =>
      rw [ENNReal.ofReal_le_iff_le_toReal hc, score, and_iff_right hr]
      constructor <;> intro hp <;> linarith
    next hr => simp [hc, hr]
  rw [he]
  exact h.closed.preimage hf

lemma measurableCutCost (x : F L) : Measurable (fun t => cutCost d (t, cut x t)) := by
  borelize (ℝ × L)
  have hf : StronglyMeasurable (fun t => (t, (cut x t : L))) :=
    continuous_id.stronglyMeasurable.prodMk (measurable_cut x)
  exact h.lower_cutCost.measurable.comp hf.measurable

lemma lower_gapCost : LowerSemicontinuous (gapCost d) := by
  intro x
  change LowerSemicontinuousAt (gapCost d) x
  rw [lowerSemicontinuousAt_iff_le_liminf]
  refine le_trans ?_ (lintegral_liminf_le h.measurableCutCost)
  apply lintegral_mono_ae
  have ha : ∀ᵐ t, ContinuousAt (cut x) t := (countable_cut x).measure_zero volume
  filter_upwards [ha] with t ht
  have hc : ContinuousAt (fun y => (t, cut y t)) x :=
    continuousAt_const.prodMk ((continuousAt_cut ht).comp (f := fun y => (y,t))
      (continuousAt_id.prodMk continuousAt_const))
  exact (LowerSemicontinuousAt.comp (f := cutCost d) (h.lower_cutCost _) hc).le_liminf

lemma gapCost_eq (hx : d.Adm x) : d.gapCost x = ENNReal.ofReal (d.s - d.obj x) := by
  rw [← h.integral_gap hx, ofReal_integral_eq_lintegral_ofReal
    (h.adm_iff_gap.mp hx).2 (hx.ae.mono fun _ ht => sub_nonneg.mpr (h.score_le_H _ ht))]
  apply lintegral_congr_ae
  filter_upwards [hx.ae] with t ht using ite_eq_left ht

lemma adm_iff_gapCost : d.Adm x ↔ d.gapCost x ≠ ∞ := by
  constructor
  · intro hx
    rw [h.gapCost_eq hx]
    exact ENNReal.ofReal_ne_top
  intro hfin
  have hae : ∀ᵐ t, d.Reg (cut x t) := by
    filter_upwards [ae_lt_top (h.measurableCutCost x) hfin] with t ht
    by_contra hn
    exact ht.ne (ite_eq_right hn)
  refine h.adm_iff_gap.mpr ⟨hae, (integrable_toReal_of_lintegral_ne_top
    (h.measurableCutCost x).aemeasurable hfin).congr ?_⟩
  filter_upwards [hae] with t ht
  rw [cutCost, ite_eq_left ht, ENNReal.toReal_ofReal (sub_nonneg.mpr (h.score_le_H _ ht))]

lemma fClosed : d.FClosed := by
  let g (p : F L × ℝ) := d.s - (p.2 - size p.1 ^ 2 / 2)
  have cg : Continuous g := by unfold g; fun_prop
  let f (p : F L × ℝ) := (p.1, ENNReal.ofReal (g p))
  have cf : Continuous f := continuous_fst.prodMk (ENNReal.continuous_ofReal.comp cg)
  have he : {p : F L × ℝ | d.Adm p.1 ∧ p.2 ≤ d.fd p.1} =
      g ⁻¹' Ici 0 ∩ f ⁻¹' {p | d.gapCost p.1 ≤ p.2} := by
    ext p
    change _ ∧ _ ↔ 0 ≤ g p ∧ d.gapCost p.1 ≤ ENNReal.ofReal (g p)
    constructor
    · rintro ⟨hp, hb⟩
      have hh : d.s - d.obj p.1 ≤ g p := by unfold g obj; linarith
      rw [h.gapCost_eq hp]
      exact ⟨le_trans (sub_nonneg.mpr (h.obj_le hp)) hh, ENNReal.ofReal_le_ofReal hh⟩
    · rintro ⟨hp, hb⟩
      have ha := h.adm_iff_gapCost.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
      rw [h.gapCost_eq ha, ENNReal.ofReal_le_ofReal_iff hp, obj] at hb
      unfold g at hb
      exact ⟨ha, by linarith⟩
  rw [FClosed, he]
  exact (isClosed_Ici.preimage cg).inter
    ((lowerSemicontinuous_iff_isClosed_epigraph.mp h.lower_gapCost).preimage cf)

lemma isOpt : d.IsOpt d.opt := by
  obtain ⟨x, hx, ht, hfd⟩ := h.exists_approx
  obtain ⟨ha, hb⟩ := h.fClosed.limit ht hfd (.of_forall fun n => ⟨h.adm (hx n), le_rfl⟩)
  apply h.isOpt_of_le ha
  rw [obj, h.size_sq_opt]
  linarith

lemma adm_opt : d.Adm d.opt := h.isOpt.adm

lemma fd_opt : d.fd d.opt = 2 * d.s := (h.isOpt_opt_iff.mp h.isOpt).2

lemma cut_opt (t) : cut d.opt t = d.hi t := by
  have hf : ∃ᶠ s in 𝓝[<] t, d.Opt s (cut d.opt s) := by
    intro he
    obtain ⟨a, hat, ha⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
    exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hat)).ne'
      (measure_mono_null ha (h.isOpt_iff_ae.mp h.isOpt))
  have ht : Tendsto (cut d.opt) (𝓝[<] t) (𝓝 (cut d.opt t)) :=
    ((isFil_cut _).left t).mono Iio_subset_Iic_self
  apply le_antisymm
  · exact le_of_tendsto_of_tendsto_of_frequently ht (h.full.hi_left t)
      (hf.mono fun _ hs => h.full.le_hi hs)
  · exact le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds ht
      ((hf.and_eventually self_mem_nhdsWithin).mono fun _ hs =>
        h.full.opt_le hs.1 (h.full.hi_opt t) hs.2)

lemma opt_cut (t) : d.Opt t (cut d.opt t) := by rw [h.cut_opt]; exact h.full.hi_opt _

lemma deg_cut (t) : d.deg (cut d.opt t) = pair d.opt (ind (cut d.opt t)) := by
  have he := (h.opt_cut t).2
  rw [score, h.H_cut] at he
  exact sub_left_inj.mp he

lemma cadd_bound (hx : d.Adm x) (hy : d.Adm y) :
    d.Adm (cadd x y) ∧ d.fd x + d.fd y ≤ d.fd (cadd x y) := by
  obtain ⟨u, hu, htu, hdu⟩ := h.approx hx
  obtain ⟨v, hv, htv, hdv⟩ := h.approx hy
  exact h.fClosed.limit (htu.cadd htv) (hdu.add hdv) (.of_forall fun n =>
    ⟨h.adm (h.finReg_cadd (hu n) (hv n)), h.le_fd_cadd (hu n) (hv n)⟩)

lemma chord_bound (hx : d.Adm x) (hy : d.Adm y) (t : I) :
    d.Adm (chord x y t) ∧
    (1 - (t : ℝ)) * d.fd x + t * d.fd y ≤ d.fd (chord x y t) := by
  rw [chord_eq_cadd]
  simpa [h.fd_dil (sub_nonneg.mpr t.2.2), h.fd_dil t.2.1] using
    h.cadd_bound (h.adm_dil hx (1 - (t:ℝ))) (h.adm_dil hy t)

lemma closed_superlevel (r : ℝ) : IsClosed {x | d.Adm x ∧ r ≤ d.fd x} :=
  h.fClosed.preimage (continuous_id.prodMk continuous_const)

lemma eventually_fd_lt {r} (hr : d.fd x < r) :
    ∀ᶠ y in 𝓝 x, d.Adm y → d.fd y < r := by
  filter_upwards [(h.closed_superlevel r).isOpen_compl.eventually_mem
    (show x ∉ {x | d.Adm x ∧ r ≤ d.fd x} from fun he => hr.not_ge he.2)] with y hy ha
  exact lt_of_not_ge fun he => hy ⟨ha, he⟩

lemma upper_fd : UpperSemicontinuous (fun x : {x | d.Adm x} => d.fd x.1) := by
  intro x r hr
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (h.eventually_fd_lt hr)] with y hy using hy y.2

lemma measurableSet_adm [MeasurableSpace (F L)] [OpensMeasurableSpace (F L)] :
    MeasurableSet {x | d.Adm x} := by
  simp_rw [h.adm_iff_gapCost]
  exact h.lower_gapCost.measurable (measurableSet_singleton ∞).compl

end EGood

end OAI.NumberTheory.BSD.RADCOM.Deg
