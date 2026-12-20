module

public import OAI.NumberTheory.BSD.C07.Pair.BandStable
public import OAI.NumberTheory.ShaFiniteness.Flags.Interval
public import OAI.NumberTheory.BSD.C04.RLim.Build
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Single-frequency fiber

Take boxes shrinking to log-frequency `t` **from the left** (so we can read
the image of a half-open frequency band exactly). Rescale length by dividing
by the log-frequency width, and take the metric ultralimit.

* `hs.Fiber t` — rank lattice of the fiber.
* `(hs.fiberRLim t).lim` — taking a sequence of cuts on the shrinking boxes.
* `hs.eval t` — restriction of a cut (constant sequence).
* `hs.fage t` — age filtration in the fiber.

Outside the band we take a non-prescribed sequence of boxes instead of shrinking
(only to have total definitions).
-/

@[expose] public section
noncomputable section

open Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

namespace OAI.NumberTheory.BSD
universe v

namespace Box
variable {B : Box} {t : ℝ}

theorem exists_leftZoom (B : Box) (t : ℝ) :
    ∃ Z : ℕ → Box,
      (∀ n, Z n ≤ B) ∧ (∀ n, (Z n).h = B.h) ∧
      (t ∈ B.band.Ioc →
        (∀ n, (Z n).band.hi = t) ∧ Tendsto (fun n => (Z n).band.lo) atTop (𝓝 t)) := by
  by_cases ht : t ∈ B.band.Ioc
  · obtain ⟨u, _, hu, h⟩ := exists_seq_strictMono_tendsto' ht.1
    exact ⟨fun n =>
      ⟨⟨u n, t, (hu n).2, (sub_le_sub ht.2 (hu n).1.le).trans B.band.short⟩, B.h, B.pos⟩,
      fun n => ⟨⟨(hu n).1.le, ht.2⟩, le_rfl⟩, fun _ => rfl, fun _ => ⟨fun _ => rfl, h⟩⟩
  · exact ⟨fun _ => B, fun _ => le_rfl, fun _ => rfl, fun h => (ht h).elim⟩

/-- Boxes shrinking to `t` from the left (for `t` in the band). -/
def leftZoom (B : Box) (t : ℝ) : ℕ → Box :=
  (exists_leftZoom B t).choose

theorem leftZoom_le (B : Box) (t : ℝ) (n : ℕ) : B.leftZoom t n ≤ B :=
  (exists_leftZoom B t).choose_spec.1 n

theorem leftZoom_h (B : Box) (t : ℝ) (n : ℕ) : (B.leftZoom t n).h = B.h :=
  (exists_leftZoom B t).choose_spec.2.1 n

theorem leftZoom_hi (ht : t ∈ B.band.Ioc) (n : ℕ) : (B.leftZoom t n).band.hi = t :=
  ((exists_leftZoom B t).choose_spec.2.2 ht).1 n

theorem tendsto_leftZoom (ht : t ∈ B.band.Ioc) :
    Tendsto (fun n => (B.leftZoom t n).band.lo) atTop (𝓝 t) :=
  ((exists_leftZoom B t).choose_spec.2.2 ht).2

theorem eventually_leftZoom_sub (ht : t ∈ B.band.Ioc) {I : Band} (hI : t ∈ I.Ioc) :
    ∀ᶠ n in atTop, (B.leftZoom t n).band ≤ I :=
  ((tendsto_leftZoom ht).eventually (lt_mem_nhds hI.1)).mono
    fun n hn => ⟨le_of_lt hn, (leftZoom_hi ht n).le.trans hI.2⟩

theorem eventually_leftZoom_apart (ht : t ∈ B.band.Ioc) {I : Band} (hI : t ∉ I.Ioc) :
    ∀ᶠ n in atTop, I.Apart (B.leftZoom t n).band := by
  rcases le_or_gt t I.lo with h | h
  · exact .of_forall fun n => .inr ((leftZoom_hi ht n).le.trans h)
  · have k : I.hi < t := not_le.mp fun h' => hI ⟨h, h'⟩
    exact ((tendsto_leftZoom ht).eventually (lt_mem_nhds k)).mono fun _ hn => .inl (le_of_lt hn)

end Box

namespace BoxLaw

def zoomUltra : Ultrafilter ℕ := Ultrafilter.of atTop

theorem zoomUltra_le : (zoomUltra : Filter ℕ) ≤ atTop :=
  Ultrafilter.of_le _

instance : UFree zoomUltra :=
  UFree.of_nat zoomUltra_le

variable {L : Type v} [RankLat L] {B b : Box} {slot : Box → L} (hs : BoxLaw B slot) (t : ℝ)

def zoomScale (B : Box) (t : ℝ) (n : ℕ) : ℝ := (B.leftZoom t n).band.ell⁻¹

theorem zoomScale_pos (n : ℕ) : 0 < zoomScale B t n :=
  inv_pos.mpr (B.leftZoom t n).band.ell_pos

include hs in
theorem zoom_len (n : ℕ) :
    zoomScale B t n * len (slot (B.leftZoom t n)) = total L / B.band.ell := by
  rw [zoomScale, hs.law (B.leftZoom_le t n), Box.m, Box.m, B.leftZoom_h]
  have := B.pos
  have := (B.leftZoom t n).band.ell_pos
  field_simp

def fiberTarget :
    RLim.Target.{0,v,v} zoomUltra (zoomScale B t) (fun n => Iic (slot (B.leftZoom t n))) :=
  (RLim.Params.rank (.of_forall fun n => (zoomScale_pos t n).le)
    ⟨total L / B.band.ell, eventually_map.mpr <| .of_forall fun n => (hs.zoom_len t n).le⟩).target

/-- Lattice fiber over a log-frequency. -/
def Fiber : Type v := (hs.fiberTarget t).K

instance : RankLat (hs.Fiber t) := (hs.fiberTarget t).lat

def fiberRLim : RLim zoomUltra (zoomScale B t) (fun n => Iic (slot (B.leftZoom t n))) (hs.Fiber t) :=
  (hs.fiberTarget t).r

theorem total_fiber : total (hs.Fiber t) = total L / B.band.ell :=
  tendsto_nhds_unique (hs.fiberRLim t).tendsto_top
    (tendsto_const_nhds.congr fun n => (hs.zoom_len t n).symm)

def zoomSeq (B : Box) (slot : Box → L) (t : ℝ) (x : L) (n : ℕ) : Iic (slot (B.leftZoom t n)) :=
  ⟨x ⊓ slot (B.leftZoom t n), inf_le_right⟩

@[simp] theorem coe_zoomSeq (x : L) (n : ℕ) :
    (zoomSeq B slot t x n : L) = x ⊓ slot (B.leftZoom t n) := rfl

/-- Evaluation (restriction) into the fiber. -/
def eval (x : L) : hs.Fiber t :=
  (hs.fiberRLim t).lim (zoomSeq B slot t x)

theorem tendsto_len_eval (x : L) :
    Tendsto (fun n => zoomScale B t n * len (x ⊓ slot (B.leftZoom t n))) zoomUltra
      (𝓝 (len (hs.eval t x))) :=
  (hs.fiberRLim t).tendsto_len (zoomSeq B slot t x)

@[gcongr]
theorem eval_mono : Monotone (hs.eval t) :=
  fun _ _ h => (hs.fiberRLim t).monotone fun _ => inf_le_inf_right _ h

@[simp] theorem eval_bot : hs.eval t ⊥ = ⊥ := by
  rw [eval, ← (hs.fiberRLim t).lim_bot]
  exact (hs.fiberRLim t).lim_congr (.of_forall fun _ => Subtype.ext (bot_inf_eq _))

@[simp] theorem eval_top : hs.eval t ⊤ = ⊤ := by
  rw [eval, ← (hs.fiberRLim t).lim_top]
  exact (hs.fiberRLim t).lim_congr (.of_forall fun _ => Subtype.ext (top_inf_eq _))

theorem eval_inf (x y : L) : hs.eval t (x ⊓ y) = hs.eval t x ⊓ hs.eval t y := by
  rw [eval, eval, eval, ← (hs.fiberRLim t).lim_inf]
  refine (hs.fiberRLim t).lim_congr (.of_forall fun n => Subtype.ext ?_)
  change x ⊓ y ⊓ _ = (x ⊓ _) ⊓ (y ⊓ _)
  rw [inf_inf_inf_comm x _ y, inf_idem]

theorem eval_sup {x y : L} (hx : BandStable B slot x) (hy : BandStable B slot y) :
    hs.eval t (x ⊔ y) = hs.eval t x ⊔ hs.eval t y := by
  rw [eval, eval, eval, ← (hs.fiberRLim t).lim_sup]
  exact (hs.fiberRLim t).lim_congr (.of_forall fun n =>
    Subtype.ext (hs.sup_inf_slot hx hy (B.leftZoom_le t n) (B.leftZoom_h t n)))

theorem eval_finset_inf {ι : Type*} (s : Finset ι) (f : ι → L) :
    hs.eval t (s.inf f) = s.inf (fun i => hs.eval t (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.inf_insert, Finset.inf_insert, eval_inf, ih]

theorem eval_finset_sup {ι : Type*} {s : Finset ι} {f : ι → L}
    (h : ∀ i ∈ s, BandStable B slot (f i)) :
    hs.eval t (s.sup f) = s.sup (fun i => hs.eval t (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sup_insert, Finset.sup_insert,
      hs.eval_sup t h.1 (BandStable.finset_sup h.2), ih h.2]

theorem eval_iInf {ι : Type*} [Finite ι] (f : ι → L) :
    hs.eval t (⨅ i, f i) = ⨅ i, hs.eval t (f i) := by
  cases nonempty_fintype ι
  simpa [Finset.inf_eq_iInf] using hs.eval_finset_inf t Finset.univ f

theorem eval_iSup {ι : Type*} [Finite ι] {f : ι → L}
    (h : ∀ i, BandStable B slot (f i)) :
    hs.eval t (⨆ i, f i) = ⨆ i, hs.eval t (f i) := by
  cases nonempty_fintype ι
  simpa [Finset.sup_eq_iSup] using hs.eval_finset_sup t (s := Finset.univ) (fun i _ => h i)

include hs in
theorem ageCut_inf_slot (hb : b ≤ B) (he : b.h = B.h) (u : ℝ) :
    ageCut B slot u ⊓ slot b = ageCut b slot u := by
  rcases le_or_gt u 0 with hu | hu
  · rw [ageCut_of_nonpos hu, bot_inf_eq, ageCut_of_nonpos hu]
  let c : Box := ⟨b.band, min b.h u, lt_min b.pos hu⟩
  have hc : c ≤ B := ⟨hb.1, (min_le_left ..).trans he.le⟩
  have hac : ageCut B slot c.h = ageCut B slot u := by
    rw [ageCut_of_le c.pos hc.2, ageCut, dite_eq_left hu]
    exact congrArg slot (Box.ext rfl (congrArg (min · u) he))
  rw [hs.slot_decomp_full hb he, ← hac, ← inf_assoc]
  exact (hs.slot_decomp hc).symm.trans (by rw [ageCut, dite_eq_left hu])

include hs in
theorem len_ageCut_inf_slot (hb : b ≤ B) (he : b.h = B.h) (u : ℝ) :
    len (ageCut B slot u ⊓ slot b) =
      len (slot b) * (min B.h (max u 0) / B.h) := by
  rcases le_or_gt u 0 with hu | hu
  · rw [ageCut_of_nonpos hu, bot_inf_eq, len_bot, max_eq_right hu,
      min_eq_right B.pos.le, zero_div, mul_zero]
  rw [hs.ageCut_inf_slot hb he, ageCut, dite_eq_left hu, hs.law, hs.law hb,
    Box.m, Box.m, Box.m, max_eq_left hu.le]
  · dsimp only
    rw [he]
    have := B.pos
    have := B.band.ell_pos
    field_simp
  · exact ⟨hb.1, (min_le_left ..).trans he.le⟩

/-- Age filtration in the fiber. -/
def fage : C07.Age (hs.Fiber t) where
  height := B.h
  pos := B.pos
  boxlet u := hs.eval t (ageCut B slot u)
  mono := (hs.eval_mono t).comp hs.ageCut_mono
  law u := by
    refine tendsto_nhds_unique (hs.tendsto_len_eval t (ageCut B slot u))
      (tendsto_const_nhds.congr fun n => ?_)
    simp only [hs.total_fiber, hs.len_ageCut_inf_slot (B.leftZoom_le t n) (B.leftZoom_h t n)]
    rw [← mul_assoc (zoomScale ..), hs.zoom_len]

@[simp] theorem fage_height : (hs.fage t).height = B.h := rfl

theorem eval_ageCut (u : ℝ) : hs.eval t (ageCut B slot u) = (hs.fage t).boxlet u := rfl

variable {t}

theorem eval_slot_of_notMem (ht : t ∈ B.band.Ioc) (hb : b ≤ B) (h : t ∉ b.band.Ioc) :
    hs.eval t (slot b) = ⊥ := by
  rw [eval, ← (hs.fiberRLim t).lim_bot]
  refine (hs.fiberRLim t).lim_congr (zoomUltra_le ?_)
  filter_upwards [Box.eventually_leftZoom_apart ht h] with n hn
  exact Subtype.ext (hs.apart hb (B.leftZoom_le t n) hn).eq_bot

theorem eval_slot_of_mem (hb : b ≤ B) (h : t ∈ b.band.Ioc) :
    hs.eval t (slot b) = (hs.fage t).boxlet b.h := by
  have ht := Band.Ioc_subset.mpr hb.1 h
  rw [← hs.eval_ageCut]
  refine (hs.fiberRLim t).lim_congr (zoomUltra_le ?_)
  filter_upwards [Box.eventually_leftZoom_sub ht h] with n hn
  apply Subtype.ext
  rw [coe_zoomSeq, coe_zoomSeq, hs.slot_decomp hb]
  have h₁ := hs.slot_le_freqCell_yes (B.leftZoom_le t n) hn.2
  have h₂ := hs.slot_le_freqCell_no (B.leftZoom_le t n) hn.1
  rw [inf_assoc, inf_eq_right.mpr h₂, inf_assoc, inf_eq_right.mpr h₁]

open MeasureTheory

variable {x y : L}

include hs in
theorem freqCDF_ac (x : L) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (freqCDF B slot x) a b := by
  exact (hs.freqCDF_lipschitz x).lipschitzOnWith.absolutelyContinuousOnInterval

/-- Differentiation in the band coordinate recovers the length in the fiber. -/
theorem ae_deriv_freqCDF (hx : BandStable B slot x) :
    deriv (freqCDF B slot x) =ᵐ[volume.restrict B.band.Ioc] fun t => len (hs.eval t x) := by
  have hm : MeasurableSet B.band.Ioc := measurableSet_Ioc
  filter_upwards [ae_restrict_mem hm,
    ae_restrict_of_ae (hs.freqCDF_lipschitz x).ae_differentiableAt_real] with t ht hd
  refine tendsto_nhds_unique ?_ (hs.tendsto_len_eval t x)
  refine Tendsto.mono_left ?_ zoomUltra_le
  have ht' : Tendsto (fun n => (B.leftZoom t n).band.lo) atTop (𝓝[≠] t) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨Box.tendsto_leftZoom ht, .of_forall fun n =>
        ((B.leftZoom t n).band.lt.trans_eq (Box.leftZoom_hi ht n)).ne⟩
  refine ((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).comp ht').congr fun n => ?_
  have he := hs.freqCDF_sub_band hx (B.leftZoom_le t n) (B.leftZoom_h t n)
  rw [Box.leftZoom_hi ht] at he
  rw [Function.comp_apply, slope_comm, slope_def_field, he, zoomScale, Band.ell, Box.leftZoom_hi ht,
    div_eq_inv_mul]

theorem integrable_len_eval (hx : BandStable B slot x) :
    Integrable (fun t => len (hs.eval t x)) (volume.restrict B.band.Ioc) :=
  (hs.freqCDF_ac x B.band.lo B.band.hi).intervalIntegrable_deriv.1.congr
    (hs.ae_deriv_freqCDF hx)

theorem integral_len_eval (hx : BandStable B slot x) :
    ∫ t in B.band.Ioc, len (hs.eval t x) = len x := by
  rw [← integral_congr_ae (hs.ae_deriv_freqCDF hx), Band.Ioc,
    ← intervalIntegral.integral_of_le B.band.lt.le,
    (hs.freqCDF_ac ..).integral_deriv_eq_sub, freqCDF_lo, freqCDF_hi, sub_zero]

theorem integral_gap_eval (hx : BandStable B slot x) (hy : BandStable B slot y) :
    ∫ t in B.band.Ioc, gap (hs.eval t x) (hs.eval t y) = gap x y := by
  simp_rw [gap_eq, ← eval_inf]
  rw [integral_sub (hs.integrable_len_eval hx) (hs.integrable_len_eval (hx.inf hs hy)),
    hs.integral_len_eval hx, hs.integral_len_eval (hx.inf hs hy)]

theorem le_of_ae_eval (hx : BandStable B slot x) (hy : BandStable B slot y)
    (h : ∀ᵐ t ∂volume.restrict B.band.Ioc, hs.eval t x ≤ hs.eval t y) :
    x ≤ y := by
  rw [← gap_eq_zero, ← hs.integral_gap_eval hx hy]
  exact (integral_congr_ae (h.mono fun t ht => gap_of_le ht)).trans (integral_zero _ _)

theorem eq_of_ae_eval (hx : BandStable B slot x) (hy : BandStable B slot y)
    (h : ∀ᵐ t ∂volume.restrict B.band.Ioc, hs.eval t x = hs.eval t y) :
    x = y :=
  le_antisymm (hs.le_of_ae_eval hx hy (h.mono fun _ e => e.le))
    (hs.le_of_ae_eval hy hx (h.mono fun _ e => e.ge))

theorem integrable_gap_eval (hx : BandStable B slot x) (hy : BandStable B slot y) :
    Integrable (fun t => gap (hs.eval t x) (hs.eval t y)) (volume.restrict B.band.Ioc) := by
  simp_rw [gap_eq, ← eval_inf]
  exact (hs.integrable_len_eval hx).sub (hs.integrable_len_eval (hx.inf hs hy))

theorem integrable_dist_eval (hx : BandStable B slot x) (hy : BandStable B slot y) :
    Integrable (fun t => dist (hs.eval t x) (hs.eval t y)) (volume.restrict B.band.Ioc) := by
  simp_rw [dist_eq_d1, d1_eq]
  exact (hs.integrable_gap_eval hx hy).add (hs.integrable_gap_eval hy hx)

theorem integral_dist_eval (hx : BandStable B slot x) (hy : BandStable B slot y) :
    ∫ t in B.band.Ioc, dist (hs.eval t x) (hs.eval t y) = dist x y := by
  simp_rw [dist_eq_d1, d1_eq]
  rw [integral_add (hs.integrable_gap_eval hx hy) (hs.integrable_gap_eval hy hx),
    hs.integral_gap_eval hx hy, hs.integral_gap_eval hy hx]

theorem exists_subseq_eval {f : ℕ → L} (hf : ∀ n, BandStable B slot (f n))
    (hx : BandStable B slot x) (h : Tendsto f atTop (𝓝 x)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧
      ∀ᵐ t ∂volume.restrict B.band.Ioc,
        Tendsto (fun n => hs.eval t (f (m n))) atTop (𝓝 (hs.eval t x)) := by
  suffices TendstoInMeasure (volume.restrict B.band.Ioc)
      (fun n t => dist (hs.eval t (f n)) (hs.eval t x)) atTop 0 by
    obtain ⟨m, hm, hm'⟩ := this.exists_seq_tendsto_ae
    exact ⟨m, hm, hm'.mono fun t ht => tendsto_iff_dist_tendsto_zero.mpr ht⟩
  apply tendstoInMeasure_of_tendsto_eLpNorm (g := 0) (p := 1) one_ne_zero
  rw [← ENNReal.ofReal_zero]
  refine (ENNReal.tendsto_ofReal (tendsto_iff_dist_tendsto_zero.mp h)).congr fun n => ?_
  rw [sub_zero, eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm (hs.integrable_dist_eval (hf n) hx)]
  simp only [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, hs.integral_dist_eval (hf n) hx]
  exact (hs.integrable_dist_eval (hf n) hx).aestronglyMeasurable

theorem isClosed_eval {s : ∀ t, Set (hs.Fiber t)} (h : ∀ t, IsClosed (s t)) :
    IsClosed {x | BandStable B slot x ∧
      ∀ᵐ t ∂volume.restrict B.band.Ioc, hs.eval t x ∈ s t} := by
  apply IsSeqClosed.isClosed
  intro f x hf hlim
  have hf₁ n : BandStable B slot (f n) := (hf n).1
  have hf₂ : ∀ᵐ t ∂volume.restrict B.band.Ioc, ∀ n, hs.eval t (f n) ∈ s t :=
    ae_all_iff.mpr fun n => (hf n).2
  have hx : BandStable B slot x :=
    isClosed_bandStable.mem_of_tendsto hlim (.of_forall hf₁)
  obtain ⟨m, _, hm⟩ := hs.exists_subseq_eval hf₁ hx hlim
  exact ⟨hx, (hm.and hf₂).mono fun t ht =>
    (h t).mem_of_tendsto ht.1 (.of_forall fun n => ht.2 (m n))⟩

variable {ι : Type*}

/-- The exceptional set may depend on the family (but no countability assumption). -/
theorem ae_eval_iSup {f : ι → L} (h : ∀ i, BandStable B slot (f i)) :
    ∀ᵐ t ∂volume.restrict B.band.Ioc, hs.eval t (⨆ i, f i) = ⨆ i, hs.eval t (f i) := by
  classical
  suffices ∀ᵐ t ∂volume.restrict B.band.Ioc, hs.eval t (⨆ i, f i) ≤ ⨆ i, hs.eval t (f i) from
    this.mono fun t ht => le_antisymm ht (iSup_le fun i => hs.eval_mono t (le_iSup f i))
  have ha : (⨆ i, f i) = ⨆ s : Finset ι, s.sup f :=
    le_antisymm (iSup_le fun i => le_iSup_of_le ({i} : Finset ι) (by simp))
      (iSup_le fun s => Finset.sup_le fun i _ => le_iSup f i)
  rw [ha]
  refine ((hs.isClosed_eval (s := fun t => Iic (⨆ i, hs.eval t (f i)))
    (fun _ => isClosed_Iic)).mem_of_tendsto
    (tendsto_atTop_iSup (fun _ _ => Finset.sup_mono)) (.of_forall fun s => ?_)).2
  refine ⟨BandStable.finset_sup fun i _ => h i, .of_forall fun t => ?_⟩
  rw [hs.eval_finset_sup t (fun i _ => h i)]
  exact Finset.sup_le fun i _ => le_iSup (fun i => hs.eval t (f i)) i

end BoxLaw
end OAI.NumberTheory.BSD
