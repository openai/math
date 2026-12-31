module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ball.Once
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.Stamp.Press
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.HighPass
import OAI.Analysis.AsymptoticField.Taylor
import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums
import OAI.Analysis.AsymptoticField.DescendJet


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.Tests.Stamp
open Analysis.AsymptoticField Set
open scoped FastCol FastNormed FastRealJet FastVJet
open FrameRegistration
open Lens
open Ball (kHeight kHeight_one)
variable [Scale] [p : Params]
variable {g : Hyper ℝ → ℝ}

/-! ## Moment prices -/

/-! ### Observation windows

Full window core sees the whole page; through the expensive bands
even the strong core suffices. -/

lemma core_left {t} (ht : t ∈ I) : SensingAperture.start + inset ≤ t.col := by
  exact (add_le_add le_rfl inset_small).trans
    (le_trans (by norm_num [SensingAperture.start]) (I_col ht).1)

section
variable [HarmonicTransfer.FarApart]

lemma core_full {t} (ht : t ∈ I) : t.col ≤ SensingAperture.full - inset := by
  have h : (HarmonicTransfer.TwoRegionControl.power 206)⁻¹ ≤ inset := by
    refine (col_lt inset_pos.le ?_).le
    rw [inset, rep_margin.col]
    trop
  rw [SensingAperture.full, sub_sub]
  refine (I_col ht).2.trans (sub_le_sub le_rfl ((add_le_add h le_rfl).trans ?_))
  exact (add_halves _).le

lemma soft_prefix {f : H} {D} (h : Thin f 1 D) (s : SensingAperture.Stops) (i : Bool) :
    BeaconRegistration.Soft (SensingAperture.win s i) f ((SensingAperture.win s i).rate * D) := by
  refine .of_primitive (BeaconRegistration.channel f) (fun t ht => ?_)
  rw [BeaconRegistration.fold_eq (h := f) (fun _ _ => rfl), ← MCad.ii_sub 0]
  exact um_sub (h _ (win_inside s i ht)) (h _ (win_inside s i (SensingAperture.win s i).left_mem))

variable [Dial] [Grid] [Spaced]

omit [HarmonicTransfer.FarApart] in
lemma core_strong [Cuts] [Cuts.OK] {s : SensingAperture.Stops} (hs : ti.col - margin.col ≤ s.strong)
    {d} (hd : roof (cell d) < ti - 8 * margin) {t} (ht : probe d t ≠ 0) :
    t.col ≤ s.strong - inset := by
  have h : t ≤ ti - margin - margin :=
    (there ht).2.trans (hd.le.trans (by linarith only [margin_pos]))
  have hm := moderate_ti.sub moderate_margin
  have lo := (moderate_I (probe_I ht)).col_le (hm.sub moderate_margin) h
  rw [hm.col_sub moderate_margin, moderate_ti.col_sub moderate_margin] at lo
  exact lo.trans (sub_le_sub hs (half_le_self (moderate_margin.col_nonneg margin_pos.le)))

variable [HarmCol]

/-- If this window sees the whole probe, charge that entry of the scan to the window. -/
lemma scan_window {f : H} {s i ε} (hw : BeaconRegistration.Soft (SensingAperture.win s i) f ε)
    (d) (hi : ∀ t, probe d t ≠ 0 → t.col ≤ s.stop i - inset) :
    ‖cget (scan f) d‖ ≤ Real.exp rate * ε :=
  (scan_price ..).trans <| mul_le_mul_of_nonneg_left
    (test_window hw ((taper_probe Spaced.price d).mono (by separate))
      (fun t _ ht => ⟨core_left (probe_I ht), hi t ht⟩))
    (Real.exp_nonneg _)

lemma scan_full {f : H} {s ε} (hw : BeaconRegistration.Soft (SensingAperture.win s true) f ε) (d) :
    ‖cget (scan f) d‖ ≤ Real.exp rate * ε :=
  scan_window hw d (fun _ ht => core_full (probe_I ht))

end

/-! ### Reading against the peak -/

/-- Charge any prefix to the peak height. -/
lemma low [HarmonicTransfer.FarApart] {t : Hyper ℝ} (ht : t ∈ Icc 0 1)
    {f : H} {D} (hD : 0 < D) (hf : ∀ s ∈ Ico 0 t, ‖f s‖ ≤ D * kHeight s) :
    MCad.IILe 0 t f D := by
  refine Ball.dust_maskK.iiLe_slow Hyper.slow_zero
    (Hyper.slow_one.of_le ht.1 ht.2) hD.le ?_
  rw [uIoo_of_le ht.1]
  exact fun s hs => hf s ⟨hs.1.le, hs.2⟩

abbrev OnTest (g : Hyper ℝ → ℝ) (f : H) (D : ℝ) :=
  ∀ t ∈ I, g t * ‖f t‖ ≤ D * kHeight t

section
variable [Dial] [Grid]

/-- The facts in common between free and weighted regimes. -/
structure Mode (g : Hyper ℝ → ℝ) : Prop where
  pos (t) : 0 < g t
  anti : Antitone g
  fee (d : Tag) : ∀ t ∈ band (cell d), g t ≤ Real.exp 2 * g (roof (cell d))

section
variable [Cuts] [Weight] [Weight.OK] [Tolls]

lemma modeG : Mode G where
  pos _ := zero_lt_one.trans_le (Weight.OK.lo _)
  anti := Weight.OK.anti
  fee d _ h := (Tolls.pay d _ h).trans (Tolls.bill d)

lemma cash (hg : g = 1 ∨ g = G) : Mode g := by
  rcases hg with rfl | rfl
  · refine ⟨fun _ => zero_lt_one, antitone_const, fun _ _ _ => ?_⟩
    change 1 ≤ _ * 1
    trop []
  · exact modeG

end

variable [Spaced] [HarmCol] [HarmonicTransfer.FarApart]

/-- Charge a reading at the weight at the roof of its cell;
all through the read, weight is at least that high. This charge
suffices even for writing back since weight varies little on the
write band. -/
lemma scan_band (hg : Mode g)
    {f} (hk : OnTest g f (stepFee 547)) (d) :
    g (roof (cell d)) * ‖cget (scan f) d‖ ≤ Real.exp rate * stepFee 547 := by
  have pos := hg.pos (roof (cell d))
  have raw := low (t := 1) ⟨zero_le_one, le_rfl⟩ (div_pos (Real.exp_pos (p.B 547)) pos)
    (f := probe d •ₜ f) (by
      intro t ht
      rw [MCad.overlay_apply]
      have high := kHeight_one t
      by_cases h : probe d t = 0
      · rw [h, zero_smul, norm_zero]; trop [pos, high]
      · trop [hk t (probe_I h), hg.anti (there h).2, pos, high, probe_le d t])
  have i := raw _ right_mem_uIcc
  rw [Hyper.col_zero, Hyper.col_one] at i
  trop [i, pos, scan_price f d]

end

/-!
## Moment cancellation gives the through-memory witness

The probes on each cell annihilate all polynomial moments (ordinary
degrees, as large as desired) of positive coordinates, if the scan
page is zero. Thus multiplying these coordinates by a slowly varying
operator and testing weakly (working in the test core) gives zero. The high-pass oracle then
upgrades this weak cancellation to witnesses.
-/

/-! ### Taylor operators -/

abbrev Op := FieldsAt →L[𝓡] FieldsAt
abbrev dirs := {x : 𝓡 | ‖x‖ ≤ Real.exp (-HP.rate)}

/-- Slowly varying operators for Taylor against a moment-free page. -/
structure Slow (A : 𝓡 → Op) : Prop where
  reg (x) : Regular (fun t => A t x)
  jet (x t) : JetBound dirs (fun t => A t x) t ‖x‖

namespace Slow
variable {A : 𝓡 → Op}

lemma restore [HarmonicTransfer.FarApart] [HarmCol] [Anchor] [Anchor.Afford] : Slow (R wide) where
  reg x := (regular_R wide).after (f := fun t => (t, x)) (RegularOn.id.prod (RegularOn.const _))
  jet x _ := jet_R _ (by
    intro u hu
    change ‖u‖ ≤ _
    exact le_trans hu (by trop [])) (JetBound.const x)

lemma mul (h : Slow A) {f : 𝓡 → 𝓡} (r : Regular f)
    (j : ∀ t, JetBound dirs f t 1) : Slow (fun t => f t • A t) :=
  ⟨fun _ => r.smul (h.reg _), fun _ _ => ((j _).smul (h.jet ..)).mono (one_mul _).le⟩

lemma linear (h : Slow A) (vs : List 𝓡) (s : 𝓡) :
    ∃ L : Op, ∀ x, cds univ vs (fun t => A t x) s = L x := by
  let l : FieldsAt →ₗ[𝓡] FieldsAt := {
    toFun x := cds univ vs (fun t => A t x) s
    map_add' x y := by
      simp only [map_add]
      exact (h.jet x s).reg.cdr.cds_add (h.jet y s).reg.cdr _
    map_smul' _ x := by
      simp only [map_smul]
      exact (h.jet x s).reg.cdr.cds_const_smul _ _
  }
  exact ⟨l.toContinuousLinearMap, fun _ => rfl⟩

abbrev ratio := Real.exp (HP.rate - rate)

/-- Taylor with linear coefficients, remainder priced by power of scale ratio. -/
lemma approx (h : Slow A) (s : 𝓡) (m : ℕ) :
    ∃ L : ℕ → Op, ∀ t, ‖t - s‖ ≤ Real.exp (-rate) → ∀ x,
      ‖A t x - ∑ k ∈ Finset.range m, (t - s) ^ k • L k x‖ ≤ ratio ^ m * ‖x‖ := by
  choose D e using fun k => h.linear (List.replicate k 1) s
  refine ⟨fun k => (k.factorial : 𝓡)⁻¹ • D k, fun t ht x => ?_⟩
  have hn (u) : JetBound (Metric.closedBall 0 (Real.exp HP.rate)⁻¹) (fun r => A r x) u ‖x‖ := by
    simpa only [dirs, Real.exp_neg, Metric.closedBall, dist_zero_right] using h.jet x u
  have b := (h.reg x).taylor_le uniqueDiffOn_univ m (x := s) (v := 1) (t := t - s)
    (fun _ _ => trivial) (fun _ _ => (hn _).bound_ones (Real.exp_pos _) m)
  simp only [smul_eq_mul, mul_one, add_sub_cancel, e] at b
  simp only [smul_apply, smul_smul, ← div_eq_mul_inv]
  refine b.trans ?_
  rw [mul_comm ‖x‖, ← mul_assoc, ← mul_pow]
  gcongr
  calc
    _ ≤ Real.exp (-rate) * Real.exp HP.rate := by gcongr
    _ = ratio := by rw [← Real.exp_add, neg_add_eq_sub]

end Slow

/-! ### By cells -/

section
variable [Dial] [Grid] [Spaced]
variable {f : H}

lemma mute {n} (hn : n < cells) {t} (ht : Hyper.Moderate t) :
    ‖mask n t‖ ≤ 1 ∧ (mask n t ≠ 0 → t ∈ zone n) := by
  obtain ⟨d, hd, e⟩ := moment hn 0 (zone_center hn)
  specialize e t ht
  simp only [pow_zero, one_mul] at e
  rw [e, ← hd]
  exact ⟨probe_le .., fun h => there h⟩

variable [HarmCol]

lemma silence (hf : scan f = 0) (d) :
    MCad.ii 0 1 (probe d •ₜ stripP f) = 0 := by
  have h := scan_inside f d
  rw [hf, cget_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (inv_ne_zero w_ne)

/-- Polynomials test to zero, by combining finitely many probes in this cell. -/
lemma replace (hf : scan f = 0) {n} (hn : n < cells) (L : ℕ → Op) (m : ℕ) :
    ∃ g : H, MCad.ii 0 1 g = 0 ∧
      ∀ t : Hyper ℝ, t.Moderate → g t = mask n t •
        ∑ k ∈ Finset.range m, (t.col - (center n).col) ^ k • L k (stripP f t) := by
  choose d _ move using fun k => moment hn k (zone_center hn)
  refine ⟨∑ k ∈ Finset.range m, w.col ^ k • (probe (d k) •ₜ
    MCad.postCLM (L k) (ILinear.clm _).ni (stripP f)), ?_, ?_⟩
  · rw [map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, probe_post, silence hf, map_zero, smul_zero]
  · intro t ht
    rw [← MCad.eval_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MCad.eval_apply, MCad.smul_apply, MCad.overlay_apply, MCad.postCLM_apply,
      smul_smul, ← move k t ht, mul_comm _ (mask n t), smul_smul]

variable [HarmonicTransfer.FarApart]

open Filter Topology in
/-- Taylor remainder tends to zero; cell scale is within the slow radius
by a sharp-norm factor strictly below one. -/
lemma cell_zero (hf : scan f = 0)
    {A : 𝓡 → Op} (ha : Slow A) {v : H}
    (hv : ∀ t ∈ I, v t = A t.col (stripP f t))
    {n} (hn : n < cells) :
    MCad.ii 0 1 (mask n •ₜ v) = 0 := by
  have lim : Tendsto (fun m : ℕ => Slow.ratio ^ m * ‖stripP f‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.exp_nonneg _) (show Slow.ratio < 1 by trop [])).mul_const ‖stripP f‖
  refine norm_le_zero_iff.mp (ge_of_tendsto lim (Eventually.of_forall (fun m => ?_)))
  obtain ⟨L, b⟩ := ha.approx (center n).col m
  obtain ⟨g, hg, e⟩ := replace hf hn L m
  rw [← sub_zero (MCad.ii 0 1 _), ← hg, ← map_sub]
  refine (MCad.norm_ii_le (M := Slow.ratio ^ m * ‖stripP f‖) ?_).trans_eq (by simp)
  intro t ht
  rw [MCad.sub_apply, MCad.overlay_apply, e t ht.1, ← smul_sub]
  have pos := pow_nonneg (Real.exp_nonneg (HP.rate - rate)) m
  by_cases hz : mask n t = 0
  · rw [hz, zero_smul, norm_zero]; exact mul_nonneg pos (norm_nonneg _)
  obtain ⟨small, h⟩ := mute hn ht.1
  rw [hv _ (Spaced.zone_I hn (h hz)), norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) small).trans ((b _ (zone_dist hn (h hz)) _).trans
    (mul_le_mul_of_nonneg_left (MCad.norm_apply_le ..) pos))

/-- Now partition the interval. Summing over cells is legitimate for
this integral: telescope via a polynomial-length sum of NI edge integrals. -/
lemma silence_global (hf : scan f = 0)
    {A : 𝓡 → Op} (ha : Slow A) {v : H}
    (hv : ∀ t ∈ I, v t = A t.col (stripP f t))
    (off : ∀ t ∉ testCore, v t = 0) :
    MCad.ii 0 1 v = 0 := by
  let z n := MCad.ii 0 1 (edge n •ₜ v)
  have ni : NearlyInternal z := by
    have g := ni_overlay.after (f := fun n => (edge n, v)) (ni_edge.prod (NearlyInternalOn.const _))
    exact (MCad.iLinear_ii 0 1).ni.after g
  have ends : z 0 - z cells = MCad.ii 0 1 v := by
    have e : (edge 0 •ₜ v) - (edge cells •ₜ v) = v :=
      MCad.ext fun t => by
        rw [MCad.sub_apply, MCad.overlay_apply, MCad.overlay_apply]
        by_cases h : t ∈ testCore
        · rw [(Spaced.partition h).1, (Spaced.partition h).2, one_smul, zero_smul, sub_zero]
        · rw [off _ h, smul_zero, smul_zero, sub_zero]
    exact (map_sub _ _ _).symm.trans (congrArg _ e)
  rw [← ends, ← neg_sub (z cells), neg_eq_zero, ← Hyper.sum_range_sub Spaced.poly
    (ni.mono (subset_univ _))]
  refine (Hyper.sum_congr Spaced.poly.card_range ?_).trans (Hyper.sum_zero Spaced.poly.card_range)
  intro n hn
  have e : mask n •ₜ v = (edge n •ₜ v) - (edge (n + 1) •ₜ v) :=
    MCad.ext fun _ => by simp [mask, sub_smul]
  have a := cell_zero hf ha hv (Hyper.mem_range.mp hn)
  rw [e, map_sub, sub_eq_zero] at a
  exact sub_eq_zero.mpr a.symm

end

/-! ### The normalized residual -/

section
variable [Dial] [Grid] [Spaced] [HarmCol] [Anchor] [Anchor.Afford]

abbrev η := cpowN (-p.B 548)
abbrev tiny := Real.exp (-p.B 511)

/-- Normalized residual. -/
def rest (y : H) := η • (y - write wide (scan y))

omit [Spaced] in
lemma rest_formula (y t) :
    cpowN (p.B 548) • resize (φ t • rest y t) =
      φ t • resize (y t) - φ t • resize (write wide (scan y) t) := by
  rw [rest, MCad.smul_apply, MCad.sub_apply, ← map_smul, smul_comm (cpowN _),
    η, cpowN_neg, smul_inv_smul₀ (cpowN_pos _).ne', map_smul, map_sub, smul_sub]

lemma scan_rest (y) : scan (rest y) = 0 := by
  rw [rest, Strings.Process.act_smul, Strings.Process.act_sub, scan_write (positive_scan y),
    sub_self, smul_zero]

lemma R_rest {y} (ha : Registry.Anchored y) {t} (ht : t ∈ I) :
    R wide t.col (rest y t) = rest y t := by
  rw [rest, MCad.smul_apply, MCad.sub_apply, map_smul, map_sub,
    restore_eq ha ht, restore_eq (anchored_write _) ht]

lemma rest_tiny [HarmonicTransfer.FarApart] (hg : Mode g)
    {y} (hk : OnTest g y (stepFee 547)) :
    OnTest g (rest y) tiny := by
  intro t ht
  rw [rest, MCad.smul_apply, MCad.sub_apply]
  have high := kHeight_one t
  by_cases h : dose t = 0
  · rw [write_zero _ _ h, sub_zero]
    trop [hk t ht, hg.pos t, high]
  · trop [hk t ht, hg.pos t, high, hg.fee _ _ (here h),
      write_spot wide (scan y) t,
      scan_band hg hk (spot t)]

end

/-! ### Partition of the normalized residual -/

namespace Split

/-- Apply a further cutoff to the normalized residual under the
insertion taper. -/
def piece (f : H) (v : CCad ℝ) := v •ₜ φ •ₜ f

lemma taper_phi [HarmonicTransfer.FarApart] : Taper HP.rate φ := taper_φ.mono (by separate)

variable {v : CCad ℝ}

lemma zero (f t) (h : v t = 0 ∨ φ t = 0) : piece f v t = 0 := by
  rw [piece, MCad.overlay_apply, MCad.overlay_apply]
  rcases h with h | h
  · rw [h, zero_smul]
  · rw [h, zero_smul, smul_zero]

/-- Everything the downstream argument needs to know about one piece,
apart from where specifically it's located. -/
structure Tail (g : Hyper ℝ → ℝ) (u : H) : Prop where
  pos (t) : 0 < g t
  anti : Antitone g
  off : ∀ t ∉ I, u t = 0
  small (t) : g t * ‖u t‖ ≤ tiny * kHeight t
  weak {w} (hw : Taper HP.rate w) : MCad.ii 0 1 (w •ₜ u) = 0

variable {u : H}

lemma Tail.holds [HarmonicTransfer.FarApart] (h : Tail g u) : Holds g u :=
  ⟨fun t => (h.small t).trans (by trop [kHeight_one t]), h.off⟩

/-- Upgrade to a witness if there's sufficient room. -/
lemma Tail.witness [HarmonicTransfer.FarApart] (h : Tail g u)
    {a b} (ha : HP.pad ≤ a) (hb : b ≤ 1)
    (off : ∀ t ∉ Ico a (b - HP.pad), u t = 0) :
    Witness a b g u := by
  refine HP.witness ⟨ha, hb, off, h.pos, ?_, fun _ hw => by rw [h.weak hw, norm_zero]⟩
  intro t ht s hs
  have pos := h.pos t
  rw [← le_div_iff₀' pos]
  refine (low ⟨hs.1.trans hs.2, ht.2.trans hb⟩ (div_pos (Real.exp_pos _) pos) ?_).ii_le
    right_mem_uIcc (Icc_subset_uIcc hs)
  intro r hr
  trop [h.small r, pos, h.anti hr.2.le, kHeight_one r]

/-- The pieces qualify. The weak test conclusion uses the silence
mechanism on the residual before the tapers. -/
lemma piece_tail [HarmonicTransfer.FarApart] [Dial] [Grid] [Spaced] [HarmCol] [Anchor] [Anchor.Afford]
    (hg : Mode g) {y} (ha : Registry.Anchored y) (hk : OnTest g y (stepFee 547))
    (hv : Taper HP.rate v) :
    Tail g (piece (rest y) v) := by
  have off : ∀ t ∉ I, piece (rest y) v t = 0 :=
    fun t ht => zero _ t (.inr (φ_off ht))
  refine ⟨hg.pos, hg.anti, off, ?_, ?_⟩
  · intro t
    by_cases h : t ∈ I
    · rw [piece, MCad.overlay_apply, MCad.overlay_apply]
      have hm := moderate_I h
      trop [hv.norm hm, taper_phi.norm hm, rest_tiny hg hk t h, hg.pos t, kHeight_one t]
    · rw [off t h, norm_zero, mul_zero]
      trop [kHeight_one t]
  · intro w hw
    obtain ⟨_, r, tr, j⟩ := hw.mul (hv.mul taper_phi)
    refine silence_global (scan_rest y) (Slow.restore.mul r j) ?_ ?_
    · intro t ht
      rw [← tr t (moderate_I ht), piece]
      simp only [MCad.overlay_apply, smul_apply, stripP_apply, R_P,
        R_rest ha ht, smul_assoc]
    · intro t ht
      rw [MCad.overlay_apply, zero _ t (.inr (not_not.mp (mt core_φ ht))), smul_zero]

/-! ### The masks -/

abbrev riseWidth : Hyper ℝ := 0.25 * margin
abbrev r := ramp foamStart riseWidth
abbrev dark := MCad.const (1 : 𝓡) - r

lemma rw_pos : 0 < riseWidth := mul_pos (by norm_num) margin_pos

lemma taper [HarmonicTransfer.FarApart] {a : Hyper ℝ} (ha : a.Moderate) :
    Taper HP.rate (ramp a riseWidth) := by
  refine taper_ramp ha ((Hyper.moderate_ofScientific ..).mul moderate_margin) ?_
  rw [(Hyper.moderate_ofScientific ..).col_mul moderate_margin,
    rep_margin.col, Hyper.col_ofScientific]
  trop [SensingAperture.gap_lower (x := 0.25) (by norm_num)]

lemma taper_r [HarmonicTransfer.FarApart] : Taper HP.rate r := taper (Hyper.moderate_ofScientific ..)
lemma taper_dark [HarmonicTransfer.FarApart] : Taper HP.rate dark :=
  SmoothTrace.sub
    ⟨fun _ => 1, RegularOn.const _, fun _ _ => MCad.const_apply ..,
      fun _ => (JetBound.const (1 : 𝓡)).mono norm_one.le⟩ taper_r

lemma r_done : foamStart + riseWidth ≤ darkEnd := by
  unfold foamStart riseWidth darkEnd
  linarith only [margin_tiny]

variable [Cuts]

abbrev late := ramp lateStart riseWidth
abbrev foam := r - late

section
variable [HarmonicTransfer.FarApart] [Cuts.OK]

lemma taper_late : Taper HP.rate late := by
  have m : lateStart.Moderate := by
    rw [lateStart, show (1 / 4 : Hyper ℝ) = 0.25 by norm_num]
    exact moderate_tb.add ((Hyper.moderate_ofScientific ..).mul moderate_margin)
  exact taper m

lemma taper_foam : Taper HP.rate foam := taper_r.sub taper_late

end

lemma dark_late [Cuts.OK] : darkEnd ≤ lateStart := by
  unfold darkEnd lateStart; linarith only [tb_lower, margin_pos]

lemma l_full : lateStart + riseWidth ≤ foamEnd - HP.pad := by
  unfold lateStart riseWidth foamEnd HP.pad; linarith only [margin_pos]

lemma off_late (f t) (ht : t ∉ Ico lateStart (lateEnd - HP.pad)) :
    piece f late t = 0 := by
  rcases le_or_gt t lateStart with h | h
  · exact zero f t (.inl (ramp_early h))
  · refine zero f t (.inr ?_)
    by_contra hn
    refine ht ⟨h.le, (active_φ hn).2.trans_le ?_⟩
    unfold lateEnd HP.pad fall
    linarith only [margin_pos]

lemma off_foam [Cuts.OK] (f t) (ht : t ∉ Ico foamStart (foamEnd - HP.pad)) :
    piece f foam t = 0 := by
  refine zero f t (.inl ?_)
  by_contra hn
  have h := active_ramps rw_pos rw_pos (r_done.trans dark_late) hn
  exact ht ⟨h.1.le, h.2.trans_le l_full⟩

lemma split (f t) :
    piece f dark t + piece f foam t + piece f late t = φ t • f t := by
  simp only [piece, dark, foam, MCad.overlay_apply, MCad.sub_apply,
    MCad.const_apply, ← add_smul, ← add_sub_assoc, sub_add_cancel, one_smul]

end Split

/-!
## Extraction estimates

* Charge against primitive by integration by parts, giving the
  extraction price.
* The **embedded** extraction on a weighted trial can be charged to
  gate height, using `scan_band` again.
* In observation, charge the embedded extraction to weak prices
  via the probes after resizing.
-/

variable [HarmonicTransfer.FarApart] [HarmCol] [Dial] [Grid] [Spaced]
variable [Cuts] [Weight] [Weight.OK] [Tolls]
variable [Anchor] [Anchor.Afford] [Beacon] [Beacon.Price] [Registry] [Score] [Registry.Law]
variable [Width] [Codec]

/-! ### Primitive price -/

/-- Charge against prefixes using the full window. -/
lemma primitive_bound {k : H} {D} (hk : MCad.IILe 0 1 k D) :
    ‖press.extract k‖ ≤ stepFee 548 * D := by
  rw [extract_eq]
  apply pack_le
  · have b := Ball.price_beat Hyper.slow_one.moderate (by rw [Hyper.col_one]; norm_num) hk
    rw [indicial_eq]
    have s : ‖(Beacon.beat k).sigma‖ ≤ ‖Beacon.beat k‖ :=
      le_trans (le_max_left ..) (le_trans (le_max_left ..) (le_max_right ..))
    exact s.trans (b.trans (by trop [hk.nonneg]))
  · rw [inspect_eq]
    have hi : left ∈ I := ⟨le_rfl, left_lt_right⟩
    let s : SensingAperture.Stops := ⟨SensingAperture.full,
      le_trans (by norm_num) ((I_col hi).1.trans
        ((core_full hi).trans (sub_le_self _ inset_pos.le))), le_rfl⟩
    have h := Ball.thin_of_iiLe Hyper.slow_one.moderate hk (t := 1) (by rw [Hyper.col_one])
    have j := Registry.Law.thin ⟨by norm_num, Age.C.good.one_lt_last.le⟩ h
    refine ColArray.norm_le_iff.mpr fun d => (scan_full (soft_prefix j s true) d).trans ?_
    have r : (SensingAperture.win s true).rate = Real.exp (4 / 5 * p.S 195) := rfl
    rw [r]
    trop [hk.nonneg]

lemma extract_norm : ‖press.extract‖ ≤ stepFee 548 :=
  press.extract.opNorm_le_bound (Real.exp_nonneg _)
    (fun _ => primitive_bound (MCad.IILe.of_slow Hyper.slow_zero Hyper.slow_one le_rfl))

variable [HarmColShift]

lemma priced : letI := press; Priced := by
  let := press
  exact ⟨recorder.ni, embedder.ni, supplier.ni, actuator.ni,
    extract_norm, embed_norm, offset_norm, beta_norm, extract_beta_id⟩

/-! ### Peak price -/

lemma meter : letI := press; Meter := by
  let := press
  refine ⟨fun _ _ => primitive_bound, ?_⟩
  intro k hk
  change ‖send k‖ ≤ stepFee 548
  rw [send_eq, inspect_eq]
  apply pack_le
  · rw [indicial_eq, Ball.beat_quiet hk.1]
    change ‖fee * 0‖ ≤ _
    rw [mul_zero, norm_zero]
    exact Real.exp_nonneg _
  · refine ColArray.norm_le_iff.mpr fun d => ?_
    rw [bill_apply]
    trop [scan_band modeG (f := Registry.y k) (fun _ => hk.pinnedG) d, norm_resize_le_one,
      (due_bound d).trans (Tolls.bill d), modeG.pos (roof (cell d))]

/-! ### Observation price -/

variable [HarmColRecovery] [Cuts.OK]

lemma marker : letI := press; Marker := by
  let := press
  constructor
  intro k s hs hw hb
  change ‖send k‖ ≤ _
  rw [send_eq, inspect_eq]
  apply pack_le
  · rw [indicial_eq]; trop [hb]
  refine ColArray.norm_le_iff.mpr fun d => ?_
  rw [bill_apply, scan_resize]
  rcases lt_or_ge (roof (cell d)) (ti - 8 * margin) with h | h
  · have q := scan_window (hw false) d (fun _ ht => core_strong hs h ht)
    simp only [SensingAperture.gain, Bool.false_eq_true, ↓reduceIte] at q
    trop [q, (due_bound d).trans (toll_budget d)]
  · have q := scan_full (hw true) d
    simp only [SensingAperture.gain, ↓reduceIte] at q
    trop [q, (due_bound d).trans (Tolls.bill d),
      modeG.pos (roof (cell d)), Weight.OK.late_le h]

/-! ## Insertion -/

open Split

lemma insertion : letI := press; Insertion := by
  let := press
  refine ⟨scalar, ?_⟩
  intro g k hg hk
  have h := fun {v} => piece_tail (cash hg) (Registry.Law.y_anchor k) hk (v := v)
  refine ⟨_, _, _, (h taper_dark).holds, (h taper_foam).holds, (h taper_late).holds,
    ?_, ?_, ?_, ?_⟩
  · intro t ht
    refine Split.zero _ t (.inl ?_)
    rw [dark, r, MCad.sub_apply, MCad.const_apply, ramp_late rw_pos (r_done.trans ht.le), sub_self]
  · refine (h taper_foam).witness ?_ ?_ (off_foam _)
    · unfold HP.pad foamStart; linarith only [margin_tiny]
    · unfold foamEnd; linarith only [Cuts.OK.b, margin_pos]
  · refine (h taper_late).witness ?_ ?_ (off_late _)
    · unfold HP.pad lateStart; linarith only [tb_lower, margin_pos]
    · unfold lateEnd; linarith only [margin_pos]
  · intro t
    change _ - (clamp k).2 t = _
    rw [Split.split, clamped, inspect_eq, rest_formula]

end StableCascade.Tests.Stamp

/-! ## The construction step -/

namespace StableCascade.Tests
open Analysis.AsymptoticField Stamp

public theorem instrumentStep [HarmCol] [HarmColShift] [HarmColRecovery] :
    WStep (HarmonicTransfer.FarApart Cuts.OK Weight.OK Width.Sized
      FrameRegistration.Beacon.Price FrameRegistration.Anchor.Afford FrameRegistration.Registry.Law)
      (Instrument Priced Launch Offer Meter Insertion : Marker) := by
  filter_upwards
  intros
  obtain ⟨_, _, _, ⟨_⟩, ⟨_⟩⟩ := engage
  exact ⟨press, priced, launch, offer, meter, insertion, marker⟩

end StableCascade.Tests

end

end OAI.MathematicalPhysics.NavierStokes
