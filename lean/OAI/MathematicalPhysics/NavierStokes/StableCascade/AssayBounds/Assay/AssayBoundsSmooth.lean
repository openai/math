module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AssayBounds.Ticket
public import OAI.Analysis.AsymptoticField.ValuationHistory.Prim
import OAI.Analysis.AsymptoticField.ValuationHistory.Slice
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.AssayBounds.Assay
open Analysis.AsymptoticField FrameRegistration Set Filter
open scoped FastCol

variable [Scale] [Params]

/-! ### One-sided filter -/

/-- Step rising across `[2 * grain, 3 * grain]`. -/
def κ := cramp (2 * grain) grain
def density := dirDerivWithin univ 1 κ

abbrev widthSet := Metric.closedBall (0 : 𝓡) ‖grain‖

lemma grain_pos : 0 < grain := cpowN_pos _

lemma width_pos : 0 < ‖grain‖ := norm_pos_iff.mpr grain_pos.ne'

lemma regular_κ : Regular κ := cramp.reg _ _

lemma jet_κ (x) : JetBound widthSet κ x 1 :=
  (cramp.jetNorm le_rfl).mono_set (fun _ h => mem_closedBall_zero_iff.mp h)

lemma κ_left {x} (h : x ≤ 2 * grain) : κ x = 0 := cramp.left grain_pos h

lemma κ_right {x} (h : 3 * grain ≤ x) : κ x = 1 := cramp.right grain_pos (by linarith only [h])

lemma deriv_κ (x) : HasDerivAt κ (density x) x :=
    hasDerivAt_dirDerivWithin (regular_κ.regAt univ_mem).diff

lemma regular_density : Regular density := regular_κ.cd uniqueDiffOn_univ _

lemma density_norm (x) : ‖density x‖ ≤ ‖grain‖⁻¹ := by
  simpa only [density, norm_one, one_mul,
    one_div] using ((jet_κ x).dirDerivWithin_ball width_pos 1).norm

lemma density_support {x} (h : density x ≠ 0) : x ∈ Icc (2 * grain) (3 * grain) := by
  constructor
  · by_contra! hh
    refine h ((deriv_κ _).unique ((hasDerivAt_const _ (0 : 𝓡)).congr_of_eventuallyEq ?_))
    exact (gt_mem_nhds hh).mono (fun _ hy => κ_left hy.le)
  · by_contra! hh
    refine h ((deriv_κ _).unique ((hasDerivAt_const _ (1 : 𝓡)).congr_of_eventuallyEq ?_))
    exact (lt_mem_nhds hh).mono (fun _ hy => κ_right hy.le)

/-! ### Smooth dependence by slices -/

section
variable {X : Type} {E : ℕ → Type} [Model X E]
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]

/-- At evaluation time `t`, take the input history times the (translated and
reflected) step. Formula on the integration interval; see `taper_apply`. -/
def taper (R : 𝓡) (a : MCad X) (t : 𝓡) : MCad X :=
  MCad.post (fun p => κ (t - p.1) • p.2)
    ((MCad.ofCurve 0 R (fun x => x)).prod a)

/-- Cumulative smoothed history. -/
def total (R : 𝓡) (a : MCad X) (t : 𝓡) := MCad.ii 0 R (taper R a t)

/-- One-sided smoothing of `a` restricted to `[0,R]`. Defined as derivative of the
cumulative version `total`. Equivalently, integrate against the density (`smooth_eq`,
`pulse_apply`). -/
def smooth (R : 𝓡) (a : MCad X) := dirDerivWithin univ 1 (total R a)

/-- Integrand using density. -/
def pulse (R : 𝓡) (a : MCad X) := dirDerivWithin univ 1 (taper R a)

lemma taper_all (R) (a : MCad X) (t y) :
    taper R a t y = κ (t - Hyper.clipCol 0 R y) • a y := by
  unfold taper
  rw [MCad.post_apply, MCad.prod_apply, MCad.ofCurve_apply NearlyInternalOn.id]
  exact (regular_κ.ni.after
    ((NearlyInternalOn.const _).sub NearlyInternalOn.id.fst)).smul NearlyInternalOn.id.snd

lemma ni_taper (R) (a : MCad X) : NearlyInternal (taper R a) := by
  apply MCad.ni
  simp only [taper_all]
  exact (regular_κ.ni.after (NearlyInternalOn.id.fst.sub (Hyper.ni_clipCol.after
    ((NearlyInternalOn.const _).prod
      ((NearlyInternalOn.const _).prod NearlyInternalOn.id.snd))))).smul
    (NearlyInternalOn.atCad (NearlyInternalOn.const _) NearlyInternalOn.id.snd)

lemma slice_taper (R) (a : MCad X) (y t) : JetBound widthSet (fun x => taper R a x y) t ‖a‖ := by
  simp only [taper_all]
  let s := Hyper.clipCol 0 R y
  have k : JetBound widthSet (fun x => κ (x - s)) t 1 := by
    have map : MapsTo (1 * ·) widthSet widthSet := fun _ hv => by simpa only [one_mul] using hv
    simpa only [one_mul, add_comm (-s), sub_eq_add_neg] using
      (jet_κ _).comp_affine_one (x := t) (-s) 1 map
  exact (k.smul (.const (a y))).mono (by rw [one_mul]; exact a.norm_apply_le y)

lemma regular_taper (R) (a : MCad X) : Regular (taper R a) := by
  refine MCad.regularOn_of_slices (fun _ _ => subset_univ _) width_pos width_pos (ni_taper R a)
    (fun y => ?_) (fun y t _ => slice_taper R a y t)
  simp only [taper_all]
  exact (regular_κ.after (RegularOn.id.sub (.const _))).smul (.const _)

lemma jet_taper (R) (a : MCad X) (t) : JetBound widthSet (taper R a) t ‖a‖ :=
  MCad.cjet_of_slices ((regular_taper R a).regAt univ_mem) (fun y => slice_taper R a y t)

lemma regular_total (R) (a : MCad X) : Regular (total R a) :=
  (regular_dcLinear _ (MCad.iLinear_ii ..).ni).after (regular_taper R a)

lemma jet_total (R) (a : MCad X) (t) :
    JetBound widthSet (total R a) t (‖MCad.ii (X := X) 0 R‖ * ‖a‖) :=
  (jet_taper ..).clm_regular _ (regular_dcLinear _ (MCad.iLinear_ii ..).ni)

lemma deriv_total (R) (a : MCad X) (t) : HasDerivAt (total R a) (smooth R a t) t :=
  hasDerivAt_dirDerivWithin (jet_total ..).reg.diff

lemma smooth_eq (R) (a : MCad X) (t) : smooth R a t = MCad.ii 0 R (pulse R a t) :=
  (jet_taper ..).reg.cdr.dirDerivWithin_clm _ _

lemma taper_apply {R y} (hy : y ∈ Hyper.colRange (uIcc 0 R)) (a : MCad X) (t) :
    taper R a t y = κ (t - y.col) • a y := by
  rw [taper_all, Hyper.clipCol_eq hy]

lemma pulse_apply {R y} (hy : y ∈ Hyper.colRange (uIcc 0 R)) (a : MCad X) (t) :
    pulse R a t y = density (t - y.col) • a y := by
  have hc : HasDerivAt (taper R a) (pulse R a t) t :=
    hasDerivAt_dirDerivWithin (jet_taper ..).reg.diff
  have hc' := (MCad.eval y).hasFDerivAt.comp_hasDerivAt t hc
  refine hc'.unique ?_
  simp only [Function.comp_def, MCad.eval_apply, taper_apply hy]
  exact ((deriv_κ _).comp_sub_const t y.col).smul_const (a y)

/-! ### Integration by parts (for cancelling charges) -/

abbrev rack (R : 𝓡) := Hyper.colRange (uIcc 0 R)

/-- Product rule; primitive relation for taper in the history variable. -/
lemma prim_taper [∀ i, CompleteSpace (E i)] {R} {a b : MCad X}
    (h : MCad.PrimOn a b (rack R)) (t : 𝓡) :
    MCad.PrimOn (taper R a t) (taper R b t - pulse R a t) (rack R) := by
  have fw : NearlyInternalOn (fun x => κ (t - x)) (uIcc 0 R) :=
    regular_κ.ni.after ((NearlyInternalOn.const _).sub .id)
  have fd : NearlyInternalOn (fun x => -density (t - x)) (uIcc 0 R) :=
    (regular_density.ni.after ((NearlyInternalOn.const _).sub .id)).neg
  have conn : (rack R).OrdConnected := Hyper.ordConnected_colRange ordConnected_uIcc
  have md : ∀ y ∈ rack R, y.Moderate := fun _ hy => hy.1
  have w := MCad.traces_ofCurve fw
  have d := MCad.traces_ofCurve fd
  have prim := MCad.PrimOn.of_traces w d conn md (fun y _ => (deriv_κ _).comp_const_sub t y.col)
  apply prim.bilinear h conn md (ContinuousLinearMap.lsmul 𝓡 𝓡)
  · exact ILinear.id.smul_const
  · intro x; exact ILinear.id.smul x
  · intro y hy
    rw [w y hy]
    exact taper_apply hy ..
  · intro y hy
    rw [w y hy, d y hy, MCad.sub_apply, taper_apply hy, pulse_apply hy,
      sub_eq_add_neg, ← neg_smul]
    exact add_comm _ _

/-- Given an input-primitive pair, with the primitive vanishing at both
endpoints, smoothing preserves the derivative relation. -/
lemma prim_smooth [∀ i, CompleteSpace (E i)] {R} {a b : MCad X}
    (hp : ∀ y ∈ rack R, a y = MCad.ii 0 y.col b)
    (hz : ∀ y ∈ rack R, y.col = R → a y = 0)
    (t) : HasDerivAt (smooth R a) (smooth R b t) t := by
  have h : MCad.PrimOn a b (rack R) := by
    intro x hx y hy; rw [hp x hx, hp y hy, MCad.ii_sub]
  have eq : smooth R a = total R b := by
    obtain ⟨y, p⟩ := Hyper.exists_projectsTo R
    have hx : 0 ∈ rack R := ⟨Hyper.slow_zero.moderate, by rw [Hyper.col_zero]; exact left_mem_uIcc⟩
    have hy : y ∈ rack R := ⟨p.moderate, by rw [p.col]; exact right_mem_uIcc⟩
    funext s
    have e := prim_taper h s _ hx _ hy
    rw [taper_apply hx, taper_apply hy, hz y hy p.col, hp _ hx, p.col, Hyper.col_zero,
      MCad.ii_self, smul_zero, smul_zero, sub_self, map_sub] at e
    rw [smooth_eq]
    exact (sub_eq_zero.mp e.symm).symm
  rw [eq]
  exact deriv_total ..

/-! ### Locality

There is no cost for smoothing in velocity. This local version will
be used in particular so as not to take a global envelope for velocity
through tag excursions.
-/

omit [Params] in
lemma ii_flat {a : MCad X} {s t} (h : s ≤ t)
    (z : s < t → ∀ y ∈ Hyper.colRange (Icc s t), a y = 0) :
    MCad.ii s t a = 0 := by
  rcases h.eq_or_lt with rfl | hst
  · exact MCad.ii_self ..
  refine (MCad.ii_congr ?_).trans (map_zero _)
  rw [uIcc_of_le h]
  exact fun y hy => by rw [MCad.zero_apply, z hst y hy]

omit [Params] in
/-- Charge only for a short interval containing all activity. -/
lemma ii_short {M : ℝ} (hM : 0 ≤ M) {a : MCad X} {s t} (h : s ≤ t)
    (p q) (hs : ∀ y ∈ Hyper.colRange (Icc s t), a y ≠ 0 →
      y.col ∈ Ioo p q ∧ ‖a y‖ ≤ M) :
    ‖MCad.ii s t a‖ ≤ ‖q - p‖ * M := by
  by_cases he : ∀ y ∈ Hyper.colRange (Icc s t), a y = 0
  · rw [ii_flat h (fun _ => he), norm_zero]
    exact mul_nonneg (norm_nonneg _) hM
  push Not at he
  obtain ⟨y, hy, ne⟩ := he
  have yc := (hs y hy ne).1
  let l := max s p
  let r := min t q
  have hl : s ≤ l := le_max_left ..
  have hr : r ≤ t := min_le_left ..
  -- Thus the two intervals overlap.
  have lr : l ≤ r :=
    (max_le hy.2.1 yc.1.le).trans (le_min hy.2.2 yc.2.le)
  -- Cut off the left and right excess; each if nondegenerate is
  -- outside (p,q), even at endpoints (hence the strict bounds).
  have L : MCad.ii s l a = 0 := by
    refine ii_flat hl (fun hs' x hx => Classical.byContradiction fun hn => ?_)
    have hx' := (hs x ⟨hx.1, hx.2.1, hx.2.2.trans (lr.trans hr)⟩ hn).1
    exact (max_lt hs' (hx'.1.trans_le hx.2.2)).false
  have R : MCad.ii r t a = 0 := by
    refine ii_flat hr (fun hs' x hx => Classical.byContradiction fun hn => ?_)
    have hx' := (hs x ⟨hx.1, (hl.trans lr).trans hx.2.1, hx.2.2⟩ hn).1
    exact (lt_min hs' (hx.2.1.trans_lt hx'.2)).false
  rw [← MCad.ii_add s l t, L, zero_add, ← MCad.ii_add l r t, R, add_zero]
  refine (MCad.norm_ii_le (M := M) ?_).trans (mul_le_mul_of_nonneg_right ?_ hM)
  · rw [uIcc_of_le lr]
    intro x hx
    by_cases hz : a x = 0
    · rwa [hz, norm_zero]
    exact (hs x ⟨hx.1, hl.trans hx.2.1, hx.2.2.trans hr⟩ hz).2
  · exact norm_mono (sub_nonneg.mpr lr)
      (sub_le_sub (min_le_right ..) (le_max_right ..))

lemma micro {M : ℝ} (hM : 0 ≤ M) {a : MCad X} {s t} (h : s ≤ t)
    (z) (hs : ∀ y ∈ Hyper.colRange (Icc s t), a y ≠ 0 →
      y.col ∈ Icc (z - 6 * grain) z ∧ ‖a y‖ ≤ M) :
    ‖MCad.ii s t a‖ ≤ ‖grain‖ * M := by
  refine (ii_short hM h (z - 7 * grain) (z + grain) ?_).trans ?_
  · intro y hy ne
    obtain ⟨⟨lo, hi⟩, pay⟩ := hs y hy ne
    exact ⟨⟨by linarith only [lo, grain_pos],
      hi.trans_lt (lt_add_of_pos_right _ grain_pos)⟩, pay⟩
  · rw [show z + grain - (z - 7 * grain) = 8 * grain by ring, norm_mul]
    simp

/-- The active interval for a sample. -/
structure Active (R t : 𝓡) (y : Tm) : Prop where
  moderate : y.Moderate
  notLate : y.col ≤ R
  near : t - y.col ∈ Icc (2 * grain) (3 * grain)

/-- Local pay-as-you-go bound: no loss on the amplitude in valuation, since
the density costs inverse width, exactly offset by support length. -/
lemma smooth_norm {R} (hR : 0 ≤ R) {a : MCad X} {t} {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ y, Active R t y → a y ≠ 0 → ‖a y‖ ≤ M) :
    ‖smooth R a t‖ ≤ M := by
  rw [smooth_eq]
  have pos := grain_pos
  have nm : 0 ≤ ‖grain‖⁻¹ * M := by positivity
  refine (micro nm hR t ?_).trans ?_
  · intro y hy hn
    have h := pulse_apply (R := R) (y := y) (by rwa [uIcc_of_le hR]) a t
    rw [h, norm_smul]
    have nz : a y ≠ 0 := fun hz => hn (by rw [h, hz, smul_zero])
    have d := density_support (x := t - y.col)
      (fun hz => hn (by rw [h, hz, zero_smul]))
    exact ⟨⟨by linarith only [pos, d.2], by linarith only [pos, d.1]⟩,
      mul_le_mul (density_norm _) (hs y ⟨hy.1, hy.2.2, d⟩ nz) (norm_nonneg _) (by positivity)⟩
  · rw [← mul_assoc, mul_inv_cancel₀ width_pos.ne', one_mul]

lemma smooth_map_norm [∀ i, CompleteSpace (E i)] {R} (hR : 0 ≤ R) {b : MCad X} {t M}
    {L : X →ₗ[𝓡] X} (il : ILinear L) (hM : 0 ≤ M)
    (hs : ∀ y, Active R t y → b y ≠ 0 → ‖L (b y)‖ ≤ M) :
    ‖L (smooth R b t)‖ ≤ M := by
  let c := MCad.post L b
  have hc (y) : c y = L (b y) := MCad.post_apply il.ni b y
  have eq : smooth R c t = L (smooth R b t) := by
    rw [smooth_eq, smooth_eq]
    refine MCad.ii_map il (fun y hy => ?_)
    rw [pulse_apply hy, pulse_apply hy, hc, map_smul]
  rw [← eq]
  refine smooth_norm hR hM (fun y hy => ?_)
  rw [hc]
  exact fun nz => hs y hy (fun h => nz (by rw [h, map_zero]))

/-! ### Closeness in primitives

The possible loss in trimming the right endpoint is also charged here.
-/

lemma total_early {R t} (hR : 0 ≤ R) (ht : 0 ≤ t) (a : MCad X) :
    ‖MCad.ii 0 (min R t) a - total R a t‖ ≤ ‖grain‖ * ‖a‖ := by
  let z := min R t
  have hz : 0 ≤ z := le_min hR ht
  have rz : z ≤ R := min_le_left ..
  have tz : z ≤ t := min_le_right ..
  -- Nothing beyond z.
  have e : MCad.ii z R (taper R a t) = 0 := by
    refine ii_flat rz (fun hlt y hy => ?_)
    have eq : z = t := (min_choice ..).resolve_left hlt.ne
    have hy' : y ∈ rack R := by
      rw [rack, uIcc_of_le hR]
      exact ⟨hy.1, hz.trans hy.2.1, hy.2.2⟩
    have h : t - y.col ≤ 0 := sub_nonpos.mpr (eq ▸ hy.2.1)
    rw [taper_apply hy', κ_left (h.trans (by linarith only [grain_pos])), zero_smul]
  rw [total, ← MCad.ii_add 0 z R (taper ..), e, add_zero, ← map_sub]
  -- On [0,z] the step is fully on, except possibly near z.
  apply micro (norm_nonneg a) hz t
  intro y hy hn
  have hy' : y ∈ rack R := by
    rw [rack, uIcc_of_le hR]
    exact ⟨hy.1, hy.2.1, hy.2.2.trans rz⟩
  rw [MCad.sub_apply, taper_apply hy'] at hn ⊢
  refine ⟨⟨?_, hy.2.2.trans tz⟩, ?_⟩
  · by_contra! h
    rw [κ_right (by linarith only [h, grain_pos]), one_smul, sub_self] at hn
    exact hn rfl
  · have : IsUltrametricDist X := ModelVectorSpace.ultraDist
    refine um_sub (a.norm_apply_le y) ?_
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (jet_κ _).norm).trans (a.norm_apply_le y)
end

/-! ### Plain tickets by trimming the right endpoint -/

lemma fine_smooth (R a) : Fine (smooth R a) := by
  exact ⟨(regular_total R a).cd uniqueDiffOn_univ 1, ‖grain‖, width_pos, _, fun t =>
    ((jet_total R a t).dirDerivWithin_ball width_pos 1).mono_set
      (fun v hv => by rw [Metric.mem_closedBall, dist_zero_right]; exact hv)⟩

/-- Trim only on the right. -/
def trimEnd (r : Tm) := max 0 (r.col - 6 * grain)

lemma end_nonneg (r) : 0 ≤ trimEnd r := le_max_left ..

/-- One-sided smoothing, inset at both ends by paying for a final trim. -/
abbrev trimSmooth (r : Tm) : Fields → Proxy := smooth (trimEnd r)

lemma trimSmooth_norm {r} {a : Fields} {t} {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ y, Active (trimEnd r) t y → a y ≠ 0 → ‖a y‖ ≤ M) :
    ‖trimSmooth r a t‖ ≤ M :=
  smooth_norm (end_nonneg r) hM hs

/-- Input requirements for a plain ticket. -/
structure Source (l r : Tm) (a : Fields) : Prop where
  left : l.Moderate
  right : r.Moderate
  off : EqOn a 0 (Ico l r)ᶜ
  norm : ‖a‖ ≤ crest

namespace Source

variable {l r : Tm} {a : Fields}

lemma band (h : Source l r a) {y} (hne : a y ≠ 0) : y ∈ Ico l r :=
  Classical.byContradiction fun hc => hne (h.off hc)

lemma packed (h : Source l r a) : Packed l r (trimSmooth r a) := by
  intro t ht
  change trimSmooth r a t = 0
  rcases max_choice 0 (r.col - 6 * grain) with zero | fit
  · rw [trimSmooth, trimEnd, zero, smooth_eq, MCad.ii_self]
  rw [← norm_le_zero_iff]
  apply trimSmooth_norm le_rfl
  intro y hy hz
  exfalso
  have pos := grain_pos
  have lo := h.left.col_le hy.moderate (h.band hz).1
  have hi := hy.notLate.trans_eq fit
  exact ht ⟨by linarith only [pos, lo, hy.near.1], by linarith only [pos, hi, hy.near.2]⟩

lemma bound (h : Source l r a) (t) : ‖trimSmooth r a t‖ ≤ crest :=
  trimSmooth_norm ((norm_nonneg _).trans h.norm) fun _ _ _ => (a.norm_apply_le _).trans h.norm

lemma close (h : Source l r a) {t} (ht : 0 ≤ t) :
    ‖MCad.ii 0 t a - total (trimEnd r) a t‖ ≤ ‖grain‖ * ‖a‖ := by
  have early := total_early (end_nonneg r) ht a
  rcases le_total t (trimEnd r) with le | le
  · rwa [min_eq_right le] at early
  rw [min_eq_left le] at early
  have late : ‖MCad.ii (trimEnd r) t a‖ ≤ ‖grain‖ * ‖a‖ := by
    apply micro (norm_nonneg a) le r.col
    intro y hy hn
    have lo := (le_max_right ..).trans hy.2.1
    have hi := hy.1.col_le h.right (h.band hn).2.le
    exact ⟨⟨lo, hi⟩, a.norm_apply_le _⟩
  rw [← MCad.ii_add 0 (trimEnd r) t, add_sub_right_comm]
  exact um_add early late

/-- Smoothed comparison field on Col time, inset support, matching primitives
on slot duration up to the voucher budget. -/
lemma ticket [HarmonicTransfer.FarApart] (h : Source l r a) : Ticket l r a (trimSmooth r a) := by
  refine ⟨h.off, h.packed, h.norm, h.bound, fine_smooth .., ?_⟩
  intro s hs t ht
  have jf : NearlyInternalOn (trimSmooth r a) (uIcc s t) :=
    (fine_smooth ..).reg.ni.mono (subset_univ _)
  rw [jf.intervalIntegral_eq_sub ((regular_total _ _).ni.mono (subset_univ _))
    (fun _ _ => deriv_total ..),
    ← MCad.ii_sub 0, sub_sub_sub_comm]
  refine le_trans (b := ‖grain‖ * ‖a‖) ?_ ?_
  · exact um_sub (h.close ht.1) (h.close hs.1)
  · trop [h.norm]

end Source

end StableCascade.AssayBounds.Assay

end

end OAI.MathematicalPhysics.NavierStokes
