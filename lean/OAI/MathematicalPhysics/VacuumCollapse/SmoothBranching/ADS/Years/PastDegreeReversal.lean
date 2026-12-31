module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootTiming
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIBoot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Force
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import Mathlib.Topology.UrysohnsLemma

/-!
# Reversal via degree

The domain of our continuation argument is a relatively open subset
of the control cylinder. At one end the reading is close to identity
in the knob. The zeros stay in a compact subset of the domain and away
from the knob sides. Therefore we can continue zeros to the far end.
In fact the zeros there have a stable property with respect to the *other*
variables (probe and extras), enough to solve an additional equation.

We give a direct proof via fixed points (`Force`), avoiding general degree
theory, for this step of ADS (ydegree). The output is contract `Reversal`.

To arrange the domain we first use underspill. This allows recovering
strict inequalities for many scores assuming qualitative negligibility
of leakage to every standard power, even though in the (internal)
continuation we must impose leakage control with a single cutoff.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Ultra Filter Set
open scoped FastInstances FastInstances.Normed

/-! ## Continuation with parameters -/

section

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Closed unit ball. -/
def B : Set E := Metric.closedBall 0 1

variable {x : E}

omit [NormedSpace ℝ E] in
theorem mem_B : x ∈ B ↔ ‖x‖ ≤ 1 := mem_closedBall_zero_iff

omit [NormedSpace ℝ E] [NormedSpace ℝ P] in
theorem B_prod : (B : Set (E × P)) = B ×ˢ B := Set.ext fun x => by
  rw [mem_B, Prod.norm_def, mem_prod, mem_B, mem_B, max_le_iff]

/-- Radial truncation to the unit ball. -/
def fit (x : E) : E := (max 1 ‖x‖)⁻¹ • x

theorem continuous_fit : Continuous (fit : E → E) :=
  ((continuous_const.max continuous_norm).inv₀ (fun _ =>
    (lt_max_of_lt_left zero_lt_one).ne')).smul continuous_id

theorem fit_id (h : ‖x‖ ≤ 1) : fit x = x := by
  rw [fit, max_eq_left h, inv_one, one_smul]

theorem fit_side (h : 1 < ‖x‖) : ‖fit x‖ = 1 := by
  have hp := zero_lt_one.trans h
  rw [fit, max_eq_right h.le, norm_smul_of_nonneg (inv_nonneg_of_nonneg hp.le),
    inv_mul_cancel₀ hp.ne']

theorem fit_mem (x : E) : fit x ∈ B := mem_B.mpr <| by
  rcases le_or_gt ‖x‖ 1 with h|h
  · rwa [fit_id h]
  exact (fit_side h).le

theorem fit_fix {y : E} (heq : y = fit x) (h : ‖x‖ < 1 ∨ ‖y‖ < 1) :
    y = x := by
  subst y
  apply fit_id
  by_contra! hl
  rcases h with h|h
  · exact h.not_ge hl.le
  · exact h.ne (fit_side hl)

/-- Cylinder of controls (interval × knob ball × parameter ball). -/
def cylinder : Set (ℝ × E × P) := Icc 0 1 ×ˢ B

/-- Domain and map for continuation with parameters in the unit ball of `P`. -/
structure Continuation (F : ℝ × E × P → E) (D : Set (ℝ × E × P)) : Prop where
  sub : D ⊆ cylinder
  op : IsOpen {w : (cylinder : Set (ℝ × E × P)) | w.1 ∈ D}
  cont : ContinuousOn F D
  comp : IsCompact {w ∈ D | F w = 0}
  start : ∀ w ∈ cylinder, w.1 = 0 → w ∈ D ∧ ‖F w - w.2.1‖ < 1
  inside : ∀ w ∈ D, F w = 0 → ‖w.2.1‖ < 1

/-- **Continue the zeros**, retaining a solving property in the other parameters.

Pick a continuous cutoff equal to one on zeros, zero outside the domain
and on the knob sides. Solve first `u = cutoff`; on solutions, we are
at the starting end (`u=0`) or else in the domain with knob interior.
So we can next update the knob using `F`, and fixed points give zeros.
Then we are at the far end (`u=1`).
-/
theorem Continuation.force {F : ℝ × E × P → E} {D} (h : Continuation F D)
    (hC : IsCompact (cylinder : Set (ℝ × E × P))) :
    Force {w ∈ D | F w = 0 ∧ w.1 = 1} B (fun w => w.2.2) := by
  obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp h.op
  have hu {w} (hw : w ∈ cylinder) : w ∈ U ↔ w ∈ D :=
    Set.ext_iff.mp he ⟨w, hw⟩
  let V := U ∩ {w | ‖w.2.1‖ < 1}
  have hV : IsOpen V := hU.inter (isOpen_lt continuous_snd.fst.norm continuous_const)
  obtain ⟨g, g₀, g₁, hg⟩ := exists_continuous_zero_one_of_isClosed
    hV.isClosed_compl h.comp.isClosed <| disjoint_left.mpr <| by
      rintro w hb ⟨hw, hz⟩
      exact hb ⟨(hu (h.sub hw)).mpr hw, h.inside w hw hz⟩
  have h₀ := Force.start hC ⟨(0,0), left_mem_Icc.mpr zero_le_one,
    mem_B.mpr (by rw [norm_zero]; exact zero_le_one)⟩
    ((convex_Icc ..).prod (convex_closedBall ..))
  have h₁ : Force {w ∈ cylinder | w.1 = g w} B Prod.snd :=
    h₀.step g.continuous.continuousOn (fun _ _ => hg _)
  rw [B_prod] at h₁
  have aux : ∀ w ∈ cylinder, w.1 = g w →
      w ∈ D ∧ (‖w.2.1 - F w‖ < 1 ∨ ‖w.2.1‖ < 1) := by
    intro w hw heq
    by_cases hv : w ∈ V
    · exact ⟨(hu hw).mp hv.1, .inr hv.2⟩
    · obtain ⟨hd, hi⟩ := h.start w hw (heq.trans (g₀ hv))
      rw [norm_sub_rev] at hi
      exact ⟨hd, .inl hi⟩
  have h₂ := h₁.step (continuous_fit.comp_continuousOn (continuousOn_snd.fst.sub
    (h.cont.mono fun _ hw => (aux _ hw.1 hw.2).1))) (fun _ _ => fit_mem _)
  convert h₂ using 1
  ext w
  constructor
  · rintro ⟨hd, hz, heq⟩
    have hone : g w = 1 := g₁ ⟨hd, hz⟩
    refine ⟨⟨h.sub hd, heq.trans hone.symm⟩, ?_⟩
    change w.2.1 = fit (w.2.1 - F w)
    rw [hz, sub_zero, fit_id (h.inside w hd hz).le]
  · rintro ⟨⟨hw, heq⟩, hf⟩
    obtain ⟨hd, hi⟩ := aux w hw heq
    have hz := sub_eq_self.mp (fit_fix hf hi).symm
    exact ⟨hd, hz, heq.trans (g₁ ⟨hd, hz⟩)⟩

end

/-! ## Probe and extra equations -/

section

variable [Dial]
variable {F : Control → Dial.V} {D : Set Control}

/-- Flagship: use the probe to cancel residual knob.
Calibration by an injective linear key. -/
theorem Continuation.flag (h : Continuation F D) (key : Dial.V →L[ℝ] Dial.V)
    (hk : Function.Injective key)
    (hc : ∀ w ∈ D, F w = 0 → w.1 = 1 → w.2.2.2 = 0 →
        ‖w.2.2.1 + key w.2.1‖ < 1) :
    ∃ w ∈ D, w.1 = 1 ∧ w.2.1 = 0 ∧ w.2.2.2 = 0 := by
  have reach := h.force compact_controlSet
  -- Keep extra variables zero. Update probe by adding key(knob) and projecting.
  let update (w : Control) := (fit (w.2.2.1 + key w.2.1), (0 : Extra))
  have cu : Continuous update :=
    (continuous_fit.comp (continuous_snd.snd.fst.add
      (key.continuous.comp continuous_snd.fst))).prodMk continuous_const
  have mu (w) : update w ∈ B := by
    rw [B_prod]
    exact ⟨fit_mem _, mem_B.mpr (by change ‖(0 : Extra)‖ ≤ _; rw [norm_zero]; exact zero_le_one)⟩
  obtain ⟨w, ⟨hd, hz, h1⟩, he⟩ := reach.hit cu.continuousOn (fun _ _ => mu _)
  have hx : w.2.2.2 = 0 := congrArg Prod.snd he
  have hp : w.2.2.1 = w.2.2.1 + key w.2.1 :=
    fit_fix (congrArg Prod.fst he) (.inl (hc w hd hz h1 hx))
  refine ⟨w, hd, h1, hk ?_, hx⟩
  rw [map_zero]
  exact add_eq_left.mp hp.symm

/-- Extra equation with response close to identity. -/
theorem Continuation.extra (h : Continuation F D) (row : Knobs → Extra)
    (cc : ContinuousOn row knobBox)
    (cm : ∀ k ∈ knobBox, ‖row k - k.2.2‖ < 1) :
    ∃ w ∈ D, w.1 = 1 ∧ w.2.2.1 = 0 ∧ row w.2 = 0 := by
  have reach := h.force compact_controlSet
  -- Keep probe zero; seek extra response zero.
  let update (w : Control) := ((0 : Dial.V), w.2.2.2 - row w.2)
  have cu : ContinuousOn update D :=
    continuousOn_const.prodMk (continuousOn_snd.snd.snd.sub
      (cc.comp' continuousOn_snd fun _ hw => (h.sub hw).2))
  have mu : MapsTo update D B := by
    rw [B_prod]
    intro w hw
    constructor
    · exact mem_B.mpr ((norm_zero.trans_le zero_le_one) : ‖(0 : Dial.V)‖ ≤ 1)
    · exact mem_B.mpr ((norm_sub_rev ..).trans_le (cm _ (h.sub hw).2).le)
  obtain ⟨w, ⟨hd, _, h1⟩, he⟩ := reach.hit (cu.mono fun _ hw => hw.1) (fun _ hw => mu hw.1)
  exact ⟨w, hd, h1, congrArg Prod.fst he, sub_eq_self.mp (congrArg Prod.snd he).symm⟩

end

/-! ## Classical score -/

section

open MeasureTheory Escape

/-- A classical bound on unit boxes from a pointwise bound. -/
theorem box_constant (k : ℕ) :
    ∃ C : ℝ, ∀ (t : ℝ) (v : ESU → Action.State) (A : ℝ), 0 ≤ A →
      (∀ w : List (Fin 4), w.length ≤ k →
        ∀ p ∈ iSlab (box t), ‖Ederivs w v p‖ ≤ A) →
      dNorm k (iSlabVol (box t)) v ≤ C * A := by
  let b := area3 {q | 0 ≤ S3.z q}
  let r := ((2 : ENNReal).toReal)⁻¹
  refine ⟨(frameWords k).card * (b ^ r).toReal, ?_⟩
  intro t v A hA h
  let μ := iSlabVol (box t)
  have hi : iSlab (box t) = (box t) ×ˢ {q | 0 ≤ S3.z q} := rfl
  have hz : Continuous S3.z := (continuous_apply _).comp continuous_subtype_val
  have hi_m : MeasurableSet (iSlab (box t)) := by
    rw [hi]
    exact measurableSet_Icc.prod (isClosed_le continuous_const hz).measurableSet
  have mass : μ univ = b := by
    rw [show μ = volESU.restrict (iSlab (box t)) from rfl, Measure.restrict_apply_univ, hi,
      Measure.prod_prod, box, Real.volume_Icc, show (t + _) - _ = (1 : ℝ) by ring,
      ENNReal.ofReal_one, one_mul]
  rw [mul_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ ?_
  intro w hw
  have hf : ∀ᵐ p ∂μ, ‖Ederivs w v p‖ ≤ A :=
    (ae_restrict_mem hi_m).mono (h w (mem_frameWords.mp hw))
  by_cases hm : AEStronglyMeasurable (Ederivs w v) μ
  · have he := eLpNorm_le_of_ae_bound (p := 2) hm hf
    rw [mass] at he
    unfold lpNorm
    have hb : b ≠ ⊤ := measure_ne_top _ _
    have hr : 0 ≤ r := inv_nonneg.mpr ENNReal.toReal_nonneg
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hr hb) ENNReal.ofReal_ne_top) he
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA] at hh
  · rw [lpNorm_of_not_aestronglyMeasurable hm]
    exact mul_nonneg ENNReal.toReal_nonneg hA

variable [Request] [Design] [Scene] [Pace] [Dial] [Timing]

/-- All legs have enough room on the circle. -/
public theorem room_leg :
    Ev (∀ w ∈ controlSet, letI := leg w; Room) := by
  filter_upwards [Timing.room_all, Timing.full_ok] with _ h ht
  intro w hw
  let := leg w
  exact h (duration_bounds hw ht)

variable [Fleet] [Vessel] [VesselOK] [Voyage]

theorem continuous_classical : Ev (ContinuousOn classicalScoreAt wet) := by
  filter_upwards [room_leg, VesselOK.cont] with _ hr hc
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_score (v := fun w : wet => phVAt w) (horizon := fun w => leg w)
    (duration_cont.comp continuous_subtype_val) (fun w => hr _ w.2.1) ?_
  intro word _
  exact (hc word).comp' (continuous_fst.subtype_val.prodMk continuous_snd).continuousOn
    fun p hp => ⟨p.1.2, hp⟩

variable [Shot] [Span] [GoodSpan] [GoodShot] [Sparse]

theorem short_classical [AtStart] [Afloat] : Ev (score phV < 1) := by
  obtain ⟨r, h⟩ := VesselOK.short D
  obtain ⟨C, box_bound⟩ := box_constant D
  have psi : Ev (C * (m * M ^ r) ≤ 1 / 2 * (m / 2 * m ^ (-gam))) := by
    unfold gam; price []
  have tiny : Ev (m * M ^ r + m * M ^ r ≤ 1 / 2 * N ^ (-kap)) := by
    unfold N alpha kap; price []
  have high : Ev (1 ≤ m ^ (-gam)) := by unfold gam; price []
  have env : Ev (∀ t : ℝ, m ^ (-gam) ≤ P t ∧ m / 2 ≤ mu t) :=
    ev_forall.mpr fun t => (Timing.envelope t).mono fun he => ⟨he.1, he.2.2.1⟩
  filter_upwards [psi, tiny, high, env, Timing.room, phV_cont, h]
    with _ hpsi htiny high env room hc h
  apply lt_of_le_of_lt _ (show (1 : ℝ) / 2 < 1 from one_half_lt_one)
  rw [score_le_iff _ room (fun w _ => hc w)]
  constructor
  · intro t ht
    have hv := box_bound t phV (m * M ^ r)
      (mul_nonneg m_pos.le (Real.rpow_nonneg M_pos.le _))
      (fun w hw p hp => h w hw p ⟨box_sub ht hp.1, hp.2⟩)
    obtain ⟨hp, hm⟩ := env t
    refine (hv.trans hpsi).trans <| mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact mul_le_mul hm (hp.trans <| le_self_pow₀ (high.trans hp) (by omega))
      (zero_le_one.trans high) (mu_pos _).le
  · intro p hp
    apply le_trans _ htiny
    have hv : ‖phV p‖ ≤ m * M ^ r := h [] (Nat.zero_le _) p hp
    exact add_le_add
      (((norm_fst_le (phV p).1).trans (norm_fst_le (phV p))).trans hv)
      ((div_le_self (norm_nonneg _) (high.trans (env _).1)).trans hv)

end

/-! ## The continuation domain for reversal -/

variable [Dial] [Fleet] [Vessel] [Bench] [Request] [Design] [Scene] [Pace]

/-- Continuity input. -/
public class BenchWet : Prop where
  cont [Voyage] :
    Ev (ContinuousOn uScoreAt wet ∧ ContinuousOn xScoreAt wet ∧
      ContinuousOn approxScoreAt wet ∧ ContinuousOn leakScoreAt wet ∧
      ContinuousOn readingAt wet)

/-- Initialization input on the short trajectory;
up to but not including the front approximation. -/
public class Spring : Prop where
  short [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [AtStart] [Afloat] :
    Ev (uScore < 1) ∧ Ev (xScore < 1) ∧ Sealed

section Voyage
variable [Voyage]

section Internal
variable [UIdx]

/-- Combine all scores except leakage. -/
def aggregate (w : Control) :=
  max (classicalScoreAt w)
    (max (uScoreAt w) (max (xScoreAt w) (approxScoreAt w)))

def relaxed (F : ℕ) : Set Control :=
  {w ∈ wet | aggregate w ≤ 1 ∧ leakScoreAt w ≤ m ^ F}

def domain (F : ℕ) : Set Control :=
  {w ∈ wet | aggregate w < 1 ∧ leakScoreAt w < m ^ F}

variable {F : ℕ}

theorem relax : domain F ⊆ relaxed F :=
  fun _ hw => ⟨hw.1, hw.2.1.le, hw.2.2.le⟩

/-- Topological requirements reduce to continuity, strict recovery,
starting calibration, and avoidance of the knob side. -/
theorem continuation
    (ho : IsOpen {w : controlSet | (w : Control) ∈ wet})
    (hk : IsCompact {w ∈ wet | classicalScoreAt w ≤ 1})
    (ca : ContinuousOn aggregate wet)
    (cl : ContinuousOn leakScoreAt wet)
    (cr : ContinuousOn readingAt wet)
    (restore : ∀ w ∈ relaxed F, readingAt w = 0 →
        w ∈ domain F ∧ ‖w.2.1‖ < 1)
    (start : ∀ w ∈ controlSet, w.1 = 0 →
        w ∈ domain F ∧ ‖readingAt w - w.2.1‖ < 1) :
    Continuation readingAt (domain F) := by
  have cc := ca.prodMk cl
  refine ⟨fun _ hw => hw.1.1, ?_, cr.mono (fun _ hw => hw.1), ?_, start,
    fun w hw hz => (restore w (relax hw) hz).2⟩
  · obtain ⟨t, ht, he⟩ := continuousOn_iff'.mp cc
      (Iio 1 ×ˢ Iio (m ^ F)) (isOpen_Iio.prod isOpen_Iio)
    have heq : domain F = t ∩ wet := by
      rw [← he, inter_comm]
      rfl
    rw [heq]
    exact (ht.preimage continuous_subtype_val).inter ho
  · -- The zeros in the domain are all zeros in a compact relaxed domain.
    have kc : IsCompact (relaxed F) := by
      obtain ⟨t, ht, he⟩ := continuousOn_iff_isClosed.mp cc
        (Iic 1 ×ˢ Iic (m ^ F)) (isClosed_Iic.prod isClosed_Iic)
      have heq : relaxed F = t ∩ {w ∈ wet | classicalScoreAt w ≤ 1} := by
        ext w
        have hew := Set.ext_iff.mp he w
        constructor
        · rintro ⟨hw, ha, hl⟩
          exact ⟨(hew.mp ⟨⟨ha, hl⟩, hw⟩).1, hw, (max_le_iff.mp ha).1⟩
        · rintro ⟨hw, hw', _⟩
          exact ⟨hw', (hew.mpr ⟨hw, hw'⟩).1⟩
      rw [heq]
      exact hk.inter_left ht
    have heq : {w ∈ domain F | readingAt w = 0} = {w ∈ relaxed F | readingAt w = 0} :=
      Set.ext fun w => ⟨fun hw => ⟨relax hw.1, hw.2⟩, fun hw =>
        ⟨(restore w hw.1 hw.2).1, hw.2⟩⟩
    rw [heq]
    exact Force.compact_eq kc (cr.mono fun _ hw => hw.1) continuousOn_const

end Internal

/-! ## Shots and internal statements -/

omit [Dial] [Fleet] [Vessel] [Bench] [Voyage] [Scene] [Pace] in
theorem m_small [Moment] : m < 1 :=
  m_lt_M.trans (M_lt_h.trans (h_lt_d.trans d_lt_one))

omit [Fleet] [Vessel] [Bench] [Voyage] in
theorem span_good [Timing] [Shot] [Span] [GoodShot] : GoodSpan :=
  ⟨by
    filter_upwards [GoodShot.course, Timing.full_ok] with _ hc ht using hc.timeOK ht⟩

omit [Fleet] [Vessel] [Bench] [Voyage] in
/-- Pass from trajectory estimates to an internal universal. -/
theorem on_control [Timing] {p : Hy (Control → Prop)}
    (h : ∀ [Shot] [Span] [GoodSpan] [GoodShot], Ev (p control)) :
    Ev (∀ w ∈ controlSet, p w) := by
  apply ev_forall.mpr
  intro w
  apply ev_imp.mpr
  intro hw
  let : Shot := ⟨⟨w⟩⟩
  let : Span := ⟨leg w⟩
  have : GoodShot := ⟨hw.mono fun hi => ⟨hi, rfl⟩⟩
  have := span_good
  exact h

/-- Given the relaxed domain, all the non-leakage bootstrap assumptions hold. -/
theorem sharp_of_relaxed [Shot] [Span] [GoodShot] {F : Hy ℕ}
    (h : Ev (control ∈ relaxed F)) : Sharp := by
  have h₀ : Ev afloat := h.mono fun hi => hi.1.2
  have hj : Ev (Escape.score phV ≤ 1 ∧ uScore ≤ 1 ∧ xScore ≤ 1 ∧ approxScore ≤ 1) := by
    filter_upwards [GoodShot.course, h] with _ hc hi
    rw [← hc.classical_eq]
    have hj := hi.2.1
    rw [aggregate, max_le_iff, max_le_iff, max_le_iff] at hj
    exact hj
  rw [ev_and, ev_and, ev_and] at hj
  have : Afloat := ⟨h₀⟩
  have : Primed := ⟨hj.1⟩
  have : Loaded := ⟨hj.2.1, hj.2.2.1⟩
  exact ⟨hj.2.2.2⟩

/-- Internal existence gives a trajectory. -/
theorem gain_shot [Timing] {F : ℕ} {p : Hy (Control → Prop)}
    (h : Ev (∃ w ∈ domain F, p w)) :
    ∃ (_ : Shot) (_ : Span), GoodSpan ∧ GoodShot ∧ Primed ∧ Ev (p control) := by
  obtain ⟨w, hw⟩ := ev_exists.mp h
  let shot : Shot := ⟨⟨w⟩⟩
  let span : Span := ⟨leg w⟩
  have : GoodShot := ⟨hw.mono fun hi => ⟨hi.1.1.1, rfl⟩⟩
  have : Sharp := sharp_of_relaxed (F := F) (hw.mono fun hi => relax hi.1)
  exact ⟨shot, span, span_good, inferInstance, inferInstance, hw.right⟩

variable [Timing]

theorem on_zero {F : Hy ℕ} {p : Hy (Control → Prop)}
    (h : ∀ [Shot] [Span] [GoodSpan] [GoodShot] [Sharp] [AtZero],
      Ev (leakScore ≤ m ^ F) → Ev (p control)) :
    Ev (∀ w ∈ relaxed F, readingAt w = 0 → p w) := by
  have aux : Ev (∀ w ∈ controlSet, w ∈ relaxed F → readingAt w = 0 → p w) := by
    apply on_control
    intro _ _ _ _
    rw [ev_imp, ev_imp]
    intro hw hz
    have := sharp_of_relaxed hw
    have : AtZero := ⟨hz⟩
    exact h (hw.mono fun hi => hi.2.2)
  exact aux.mono fun hi w hw => hi w hw.1.1 hw

/-- Given a trajectory property under the full bootstrap,
it holds internally at zeros even with a finite leakage cutoff
(provided that cutoff is sufficiently severe). -/
theorem via_sealed {p : Hy (Control → Prop)}
    (h : ∀ [Shot] [Span] [GoodSpan] [GoodShot] [Sharp] [Sealed] [AtZero], Ev (p control)) :
    ∀ᶠ F : ℕ in atTop, Ev (∀ w ∈ relaxed F, readingAt w = 0 → p w) := by
  let q : Hy (ℕ → Prop) := fun F => ∀ w ∈ relaxed F, readingAt w = 0 → p w
  have hall (F : Hy ℕ) (hF : Near atTop F) : Ev (q F) := by
    unfold q
    apply on_zero
    intro _ _ _ _ _ _ hl
    have : Sealed := ⟨fun k => by
      filter_upwards [hl, near_atTop.mp hF k] with _ hli hk
      exact hli.trans (pow_le_pow_of_le_one m_pos.le m_small.le hk)⟩
    exact h
  obtain ⟨s, hs, hs'⟩ := exists_set_of_near q hall
  filter_upwards [hs] with F hF
  exact hs'.mono fun hi => hi F hF

/-! ## Recovery and conclusion -/

variable [VesselOK] [Sparse] [Spring] [RestoreApprox] [ReadingOK]

/-- The starting end satisfies all strict bounds, and calibration. -/
theorem initialize_face (F : ℕ) :
    Ev (∀ w ∈ controlSet, w.1 = 0 →
        w ∈ domain F ∧ ‖readingAt w - w.2.1‖ < 1) := by
  apply on_control
  intro _ _ _ _
  rw [ev_imp]
  intro hs
  have : AtStart := ⟨hs⟩
  have : Afloat := ⟨by
    filter_upwards [VesselOK.start, GoodShot.course, hs] with _ h hc hs using h _ hc.1 hs⟩
  obtain ⟨hu, hx, hseal⟩ := Spring.short
  have hp := short_classical
  have : Primed := ⟨hp.mono fun h => h.le⟩
  have : Loaded := ⟨hu.mono (fun h => h.le), hx.mono fun h => h.le⟩
  have ha := RestoreApprox.short
  have : Sharp := ⟨ha.mono fun h => h.le⟩
  apply Ev.and _ ReadingOK.short
  filter_upwards [GoodShot.course, wet_control, hp, hu, hx, ha, Sealed.leak (F+1)]
    with _ hc hw hp hu hx ha hl
  refine ⟨hw, ?_, lt_of_le_of_lt hl ?_⟩
  · rw [aggregate, max_lt_iff, max_lt_iff, max_lt_iff, hc.classical_eq]
    exact ⟨hp, hu, hx, ha⟩
  · rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos m_pos _) m_small

variable [RestorePhysical] [RestoreU] [RestoreX] [RestoreLeak]

/-- Recover all scores. Handle leakage separately,
using recovery at the prescribed cutoff itself. -/
theorem ready [BenchWet] :
    ∀ᶠ F : ℕ in atTop, Ev (Continuation readingAt (domain F)) := by
  have good : ∀ᶠ F : ℕ in atTop, Ev (∀ w ∈ relaxed F, readingAt w = 0 →
      aggregate w < 1 ∧ ‖w.2.1‖ < 1) := by
    apply via_sealed
    intro _ _ _ _ _ _ _
    apply Ev.and _ ReadingOK.knob
    filter_upwards [GoodShot.course, RestorePhysical.improve, RestoreU.improve,
      RestoreX.improve, RestoreApprox.improve] with _ hc hp hu hx ha
    rw [aggregate, max_lt_iff, max_lt_iff, max_lt_iff, hc.classical_eq]
    exact ⟨hp, hu, hx, ha⟩
  filter_upwards [good, RestoreLeak.improve] with F hg h
  have hl : Ev (∀ w ∈ relaxed F, readingAt w = 0 → leakScoreAt w < m ^ F) :=
    on_zero h
  filter_upwards [VesselOK.wetOpen, VesselOK.compact, continuous_classical, BenchWet.cont,
    initialize_face F, hg, hl]
    with _ ho hk cp hc hs hg hl
  obtain ⟨cu, cx, ca, cl, cr⟩ := hc
  refine continuation ho hk (fun w hw =>
    (cp w hw).max ((cu w hw).max ((cx w hw).max (ca w hw)))) cl cr ?_ hs
  intro w hw hz
  exact ⟨⟨hw.1, (hg w hw hz).1, hl w hw hz⟩, (hg w hw hz).2⟩

end Voyage

/-- Provide the reversal contract via continuation. -/
public theorem provideReversal [Timing] [VesselOK] [Sparse] [Spring] [BenchWet] [ReadingOK]
    [RestorePhysical] [RestoreU] [RestoreX] [RestoreApprox] [RestoreLeak] :
    Reversal where
  reverseFlag hf := by
    obtain ⟨key, hk, hc⟩ := ReadingOK.cap hf
    -- Include cap calibration in the internal requirements.
    have cap : ∀ᶠ F : ℕ in atTop, Ev (∀ w ∈ relaxed F, readingAt w = 0 →
        w.1 = 1 → w.2.2.2 = 0 → ‖w.2.2.1 + key w.2.1‖ < 1) := by
      apply via_sealed
      intro _ _ _ _ _ _ _
      rw [ev_imp, ev_imp]
      exact hc
    obtain ⟨F, hr, hc'⟩ := (ready.and cap).exists
    apply gain_shot (F := F) (p := fun w => w.1 = 1 ∧ w.2.1 = 0 ∧ w.2.2.2 = 0)
    filter_upwards [hr, hk, hc'] with _ hr hk hc'
    exact hr.flag key hk (fun w hw => hc' w (relax hw))
  reverseAD _ row he := by
    obtain ⟨F, hr⟩ := ready.exists
    apply gain_shot (F := F) (p := fun w => w.1 = 1 ∧ w.2.2.1 = 0 ∧ row w.2 = 0)
    filter_upwards [hr, he] with _ hr he using hr.extra row he.1 he.2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Years.provideReversal

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
