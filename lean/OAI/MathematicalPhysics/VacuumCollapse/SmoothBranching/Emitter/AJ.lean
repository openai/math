module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.AJCylinder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Impl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.CausalEdgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalGeo

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Exit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Emission

/-!
# Jacobi readings at tip

* Rate and precision results for any null visitor.
* Tide test.
* Interface to null geodesics given on a manifold.
* Assembly: providers for `JacobiAnalysis` and `FlatAJ`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.AJ

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped RealArith
open Filter Set Topology
open scoped Asymptotics FastInstances FastInstances.Normed

section
open SmoothBranching.Extensions
open Slope Obs

variable {p : Profile} {s : Station p} {g : MatField} {T : Tail}

def Tail.path (T : Tail) (t : ℝ) : Tangent (flat 4) :=
  ⟨T.x t, T.v t⟩

def Tail.readout (T : Tail) (g : MatField) (s : ℝ) :=
  Real.log ((Lor.ofSlice g).jacNorm T.path T.a (T.L - s) s)

/-- The reading j agrees up to bounded error in log norm with the coordinate tail. -/
structure Reading (g : MatField) (T : Tail) (j : ℝ → ℝ) : Prop where
  slices : ∀ t ∈ T.I, Sliced (g (T.x t))
  match_log : ∃ C, ∀ᶠ s in 𝓝[>] 0, |j s * Real.log s - T.readout g s| ≤ C

def tube (g : MatField) : Set (V 4) :=
  {x | Coord.IsMetricAt 2 g x ∧ Sliced (g x)}

open scoped Matrix.Norms.Elementwise in
lemma tube_regular (g : MatField) : (Lor.ofSlice g).Regular 2 (tube g) := by
  apply Lor.regular_ofSlice (fun x hx => hx.2) _
    (fun x hx => hx.1.contDiffAt.contDiffWithinAt)
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hg, hs⟩
  exact (hg.eventually (by decide)).and (hg.contDiffAt.continuousAt.tendsto.eventually_sliced hs
    hg.eventually_isSymm)

section
variable [ConnectAPI]

lemma Visitor.screen (h : Visitor s g 0 T) (slice : ∀ t ∈ T.I, Sliced (g (T.x t))) :
    (Lor.ofSlice g).ScreenPath T.path T.I := by
  refine ⟨h.ord, ?_, ⟨_, tube_regular g, fun t ht => ⟨(h.geo t ht).1, slice t ht⟩⟩,
    fun t ht => (h.norm t ht).trans (neg_zero), ?_⟩
  · intro t ht
    rw [ConnectAPI.hasCov_flat_iff, zero_sub]
    exact (h.geo t ht).2
  · exact fun t ht hz => (h.forward t ht).ne' (congrFun hz 0)

variable [Slope.API] [Slope.GeoAPI] [Slope.AffAPI] [ContactAPI] [Screen.Comparison]
  {z : Z} {j : ℝ → ℝ}

lemma Orbit.read_bound (h : Orbit s g 0 T z) (test : JTest s) (reading : Reading g T j) :
    ∃ C, ∀ᶠ t in atTop, |j (T.σ t) * Real.log (T.σ t) - T.gain s g (p.index t)| ≤ C := by
  apply h.bound
  intro l u _ ph
  obtain ⟨c, cp, hc⟩ := h.speed_bound
  have late := T.late.filter_mono ph.late
  obtain ⟨A, hA⟩ := (h.screen reading.slices).log_jacNorm
    (b := T.r) (L := s.L ∘ p.index) (shift := p.shift) (s := T.σ)
    h.forward h.base (late.mono fun _ ht => (h.right ht).1)
    (Eventually.of_forall fun _ => h.scale _) (late.mono fun t ht =>
      (h.right ht).2.trans (p.shift_frac t).symm)
    ph.tendsto (h.partial_limit ph).1 ((h.partial_metric ph).of_le (by decide))
    (test.slice u ph.mem _ (h.stay_lim.mem u ph.mem)).toLorentz
    ⟨c, cp, hc.filter_mono ph.late⟩
  obtain ⟨B, hB⟩ := h.final_bound
  obtain ⟨C, hC⟩ := reading.match_log
  refine ⟨C + (A + B), ?_⟩
  filter_upwards [late, hA, hB.filter_mono ph.late, (h.limit.mono_left ph.late).eventually hC]
    with t ht a b c
  refine (abs_sub_le _ _ _).trans (add_le_add c ((abs_sub_le _ _ _).trans
    (add_le_add (show |T.readout g (T.σ t) - (Real.log (s.L (p.index t)) + T.magn g t)| ≤ A from
      ?_) ?_)))
  · rw [Tail.readout, T.L_sub, Tail.magn, Tail.η, h.left h.base]
    simp only [Tail.path, (h.right ht).2] at a
    exact a
  rw [Tail.gain, add_sub_add_left_eq_sub]
  exact b

def rate (s : Station p) (z : Z) : ℝ :=
  (-p.P + Real.log (multiplier s z)) / Real.log (theta s.g 0 z p.P)

/-- Jacobi exponent from limiting station data. -/
lemma Orbit.read (h : Orbit s g 0 T z) (test : JTest s) (reading : Reading g T j) :
    Tendsto j (𝓝[>] 0) (𝓝 (rate s z)) := by
  have ti : Tendsto (fun t => (p.index t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.index
  have pos := ti.eventually (eventually_gt_atTop (0 : ℝ))
  have e : Tendsto (fun t =>
      (j (T.σ t) * Real.log (T.σ t) - T.gain s g (p.index t)) / p.index t) atTop (𝓝 0) := by
    obtain ⟨C, bd⟩ := h.read_bound test reading
    have ct : Tendsto (fun t => C / p.index t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ti
    refine squeeze_zero_norm' ?_ ct
    filter_upwards [bd, pos] with t bt tp
    rw [Real.norm_eq_abs, abs_div, abs_of_pos tp]
    exact div_le_div_of_nonneg_right bt tp.le
  rw [← h.map, tendsto_map'_iff]
  have num := e.add (h.gain_rate.comp h.index)
  rw [zero_add] at num
  have neg := Real.log_neg (theta_pos ..) h.rate_lt
  refine (num.div h.σ_rate neg.ne).congr' ?_
  filter_upwards [h.σ_rate.eventually (gt_mem_nhds neg)] with t tl
  rw [Pi.div_apply, sub_div, Function.comp_apply, sub_add_cancel, mul_div_assoc,
    mul_div_cancel_right₀ _ tl.ne]
  rfl

end

section

variable [Slope.API] [ContactAPI]

lemma Orbit.red_pos (h : Orbit s g 0 T s.z) : 0 < rate s s.z := by
  apply div_pos_of_neg_of_neg _ (Real.log_neg (theta_pos ..) h.rate_lt)
  have lt : Real.log (multiplier s s.z) < p.P := by
    refine (Real.log_lt_iff_lt_exp h.positive).mpr (radius_le_norm.trans_lt (h.D_lt.trans ?_))
    have slow := h.slow
    rwa [Profile.ρ, Real.exp_neg, ← div_eq_inv_mul, div_lt_one (Real.exp_pos _)] at slow
  rarith [lt]

/-- Other orbits have strictly negative exponent (bridge), or positive but
still smaller exponent (sink). -/
lemma Orbit.other {z : Z} (h : Orbit s g 0 T z) (test : JTest s) (ne : z ≠ s.z) :
    rate s z < 0 ∨ 0 < rate s z ∧ rate s z ≤ 1 - 1 / p.d := by
  have neg := Real.log_neg (theta_pos ..) h.rate_lt
  rcases test.fixed z h.stay_lim h.null_lim h.fixed_lim ne with ⟨r, lt, gr⟩ |
    ⟨km, gr, r, rp, lt, ng⟩
  · left
    have gt : p.P < Real.log (multiplier s z) :=
      (Real.lt_log_iff_exp_lt h.positive).mpr (lt.trans_le (le_radius gr))
    exact div_neg_of_pos_of_neg (by rarith [gt]) neg
  right
  have lo : p.P * s.k z ≤ Real.log (multiplier s z) :=
    (Real.le_log_iff_exp_le h.positive).mpr (le_radius gr)
  have hi : Real.log (multiplier s z) < p.P :=
    (Real.log_lt_iff_lt_exp h.positive).mpr ((radius_le rp.le ng).trans_lt lt)
  refine ⟨div_pos_of_neg_of_neg (by rarith [hi]) neg, (div_le_iff_of_neg neg).mpr ?_⟩
  have step := mul_le_mul_of_nonneg_left km h.period.le
  rw [Station.k, mul_add, mul_div_cancel₀ _ h.period.ne'] at lo step
  rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul, sub_le_comm, le_div_iff₀ h.d_pos]
  rarith [lo * h.d_pos, step]

lemma Orbit.nonzero {z : Z} (h : Orbit s g 0 T z) (test : JTest s) : rate s z ≠ 0 := by
  rcases eq_or_ne z s.z with rfl | ne
  · exact h.red_pos.ne'
  rcases h.other test ne with ht | ht
  · exact ht.ne
  exact ht.1.ne'

end

/-- Precision targets and the tests needed for them. -/
structure Tests (s : Station p) (g : MatField) (f : Firmware) (scr : Script) : Prop
    extends JTest s where
  valid : f.Valid
  allows : f.Allows scr
  lo : 0 < f.lo
  d : 1 < p.d
  d_eq : p.d = f.d
  scored : ∃ (cal : Calendar) (reps : ℕ) (c : Score), f.Timed cal ∧ p.P = reps * cal.P ∧
    OnScore s g c (p.schedule f scr cal reps)

variable {f : Firmware} {scr : Script}

lemma Tests.gap (test : Tests s g f scr) : 1 - 1 / p.d < f.J scr := by
  rw [test.d_eq, Firmware.J, Firmware.j, lt_div_iff₀ test.valid.d_pos, sub_mul,
    div_mul_cancel₀ _ test.valid.d_pos.ne', Firmware.d]
  have lp := (Rat.cast_pos.mpr test.lo).trans_le test.allows.lim_mem.1
  have kp : 0 < (f.κ : ℝ) := Rat.cast_pos.mpr test.valid.κ_pos
  rarith [lp * kp]

lemma Tests.gap_pos (test : Tests s g f scr) : 0 < 1 - 1 / p.d :=
  sub_pos.mpr ((div_lt_one (zero_lt_one.trans test.d)).mpr test.d)

lemma Orbit.red_read [ConnectAPI] [Slope.API] [Slope.GeoAPI] [Slope.AffAPI] [ContactAPI]
    [Screen.Comparison] [YearAPI] [ClockAPI] [JacClockAPI]
    (h : Orbit s g 0 T s.z) (test : Tests s g f scr)
    {j : ℝ → ℝ} (reading : Reading g T j) : JReading f scr j := by
  obtain ⟨cal, reps, c, timed, P, score⟩ := test.scored
  have clock := ClockAPI.strip h.d_pos h.period (h.strip test.d score .rfl)
  rw [test.d_eq] at clock
  apply JacClockAPI.reading test.valid timed test.allows h.period P clock
  have err : (fun s' => j s' * Real.log s' - T.gain s g (p.index (T.time s'))) =O[𝓝[>] 0]
      (fun s' => totErr (p.index (T.time s'))) := by
    obtain ⟨C, bd⟩ := h.read_bound test.toJTest reading
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [h.time.eventually bd, h.rightInv] with s' hs he
    rw [he] at hs
    exact hs.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hs)
      ((one_le_totErr _).trans (le_abs_self _)))
  apply err.triangle
  simpa only [add_mul, neg_mul, one_mul, Profile.schedule, Function.comp_def, Profile.index]
    using (h.gain_error test.d score).comp_tendsto (h.index.comp h.time)

/-! ## The tide test -/

section
variable [ConnectAPI] [Slope.API] [Slope.GeoAPI] [Slope.AffAPI] [CompactAPI] [ContactAPI]
    [Screen.API] [Screen.Comparison]

lemma not_tidal (h : Visitor s g 0 T) (test : JTest s) (sl : ∀ b ∈ T.I, Sliced (g (T.x b)))
    (flat : ∀ b ∈ T.I, Coord.FlatTide g (T.x b) (T.v b)) : False := by
  have screen := h.screen sl
  -- Zero reading up to bounded log errors.
  have reading : Reading g T (fun _ => 0) := by
    refine ⟨sl, Real.log (2 * (1 + (T.L - T.a))), ?_⟩
    filter_upwards [(remaining T.L).eventually (Ico_mem_nhdsLT h.lt)] with t ht
    obtain ⟨lo, hi⟩ := screen.jacNorm_flatTide flat h.base ht t
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_pos (sub_lt_self_iff _ |>.mp ht.2)] at hi
    rw [zero_mul, zero_sub, abs_neg, Tail.readout, abs_of_nonneg (Real.log_nonneg lo)]
    exact Real.log_le_log (zero_lt_one.trans_le lo) (hi.trans (by rarith))
  obtain ⟨z, hz⟩ := h.converges
  exact hz.nonzero test (tendsto_nhds_unique (hz.read test reading) tendsto_const_nhds)

lemma tide (h : Good p s g) (test : JTest s) (sl : Slices g p.D) :
    NoFlatTide g p.D := by
  intro z stays null
  by_contra! flat
  let r := aff g 0 z
  let I := Ici (1 : ℝ)
  have one : (1 : ℝ) ∈ I := self_mem_Ici
  have tp {t} (ht : t ∈ I) : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have lives t (ht : t ∈ I) := (stays t (tp ht).le).lives
  have deriv t (ht : t ∈ I) : HasDerivWithinAt r (1 * theta g 0 z t) I t := by
    rw [one_mul]
    exact (lives t ht).aff_deriv.hasDerivWithinAt
  have strict : StrictMonoOn r I := by
    intro t ht u hu lt
    dsimp only [r]
    rw [(lives t ht).aff_comp (lives u hu)]
    exact lt_add_of_pos_right _ (mul_pos (theta_pos ..)
      (((lives t ht).move (lives u hu)).aff_pos lt))
  obtain ⟨B, bd⟩ := h.finite_aff (ge_of_eq null) (fun t ht => stays t ht.le)
  have bdd : BddAbove (r '' I) := ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact bd t (tp ht)⟩
  obtain ⟨x, v, geo, ex⟩ := toGeo isPreconnected_Ici lives deriv zero_lt_one
  let T : Tail := ⟨r 1, sSup (r '' I), x, v⟩
  have image : T.I = r '' I := by
    apply Subset.antisymm
    · intro b hb
      have ct : ContinuousOn r I := fun t ht => (deriv t ht).continuousWithinAt
      have ha := mem_image_of_mem r one
      obtain ⟨u, hu, lt⟩ := exists_lt_of_lt_csSup ⟨_, ha⟩ hb.2
      exact (isPreconnected_Ici.image r ct).ordConnected.out ha hu ⟨hb.1, lt.le⟩
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨u, lt⟩ := exists_gt t
      have hu : u ∈ I := le_trans ht lt.le
      exact ⟨strict.monotoneOn one ht ht,
        lt_csSup_of_lt bdd (mem_image_of_mem r hu) (strict ht hu lt)⟩
  have all b (hb : b ∈ T.I) : 0 < T.v b 0 ∧ sp (T.x b) ∈ p.D ∧
      bil (g (T.x b)) (T.v b) (T.v b) = -0 ∧
      Sliced (g (T.x b)) ∧ Coord.FlatTide g (T.x b) (T.v b) := by
    obtain ⟨t, ht, rfl⟩ := show b ∈ r '' I from image ▸ hb
    have hp := tp ht
    have mem := (stays t hp.le).finish
    have e := (lives t ht).b_flow
    rw [null, zero_mul, Slope.b, neg_eq_zero] at e
    dsimp only [T]
    rw [(ex t ht).1, (ex t ht).2, one_mul, bil_smul_smul, e, mul_zero]
    refine ⟨?_, ?_, (neg_zero).symm, sl t hp.le _ mem, (flat t hp).smul _⟩
    · exact (show (theta g 0 z t)⁻¹ * 1 > 0 from
        mul_pos (inv_pos.mpr (theta_pos ..)) zero_lt_one)
    rw [Slope.pos, sp_tx]
    exact mem
  refine not_tidal (T := T) (g := g) ?_ test
    (fun b hb => (all b hb).2.2.2.1) (fun b hb => (all b hb).2.2.2.2)
  have base : T.a ∈ T.I := image.symm ▸ mem_image_of_mem r one
  refine ⟨⟨ordConnected_Ico, image.symm ▸ geo, fun b hb => (all b hb).1,
    fun b hb => (all b hb).2.1, ?_⟩, h, base.2, fun b hb => (all b hb).2.2.1⟩
  rw [image]
  refine tendsto_atTop.mpr fun a => ?_
  have ha : max 1 a ∈ I := le_max_left 1 a
  filter_upwards [upperEnd_ge (mem_image_of_mem r ha), upperEnd_mem (r '' I)]
  rintro _ le ⟨t, ht, rfl⟩
  change a ≤ x (r t) 0
  rw [(ex t ht).1, Slope.pos, tx_zero]
  exact (le_max_right ..).trans ((strict.le_iff_le ha ht).mp le)

end

/-! ## Manifold interface

Transfer to any realizing chart. Here `M` can be any regular open region
containing the late shrinking chamber; it needn't be the final spacetime W.
-/

section
variable {N : Mfd 4} {G : Lor N} {M : Set N} {e : OpenPartialHomeomorph N (V 4)}
  {γ : ℝ → Tangent N}

/-- Chart relationship along a coordinate tail. -/
def Follows (e : OpenPartialHomeomorph N (V 4)) (G : Lor N) (M : Set N)
    (g : MatField) (T : Tail) (γ : ℝ → Tangent N) : Prop :=
  ∀ t ∈ T.I, Rel e G M g (γ t) (T.x t) (T.v t)

lemma visit [ConnectAPI] (h : Good p s g) (r : Realizes p e G M g)
    {a L m : ℝ} (lt : a < L) (geo : G.GeoOn γ (Ico a L))
    (hc : ∀ t ∈ Ico a L, G.IsCausal (γ t) ∧ (γ t).vec ≠ 0)
    (hn : ∀ t ∈ Ico a L, G.normSq (γ t) = -m)
    (tip : Tip p e (fun t => (γ t).base) (𝓝[<] L)) :
    ∃ T, a ≤ T.a ∧ T.L = L ∧ Visitor s g m T ∧ Follows e G M g T γ := by
  rw [← upperEnd_Ico lt] at tip
  obtain ⟨t, ht, x, v, cg, rel⟩ := to_tipGeo r (nonempty_Ico.mpr lt)
    ordConnected_Ico geo (fun u hu _ => hc u hu) tip
  have eq : Ico a L ∩ Ici t = Ico t L := by
    ext u
    exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨ht.1.trans hx.1, hx.2⟩, hx.1⟩⟩
  rw [eq] at cg rel
  refine ⟨⟨t, L, x, v⟩, ht.1, rfl, ⟨cg, h, ht.2, ?_⟩, rel⟩
  exact fun u hu => (rel u hu).norm.trans (hn u ⟨ht.1.trans hu.1, hu.2⟩)

section
variable [ConnectAPI] [Screen.API]

lemma Visitor.jacNorm (h : Visitor s g 0 T) (follows : Follows e G M g T γ)
    (path : G.ScreenPath γ T.I) {b} (hb : b ∈ T.I) (r : ℝ) :
    G.jacNorm γ T.a b r = (Lor.ofSlice g).jacNorm T.path T.a b r := by
  have reg := (follows _ h.base).regular
  have chart := (follows _ h.base).chart
  have op := e.open_source.inter reg.isOpen
  have mt : MapsTo e (e.source ∩ M) (e.target ∩ e.symm ⁻¹' M) :=
    fun x hx => ⟨e.map_source hx.1, show e.symm (e x) ∈ M by rw [e.left_inv hx.1]; exact hx.2⟩
  have iso := (G.isoEmb_chart (k := 2) chart).toLocalIso.mono op inter_subset_left mt
  rw [← iso.jacNorm_map (reg.mono op inter_subset_right) (reg.inChartOn chart)
    path (fun t ht => ⟨(follows t ht).source, (follows t ht).mem⟩) h.base hb]
  have eq : EqOn (fun t => tangentMap N (flat 4) e (γ t)) T.path T.I :=
    fun t ht => Tangent.ext (follows t ht).base (follows t ht).vel
  rw [(G.inChart e).jacNorm_congr (eq.mono (path.ord.uIcc_subset h.base hb))]
  refine (h.screen fun t ht => (follows t ht).sliced).jacNorm_homothety h.base hb zero_lt_one
    (fun t ht => ?_)
  simp only [one_smul]
  exact (follows t ht).metric

omit [ConnectAPI] in
lemma log_rebase {I : Set ℝ} (path : G.ScreenPath γ I) {x y} (hx : x ∈ I) (hy : y ∈ I) :
    ∃ C, ∀ t ∈ I, ∀ r, |Real.log (G.jacNorm γ x t r) - Real.log (G.jacNorm γ y t r)| ≤ C := by
  refine ⟨max (Real.log (G.jacNorm γ x y 1)) (Real.log (G.jacNorm γ y x 1)), fun t ht r => ?_⟩
  have le {x y} (hx : x ∈ I) (hy : y ∈ I) :
      Real.log (G.jacNorm γ x t r) - Real.log (G.jacNorm γ y t r) ≤
        Real.log (G.jacNorm γ x y 1) := by
    rw [sub_le_iff_le_add, ← Real.log_mul (path.jacNorm_pos hx hy 1).ne'
      (path.jacNorm_pos hy ht r).ne']
    exact Real.log_le_log (path.jacNorm_pos hx ht r) (path.jacNorm_mul hx hy ht r)
  exact abs_sub_le_iff.mpr ⟨le_max_of_le_left (le hx hy), le_max_of_le_right (le hy hx)⟩

lemma Visitor.reading (h : Visitor s g 0 T) (follows : Follows e G M g T γ)
    {a} (ha : a ≤ T.a) (path : G.ScreenPath γ (Ico a T.L)) :
    Reading g T (fun r => Real.log (G.jacNorm γ a (T.L - r) r) / Real.log r) := by
  have sub : T.I ⊆ Ico a T.L := Ico_subset_Ico_left ha
  obtain ⟨C, hc⟩ := log_rebase path (left_mem_Ico.mpr (ha.trans_lt h.lt)) (sub h.base)
  refine ⟨fun t ht => (follows t ht).sliced, C, ?_⟩
  filter_upwards [(remaining T.L).eventually (Ico_mem_nhdsLT h.lt),
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0)] with r hr hl
  rw [div_mul_cancel₀ _ hl.ne, Tail.readout,
    ← h.jacNorm follows (path.mono h.ord sub) hr]
  exact hc _ (sub hr) _

end

lemma scale_pos {c : ℝ} (cp : 0 < c) : Tendsto (c * ·) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero cp).ge

lemma neg_pos_side : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[<] 0) := by
  simpa only [zero_sub] using remaining 0

lemma neg_neg_side : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [neg_zero] using ht.neg,
    eventually_mem_nhdsWithin.mono fun x hx => neg_pos.mpr (show x < 0 from hx)⟩

lemma state_pos {r : ℝ} (ne : r ≠ 0) (t : ℝ) (z : Z) :
    state (pos t z) (r • vec z) = z := by
  have sp_eq : sp (r • vec z) = r • sp (vec z) := rfl
  rw [state, pos, sp_tx, Pi.smul_apply, smul_eq_mul, sp_eq, vec, tx_zero,
    mul_one, sp_tx, inv_smul_smul₀ ne]

variable {δ : ℝ → Tangent N}

/-- Identification with the tail of a given track forces red limit. -/
lemma Visitor.red {m} (h : Visitor s g m T) (follows : Follows e G M g T γ)
    {U : Set N} {i R} (lift : Lift p s g i R e G U δ)
    {c : ℝ} (cp : 0 < c)
    (same : ∀ᶠ r in 𝓝[>] 0, γ (T.L - r) = c • δ (-(c * r))) :
    Orbit s g m T s.z := by
  let r (t : ℝ) := c⁻¹ * (-R.param t)
  have tr : Tendsto r atTop (𝓝[>] 0) :=
    (scale_pos (inv_pos.mpr cp)).comp (neg_neg_side.comp lift.limit)
  have eq : R.η =ᶠ[atTop] T.η := by
    filter_upwards [eventually_ge_atTop R.t₀, tr.eventually same,
      (remaining T.L |>.comp tr).eventually (Ico_mem_nhdsLT h.lt)] with t ht he hr
    change T.L - r t ∈ T.I at hr
    have : -(c * r t) = R.param t := by
      dsimp only [r]
      rw [mul_inv_cancel_left₀ cp.ne', neg_neg]
    rw [this] at he
    have ex : T.x (T.L - r t) = R.pos t := by
      rw [← (follows _ hr).base, he]
      exact lift.base ht
    have ev : T.v (T.L - r t) = (c * (R.speed t)⁻¹) • vec (R.η t) := by
      rw [← (follows _ hr).vel]
      change (γ _).coord N e = _
      rw [he, Tangent.coord_smul, lift.vel ht, Track.vel, smul_smul]
    have et := h.left hr
    rw [Tail.τ, ex, Track.pos, Slope.pos, tx_zero] at et
    rw [Tail.η, et, ex, ev, Track.pos, state_pos (mul_pos cp (inv_pos.mpr
      (lift.speed_pos t ht))).ne']
  exact ⟨h, h.toGood.stays, h.null, h.fixed, lift.track_seam.congr' (eq.comp_tendsto h.a_tendsto)⟩

open scoped _root_.Matrix in
lemma chart_ext {u v : Tangent N} (chart : IsChart N 1 e)
    (hu : u.base ∈ e.source) (hv : v.base ∈ e.source)
    (he : e u.base = e v.base) (eq : u.coord N e = v.coord N e) : u = v := by
  have b := e.injOn hu hv he
  apply Tangent.ext b
  unfold Tangent.coord at eq
  rw [b] at eq
  have a := congrArg (jac (flat 4) N e.symm (e v.base) *ᵥ ·) eq
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, chart.jac_left_inv hv,
    Matrix.one_mulVec, Matrix.one_mulVec] at a

lemma Orbit.mates [Slope.API] [Slope.GeoAPI]
    (h : Orbit s g 0 T s.z) (follows : Follows e G M g T γ)
    {M' : Set N} {U : Tail} (k : Orbit s g 0 U s.z) (follows' : Follows e G M' g U δ) :
    ∃ c > 0, ∀ᶠ r in 𝓝[>] 0, γ (T.L - r) = c • δ (U.L - c * r) := by
  obtain ⟨c, cp, same⟩ := h.same k
  refine ⟨c, cp, ?_⟩
  filter_upwards [same, (remaining T.L).eventually (Ico_mem_nhdsLT h.lt),
    ((remaining U.L).comp (scale_pos cp)).eventually (Ico_mem_nhdsLT k.lt)] with r eq hr hr'
  have l := follows _ hr
  have l' := follows' _ hr'
  refine chart_ext l.chart_one l.source l'.source (l.base.trans (eq.1.trans l'.base.symm)) ?_
  rw [Tangent.coord_smul]
  exact l.vel.trans (eq.2.trans (congrArg (c • ·) l'.vel.symm))

/-! ## Maximal Jacobi exponent -/

lemma rem_map (L : ℝ) : Filter.map (L - ·) (𝓝[>] 0) = 𝓝[<] L := by
  apply le_antisymm (remaining L)
  have ht : Tendsto (L - ·) (𝓝[<] L) (𝓝[>] 0) := by
    have hs : Tendsto (fun t => t) (𝓝[<] L) (𝓝 L) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hs.const_sub L, ?_⟩
    exact eventually_mem_nhdsWithin.mono fun t h => sub_pos.mpr (show t < L from h)
  have inc := Filter.map_mono (m := (L - ·)) ht
  rwa [Filter.map_map, show (L - ·) ∘ (L - ·) = id from funext (sub_sub_cancel L),
    Filter.map_id] at inc

lemma tip_of_same {v : Tangent N} {L} (tip : Tip p e (fun t => (γ t).base) (𝓝[<] 0))
    (same : G.SameTail M v L γ) : Tip p e (G.pos M v) (𝓝[<] L) := by
  obtain ⟨c, cp, hs⟩ := same
  have ht := neg_pos_side.comp (scale_pos cp)
  rw [← rem_map L]
  have eq : ∀ᶠ s in 𝓝[>] 0, G.pos M v (L - s) = (γ (-(c * s))).base :=
    hs.mono fun _ he => (congrArg Tangent.base he).trans rfl
  refine ⟨eventually_map.mpr ?_, tendsto_map'_iff.mpr ((tip.2.comp ht).congr' ?_)⟩
  · filter_upwards [eq, ht.eventually tip.1] with _ he hg
    rwa [he]
  filter_upwards [eq] with _ he
  simp only [Function.comp_apply, he]

variable [Lor.GeoAPI]

variable {v : Tangent N} {L : ℝ}

lemma flow_screen (reg : G.Regular 2 M) (null : G.normSq v = 0) (ne : v.vec ≠ 0) :
    G.ScreenPath (G.flow M v) (G.life M v) :=
  ⟨G.life_ordConnected .., reg.geoOn_flow _, ⟨_, reg, fun _ h => Lor.Lives.pos_mem h⟩,
    fun _ h => (Lor.Lives.normSq_flow h reg).trans null,
    fun _ h => Lor.Lives.flow_vec_ne_zero h reg ne⟩

lemma regular_end [Screen.API] {U : Set N} (reg : G.Regular 2 U) (sub : M ⊆ U)
    (final : G.FinalNull M v L) (endpt : G.Lives U v L) :
    Tendsto (G.j M v L) (𝓝[>] 0) (𝓝 0) := by
  have path := flow_screen reg final.null final.ne
  have mem := (remaining L).eventually (Ico_mem_nhdsLT final.pos)
  have ct := path.continuousOn_jacNorm endpt.zero (x := (L, 0)) ⟨endpt, trivial⟩
  have t : Tendsto (fun s => (L - s, s)) (𝓝[>] 0) (𝓝[G.life U v ×ˢ univ] (L, 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(tendsto_nhdsWithin_iff.mp (remaining L)).1.prodMk_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id), ?_⟩
    exact mem.mono fun _ hs => ⟨(final.lives _ hs).mono sub, trivial⟩
  have norm : Tendsto (fun s => G.jacNorm (G.flow M v) 0 (L - s) s) (𝓝[>] 0)
      (𝓝 (G.jacNorm (G.flow U v) 0 L 0)) := by
    refine ((ct.tendsto).comp t).congr' ?_
    filter_upwards [mem] with s hs
    exact G.jacNorm_congr (fun _ hr => ((final.lives _ hs).of_mem hr).flow_mono reg sub)
  exact (norm.log (path.jacNorm_pos endpt.zero endpt _).ne').div_atBot Real.tendsto_log_nhdsGT_zero

lemma emitter_future {a : ℝ} (emit : G.IsEmitter M true false a γ) {t} (ht : t ∈ Ioo a 0)
    (reg : G.Regular 2 M) :
    G.FinalNull M (γ t) (-t) ∧ G.SameTail M (γ t) (-t) γ := by
  have mem : MapsTo (fun t => (γ t).base) (Ioo a 0) M := fun _ => emit.mem _
  refine ⟨⟨emit.causal t ht, emit.norm t ht, emit.ne t ht, neg_pos.mpr ht.2, ?_⟩, 1, one_pos, ?_⟩
  · intro s hs
    have hu : s + t ∈ Ioo a 0 :=
      ⟨ht.1.trans_le (le_add_of_nonneg_left hs.1), by rarith [hs.2]⟩
    simpa only [add_sub_cancel_right] using emit.geo.lives mem (ordConnected_Ioo.uIcc_subset ht hu)
  filter_upwards [neg_pos_side.eventually (Ioo_mem_nhdsLT emit.neg)] with s hs
  rw [one_mul, one_smul, show -t - s = -s - t by simp [sub_eq_add_neg, add_comm]]
  exact emit.geo.flow_sub reg mem (ordConnected_Ioo.uIcc_subset ht hs)

variable [ConnectAPI] [Screen.API]

lemma visit_final (h : Good p s g) (r : Realizes p e G M g)
    (final : G.FinalNull M v L) (tip : Tip p e (G.pos M v) (𝓝[<] L)) :
    ∃ T, T.L = L ∧ Visitor s g 0 T ∧ Follows e G M g T (G.flow M v) ∧
      Reading g T (G.j M v L) := by
  have path := (flow_screen r.regular final.null final.ne).mono ordConnected_Ico
    (fun _ => final.lives _)
  obtain ⟨T, start, rfl, vis, fol⟩ := visit (m := 0) h r final.pos path.geo
    (fun _ ht => ⟨(final.lives _ ht).isCausal r.regular final.causal, path.ne _ ht⟩)
    (fun _ ht => (path.null _ ht).trans (neg_zero).symm) tip
  exact ⟨T, rfl, vis, fol, vis.reading fol start path⟩

variable [Slope.API] [Slope.GeoAPI] [Slope.AffAPI] [CompactAPI] [ContactAPI]
    [Screen.Comparison] [YearAPI] [ClockAPI] [JacClockAPI]

theorem jacobi (k : Orbit s g 0 T s.z) (test : Tests s g f scr)
    (fol : Follows e G M g T γ) (zero : T.L = 0)
    {R} (lift : Lift p s g false R e G M γ)
    (tip : Tip p e (fun t => (γ t).base) (𝓝[<] 0))
    {a} (emit : G.IsEmitter M true false a γ)
    {U : Set N} (sub : M ⊆ U) (reg : G.Regular 2 U)
    (exit : ∀ v L, G.FinalNull M v L → G.Lives U v L ∨ Tip p e (G.pos M v) (𝓝[<] L)) :
    Jacobi f scr G M a γ := by
  have r := lift.toRealizes
  have red (v L) (final : G.FinalNull M v L) (same : G.SameTail M v L γ) :
      JReading f scr (G.j M v L) := by
    obtain ⟨T, rfl, h, follows, reading⟩ := visit_final k.toGood r final (tip_of_same tip same)
    obtain ⟨c, cp, hs⟩ := same
    exact (h.red follows lift cp hs).red_read test reading
  have jp := test.gap_pos.trans test.gap
  refine ⟨emit.neg, jp, ?_, red, _, test.gap, ?_⟩
  · intro t ht
    obtain ⟨final, same⟩ := emitter_future emit ht lift.regular
    exact ⟨final, fun hl => jp.ne (tendsto_nhds_unique (regular_end reg sub final (hl.mono sub))
      (red _ _ final same).tends), same⟩
  · intro v L final notSame
    rcases exit v L final with ok | hit
    · exact ⟨0, test.gap_pos.le, regular_end reg sub final ok⟩
    obtain ⟨T', rfl, h, follows, reading⟩ := visit_final k.toGood r final hit
    obtain ⟨z, hz⟩ := h.converges
    refine ⟨_, ?_, hz.read test.toJTest reading⟩
    have ne : z ≠ s.z := by
      rintro rfl
      have hs := hz.mates follows k fol
      rw [zero] at hs
      exact notSame (by simpa only [zero_sub, Lor.SameTail] using hs)
    exact (hz.other test.toJTest ne).elim (fun lt => (lt.trans test.gap_pos).le) And.right

end

/-! ## Workspace assembly -/

open World

variable {w : Workspace} {M : Set w.N} {γ : ℝ → Tangent w.N} {m : ℝ}

structure Companion (w : Workspace) (M : Set w.N) (γ : ℝ → Tangent w.N)
    (s : Station p) (g : MatField) (m : ℝ) (T : Tail) : Prop where
  orbit : Orbit s g m T s.z
  zero : T.L = 0
  follows : Follows w.ic w.g M g T γ
  tracker : Tracker w p M γ

lemma Companion.time (k : Companion w M γ s g m T) :
    w.emitTime γ =ᶠ[𝓝[>] 0] T.time := by
  filter_upwards [(remaining T.L).eventually (Ico_mem_nhdsLT k.orbit.lt)] with r hr
  have eq := (k.follows _ hr).base
  rw [Workspace.emitTime, Tail.time, Tail.τ, ← eq, k.zero, zero_sub]

lemma in_chart (h : Orbit s g m T s.z) (follows : Follows w.ic w.g M g T γ) (zero : T.L = 0) :
    ∀ᶠ t in atTop, Rel w.ic w.g M g (γ (-T.σ t)) (T.x (T.r t)) (T.v (T.r t)) := by
  filter_upwards [T.late] with t ht
  have eq := T.L_sub t
  rw [zero, zero_sub] at eq
  rw [eq]
  exact follows _ (h.right ht).1

lemma Companion.emit (k : Companion w M γ s g m T) :
    (∀ᶠ t in atTop, w.emitTime γ (T.σ t) = t) ∧
    ∀ᶠ t in atTop, w.emitState γ (T.σ t) = T.η t := by
  rw [← eventually_and]
  filter_upwards [in_chart k.orbit k.follows k.zero, T.late] with t r ht
  rw [Workspace.emitTime, Workspace.τ, Workspace.emitState, r.base, Tangent.coord, r.vel]
  exact ⟨(k.orbit.right ht).2, rfl⟩

lemma scale_neg {c : ℝ} (cp : 0 < c) : Tendsto (c * ·) (𝓝[<] 0) (𝓝[<] 0) := by
  simpa only [Function.comp_def, mul_neg, neg_neg] using
    neg_pos_side.comp ((scale_pos cp).comp neg_neg_side)

lemma scale_samples (h : Good p s g) (sam : Samples p w.ic γ) {c : ℝ} (cp : 0 < c) :
    Samples p w.ic (fun t => c • γ (c * t)) := by
  obtain ⟨f, x, lim, rate, tends, ev⟩ := sam
  refine ⟨_, x, (scale_neg (inv_pos.mpr cp)).comp lim, ?_, tends, ?_⟩
  · have r : Tendsto (fun n => Real.log c⁻¹ / p.a n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h.a_tendsto
    have t := r.add rate
    rw [zero_add] at t
    refine t.congr' ?_
    filter_upwards [lim.eventually eventually_mem_nhdsWithin] with n hn
    change f n < 0 at hn
    rw [Function.comp_apply, ← mul_neg, Real.log_mul (inv_ne_zero cp.ne') (neg_ne_zero.mpr hn.ne),
      add_div]
  · filter_upwards [ev] with n hn
    rw [Function.comp_apply, mul_inv_cancel_left₀ cp.ne']
    exact hn

variable [Slope.API] [Slope.GeoAPI] [Slope.AffAPI]

lemma Companion.cov (k : Companion w M γ s g m T) :
    Tendsto (fun r => Real.log ‖spatialCov w (γ (-r))‖ / w.emitTime γ r)
      (𝓝[>] 0) (𝓝 (-(2 - p.d))) := by
  rw [← k.orbit.map, tendsto_map'_iff]
  refine k.orbit.cov_rate.congr' ?_
  filter_upwards [T.late, in_chart k.orbit k.follows k.zero] with t ht r
  rw [Function.comp_apply, spatialCov, Workspace.emitTime, Workspace.τ, r.base,
    (k.orbit.right ht).2, r.metric.self_of_nhds, Tangent.coord, r.vel]
  rfl

lemma companion [Lor.GeoAPI] [ConnectAPI]
    (h : Good p s g) (frame : w.Frame) (hd : p.D = disk)
    {i a R} (chip : w.Chip p M true i a γ) (lift : Lift p s g i R w.ic w.g M γ)
    {c : ℝ} (cp : 0 < c) :
    ∃ T, Companion w M (fun t => c • γ (c * t)) s g (if i then c ^ 2 else 0) T := by
  let δ (t : ℝ) := c • γ (c * t)
  let m : ℝ := if i then c ^ 2 else 0
  have tip : w.Tip (fun t => (δ t).base) (𝓝[<] 0) :=
    ⟨(scale_neg cp).eventually chip.tip.1, chip.tip.2.comp (scale_neg cp)⟩
  obtain ⟨b, bl, bn⟩ := exists_between (div_neg_of_neg_of_pos chip.emitter.neg cp)
  have maps : MapsTo (c * ·) (Ico b 0) (Ioo a 0) := fun _ ht =>
    ⟨(div_lt_iff₀' cp).mp (bl.trans_le ht.1), mul_neg_of_pos_of_neg cp ht.2⟩
  have geo : w.g.GeoOn δ (Ico b 0) := chip.emitter.geo.scale _ maps
  have causal (t) (ht : t ∈ Ico b 0) : w.g.IsCausal (δ t) ∧ (δ t).vec ≠ 0 :=
    ⟨Cone.causal.smul (chip.emitter.causal _ (maps ht)) cp.le,
      smul_ne_zero cp.ne' (chip.emitter.ne _ (maps ht))⟩
  have norm (t) (ht : t ∈ Ico b 0) : w.g.normSq (δ t) = -m := by
    have : w.g.normSq (δ t) = c ^ 2 * w.g.normSq (γ (c * t)) := bil_smul_smul ..
    rw [this, chip.emitter.norm _ (maps ht)]
    cases i <;> simp [m]
  obtain ⟨T, _, zero, vis, fol⟩ := visit h lift.toRealizes bn geo causal norm
    ((frame.tip_iff hd).mp tip)
  have orb : Orbit s g m T s.z := by
    apply vis.red fol lift cp
    refine Eventually.of_forall fun r => ?_
    rw [zero, zero_sub, ← mul_neg]
  have ev := neg_pos_side.eventually (Ico_mem_nhdsLT bn)
  have rel := in_chart orb fol zero
  refine ⟨T, orb, zero, fol, show Tracker w p M δ from
    ⟨⟨b, bn, geo.mono Ioo_subset_Ico_self⟩,
      ev.mono (fun _ ht => (causal _ ht).1), ev.mono (fun _ ht => (causal _ ht).2),
      ev.mono (fun _ ht => chip.emitter.mem _ (maps ht)), tip,
      scale_samples h chip.samples cp, ?_, ?_, ?_⟩⟩
  · obtain ⟨ε, ep, he⟩ := orb.inner hd
    rw [← orb.map]
    refine ⟨ε, ep, eventually_map.mpr ?_⟩
    filter_upwards [rel, he] with t r ht
    rwa [r.base]
  · obtain ⟨C, hp, hc⟩ := orb.speed_bound
    rw [← orb.map]
    refine ⟨C, hp, eventually_map.mpr ?_⟩
    filter_upwards [rel, hc] with t r ht
    rwa [Tangent.coord, r.vel]
  · obtain ⟨C, hc⟩ := orb.vel_bound
    rw [← orb.map]
    refine ⟨C, eventually_map.mpr ?_⟩
    filter_upwards [rel, hc] with t r ht
    rwa [Tangent.coord, r.vel]

variable [YearAPI] [ClockAPI]

lemma twin (test : Tests s g f scr) {γ : Bool → ℝ → Tangent w.N} {U : Tail}
    (k : Companion w M (γ false) s g 0 T) (l : Companion w M (γ true) s g m U) :
    TrackerPair w p M γ := by
  let C i := cond i U T
  constructor
  · rintro (_ | _)
    · exact k.tracker
    · exact l.tracker
  · obtain ⟨_, _, _, _, _, score⟩ := test.scored
    refine ClockAPI.twin (σ := Tail.σ ∘ C) (v := Tail.speed ∘ C)
      k.orbit.d_pos k.orbit.period ?_ (l.orbit.comparable k.orbit test.d)
    rintro (_ | _)
    · exact k.orbit.strip test.d score k.time
    · exact l.orbit.strip test.d score l.time
  · refine ⟨Tail.σ ∘ C, fun i => ?_, ?_⟩
    · cases i
      · exact ⟨k.orbit.map, k.emit.1⟩
      · exact ⟨l.orbit.map, l.emit.1⟩
    · have h : Tendsto (fun t => U.η t - T.η t) atTop (𝓝 0) := by
        apply k.orbit.by_phase
        intro _ _ _ ph
        simpa only [sub_self] using
          (l.orbit.partial_limit ph).1.sub (k.orbit.partial_limit ph).1
      refine h.congr' ?_
      filter_upwards [k.emit.2, l.emit.2] with t h₀ h₁ using congrArg₂ (· - ·) h₁.symm h₀.symm

variable [Lor.GeoAPI] [ConnectAPI] [Screen.API] [CompactAPI] [ContactAPI]
  [Screen.Comparison] [JacClockAPI] [ShootAPI] [JacobiAPI] [WindsAPI]

theorem inputs (h : Good p s g) (curv : s.Curvature true) (test : Tests s g f scr)
    (hd : p.D = disk) (ang : Tangential s.g s.z f.period f.κ scr.lim) (mark : s.MarksRed) :
    AJInputs f scr p s.g g := by
  intro w M frame op sub chamber matchG exit
  have r := frame.realizes M op chamber sub hd matchG
  choose R γ lift emit tip samples using emit_track r h curv
  let a (i : Bool) := (R i).param (R i).t₀
  have chip (i) : w.Chip p M true i (a i) (γ i) :=
    ⟨emit i, (frame.tip_iff hd).mpr (tip i), samples i⟩
  obtain ⟨T, k⟩ : ∃ T, Companion w M (γ false) s g 0 T := by
    simpa using companion h frame hd (chip false) (lift false) one_pos
  refine ⟨a, γ, chip, jacobi k.orbit test k.follows k.zero (lift false) (tip false) (emit false)
    sub frame.regular (fun v L final => (exit v L final).imp_right (frame.tip_iff hd).mp), ?_, ?_⟩
  · intro c cp
    obtain ⟨_, l⟩ := companion h frame hd (chip true) (lift true) cp
    exact twin test k l
  · refine ⟨?_, s, rfl, mark, h, curv, ang, R false, (lift false).toTracks, fun _ ht =>
      ⟨(lift false).source ht, (lift false).base ht, (lift false).vel ht⟩⟩
    simpa only [test.d_eq, Firmware.d, sub_sub_cancel] using k.cov

theorem makeAPI : JacobiAnalysis where
  noFlatTide := tide
  aj := by
    intro p s g f scr cal reps c valid allow timed lo κ period d disk h curv test score
    have dgt : 1 < p.d := by
      have lt : (f.κ : ℝ) < 1 := by exact_mod_cast κ
      rw [d, Firmware.d]
      rarith [lt]
    exact inputs h curv
      ⟨test, valid, allow, lo, dgt, d, cal, reps, c, timed, period, score⟩ disk

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Emitter.AJ.makeAPI

end

open Lor Obs World

variable [GeoAPI] {w : Workspace} {M : Set w.N}

/-! ## Exit and launch for the flat development -/

theorem pre_exit [PathTheory] [LimitAPI] [Cau.EdgeGeoAPI] {B : Set w.N} {F : Sky w.N}
    (hw : w.Good) (hb : w.Pre B) (ok : F.Ok w.g w.h w.P w.D) :
    w.ExitAJ (B ∩ w.P) := by
  intro p L final
  apply or_iff_not_imp_left.mpr
  intro stop
  have reg := hw.regular.mono (hb.open_M hw) inter_subset_right
  have start := left_mem_Ico.mpr final.pos
  have hc := (reg.causalOn_pos final.causal).mono (fun _ => final.lives _)
  rw [hw.same.causalOn] at hc
  rw [← upperEnd_Ico final.pos]
  rcases hb.exit hw ordConnected_Ico ⟨0, start⟩ hc
    (fun _ ht => (final.lives _ ht).pos_mem.1) with ⟨x, hx, ht⟩ | tip
  · have sub : Ico 0 L ⊆ w.g.life w.P p :=
      fun _ ht => (final.lives _ ht).mono inter_subset_right
    have eq : w.g.life w.P p ∩ Ici 0 = Ico 0 L := by
      refine Subset.antisymm ?_ (subset_inter sub Ico_subset_Ici_self)
      rintro t ⟨hl, t0⟩
      exact ⟨t0, lt_of_not_ge (fun ge => stop
        (Lives.of_mem hl (mem_uIcc.mpr (.inl ⟨final.pos.le, ge⟩))))⟩
    have lim : Tendsto (w.g.pos w.P p) (upperEnd (w.g.life w.P p)) (𝓝 x) := by
      rw [← upperEnd_inter_Ici (sub start), eq]
      exact ht.congr' ((upperEnd_mem _).mono fun _ hs =>
        ((final.lives _ hs).pos_mono hw.regular inter_subset_right).symm)
    have hp := Lives.base_mem (sub start)
    have np : x ∉ w.P := fun xp =>
      hw.regular.no_endpoint hp final.ne (.inl rfl) xp lim
    obtain ⟨_, hm, he, fit⟩ := ok.edge x ⟨hx, np⟩
    exact (stop ((Cau.EdgeGeoAPI.exclusion hw.regular hw.same fit.«matches»
      hm he hp final.causal lim).1 (mem_Ici.mpr final.pos.le))).elim
  · exact tip

variable {p : Profile} {q : Tangent w.N} {L : ℝ} {γ : ℝ → Tangent w.N}

lemma incomplete (hw : w.Frame) (reg : w.g.Regular 2 M) (trk : Tracker w p M γ)
    (same : w.g.SameTail M q L γ) : ¬w.g.Lives M q L := by
  intro ok
  obtain ⟨c, cp, hs⟩ := same
  obtain ⟨K, hc, nk⟩ := exists_compact_mem_nhds (w.g.pos M q L)
  have here := ((ok.continuousAt_path reg).tendsto.comp
    (tendsto_nhdsWithin_iff.mp (remaining L)).1).eventually (eventually_mem_set.mpr nk)
  have away := (neg_pos_side.comp (scale_pos cp)).eventually (hw.escape_tip trk.tip K hc)
  obtain ⟨s, he, hi, ho⟩ := (hs.and (here.and away)).exists
  change (w.g.flow M q (L - s)).base ∈ K at hi
  rw [he] at hi
  exact ho hi

lemma coord_ct (hw : w.Frame) {t} (live : w.g.Lives M q t) (reg : w.g.Regular 2 M)
    (hi : w.g.pos M q t ∈ w.I) :
    ContinuousAt (fun t => (w.g.flow M q t).coord w.N w.ic) t := by
  have flow : ContinuousAt (w.g.flow M q) t :=
    (live.continuousAt_flow reg).comp (continuousAt_const.prodMk continuousAt_id)
  have chart : IsChart w.N 1 w.ic := hw.ibox.chart.of_le (by decide)
  have mem : w.g.flow M q t ∈ chart.lift.source := hw.ibox.source hi
  simpa only [Function.comp_def, IsChart.lift_apply, tangentCoords, Tangent.coord,
    ContinuousLinearEquiv.symm_apply_apply] using
    (((vprod 4 4).symm.continuousAt.comp ((chart.lift.continuousAt mem).comp flow)).snd)

lemma runs [PathTheory] (hw : w.Frame) (reg : w.g.Regular 2 M) (sub : M ⊆ w.P)
    (trk : Tracker w p M γ) (same : w.g.SameTail M q L γ) (final : w.g.FinalNull M q L)
    (base : q.base ∈ range w.σ) :
    RunsRed w M γ q L := by
  obtain ⟨C, vel⟩ := trk.vel
  let f (t : ℝ) := (L - t) * ‖(w.g.flow M q t).coord w.N w.ic‖
  have tail : ∀ᶠ t in 𝓝[<] L, w.g.pos M q t ∈ w.I ∧ f t ≤ C := by
    obtain ⟨c, cp, hs⟩ := same
    rw [← rem_map L, eventually_map]
    filter_upwards [hs, (scale_pos cp).eventually vel,
      (neg_pos_side.comp (scale_pos cp)).eventually trk.tip.1] with s he v i
    unfold f Lor.pos
    rw [sub_sub_cancel, he, Tangent.coord_smul, norm_smul, Real.norm_eq_abs, abs_of_pos cp,
      ← mul_assoc, mul_comm s c]
    exact ⟨i, v⟩
  have caus := (reg.causalOn_pos final.causal).mono (fun _ => final.lives _)
  rw [hw.same.causalOn] at caus
  have mem : MapsTo (w.g.pos M q) (Ico 0 L) w.W :=
    fun _ ht => hw.DW (hw.PD (sub (final.lives _ ht).pos_mem))
  have later {s t} (hs : s ∈ Ico 0 L) (ht : t ∈ Ico 0 L) (le : s ≤ t) :=
    caus.causal_of_le mem le (ordConnected_Ico.out hs ht)
  have stays (t) (ht : t ∈ Ico 0 L) : w.g.pos M q t ∈ w.I := by
    have ev : ∀ᶠ s in 𝓝[<] L, s ∈ Ico t L := Ico_mem_nhdsLT ht.2
    obtain ⟨s, hs, i, _⟩ := (ev.and tail).exists
    apply hw.past_I (later ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1) i
    apply hw.start_cut.future_nonneg (later (left_mem_Ico.mpr final.pos) ht ht.1)
    rw [hw.range_σ] at base
    rw [pos_zero]
    exact base.2.ge
  refine ⟨final, incomplete hw reg trk same, same, stays, ?_⟩
  have ct : ContinuousOn f (Ico 0 L) := fun t ht =>
    ((continuousAt_const.sub continuousAt_id).mul (coord_ct hw (final.lives t ht) reg
      (stays t ht)).norm).continuousWithinAt
  obtain ⟨a, ha, sub⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp tail
  obtain ⟨A, hA⟩ := isCompact_Icc.bddAbove_image (ct.mono (Icc_subset_Ico_right ha))
  refine ⟨max A C, fun t ht => ?_⟩
  rcases le_total t a with h | h
  · exact le_max_of_le_left (hA (mem_image_of_mem _ ⟨ht.1, h⟩))
  · exact le_max_of_le_right (sub ⟨h, ht.2⟩).2

variable [PathTheory]

lemma rerun (hw : w.Frame) (reg : w.g.Regular 2 M) (sub : M ⊆ w.P)
    (trk : Tracker w p M γ) (same : w.g.SameTail M q L γ) (final : w.g.FinalNull M q L)
    {t} (ht : w.g.Lives M q t) (base : w.g.pos M q t ∈ range w.σ)
    {c : ℝ} (cp : 0 < c) :
    RunsRed w M γ (c • w.g.flow M q t) ((L - t) / c) := by
  have lt : t < L := lt_of_not_ge fun ge => incomplete hw reg trk same
    (ht.of_mem (mem_uIcc.mpr (.inl ⟨final.pos.le, ge⟩)))
  refine runs hw reg sub trk ?_ ?_ base
  · obtain ⟨d, dp, eq⟩ := same
    refine ⟨c * d, mul_pos cp dp, ?_⟩
    have ev := (remaining L).eventually (Ico_mem_nhdsLT final.pos)
    filter_upwards [(scale_pos cp).eventually eq, (scale_pos cp).eventually ev] with s e hs
    have shift : c * ((L - t) / c - s) = L - c * s - t := by
      rw [mul_sub, mul_div_cancel₀ _ cp.ne', sub_right_comm]
    have old := final.lives _ hs
    have new := ht.sub reg old
    rw [← shift] at new
    rw [new.flow_smul reg, shift, ht.flow_sub reg old, e, smul_smul, ← mul_assoc, mul_comm d c]
  · refine ⟨Cone.causal.smul (ht.isCausal reg final.causal) cp.le, ?_,
      smul_ne_zero cp.ne' (ht.flow_vec_ne_zero reg final.ne), div_pos (sub_pos.mpr lt) cp,
      fun s hs => Lives.smul ((ht.add_iff reg).mp ?_)⟩
    · have : w.g.normSq (c • w.g.flow M q t) = c ^ 2 * w.g.normSq (w.g.flow M q t) :=
        bil_smul_smul ..
      rw [this, ht.normSq_flow reg, final.null, mul_zero]
    · have lo := le_add_of_nonneg_right (a := t) (mul_nonneg cp.le hs.1)
      rcases le_total 0 (t + c * s) with pos | neg
      · exact final.lives _ ⟨pos, by rarith [(lt_div_iff₀' cp).mp hs.2]⟩
      · exact ht.of_mem (mem_uIcc.mpr (.inr ⟨lo, neg⟩))

theorem makeFlat [LimitAPI] [Cau.EdgeGeoAPI] : FlatAJ where
  exit := pre_exit
  launch := by
    intro w M p γ a hw sub mg chip trk
    have reg := hw.regular.mono mg.isOpen sub
    obtain ⟨b, hb⟩ := nonempty_Ioo.mpr chip.emitter.neg
    obtain ⟨final, same⟩ := emitter_future chip.emitter hb reg
    obtain ⟨t, ht, base⟩ := mg.cauchy.exists_pos_mem reg (chip.emitter.mem b hb)
      final.causal final.ne
    exact ⟨w.g.flow M (γ b) t, base, fun _ cp =>
      ⟨_, rerun hw.toFrame reg sub trk same final ht base cp⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Emitter.AJ.makeFlat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.AJ
