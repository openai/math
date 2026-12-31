module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelMemory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondLineup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymSlope -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Listening -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondTailLinPullEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassUniform

-- internal

/-!
# Reading estimates

Past ray integration respects sufficiently slow exponential envelopes,
using linearized contact alignment. Compare [V] H5, I1.

Even though momentum grows exponentially in the past, the integrand of
the reading decays exponentially, by linearized contact alignment
(`silent_variation`, `deep`). At high order combine this with H3.
The comoving width along the ray costs only O(1) in H3 wedge estimates,
using nonzero limiting displacement (`Air.cold`, `Cold.high`). Thus
get crude all-order derivative bounds like O(1/d) on the integrand
(d depth), then exponential decay by interpolation. Use differentiation
under the integral. All estimates respect sufficiently slow envelopes
on the solution: with envelope at sampling time the crude cost is a
factor of O(1/d), and we get exponential decay even relative to the
envelope at a fixed later time. We work on phase launches reaching
nonpolar past infinity from inside the horizon, then specialize to ports.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section

open Kernel ER Tail Wedge Set MeasureTheory
variable {c : Source.Config}

namespace Station
open Veil Aug

public section

/-- Fixed-lobby read estimate, uniform in echoes. Use the solution norms
of `Memory`; for all-order estimates also the H3 force class.
Here `I` is the past time set on which estimates are desired. -/
structure Audible (s : Station c) (D : Drum) (R ε : ℝ) : Prop where
  low {G} {I : ℋ (Set ℝ)} {w : ℋ (ℝ → ℝ)} {f : ℋ TenF} {x : ℋ (Run c ℝ)}
    (he : Tail.Envelope G ε I w) (h : s.Kept G I w f x)
    (q : Port) (_ : s.Inlet R q) (n : ℋ ℤ) (T : ℝ) (ht : q.time < T)
    (hi : Ev (T+n*s.L ∈ I)) (p : ℋ Port) (hp : Cv p q) :
    Ev (let r := p.shift (n*s.L)
        IntegrableOn (rate s.glass (s.orbit.linPull x) r) (Iic r.time)) ∧
    G.Dom (s.orbit.reading x (p.shift (n*s.L))) (w (T + n*s.L))

  high {G} {I : ℋ (Set ℝ)} {w : ℋ (ℝ → ℝ)} {f : ℋ TenF} {x : ℋ (Run c ℝ)}
    (he : Tail.Envelope G ε I w) (h : s.Retained G I w true f x)
    (hf : WSmooth G D I w (order c - 1) (f ∘ s.orbit.phi))
    (q : Port) (_ : s.Inlet R q) (n : ℋ ℤ) (T : ℝ) (ht : q.time < T)
    (hi : Ev (T+n*s.L ∈ I)) (p : ℋ Port) (hp : Cv p q) :
    G.Sym ⊤ (fun z : Port => s.orbit.reading x (z.shift (n*s.L))) p 1 (w (T + n*s.L))

end

end Station

-- begin internal

namespace Listening
open scoped Dominance
open Station Gauge Source Ray Cyl Filter
open Aug (Run)
open scoped Topology Accelerate

variable {G : Gauge} {s : Station c} [c.Ready] {D : Drum} {k : ℕ∞}

/-! ## The two levels of estimates, and the crude bound -/

/-- The integral density as a function of sampled phase, before negating. -/
def sounder (s : Station c) (x : Run c ℝ) (n : ℤ) (a : Sample) : ℝ :=
  variation s x (a.1+n*s.L) (fly s a)

/-- Small exponent (in depth), also used to set the admissible growth rate. -/
def slack (s : Station c) := 0.1 * αs s.v 0

def rateExp (s : Station c) := slack s * s.v.κ

lemma slack_bounds (hs : s.Good) :
    0 < slack s ∧ 0 < rateExp s ∧ rateExp s ≤ s.v.κ := by
  obtain ⟨h, h'⟩ := hs.source.weights 0
  have h1 : 0 < slack s := by unfold slack; positivity
  have h2 : slack s ≤ 1 := by unfold slack; linarith only [h']
  exact ⟨h1, mul_pos h1 hs.source.pos, mul_le_of_le_one_left hs.source.pos.le h2⟩

/-- The assumptions. For zero-order estimates on the reading we need
low bounds only, as in `Kept`; for all orders, add an H3 extension of
the pullback variation from the wedge. -/
structure Hearing (s : Station c) (D : Drum) (G : Gauge) (I : ℋ (Set ℝ)) (w : ℋ (ℝ → ℝ))
    (x : ℋ (Run c ℝ)) (k : ℕ∞) : Prop where
  deck : s.Deck D
  env : Envelope G (rateExp s) I w
  kept : ∃ f : ℋ TenF, s.Kept G I w f x
  levels : k = 0 ∨ (k = ⊤ ∧
    ∃ f : ℋ TenF, WSmooth G D I w (Source.m s.v) f ∧
      Ev (∀ y : X 4, y 0 ∈ I → y ∈ D.wedge → s.orbit.linPull x y = f y))

variable {I : ℋ (Set ℝ)} {w : ℋ (ℝ → ℝ)} {x : ℋ (Run c ℝ)}

namespace Hearing
open scoped Source.Config
variable (h : Hearing s D G I w x k)
include h

lemma low (y : ℋ (X 4)) (hy : Ev (y ∈ tube 1)) (ht : Ev (y 0 ∈ I)) :
    G.Sym (c.N+2) (tensor (s.orbit.linPull x)) y 1 (w (y 0)) := by
  obtain ⟨_, hk⟩ := h.kept
  have hs := h.deck.good
  have lo := hs.linPull_pointwise hy (hk.slots _ ht)
    (hk.g _ ((hy.and ht).mono fun h => ⟨_, h, rfl⟩))
  exact (lo.lower (by budget c [])).clm unpackCLM

lemma pulled {a : ℋ Sample} (ha : Cold s a) {n : ℋ ℤ} (hn : Ev (a.1+n*s.L ∈ I)) :
    G.Sym k (fun y => tensor (s.orbit.linPull x) (eventAt s n y)) a 1 (w (a.1+n*s.L)) := by
  have hd := h.deck
  have hs := hd.good
  have ht := ha.fits_one (G := G) hs n
  rcases h.levels with rfl | ⟨rfl, f, hf, he⟩
  · have hm : Ev (eventAt s n a ∈ tube 1) := (ha.advance hs n).mono fun h => h.tube_mem hs
    exact ((h.low _ hm hn).lower bot_le).comp (ht.lower le_top)
  apply ((ha.high hd hs.source.m_positive.le hf hn).clm unpackCLM).congr
  evt [hn, he, h.kept.choose_spec.past, ht.uc 0 le_top, ha.wedge hd n] with hn he hi ht hw
  have hu := ht.continuousAt
  filter_upwards [
    hu (mem_interior_iff_mem_nhds.mp hw.1),
    (tendsto_pi_nhds.mp hu 0) (hi.open_set.mem_nhds hn)] with y hy hi
  exact congrArg unpack (he _ hi hy)

lemma crude {a : ℋ Sample} (ha : Cold s a) {n : ℋ ℤ} (hn : Ev (a.1+n*s.L ∈ I)) :
    G.Sym k (sounder s x n) a 1 ((dep s a)⁻¹ * w (a.1+n*s.L)) :=
  ((ha.note_bound h.deck n).of_ordinary.lower le_top).bilinear (h.pulled ha hn) (.id ℝ _)

/-! ## Vanishing contacts and gain in value -/

lemma off_bound (t : ℋ ℝ) (ht : Ev (t ∈ I)) {y : ℋ Stage} (hy : Cv y pole) :
    G.Sym (c.N+2) (off (variation s x t)) y 1 (w t) := by
  have hs := h.deck.good
  have hz : Cv y.1 focus := hy.fst_nhds
  have hx : Ev (X.cons t y.1 ∈ tube 1) := by
    have h0 := hz.post (by fun_prop : ContinuousAt (X.cons 0) focus)
    simpa [tube, rad] using h0.ev (mem_interior_iff_mem_nhds.mp (focus_mem hs 0))
  have hd : G.Fits (c.N+2) (fun z => X.cons t z.1) y 1 1 :=
    ((Drift.const t).xcons Drift.id.fst).fits_one
  obtain ⟨⟨_, hc, hT⟩, hg⟩ := glass_low hs hx
  have hp : CAt (c.N+2) (fun z => ratio z.2) pole := by unfold ratio CAt; fun_prop
  have hi := (hd.postSym hg.of_ordinary).prodMk (Drift.id.post_smooth_cv hy hp)
  have hn := hi.drift.post_smooth_cv (hc.prodMk_nhds (hy.post hp.continuousAt))
    ((note_reg hT (ratio_ne _)).lower le_top)
  simpa only [one_mul] using! hn.bilinear (hd.postSym (h.low _ hx ht)) (.id ℝ _)

lemma gain {a : ℋ Sample} (ha : Cold s a) {n : ℋ ℤ} (hn : Ev (a.1+n*s.L ∈ I)) :
    G.Dom (sounder s x n a) (w (a.1+n*s.L) * dep s a ^ (4 * slack s)) := by
  obtain ⟨r, z, hd, hz, _, _, hz0⟩ := ha.limits
  by_cases hr : r = 0
  · subst r
    let t : ℋ ℝ := a.1+n*s.L
    have hs := h.deck.good
    have hv : Ev (Silent c (variation s x t)) :=
      h.kept.choose_spec.lin.mono fun hx => silent_variation hs hx rfl t
    rw [show 4 * slack s = 0.4 * αs s.v 0 by unfold slack; ring]
    simp only [sounder, fly_eq]
    exact deep hs.source hd (Ev.all (dp ..)) hz (hz0 rfl) hv (fun _ hy => h.off_bound t hn hy)
  · refine (h.crude ha hn).val.trans ?_
    dominance only [ha.bounded, hd.lower_dom hr, Ev.all (dp s a)]

end Hearing

/-! ## Preparing to integrate: fixed domain and exponential bound -/

/-- Sample by time relative to launch. -/
def lag (t : ℝ) (l : Launch) : Sample := (t + l.1, l)

namespace Hearing
variable (h : Hearing s D G I w x k)
  {l : Launch} (hl : Air s l) {T : ℝ} (ht : l.1 < T) {n : ℋ ℤ} (hi : Ev (T+n*s.L ∈ I))
include h hl ht hi

/-- The cost of moving the envelope to the fixed reference time is a small
loss in powers of depth. -/
lemma lag_window {p : ℋ Launch} (hp : Cv p l) {u : ℋ ℝ} (hu : Ev (u ∈ Iic 0)) :
    let a : ℋ Sample := lag u p
    let t : ℋ ℝ := a.1+n*s.L
    Cold s a ∧ Ev (t ∈ I) ∧
      ∀ r : ℝ, G.Dom (w t * dep s a ^ r)
        (w (T+n*s.L) * depth s.v 0 u ^ (r - slack s)) := by
  intro a t
  have ha : Ev (a.1 ≤ a.2.1) := hu.mono fun h => add_le_of_nonpos_left h
  have ht' : Ev (t ≤ T+n*s.L) := by
    evt [ha, (show Cv p.1 l.1 from hp.fst_nhds).ev (gt_mem_nhds ht)] with ha hp
    exact add_le_add_left (ha.trans (le_of_lt hp)) _
  refine ⟨hl.cold h.deck.good hp ha, ?_, fun r => ?_⟩
  · evt [h.kept.choose_spec.past, ht', hi] with hm ht hi
    exact hm.lower ht hi
  let C := fun q => Real.exp (rateExp s * (T-q) + r * s.v.κ * q)
  have hc : Cv (C p.1) (C l.1) :=
    Cv.post hp.fst_nhds (by unfold C; fun_prop)
  refine ((h.env.past (ht'.and hi)).mul_right (dep s a ^ r)).trans ?_
  have he [Cur] :
      w (T+n*s.L) * Real.exp (rateExp s * (T+n*s.L-t)) * dep s a ^ r =
      w (T+n*s.L) * depth s.v 0 u ^ (r - slack s) * C p.1 := by
    unfold C
    rw [dep, depth_rpow, depth_rpow, mul_assoc, mul_assoc (w _), ← Real.exp_add, ← Real.exp_add]
    simp only [t, add_sub_add_right_eq_sub, a, lag, rateExp, sub_zero]
    congr 2
    ring
  simp only [he]
  dominance only [hc.dom]

/-- With this parametrization and fixed envelope, both low and high
bounds are available on the whole launch monad. Interpolation gives
an integrable exponential majorant, including for all derivatives at
the high level. -/
lemma lag_gain {p : ℋ Launch} (hp : Cv p l) {u : ℋ ℝ} (hu : Ev (u ∈ Iic 0)) :
    Ev (ContinuousAt (fun t => sounder s x n (lag t p)) u) ∧
    G.Sym k (fun q => sounder s x n (lag u q)) p 1 (w (T+n*s.L) * Real.exp (rateExp s * u)) := by
  have hs := h.deck.good
  let W : ℋ ℝ := w (T+n*s.L)
  let d : ℋ ℝ := depth s.v 0 u
  have hd : Ev (0 < d) := Ev.all (depth_pos ..)
  have hd' : G.Dom d 1 := by
    apply Dom.of_le
    evt [hu, hd]
    rw [Real.norm_eq_abs, abs_of_pos hd, abs_one]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hs.source.pos.le (by simpa using hu))
  let F : ℋ (Launch → ℝ) := fun q => sounder s x n (lag u q)
  have hw := h.lag_window hl ht hi hp hu
  constructor
  · evt [(h.crude hw.1 hw.2.1).uc 0 bot_le] with hc
    exact hc.continuousAt.comp' (f := fun t => lag t p) (by unfold lag; fun_prop)
  have lo (q : ℋ Launch) (hq : Cv q l) :
      G.Dom (F q) (W * d ^ (4 * slack s - slack s)) := by
    obtain ⟨ha, hb, hc⟩ := h.lag_window hl ht hi hq hu
    exact (h.gain ha hb).trans (hc _)
  have high (q : ℋ Launch) (hq : Cv q l) :
      G.Sym k F q 1 (W * d ^ (-1 - slack s)) := by
    obtain ⟨ha, hb, hc⟩ := h.lag_window hl ht hi hq hu
    refine ((h.crude ha hb).comp (f := lag u)
      (((Drift.const u).add Drift.id.fst).prodMk Drift.id).fits_one).mono ?_
    exact (hc (-1)).congr (Ev.all (by
      intro
      rw [Real.rpow_neg (dp s _).le, Real.rpow_one, mul_comm]))
  have he [Cur] : Real.exp (rateExp s * u) = d ^ slack s := by
    simp [rateExp, d, depth_rpow]
  simp only [he]
  have hlt : slack s < 4 * slack s - slack s := by linarith only [(slack_bounds hs).1]
  rcases h.levels with rfl | ⟨rfl, _⟩
  · refine (Drift.build0 (high p hp).uc).sym ?_
    exact (lo p hp).trans (by dominance! only [hlt, hd, hd'])
  exact interp hp hlt hd hd' lo high

end Hearing

/-! ## Integration -/

/-- Near the limit point `a`, suppose the family has continuous dependence
on the integration variable, and symbols in the parameter variable with an
integrable majorant. Integrate these symbols. -/
theorem integrate {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [Finite ι] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {S : Set ℝ} {f : ℋ (E → ℝ → F)} {M : ℋ ℝ} {w : ℝ → ℝ}
    {a : E} {p : ℋ E} (hp : Cv p a)
    (hs : MeasurableSet S) (hw : IntegrableOn w S)
    (hf : ∀ x : ℋ E, Cv x a → ∀ t : ℋ ℝ, Ev (t ∈ S) →
        Ev (ContinuousAt (f x) t) ∧
        G.Sym k (fun y => f y t) x 1 (M * w t)) :
    Ev (IntegrableOn (f p) S) ∧
    G.Sym k (fun y => ∫ t in S, f y t) p 1 M := by
  -- Apply uniform integration on an infinitesimal ball around p.
  obtain ⟨r, hr, hr'⟩ := exists_pos_cv_zero
  let B : ℋ (Set E) := Metric.ball p r
  have hB (y : ℋ E) (hy : Ev (y ∈ B)) : Cv y a :=
    hp.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (hy.mono fun h => (dist_comm ..).trans_le (Metric.mem_ball.mp h).le) hr)
  have h : Ev (∀ y ∈ B, ∀ t ∈ S, ContinuousAt (f y) t) :=
    Ev.forall_imp.mpr fun y hy => Ev.forall_imp.mpr fun t ht => (hf y (hB y hy) t ht).1
  exact sym_integral_uniform (hr'.mono fun hr => Metric.ball_mem_nhds p hr)
    (h.mono fun hc y hy => ContinuousOn.aestronglyMeasurable
      (fun t ht => (hc y hy t ht).continuousWithinAt) hs)
    (Ev.all (ae_restrict_mem hs))
    (MassDom.majorant hw M)
    (fun y hy t ht => (hf y (hB y hy) t ht).2)

/-! ## The reading -/

lemma reading_lag (hs : s.Good) {p : Port} (hp : Air s (point s p))
    (x : Run c ℝ) (n : ℤ) :
    let q := p.shift (n*s.L)
    let f := fun u => sounder s x n (lag u (point s p))
    s.orbit.reading x q = -(∫ u in Iic 0, f u) ∧
    (IntegrableOn f (Iic 0) →
      IntegrableOn (Kernel.rate s.glass (s.orbit.linPull x) q) (Iic q.time)) := by
  intro q f
  let R := Kernel.rate s.glass (s.orbit.linPull x) q
  have hm := (measurePreserving_add_right volume q.time).restrict_preimage
    (s := Iic q.time) measurableSet_Iic
  rw [show (· + q.time) ⁻¹' Iic q.time = Iic 0 by ext; simp] at hm
  have he := (MeasurableEquiv.addRight q.time).measurableEmbedding
  have ha : (fun u => R (u+q.time)) =ᵐ[volume.restrict (Iic 0)] (fun u => -f u) := by
    refine (ae_restrict_mem measurableSet_Iic).mono fun u hu => ?_
    change R (u + (p.time + n*s.L)) = -f u
    rw [← add_assoc]
    exact rate_note hs hp.pilot _ _ (add_le_of_nonpos_left hu)
  exact ⟨(hm.integral_comp he R).symm.trans ((integral_congr_ae ha).trans (integral_neg f)),
    fun hf => (hm.integrable_comp_emb he).mp (hf.integrable.neg.congr ha.symm)⟩

lemma Hearing.result (h : Hearing s D G I w x k)
    {R : ℝ} (hl : s.Lobby R) {q : Port} (hq : s.Inlet R q)
    {T : ℝ} (ht : q.time < T) {n : ℋ ℤ} (hi : Ev (T+n*s.L ∈ I))
    {p : ℋ Port} (hp : Cv p q) :
    Ev (let r := p.shift (n*s.L)
        IntegrableOn (Kernel.rate s.glass (s.orbit.linPull x) r) (Iic r.time)) ∧
    G.Sym k (fun z : Port => s.orbit.reading x (z.shift (n*s.L))) p 1 (w (T+n*s.L)) := by
  have hs := h.deck.good
  obtain ⟨ha, hc⟩ := inlet_air hs hl hq
  obtain ⟨hf, hg⟩ := integrate (f := fun l u => sounder s x n (lag u l))
    (hp.post hc.continuousAt) measurableSet_Iic
    (integrableOn_exp_mul_Iic (slack_bounds hs).2.1 0)
    (fun _ hp _ hu => h.lag_gain ha ht hi hp hu)
  have hm := hp.ev (hl.inlet_near hs hq)
  constructor
  · evt [hf, hm]
    exact (reading_lag hs (inlet_air hs hl hm).1 x n).2 hf
  refine (hg.comp (Drift.id.post_smooth_cv hp (hc.lower le_top)).drift.fits_one).neg.congr ?_
  evt [hm]
  exact (hl.inlet_near hs hm).mono fun _ hb =>
    (reading_lag hs (inlet_air hs hl hb).1 x n).1

end Listening

-- end internal

namespace Station
public section

open Listening in -- internal
theorem Deck.audible [c.Ready] {s : Station c} {D R} (hd : s.Deck D) (hl : s.Lobby R) :
    ∃ ε > 0, s.Audible D R ε := /-impl-/ by
  refine ⟨_, (slack_bounds hd.good).2.1, ?_, ?_⟩
  · intro G I w f x he h q hq n T ht hi p hp
    have hh : Hearing s D G I w x 0 := ⟨hd, he, ⟨f, h⟩, Or.inl rfl⟩
    obtain ⟨ha, hg⟩ := hh.result hl hq ht hi hp
    exact ⟨ha, hg.val⟩
  · intro G I w f x he h hf q hq n T ht hi p hp
    have he' : Envelope G s.v.κ I w := by
      refine ⟨he.nonneg, fun {t u} hs => (he.past hs).mono ?_⟩
      evt [hs]
      rw [abs_mul, abs_mul, Real.abs_exp, Real.abs_exp]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (slack_bounds hd.good).2.2 (sub_nonneg.mpr hs.1))) (abs_nonneg _)
    have hh : Hearing s D G I w x ⊤ :=
      ⟨hd, he, ⟨f, h.toKept⟩,
        Or.inr ⟨rfl, hd.linPull_interior (h.history hd.good D) he' hf⟩⟩
    exact (hh.result hl hq ht hi hp).2

end

end Station

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
