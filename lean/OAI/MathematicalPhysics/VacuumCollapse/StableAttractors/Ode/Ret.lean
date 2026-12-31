module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.RetDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODERhythm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.FlowCongr

-- internal

/-!
# Stable retarded systems

On a past half-line consider y' = A y + f with bounded f and exponentially
stable A (not a priori bounded). We get:

* `Stable.hasDerivAt`, `Stable.past`, `Stable.eq_ret`: unique bounded
  solution, by Duhamel and decay.
* `Stable.eventually`, `Stable.pastReg`: with bounded derivatives of
  A and f in time and parameters, the solution is likewise regular.
* `UStable.perturb`, `UStable.sym_ret`: robustness and joint symbols.

Trick: put the solution integral in terms of lag r ≤ 0 from current time.
Then we need estimates for derivatives of its kernel (at fixed lag).
This reduces to fixed-endpoint propagator estimates. We have exponential
decay at order zero, and keep half the exponent through all orders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

open scoped Dominance

open Set Function Filter
open scoped Topology

variable {P E ι : Type} {k : ℕ∞}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]

section Standard

/-! ### Qualitative regularity on a half-line -/

variable {s t : ℝ} {p : P} {f : P → ℝ → E}

public theorem PastReg.mono (h : PastReg k f p t) (hs : s ≤ t) : PastReg k f p s := /-impl-/ by
  intro n hn
  obtain ⟨C, h⟩ := h n hn
  exact ⟨C, h.mono fun _ h r hr => h r (hr.trans hs)⟩

public theorem PastReg.cat (h : PastReg k f p t) : CAt k (uncurry f) (p, t) := /-impl-/ by
  refine CAt.of_nat fun n hn => ?_
  obtain ⟨_, h⟩ := h n hn
  exact (h.self_of_nhds t le_rfl).1

public theorem PastReg.past (h : PastReg k f p t) : Past (f p) t := /-impl-/ by
  obtain ⟨C, h⟩ := h 0 zero_le
  replace h := h.self_of_nhds
  exact ⟨fun r hr => (h r hr).1.comp _ (contDiffAt_const.prodMk contDiffAt_id),
    C, fun r hr => (h r hr).2 [] le_rfl⟩

/-- Uniform symbols on a past cylinder imply internal past regularity;
the parameter neighborhood can be infinitesimal! -/
public theorem UPastReg.of_local [Fintype ι] {f : ℋ (P → ℝ → E)} {p : ℋ P}
    {t : ℋ ℝ} {U : ℋ (Set P)} (G : Gauge) (hU : Ev (U ∈ 𝓝 p))
    (h : ∀ z : ℋ P, Ev (z ∈ U) → ∀ r : ℋ ℝ, Ev (r ≤ t) →
      G.Sym k (uncurry f) (z, r) 1 1) :
    UPastReg k f p t := /-impl-/ by
  intro n hn
  obtain ⟨C, hC, _⟩ := Gauge.Dom.exists_big G
  have b : Ev (∀ z ∈ U, ∀ r ≤ t,
      CAt n (uncurry f) (z, r) ∧
      ∀ w : List (ι ⊕ Unit), w.length ≤ n → ‖pds w (uncurry f) (z, r)‖ ≤ |C|) := by
    refine Ev.forall_imp.mpr fun z hz => Ev.forall_imp.mpr fun r hr => ?_
    have g := h z hz r hr
    refine (g.uc n hn).and (Ev.forall_words fun w hw => ?_)
    simpa [Pi.one_def] using (g.bound w ((Nat.cast_le.mpr hw).trans hn)).factor_big hC
  evt [b, hU]
  exact fun _ hi => ⟨_, (eventually_mem_set.mpr hU).mono fun z hz r hr =>
    ⟨(b z hz r hr).1.lower hi, fun w hw => (b z hz r hr).2 w (hw.trans (Nat.cast_le.mp hi))⟩⟩

section Test
variable {T : ℝ}

/-- Ordinary symbols, testing past regularity. -/
public theorem PastReg.test {n : ℕ∞} (hf : PastReg n f p T) {q : ℋ P} {t : ℋ ℝ}
    (hq : Cv q p) (ht : Ev (t ≤ T)) :
    ordinary.Sym n (uncurry f) (q, t) 1 1 := /-impl-/ by
  constructor
  · intro k hk
    obtain ⟨_, h⟩ := hf k hk
    exact ((hq.ev h).and ht).mono fun h => (h.1 _ h.2).1
  · intro w hw _
    obtain ⟨C, hC⟩ := hf w.length hw
    apply Gauge.Dom.of_const (C := C)
    evt [hq.ev hC, ht] with h ht
    simpa [Pi.one_def] using (h _ ht).2 w le_rfl

-- begin internal

omit [Axes P ι] [NormedSpace ℝ P] in
theorem window {q : ℋ P} (h : Cv q p) :
    ∃ U : ℋ (Set P), Ev (U ∈ 𝓝 q) ∧ ∀ x : ℋ P, Ev (x ∈ U) → Cv x p := by
  obtain ⟨ε, he, hp⟩ := exists_pos_cv_zero
  exact ⟨Metric.ball q ε, hp.mono fun hp => Metric.ball_mem_nhds _ hp,
    fun x hx => h.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (hx.mono fun hx => (dist_comm ..).trans_le (Metric.mem_ball.mp hx).le) he)⟩

-- end internal

public theorem pastReg_from_tests [Fintype ι] {n : ℕ∞}
    (h : ∀ {q : ℋ P} {t : ℋ ℝ}, Cv q p → Ev (t ≤ T) →
      ordinary.Sym n (uncurry f) (q, t) 1 1) : PastReg n f p T := /-impl-/ by
  obtain ⟨U, hu, hc⟩ := window (cv_const (a := p))
  have g : UPastReg n f p T := .of_local ordinary hu (fun _ hx _ => h (hc _ hx))
  exact fun k hk => Ev.const_iff.mp (g k hk) k le_rfl

end Test

-- begin internal

theorem PastReg.testPlus {q : ℋ P} {T r : ℋ ℝ} (hf : PastReg k f p t)
    (hq : Cv q p) (hT : Cv T t) (hr : Ev (r ≤ T)) :
    ordinary.Sym k (uncurry f) (q, r) 1 1 := by
  by_cases h : Ev (r ≤ t)
  · exact hf.test hq h
  have hc : Cv r t := tendsto_of_tendsto_of_tendsto_of_le_of_le' cv_const hT
    ((Ev.not_iff.mpr h).mono fun hn => (not_le.mp hn).le) hr
  exact (CvJet.fixed hf.cat (hq.prodMk_nhds hc)).sym

-- end internal

public theorem PastReg.eventually [Fintype ι] {n : ℕ} (h : PastReg k f p t) (hn : n ≤ k) :
    ∀ᶠ q in 𝓝 (p, t), PastReg n f q.1 q.2 := /-impl-/ by
  refine eventually_of_follows fun z hz => ?_
  obtain ⟨U, hu, hc⟩ := window hz.fst_nhds
  exact UPastReg.of_local ordinary hu (fun _ hx _ => h.testPlus (hc _ hx) hz.snd_nhds) n hn

/-- Parameter continuity uniform on a half-line. -/
public theorem PastReg.cv_sub [Fintype ι] (hp : PastReg 1 f p t) {q : ℋ P} {T r : ℋ ℝ}
    (hq : Cv q p) (hT : Cv T t) (hr : Ev (r ≤ T)) :
    Cv (f q r - f p r) 0 := /-impl-/ by
  have hd : ordinary.Dom (f q r - f p r) ‖q - p‖ :=
    Gauge.Dom.self_norm.one_segment (f := fun x => f x r) fun z hz =>
      (hp.testPlus (cv_segment cv_const hq hz) hT hr).curryL.drift
  exact hd.cv_zero (by simpa using (hq.sub (cv_const (a := p))).norm)

-- begin internal

open MeasureTheory

theorem room {I : Set ℝ} (h : I ∈ 𝓝 t) : ∃ T > t, Icc t T ⊆ I := by
  exact mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds h)

/-! ### Translation -/

theorem prop_shift (A : ℝ → E →L[ℝ] E) (s t d : ℝ) :
    prop A (s + d) (t + d) = prop (fun u => A (u + d)) s t :=
  congrFun (flow_shift (c := d) (w := fun r U => (A r).comp U)
    (v := fun r U => (A (r + d)).comp U) (fun _ => rfl)) _

theorem integral_translate (f : ℝ → E) (s d : ℝ) :
    (∫ x in Iic (s + d), f x) = ∫ x in Iic s, f (x + d) := by
  rw [← (measurePreserving_add_right volume d).setIntegral_preimage_emb
    (Homeomorph.addRight d).measurableEmbedding]
  rw [show (fun x => x + d) ⁻¹' Iic (s + d) = Iic s by ext; simp]

-- end internal

variable {A : ℝ → E →L[ℝ] E} {g : ℝ → E}

public theorem ret_shift {A' : ℝ → E →L[ℝ] E} {g' : ℝ → E} {d : ℝ}
    (h : ∀ s < t, A' (s + d) = A s ∧ g' (s + d) = g s) :
    ∀ s < t, ret A' g' (s + d) = ret A g s := /-impl-/ by
  intro s hs
  rw [ret, ret, integral_translate]
  refine setIntegral_congr_fun measurableSet_Iic fun r hr => ?_
  rw [prop_shift, (h r (lt_of_le_of_lt hr hs)).2]
  rw [prop_restrict (b := A)]
  rw [uIcc_of_le hr]
  intro v hv
  exact (gt_mem_nhds (hv.2.trans_lt hs)).mono fun x hx => (h x hx).1

public theorem Past.mono (h : Past g t) (hs : s ≤ t) : Past g s := /-impl-/ by
  obtain ⟨hc, C, hb⟩ := h
  exact ⟨fun _ hr => hc _ (le_trans hr hs), C, fun _ hr => hb _ (hr.trans hs)⟩

public theorem Stable.mono (h : Stable A t) (hs : s ≤ t) : Stable A s := /-impl-/ by
  obtain ⟨hc, δ, hδ, C, hb⟩ := h
  exact ⟨fun _ hr => hc _ (le_trans hr hs), δ, hδ, C, fun _ hr => hb _ (hr.trans hs)⟩

/-! ### Qualitative exponential stability -/

-- begin internal

variable {δ C : ℝ}

-- Quantified stability (decay exponent δ, prefactor C).

structure Slack (A : ℝ → E →L[ℝ] E) (t δ C : ℝ) : Prop where
  cont : COn 0 A (Iic t)
  pos : 0 < δ
  amp : 1 ≤ C
  prop_le (r) (hr : r ≤ t) (s) (hs : s ≤ r) :
    ‖prop A s r‖ ≤ C * Real.exp (-δ * (r - s))

theorem Stable.slack (h : Stable A t) : ∃ δ C, Slack A t δ C := by
  obtain ⟨hc, δ, hd, C, hp⟩ := h
  exact ⟨δ, max C 1, hc, hd, le_max_right .., fun r hr s hs =>
    (hp r hr s hs).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le)⟩

theorem Slack.stable (h : Slack A t δ C) : Stable A t :=
  ⟨h.cont, δ, h.pos, C, h.prop_le⟩

theorem Slack.mono (h : Slack A t δ C) (hs : s ≤ t) : Slack A s δ C :=
  ⟨(h.stable.mono hs).1, h.pos, h.amp, fun r hr => h.prop_le r (hr.trans hs)⟩

theorem coeff_past (h : COn 0 A (Iic t)) {r} (hs : s ≤ t) (hr : r ≤ t) : Coeff A s r :=
  fun _ hu => h _ (le_trans hu.2 (max_le hs hr))

theorem Stable.coeff (h : Stable A t) {r} (hs : s ≤ t) (hr : r ≤ t) : Coeff A s r :=
  coeff_past h.1 hs hr

theorem Past.extend (h : Past g t) : ∃ T > t, Past g T := by
  obtain ⟨hc, C, hb⟩ := h
  have ht := hc t self_mem_Iic
  obtain ⟨T, hT, he⟩ := room ((ht.ev_nat).and (ht.continuousAt.norm.eventually
    (gt_mem_nhds ((hb t le_rfl).trans_lt (lt_add_one _)))))
  refine ⟨T, hT, fun r hr => ?_, C + 1, fun r hr => ?_⟩
  · exact (le_total r t).elim (hc r) fun hs => (he ⟨hs, hr⟩).1
  exact (le_total r t).elim (fun hs => (hb _ hs).trans (lt_add_one _).le)
    fun hs => (he ⟨hs, hr⟩).2.le

theorem cascade (a b c δ : ℝ) :
    Real.exp (-δ * (c - b)) * Real.exp (-δ * (b - a)) = Real.exp (-δ * (c - a)) := by
  rw [← Real.exp_add, ← mul_add, sub_add_sub_cancel]

theorem Stable.extend [CompleteSpace E] (h : Stable A t) : ∃ T > t, Stable A T := by
  obtain ⟨δ, C, g⟩ := h.slack
  have he : ∀ᶠ z in 𝓝 (t, t), CAt 0 A z.1 ∧
      ‖prop A z.1 z.2‖ < 2 * Real.exp (-δ * (z.2 - z.1)) := by
    refine (continuousAt_fst.eventually ((g.cont t self_mem_Iic).ev_nat)).and ?_
    refine ((h.coeff le_rfl le_rfl).continuousAt.norm.eventually_lt
      (g := fun z => 2 * Real.exp (-δ * (z.2 - z.1))) (by fun_prop) ?_ :)
    simp only [uncurry_apply_pair, prop_self, sub_self, mul_zero, Real.exp_zero, mul_one]
    exact lt_of_le_of_lt (ContinuousLinearMap.norm_id_le ..) (by norm_num)
  obtain ⟨_, hl, _, hr, he⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨T, hT, hs⟩ := room (inter_mem hl hr)
  have hc : COn 0 A (Iic T) := by
    intro r hr
    rcases le_total r t with hr' | hr'
    · exact h.1 r hr'
    have p := hs ⟨hr', hr⟩
    exact (he (a := (r, r)) ⟨p.1, p.2⟩).1
  refine ⟨T, hT, hc, δ, g.pos, 2 * C, fun r hr s hs' => ?_⟩
  have hC := g.amp
  rcases le_total r t with rt | rt
  · exact (g.prop_le r rt s hs').trans
      (mul_le_mul_of_nonneg_right (by linarith only [hC]) (by positivity))
  have tail (u) (hu : u ∈ Icc t T) :=
    (he (a := (u, r)) ⟨(hs hu).1, (hs ⟨rt, hr⟩).2⟩).2.le
  rcases le_total t s with ts | ts
  · exact (tail s ⟨ts, hs'.trans hr⟩).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hC]) (by positivity))
  rw [← (h.coeff ts le_rfl).prop_trans (coeff_past hc hT.le hr)]
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans
    ((mul_le_mul (tail t ⟨le_rfl, hT.le⟩) (g.prop_le t le_rfl s ts)
      (norm_nonneg _) (by positivity)).trans ?_)
  rw [mul_mul_mul_comm, cascade]

section
variable [CompleteSpace E]

theorem Stable.extend_past (h : Stable A t) (hg : Past g t) :
    ∃ T > t, Stable A T ∧ Past g T := by
  obtain ⟨b, hb, h⟩ := h.extend
  obtain ⟨c, hc, hg⟩ := hg.extend
  exact ⟨_, lt_min hb hc, h.mono (min_le_left ..), hg.mono (min_le_right ..)⟩

theorem measurable_past (h : ∀ r ≤ t, CAt 0 A r ∧ CAt 0 g r) :
    AEStronglyMeasurable (fun r => prop A r t (g r)) (volume.restrict (Iic t)) := by
  refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) measurableSet_Iic
  have hc := coeff_past (fun _ hr => (h _ hr).1) hr le_rfl
  exact (hc.hasDerivAt_left.continuousAt.clm_apply (h r hr).2.continuousAt).continuousWithinAt

theorem Slack.bound (h : Slack A t δ C) (hg : Past g t)
    {D : ℝ} (hD : ∀ r ≤ t, ‖g r‖ ≤ D) :
    IntegrableOn (fun r => prop A r t (g r)) (Iic t) ∧
    ‖ret A g t‖ ≤ C * D / δ := by
  have hc := measurable_past fun _ hr => ⟨h.cont _ hr, hg.1 _ hr⟩
  let L := C * D * Real.exp (-(δ * t))
  have ha : ∀ᵐ r ∂(volume.restrict (Iic t)), ‖prop A r t (g r)‖ ≤ L * Real.exp (δ * r) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with r hr
    refine ((prop A r t).le_opNorm _).trans
      ((mul_le_mul (h.prop_le t le_rfl r hr) (hD r hr) (norm_nonneg _)
        (mul_nonneg (zero_le_one.trans h.amp) (by positivity))).trans ?_)
    unfold L
    rw [mul_assoc (C * D), ← Real.exp_add]
    exact le_of_eq (by ring_nf)
  have hi := (integrableOn_exp_mul_Iic h.pos t).const_mul L
  refine ⟨hi.mono' hc ha,
    (norm_integral_le_of_norm_le hi ha).trans ?_⟩
  rw [integral_const_mul, integral_exp_mul_Iic h.pos]
  unfold L
  rw [← mul_div_assoc, mul_assoc (C * D), ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

theorem Stable.split (h : Stable A t) (hg : Past g t) (hs : s ≤ t) :
    ret A g t = prop A s t (ret A g s) + ∫ r in s..t, prop A r t (g r) := by
  obtain ⟨_, _, m⟩ := h.slack
  obtain ⟨_, hd⟩ := hg.2
  have hi := (m.bound hg hd).1
  have hj := ((m.mono hs).bound (hg.mono hs) (fun _ hr => hd _ (hr.trans hs))).1
  rw [add_comm, ← sub_eq_iff_eq_add,
    ← intervalIntegral.integral_Iic_sub_Iic (hi.mono_set (Iic_subset_Iic.mpr hs)) hi,
    ret, ret, sub_right_inj, ← (prop A s t).integral_comp_comm hj]
  refine setIntegral_congr_fun measurableSet_Iic fun r hr => ?_
  rw [← (h.coeff (le_trans hr hs) hs).prop_trans (h.coeff hs le_rfl)]
  rfl

end

-- end internal

variable [CompleteSpace E]

public theorem Stable.hasDerivAt (h : Stable A t) (hg : Past g t) :
    HasDerivAt (ret A g) (A t (ret A g t) + g t) t := /-impl-/ by
  obtain ⟨T, ht, h, hg⟩ := h.extend_past hg
  obtain ⟨s, hs⟩ := exists_lt t
  have hd := (h.coeff (hs.trans ht).le le_rfl).duhamel_hasDerivWithinAt
    (g := g) (by
      rw [uIcc_of_le (hs.trans ht).le]
      exact fun r hr => (hg.1 r hr.2).continuousAt.continuousWithinAt)
    (ret A g s)
  rw [uIcc_of_le (hs.trans ht).le] at hd
  rw [(h.mono ht.le).split (hg.mono ht.le) hs.le]
  refine ((hd t ⟨hs.le, ht.le⟩).hasDerivAt (Icc_mem_nhds hs ht)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hs ht] with r hr
  exact (h.mono hr.2).split (hg.mono hr.2) hr.1

public theorem Stable.past (h : Stable A t) (hg : Past g t) :
    Past (ret A g) t := /-impl-/ by
  constructor
  · obtain ⟨T, ht, h, hg⟩ := h.extend_past hg
    exact fun _ hr => contDiffAt_zero.mpr ⟨Iic T, Iic_mem_nhds (lt_of_le_of_lt hr ht),
      fun _ hu => ((h.mono hu).hasDerivAt (hg.mono hu)).continuousAt.continuousWithinAt⟩
  obtain ⟨δ, C, m⟩ := h.slack
  obtain ⟨_, hd⟩ := hg.2
  exact ⟨_, fun r hr => ((m.mono hr).bound (hg.mono hr) (fun _ hs => hd _ (hs.trans hr))).2⟩

public theorem Stable.eq_ret (h : Stable A t) (hg : Past g t) {y : ℝ → E}
    (hy : ∀ r ≤ t, HasDerivWithinAt y (A r (y r) + g r) (Iic t) r)
    (hb : ∃ C, ∀ r ≤ t, ‖y r‖ ≤ C) :
    y t = ret A g t := /-impl-/ by
  obtain ⟨δ, C, m⟩ := h.slack
  obtain ⟨D, hd⟩ := hb
  obtain ⟨F, hf⟩ := (h.past hg).2
  let z r := y r - ret A g r
  have decay (s : ℝ) (hs : s ≤ t) :
      ‖z t‖ ≤ C * Real.exp (-δ * (t - s)) * (D + F) := by
    rw [(h.coeff hs le_rfl).eq_prop_apply (f := z) (by
      rw [uIcc_of_le hs]
      intro r hr
      have he := (h.mono hr.2).hasDerivAt (hg.mono hr.2)
      simpa [z] using! ((hy r hr.2).mono Icc_subset_Iic_self).sub he.hasDerivWithinAt)]
    have hp := m.prop_le t le_rfl s hs
    exact ((prop A s t).le_opNorm _).trans (mul_le_mul hp
      ((norm_sub_le ..).trans (add_le_add (hd s hs) (hf s hs)))
      (norm_nonneg _) (
      (norm_nonneg _).trans hp))
  have he := ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
    (neg_lt_zero.mpr m.pos))).const_mul C).mul_const (D + F)
  have hm : ‖z t‖ ≤ 0 := by
    simpa using ge_of_tendsto he (b := ‖z t‖) (by
      filter_upwards [eventually_ge_atTop 0] with r hr
      simpa using decay (t - r) (sub_le_self _ hr))
  simpa [z, sub_eq_zero] using hm

-- begin internal

theorem Slack.perturb {B : ℝ → E →L[ℝ] E} (h : Slack A t δ C) (hB : COn 0 B (Iic t))
    (hc : ∀ r ≤ t, C * ‖B r - A r‖ ≤ δ / 2) :
    Slack B t (δ / 2) C := by
  refine ⟨hB, half_pos h.pos, h.amp, fun r hr s hs => ?_⟩
  have hC := zero_le_one.trans h.amp
  have ha := h.stable.coeff (hs.trans hr) hr
  have hb := coeff_past hB (hs.trans hr) hr
  have hh := hb.norm_prop_le_of_close ha hC (w := fun u => Real.exp (-δ * (u - s)))
    (by fun_prop) (fun _ _ => Real.exp_pos _) (by
      rw [uIcc_of_le hs]
      intro v hv
      rw [uIcc_of_le hv.1]
      intro u hu
      rw [← cascade s u v, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.prop_le v (hv.2.trans hr) u hu.2) (Real.exp_pos _).le)
  have hi := ((hb.cont.sub ha.cont).norm.integrableOn_compact
    (μ := volume) isCompact_uIcc).const_mul C
  rw [uIcc_of_le hs] at hi hh
  rw [sub_self, mul_zero, Real.exp_zero, mul_one, ← integral_const_mul, mul_assoc,
    ← Real.exp_add] at hh
  have he := setIntegral_mono_on hi (continuousOn_const.integrableOn_compact isCompact_Icc)
    measurableSet_Icc (fun u hu => hc u (hu.2.trans hr))
  rw [setIntegral_const, Real.volume_real_Icc_of_le hs, smul_eq_mul] at he
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    ((add_le_add_left he _).trans (le_of_eq (by ring)))) hC)

theorem Stable.uniform [Fintype ι] {B : P → ℝ → E →L[ℝ] E}
    (h : Stable (B p) t) (hB : PastReg 1 B p t) :
    ∃ δ C, ∀ {q : ℋ P} {T : ℋ ℝ}, Cv q p → Cv T t → Ev (Slack (B q) T δ C) := by
  obtain ⟨b, hb, h⟩ := h.extend
  obtain ⟨δ, C, h⟩ := h.slack
  refine ⟨δ / 2, C, fun {q T} hq hT => ?_⟩
  have he : Ev (∀ r ≤ T, C * ‖B q r - B p r‖ ≤ δ / 2) := by
    refine Ev.forall_imp.mpr fun r hr => ?_
    have hc := hB.cv_sub hq hT hr
    exact (hc.norm.const_mul C).eventually (ge_mem_nhds (by simpa using half_pos h.pos))
  have hc := (hq.prodMk_nhds hT).eventually (hB.eventually (n := 1) le_rfl)
  evt [he, hc, hT.ev (ge_mem_nhds hb)] with he hc hT
  exact (h.mono hT).perturb hc.past.1 he

-- end internal

variable [Fintype ι] {B : P → ℝ → E →L[ℝ] E}

public theorem Stable.eventually (h : Stable (B p) t) (hB : PastReg 1 B p t) :
    ∀ᶠ q in 𝓝 (p, t), Stable (B q.1) q.2 := /-impl-/ by
  obtain ⟨_, _, h⟩ := h.uniform hB
  refine eventually_of_follows fun z hz => ?_
  exact (h hz.fst_nhds hz.snd_nhds).mono fun h => h.stable

-- begin internal

/-! ### Lag form and estimates for the kernel -/

def lag (f : P → ℝ → E) (z : P × ℝ) (r : ℝ) := f z.1 (r + z.2)

def kernel (B : P → ℝ → E →L[ℝ] E) (f : P → ℝ → E) (z : P × ℝ) (r : ℝ) :=
  prop (lag B z) r 0 (lag f z r)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace E] in
theorem kernelIntegral :
    (fun z => ret (B z.1) (f z.1) z.2) =
      (fun z : P × ℝ => ∫ r in Iic 0, kernel B f z r) := by
  funext z
  rw [ret, ← zero_add z.2, integral_translate]
  simp_rw [prop_shift]
  rfl

section Lag

open Gauge

variable {G : Gauge}

-- Paying a polynomial from half the decay.

theorem slower (n : ℕ) (hd : 0 < δ) {r : ℋ ℝ} (hr : Ev (r ≤ 0)) :
    G.Dom (Real.exp (δ * r) * (1 - r) ^ n) (Real.exp (δ / 2 * r)) := by
  have amp : Ev (δ / 2 * (1 - r) ≥ 0) := hr.mono fun hr =>
    mul_nonneg (half_pos hd).le (sub_nonneg.mpr (hr.trans zero_le_one))
  have he : Ev ((δ / 2 * (1 - r)) ^ n / n.factorial ≤ Real.exp (δ / 2 * (1 - r))) :=
    amp.mono fun h => Real.pow_div_factorial_le_exp _ h n
  have he' : Ev (Real.exp (δ / 2 * (1 - r)) * Real.exp (δ * r) =
      Real.exp (δ / 2) * Real.exp (δ / 2 * r)) :=
    .all (by intro; rw [← Real.exp_add, ← Real.exp_add]; ring_nf)
  have hn : 0 < (n.factorial : ℝ) := by positivity
  dominance

-- At lag r ≤ 0, write R = 1 - r. If prices increase with power N
-- going into the past, inflate today's prices by R^(N+1). This covers
-- all increases; moreover for all nonempty words we gain a factor R⁻¹.
-- Thus coefficient derivatives are controlled with integrable rate
-- R⁻¹ and the spatial lemma preserves full decay for all derivatives,
-- at inflated prices. Then trade half the decay for the inflation.

theorem kernelSym
    {p : ℋ P} {t : ℋ ℝ} {L : ℋ (P → ℝ → E →L[ℝ] E)} {f : ℋ (P → ℝ → E)}
    {c : ℋ (ℝ → ι ⊕ Unit → ℝ)} {σ C : ℋ ℝ} {m : Mask (ι ⊕ Unit)}
    (hd : 0 < δ) (hC : G.Dom C 1) (hs : Ev (Slack (L p) t δ C))
    (hsym : ∀ r : ℋ ℝ, Ev (r ≤ t) →
      G.Drift k (uncurry L) (p, r) (c r) 1 m ∧ G.Sym k (uncurry f) (p, r) (c r) σ m)
    (hc : ∀ i, ∃ n : ℕ, ∀ r : ℋ ℝ, Ev (r ≤ t) →
      G.Dom (c r i) (c t i * (1 + t - r) ^ n))
    (r : ℋ ℝ) (hr : Ev (r ≤ 0)) :
    G.Sym k (fun q => kernel L f q r) (p, t) (c t) (Real.exp (δ / 2 * r) * σ) m := by
  let R : ℋ ℝ := 1 - r
  have hR : Ev (1 ≤ R) := hr.mono fun hr => by unfold R; linarith only [hr]
  choose n hn using hc
  let N := Finset.univ.sup n
  let infl : ℋ ℝ := R ^ (N + 1)
  let c' : ℋ (ι ⊕ Unit → ℝ) := fun i => infl * c t i

  have hb : Mass G (fun _ => R⁻¹) r 0 := by
    have h : Ev (0 - r = R - 1) := .all (by intro; unfold R; ring)
    exact .const (by dominance only [h, hR])
  have le (u : ℋ ℝ) (hu : Ev (u ∈ uIcc r 0)) : Ev (u + t ≤ t) := by
    evt [hr, hu]
    rw [uIcc_of_le hr] at hu
    exact add_le_of_nonpos_left hu.2
  have gain (u : ℋ ℝ) (hu : Ev (u ∈ uIcc r 0)) (i) : G.Dom (1 * c (u + t) i) (R⁻¹ * c' i) := by
    have hw : Ev (1 ≤ 1 + t - (u + t) ∧ 1 + t - (u + t) ≤ R) := by
      unfold R; evt [hr, hu]
      rw [uIcc_of_le hr] at hu
      exact ⟨by linarith only [hu.2], by linarith only [hu.1]⟩
    have hn' : n i ≤ N := Finset.le_sup (f := n) (Finset.mem_univ i)
    unfold c' infl
    dominance only [hn', hw.mono And.left, hw.mono And.right, hn i _ (le u hu), hR]
  have cost (u : ℋ ℝ) (hu : Ev (u ∈ uIcc r 0)) (i) : G.Dom (c (u + t) i) (c' i) := by
    dominance only [gain u hu i, hR]
  have shift (q : P × ℝ) (u : ℝ) : q + ((0, u) : P × ℝ) = (q.1, u + q.2) := by
    ext <;> simp [add_comm]

  -- Transport and source at inflated cost.
  have hv : G.Sym k (fun q => prop (lag L q) r 0) (p, t) c' (Real.exp (δ * r)) m := by
    simp_rw [show ∀ r, Real.exp (δ * r) = Real.exp (-δ * 0) / Real.exp (-δ * r) from
      fun r => by rw [← Real.exp_sub]; ring_nf]
    refine spatial_prop (A := lag L) (w := fun u => Real.exp (-δ * u)) hb
      (.all (by intros; positivity)) ?_ ?_
    · intro u hu v hv
      refine Dom.trans (a := C * (Real.exp (-δ * u) / Real.exp (-δ * v))) (.of_le ?_)
        ((hC.mul_right _).congr_right (.all (one_mul _)))
      evt [hr, hs, hu, hv]
      rw [uIcc_of_le hr] at hu
      rw [uIcc_of_le hu.1] at hv
      unfold lag
      rw [← prop_shift, ← Real.exp_sub]
      apply le_trans _ (le_abs_self _)
      refine (hs.prop_le (u + t) (add_le_of_nonpos_left hu.2)
        (v + t) (by gcongr; exact hv.2)).trans ?_
      rw [add_sub_add_right_eq_sub, mul_sub]
    · intro u hu
      have g := (hsym _ (le u hu)).1
      refine ⟨UCAt.comp (g := uncurry L) (x := ((p, t), u))
        (f := fun q => (q.1.1, q.2 + q.1.2)) g.uc
        (.of_ev (.all (by unfold CAt; fun_prop))), ?_⟩
      have g' := g.reprice (cost u hu) (gain u hu)
      simpa only [shift] using!
        (Drift.translate (x := (p, t)) (v := (0, u))
          (g'.repoint (.all (shift _ _))))
  have hf : G.Sym k (fun q => lag f q r) (p, t) c' σ m := by
    have hu : Ev (r ∈ uIcc r 0) := .all left_mem_uIcc
    have g := (hsym _ (le r hu)).2
    have g' := g.cost (cost r hu)
    simpa only [shift] using!
      (Sym.translate (x := (p, t)) (v := (0, r)) (g'.repoint (.all (shift _ _))))
  refine (hv.eval hf).trade infl (fun _ => .refl) ?_
  intro j _
  unfold infl R
  simpa only [← pow_mul, mul_right_comm] using
    (slower (G := G) ((N + 1) * j) hd hr).mul_right σ

end Lag

section
open Gauge

-- The kernel estimate applies just as well passing from standard
-- bounds to standard bounds via ordinary gauge! Thus we get locally
-- uniform bounds with an integrable majorant, as needed for actual
-- differentiation under the integral sign.

theorem Stable.kernelBounds {n : ℕ} (h : Stable (B p) t)
    (hB1 : PastReg 1 B p t) (hB : PastReg n B p t) (hf : PastReg n f p t) :
    IntJet n (volume.restrict (Iic 0)) (kernel B f) (p, t) ∧
    PastReg n (fun p => ret (B p) (f p)) p t := by
  let μ := volume.restrict (Iic (0 : ℝ))
  let g z := ∫ r, kernel B f z r ∂μ
  suffices ∀ (q : ℋ P) (s : ℋ ℝ), Cv q p → Ev (s ≤ t) →
      Ev (IntJet n μ (kernel B f) (q, s)) ∧ ordinary.Sym n g (q, s) 1 1 by
    refine ⟨Ev.const_iff.mp (this p t cv_const (.all le_rfl)).1, pastReg_from_tests ?_⟩
    intro q s hq hs
    unfold uncurry
    rw [kernelIntegral]
    exact (this q s hq hs).2
  intro q s hq hs
  -- Internal testing region. Parameter infinitesimally close to p;
  -- time up to infinitesimally beyond t.
  obtain ⟨U, hU, hu⟩ := window hq
  obtain ⟨ε, hε, hpos⟩ := exists_pos_cv_zero
  let T : ℋ ℝ := t + ε
  have hT : Cv T t := by simpa using hε.const_add t
  let S : ℋ (Set (P × ℝ)) := U ×ˢ Iic T
  have hS : Ev (S ∈ 𝓝 (q, s)) := by
    evt [hU, hs, hpos]
    exact prod_mem_nhds hU (Iic_mem_nhds (hs.trans_lt (lt_add_of_pos_right _ hpos)))

  obtain ⟨δ, C, h⟩ := h.uniform hB1
  have hδ := (Ev.const_iff.mp (h cv_const cv_const)).pos
  let w (r : ℝ) := Real.exp (δ / 2 * r)
  have hw : ordinary.MassDom μ w 1 := by
    have hi : Integrable w μ := integrableOn_exp_mul_Iic (half_pos hδ) 0
    simpa only [one_mul] using MassDom.majorant (G := ordinary) hi 1
  have ha : Ev (∀ᵐ r ∂μ, r ≤ 0) := .all (ae_restrict_mem measurableSet_Iic)
  have hm : Ev (∀ z ∈ S, AEStronglyMeasurable (kernel B f z) μ) := by
    refine Ev.forall_imp.mpr fun z hz => ?_
    have hc := hu _ (hz.mono And.left)
    have hg := (hc.prodMk_nhds hT).eventually (hf.eventually (n := n) le_rfl)
    evt [hz, h hc hT, hg] with hz h hg
    apply measurable_past
    intro r hr
    have le := (add_le_of_nonpos_left hr).trans hz.2
    exact ⟨(h.cont _ le).comp r (contDiffAt_id.add contDiffAt_const),
      (hg.past.1 _ le).comp r (contDiffAt_id.add contDiffAt_const)⟩
  have sym (z : ℋ (P × ℝ)) (hz : Ev (z ∈ S)) (r : ℋ ℝ) (hr : Ev (r ≤ 0)) :
      ordinary.Sym n (fun q => kernel B f q r) z (fun _ => 1) (w r) := by
    simp_rw [show ∀ r, w r = Real.exp (δ / 2 * r) * 1 from fun r => (mul_one _).symm]
    have hc := hu _ (hz.mono And.left)
    have hb : Ev (Slack (B z.1) z.2 δ C) := by
      evt [hz, h hc hT] with hz h; exact h.mono hz.2
    refine kernelSym (L := B) (p := z.1) (c := fun _ _ => 1) hδ (Dom.const C) hb ?_ ?_ r hr
    · intro u hu
      have le : Ev (u ≤ T) := by evt [hu, hz]; exact hu.trans hz.2
      exact ⟨(hB.testPlus hc hT le).drift, hf.testPlus hc hT le⟩
    · exact fun _ => ⟨0, fun _ _ => by dominance only⟩

  exact ⟨intJet_uniform hS hm ha hw.int sym n le_rfl, (sym_integral_uniform hS hm ha hw sym).2⟩

end

omit [Fintype ι] [CompleteSpace E] in
theorem PastReg.lower (h : PastReg k f p t) {l} (hl : l ≤ k) : PastReg l f p t :=
  fun n hn => h n (hn.trans hl)

-- end internal

/-- Bounded past regularity, locally uniformly in parameters. -/
public theorem Stable.pastReg (h : Stable (B p) t) (hk : 1 ≤ k)
    (hB : PastReg k B p t) (hf : PastReg k f p t) :
    PastReg k (fun p => ret (B p) (f p)) p t := /-impl-/ by
  intro n hn
  exact (h.kernelBounds (hB.lower hk) (hB.lower hn) (hf.lower hn)).2 n le_rfl

-- begin internal

omit [Fintype ι] [CompleteSpace E] in
theorem PastReg.past_pd (h : PastReg 1 f p t) (i : ι) :
    Past (fun r => pd i (fun q => f q r) p) t := by
  obtain ⟨C, h⟩ := h 1 le_rfl
  replace h := h.self_of_nhds
  refine ⟨fun r hr => ?_, C, fun r hr => ?_⟩
  · have hc : CAt 1 (uncurry (fun s q => f q s)) (r, p) :=
      (h _ hr).1.comp (f := fun z : ℝ × P => (z.2, z.1)) (r, p) (by fun_prop)
    exact (hc.pds_joint [i] (l := 0) (by simp)).comp (f := fun s => (s, p)) r
      (contDiffAt_id.prodMk contDiffAt_const)
  change ‖pds [i] (fun q => uncurry f (q, r)) p‖ ≤ _
  rw [pds_left [i] (h _ hr).1]
  exact (h _ hr).2 _ le_rfl

omit [Fintype ι] [CompleteSpace E] in
theorem PastReg.dx (h : PastReg 1 f p t) :
    DifferentiableAt ℝ (fun q => f q t) p :=
  h.cat.diff1.comp (f := fun q => (q, t)) p (differentiableAt_id.prodMk (differentiableAt_const _))

-- end internal

/-- Derivative of the retarded solution: differentiate the equation
(uniqueness criterion still applies). -/
public theorem pd_ret (h : Stable (B p) t)
    (hB : PastReg 1 B p t) (hf : PastReg 1 f p t) (i : ι) :
    pd i (fun p => ret (B p) (f p) t) p =
      ret (B p) (fun r =>
        pd i (fun p => B p r) p (ret (B p) (f p) r) + pd i (fun p => f p r) p) t := /-impl-/ by
  let y q := ret (B q) (f q)
  have hy : PastReg 1 y p t := h.pastReg le_rfl hB hf
  refine h.eq_ret (y := fun r => pd i (fun q => y q r) p) ?_ ?_ (hy.past_pd i).2
  · obtain ⟨ca, C, ha⟩ := hB.past_pd i
    obtain ⟨cb, D, hb⟩ := hy.past
    obtain ⟨cc, F, hc⟩ := hf.past_pd i
    refine ⟨fun _ hr => ((ca _ hr).clm_apply (cb _ hr)).add (cc _ hr),
      C * D + F, fun r hr => (norm_add_le ..).trans (add_le_add ?_ (hc r hr))⟩
    exact (ContinuousLinearMap.le_opNorm ..).trans
      (mul_le_mul (ha r hr) (hb r hr) (norm_nonneg _) ((norm_nonneg _).trans (ha r hr)))
  intro r hr
  replace h := h.mono hr
  replace hB := hB.mono hr
  replace hf := hf.mono hr
  replace hy := hy.mono hr
  have hd := (rate_pds (y := uncurry y) [i] hy.cat ((hB.cat.clm_apply hy.cat).add hf.cat)
    (by
      filter_upwards [h.eventually hB, hf.eventually (n := 1) le_rfl] with _ hs hg
      exact hs.hasDerivAt hg.past)).1
  change HasDerivAt _ (pd i (fun q => B q r (y q r) + f q r) p) r at hd
  rw [pd_add _ (hB.dx.clm_apply hy.dx) hf.dx, pd, fderiv_clm_apply hB.dx hy.dx,
    add_apply, add_assoc] at hd
  exact hd.hasDerivWithinAt

end Standard

/-! ### Uniform stability and retarded estimates -/

variable {G : Gauge} {s t : ℋ ℝ} {p : ℋ P} {f : ℋ (P → ℝ → E)}

public theorem UPastReg.mono (h : UPastReg k f p t) (hs : Ev (s ≤ t)) :
    UPastReg k f p s := /-impl-/ by
  intro n hn
  evt [h n hn, hs] with h hs
  exact h.mono hs

public theorem UPastReg.uc (h : UPastReg k f p t) :
    UCAt k (uncurry f) (p, t) := /-impl-/ by
  exact fun n hn => (h n hn).mono fun h => h.cat

public theorem UPastReg.past (h : UPastReg k f p t) : Ev (Past (f p) t) := /-impl-/ by
  exact (h 0 zero_le).mono fun h => h.past

variable {A B : ℋ (ℝ → E →L[ℝ] E)}

public theorem UStable.mono (h : UStable G A t) (hs : Ev (s ≤ t)) : UStable G A s := /-impl-/ by
  obtain ⟨hc, δ, hd, hp⟩ := h
  refine ⟨?_, δ, hd, fun r hr => hp _ ?_⟩
  · evt [hc, hs]
    exact fun _ hr => hc _ (le_trans hr hs)
  evt [hr, hs]; exact hr.trans hs

-- begin internal

open Gauge

theorem slack_iff : UStable G A t ↔
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℋ ℝ, G.Dom C 1 ∧ Ev (Slack A t δ C) := by
  constructor
  · rintro ⟨hc, δ, hd, hp⟩
    obtain ⟨C, hC, hm⟩ := Dom.uniform (I := ℝ × ℝ) (E := E →L[ℝ] E) (G := G)
      (x := fun i => prop A i.2 i.1) (a := fun i => Real.exp (-δ * (i.1 - i.2)))
      (p := fun i => i.1 ≤ t ∧ i.2 ≤ i.1)
      (fun i hi => hp _ (hi.mono fun h => h.1) _ (hi.mono fun h => h.2))
    refine ⟨δ, hd, C, hC, ?_⟩
    evt [hc, hm]
    exact ⟨hc, hd, hm.1, fun r hr s hs => by simpa using hm.2 (r, s) ⟨hr, hs⟩⟩
  rintro ⟨δ, hd, C, hC, hm⟩
  refine ⟨hm.mono fun h => h.cont, δ, hd, fun r hr s hs => Dom.trans
    (a := C * _) (.of_le ?_) ((hC.mul_right _).congr_right (.all (one_mul _)))⟩
  evt [hm, hr, hs]
  exact (hm.prop_le r hr s hs).trans (le_abs_self _)

-- end internal

public theorem UStable.stable (h : UStable G A t) : Ev (Stable A t) := /-impl-/ by
  obtain ⟨_, _, _, _, hs⟩ := slack_iff.mp h
  exact hs.mono fun h => h.stable

variable [CompleteSpace E]

/-- Robust under small perturbations (strictly below gauge). -/
public theorem UStable.perturb (h : UStable G A t) (hB : Ev (COn 0 B (Iic t)))
    (hb : ∀ r : ℋ ℝ, Ev (r ≤ t) → ¬ G.Dom (1 : ℋ ℝ) ‖B r - A r‖) :
    UStable G B t := /-impl-/ by
  obtain ⟨δ, hd, C, hC, hs⟩ := slack_iff.mp h
  have hc : Ev (∀ r ≤ t, C * ‖B r - A r‖ ≤ δ / 2) := by
    refine Ev.forall_imp.mpr fun r hr => ?_
    dominance only [hb r hr, hC, hd]
  refine slack_iff.mpr ⟨_, half_pos hd, C, hC, ?_⟩
  evt [hs, hB, hc]
  exact hs.perturb hB hc

public theorem UStable.dom_ret (h : UStable G A t)
    {g : ℋ (ℝ → E)} {σ : ℋ ℝ} (hg : Ev (Past g t))
    (hb : ∀ r : ℋ ℝ, Ev (r ≤ t) → G.Dom (g r) σ) :
    G.Dom (ret A g t) σ := /-impl-/ by
  obtain ⟨δ, hd, C, hC, hs⟩ := slack_iff.mp h
  obtain ⟨D, hD, he⟩ := Dom.uniform (G := G) (I := ℝ) (E := E) (x := g) (a := fun _ => σ)
    (p := fun r => r ≤ t) hb
  have h : Ev (‖ret A g t‖ ≤ C * (D * |σ|) / δ) := by
    evt [hs, hg, he]
    exact (hs.bound hg he.2).2
  dominance only [h, hC, hD]

variable [Fintype ι] {L : ℋ (P → ℝ → E →L[ℝ] E)}

public theorem UPastReg.ret (hf : UPastReg k f p t) (hk : 1 ≤ k)
    (h : Ev (Stable (L p) t)) (hL : UPastReg k L p t) :
    UPastReg k (fun p => Ode.ret (L p) (f p)) p t := /-impl-/ by
  intro n hn
  evt [h, hL 1 hk, hL n hn, hf n hn] with h h1 hL hf
  exact (h.kernelBounds h1 hL hf).2

open MeasureTheory -- internal

/-- Joint symbol bounds, allowing time-dependent costs,
provided they vary at most polynomially as we move into the past.
Use qualitative differentiation under the integral (already established)
and apply our kernel estimate at the requested scale. -/
public theorem UStable.sym_ret_poly (h : UStable G (L p) t)
    {c : ℋ (ℝ → ι ⊕ Unit → ℝ)} {m : Mask (ι ⊕ Unit)} {σ : ℋ ℝ}
    (hk : 1 ≤ k) (hL : UPastReg k L p t) (hf : UPastReg k f p t)
    (hsym : ∀ r : ℋ ℝ, Ev (r ≤ t) →
      G.Drift k (uncurry L) (p, r) (c r) 1 m ∧ G.Sym k (uncurry f) (p, r) (c r) σ m)
    (hc : ∀ i, ∃ n : ℕ, ∀ r : ℋ ℝ, Ev (r ≤ t) →
      G.Dom (c r i) (c t i * (1 + t - r) ^ n)) :
    G.Sym k (fun q : P × ℝ => ret (L q.1) (f q.1) q.2) (p, t) (c t) σ m := /-impl-/ by
  obtain ⟨δ, hd, C, hC, hs⟩ := slack_iff.mp h
  rw [show (fun [Cur] (q : P × ℝ) => ret (L q.1) (f q.1) q.2) =
    (fun [Cur] q => ∫ r in Iic (0 : ℝ), kernel L f q r) by funext _; exact kernelIntegral]
  refine sym_integral_of_jet_on (p := fun r => r ≤ 0) (a := fun r => Real.exp (δ / 2 * r) * σ)
    (f := kernel L f) (μ := volume.restrict (Iic 0))
    ?_ (.all (ae_restrict_mem measurableSet_Iic)) ?_ ?_
  · intro i hi
    evt [hs, hL 1 hk, hL i hi, hf i hi] with hs h1 hL hf
    exact (hs.stable.kernelBounds h1 hL hf).1
  · simpa only [mul_comm] using MassDom.majorant (G := G)
      (integrableOn_exp_mul_Iic (half_pos hd) 0) σ
  exact kernelSym hd hC hs hsym hc

public theorem UStable.sym_ret (h : UStable G (L p) t)
    {c : ℋ (ι ⊕ Unit → ℝ)} {m : Mask (ι ⊕ Unit)} {σ : ℋ ℝ}
    (hk : 1 ≤ k) (hL : UPastReg k L p t) (hf : UPastReg k f p t)
    (hsym : ∀ r : ℋ ℝ, Ev (r ≤ t) →
      G.Drift k (uncurry L) (p, r) c 1 m ∧ G.Sym k (uncurry f) (p, r) c σ m) :
    G.Sym k (fun q : P × ℝ => ret (L q.1) (f q.1) q.2) (p, t) c σ m := /-impl-/ by
  exact h.sym_ret_poly (c := fun _ => c) hk hL hf hsym (fun _ => ⟨0, fun _ _ => by dominance only⟩)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode
