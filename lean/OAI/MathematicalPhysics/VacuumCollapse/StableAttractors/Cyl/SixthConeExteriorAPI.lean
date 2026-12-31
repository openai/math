module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Cone.SkyCoord
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthFreq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Cone.Lens -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonHorizontal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonAttractor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeSkyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear

-- internal

/-!
# Large-age bounds on exterior cone charts (V B3.5, N)

Here we state the unperturbed chart estimates needed for exterior
continuation. The exponent for high derivatives can be taken
universal (depending only on derivative count), and is charged
against the frequency rate. We allow ourselves to localize the
vertex time to a bounded interval, e.g. a period.

Main theorem at end.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

-- begin internal

open scoped Accelerate FastAdditive

namespace Cone.Late
open scoped Dominance

open Set Filter Topology Function Ray

/-! ## Derivative bounds with one isotropic cost -/

section Gauge

open Gauge

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type} [Axes E ι]
variable {H D : ℋ ℝ} {f : ℋ (E → F)} {x : ℋ E} {k : ℕ∞}

abbrev Cost (k : ℕ∞) (f : ℋ (E → F)) (x : ℋ E) (D : ℋ ℝ) :=
  ordinary.Drift k f x (fun _ => D) 1

lemma charge (c : Cost k f x D) (w : List ι) (hn : w ≠ []) (hw : w.length ≤ k) :
    ordinary.Dom (pds w f x) (D^w.length) := by
  simpa only [List.map_const', List.prod_replicate, one_mul] using c.bound w hn hw

lemma costMk (h : UCAt k f x)
    (b : ∀ w : List ι, w ≠ [] → w.length ≤ k → ordinary.Dom (pds w f x) (D^w.length)) :
    Cost k f x D := by
  refine ⟨h, fun w hn hw _ => ?_⟩
  simpa only [List.map_const', List.prod_replicate, one_mul] using b w hn hw

private lemma widen {κ : Type} [Axes F κ] (c : Cost k f x D) (h : ordinary.Dom (1 : ℋ ℝ) H) :
    ordinary.Fits k f x (fun _ => D*H) (fun _ => H) := by
  refine ⟨c.uc, fun w j hn hw _ => ?_⟩
  simp only [List.map_const', List.prod_replicate]
  apply (((charge c w hn hw).clm (Axes.coord j)).mul_left H).trans
  dominance only [h, List.length_pos_iff.mpr hn]

lemma recenter {x' : ℋ E} (c : Cost k f x D) (he : Ev (x = x')) : Cost k f x' D := by
  refine ⟨fun n h => ?_, fun w hn hw _ => ?_⟩
  · evt [c.uc n h, he] with r eq; rwa [← eq]
  · exact (c.bound w hn hw).congr (he.mono fun eq => congrArg (StableAttractors.pds w f) eq)

/-- Differentiate the identity; assuming an upper cost H and
first-derivative inverse bound H², inverter costs at most H^(3n). -/
lemma reverseCost {κ : Type} [Axes F κ] [Fintype κ] {g : ℋ (F → E)}
    (h : ordinary.Dom (1 : ℋ ℝ) H) (eq : Ev ((g ∘ f) =ᶠ[𝓝 x] id))
    (low : ∀ v : ℋ F, ordinary.Dom v (H^2 * ‖fderiv ℝ g (f x) v‖))
    {n : ℕ} (uc : UCAt n f x) (c : Cost n g (f x) H) :
    Cost n f x (H^(3*n)) := by
  induction n with
  | zero => exact Drift.build0 uc
  | succ n ih =>
    have step : (n : ℕ∞) ≤ (n+1 : ℕ) := by simp
    have cf := ih (uc.lower step) (c.lower step)
    refine costMk uc fun w hn hw => ?_
    have he : w.length ≤ n+1 := by exact_mod_cast hw
    rcases he.eq_or_lt with he|he
    · let D : ℋ ℝ := H^(3*n)*H
      have through : Cost (n+1 : ℕ) (g ∘ f) x D :=
        (Drift.id.congr eq).cost fun _ => by unfold D; dominance only [h]
      have tail := c.comp_tail uc (widen cf h) w he
      simp only [List.map_const', List.prod_replicate, one_mul] at tail
      have inner := (charge through w hn hw).sub tail
      simp only [sub_sub_cancel] at inner
      apply (low _).trans
      apply (inner.norm.mul_left (H^2)).trans
      unfold D
      simp only [he]
      dominance only [h]
    · apply (charge cf w hn (by exact_mod_cast Nat.lt_succ_iff.mp he)).trans
      dominance only [h]

lemma compCost {κ : Type} [Axes F κ] [Fintype κ] {G : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : ℋ (F → G)}
    (h : ordinary.Dom (1 : ℋ ℝ) H) (c : Cost k f x 1) (d : Cost k g (f x) H) : Cost k (g ∘ f) x H := by
  have := d.comp (widen c h)
  simpa using this

end Gauge

open Gauge
open Real (exp)
/-! ## Set-up -/

structure Setup (k : ℕ) (g : Pair) (h : Side → Horizon) (R : ℝ)
    (a : ℝ → X 3) (r : ℝ) : Prop where
  cone : ConeTube g h R
  hk : 1 ≤ k
  good : Good (k+1) g
  line : IsLine k g R a
  pos : 0 < r
  freq : ∃ lo, Freq (g .outer) (tube 1) lo r

variable {k : ℕ} {g : Pair} {h : Side → Horizon} {R : ℝ} {a : ℝ → X 3} {r : ℝ}

namespace Setup
variable (e : Setup k g h R a r)
include e

lemma kpos : (1:ℕ∞) ≤ k := by exact_mod_cast e.hk
lemma lens : Lens g h R a := ⟨e.cone, e.line.one e.kpos⟩

/-- Compare the two rate bounds along a single generator. -/
lemma growth : ∃ μ ∈ Ioc 0 r, HorGrowth .outer (g .outer) (h .outer) μ := by
  obtain ⟨μ, mp, w, s, sl, C, low⟩ := (e.cone.attractor .outer).bunched
  obtain ⟨lo, l, _, u, ur, B, high⟩ := e.freq
  have hm : μ < s := by
    norm_num [bunch] at sl
    linarith
  refine ⟨μ, ⟨mp, ?_⟩, w⟩
  by_contra! n
  have p : 0 < s-u := by linarith
  obtain ⟨t, ht, hbig⟩ := exists_gt (max 0 ((B+C)/(s-u))) |>.imp fun _ h => max_lt_iff.mp h
  obtain ⟨θ, hθ⟩ : (shell 3).Nonempty := nonempty_shell (by decide)
  have seg := (e.cone.hor₂ .outer).segment_lift (e.cone.side₂ _) 0 t (ne_zero_of_mem_shell hθ)
  have h₁ := (high _ _ _ ht.le seg).2
  have h₂ := low 0 t (by simpa [Side.sign] using ht.le) θ hθ
  rw [sub_zero, abs_of_pos ht] at h₂
  rw [div_lt_iff₀ p] at hbig
  linarith

end Setup

abbrev birthAt (g : Pair) (a : ℝ → X 3) (q : Emission) :=
  entry g .outer q.1 (start g a q.1 q.2)
abbrev phaseAt (g : Pair) (a : ℝ → X 3) (q : Emission) (t : ℝ) :=
  ride g .outer a q.1 q.2 t

/-- A ray observed at time t; launch data converge, observation time can be unlimited. -/
structure Sample (k : ℕ) (g : Pair) (h : Side → Horizon) (R : ℝ)
    (a : ℝ → X 3) (r : ℝ) (t : ℋ ℝ) (q : ℋ Emission) (p : Emission) : Prop
    extends Setup k g h R a r where
  ok : Ev (Target g h R .outer a q.1 q.2 t)
  cv : Cv q p

variable {t : ℋ ℝ} {q : ℋ Emission} {p : Emission}

namespace Sample
variable (s : Sample k g h R a r t q p)
include s

lemma unit : p.2 ∈ shell 3 :=
  Cv.mem_closed s.cv.snd_nhds (isCompact_shell _).isClosed (s.ok.mono fun x => x.unit)

lemma limit_run : Ride g p.1 (start g a p.1 p.2) := s.lens.start_ride _ s.unit

lemma reg_start : CAt k (fun b => start g a b.1 b.2) p :=
  s.lens.start_reg (s.line.reg _) (s.good.of_le (by simp))

lemma reg_birth : CAt k (birthAt g a) p :=
  CAt.thenPost (contDiffAt_fst.prodMk s.reg_start) (s.limit_run.entry_reg _ s.good)

lemma birth_cv : Cv (birthAt g a q) (birthAt g a p) :=
  s.cv.post s.reg_birth.continuousAt

lemma born : Ev ((birthAt g a q).1 ≤ t) := s.ok.mono fun x => x.time

lemma seg : Ev (Segment (g .outer) (birthAt g a q).1 t (birthAt g a q).2 (tube 1)) :=
  s.ok.mono fun x => x.run.outer x.time

lemma age {μ : ℝ} (hm : μ ≤ r) :
    ordinary.Dom (exp (μ * |t-(birthAt g a q).1|)) (exp (r*t)) := by
  have j := Cv.dom (s.birth_cv.fst_nhds.const_mul (-r)).rexp
  have b := j.mul_right (exp (r*t))
  simp only [one_mul] at b
  refine (Dom.of_le ?_).trans b
  evt [s.born] with h
  rw [Real.norm_eq_abs, ← Real.exp_add, Real.abs_exp, Real.abs_exp, Real.exp_le_exp,
    abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr h)]

lemma floor : ordinary.Dom (1 : ℋ ℝ) (exp (r*t)) := by
  simpa only [zero_mul, Real.exp_zero] using s.age s.pos.le

lemma factor_bound :
    ordinary.Dom (factor (g .outer) (birthAt g a q).1 t (birthAt g a q).2) (exp (r*t)) := by
  obtain ⟨-, _, _, u, ur, B, hi⟩ := s.freq
  refine Dom.trans ?_ (s.age ur.le)
  refine ⟨exp B, ?_⟩
  evt [s.seg, s.born] with seg born
  rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg (sub_nonneg.mpr born), mul_comm,
    ← Real.exp_add, Real.norm_eq_abs, abs_of_pos seg.flows.factor_pos]
  exact (Real.log_le_iff_le_exp seg.flows.factor_pos).mp (hi _ _ _ born seg).2

lemma birth_freq_cv :
    Cv (freq (birthAt g a q).2) (freq (birthAt g a p).2) :=
  Cv.post s.birth_cv.snd_nhds.snd_nhds continuous_len.continuousAt

lemma phase_bound : ordinary.Dom (phaseAt g a q t).2 (exp (r*t)) := by
  have prod := s.factor_bound.mul s.birth_freq_cv.dom
  simp only [mul_one] at prod
  refine (Dom.of_le ?_).trans prod
  evt [s.seg] with seg
  exact (norm_le_len _).trans (seg.flows.freq_flow.le.trans (le_abs_self _))

lemma birth_pos : 0 < freq (birthAt g a p).2 :=
  len_pos.mpr s.limit_run.newborn_ne

abbrev flux (g : Pair) (a : ℝ → X 3) (p : Emission) :=
  (g .inner (vertex a p.1)).skyQ p.2 ⬝ᵥ tangent a p.1

lemma inv_flux_bound : ordinary.Dom (flux g a q)⁻¹ 1 := by
  have cv := s.cv.fst_nhds
  have v := Cv.post cv (vertex_reg (s.line.reg _)).continuousAt
  have m := (s.lens.vertex_at s.good p.1)
  have d := Cv.post ((v.post m.smooth.continuousAt).prodMk_nhds s.cv.snd_nhds)
    (m.temporal.skyQ_reg p.2).continuousAt
  have j := Cv.post cv ((s.lens.line.reg _).continuousAt_fderiv (by simp))
  have c := cv_dot d (Cv.post ((cvK (1:ℝ)).prodMk_nhds (cv_eval j (cvK 1)))
    X.continuous_cons.continuousAt)
  change Cv (flux g a q) (flux g a p) at c
  have hp : 0 < flux g a p := m.temporal.skyQ_pos s.unit (s.line.time p.1)
  exact Cv.dom (c.inv₀ hp.ne')

/-- The spatial derivative of the emission time costs at most frequency growth. -/
lemma optic {v : ℋ (X 4)} {b : ℋ ℝ} (hv : ordinary.Dom v b) (hz : Ev (v 0 = 0)) :
    ordinary.Dom (fderiv ℝ (emit g .outer a) (hit g .outer a q.1 q.2 t) v)
      (exp (r*t) * b) := by
  have d : ordinary.Dom ((phaseAt g a q t).2 ⬝ᵥ X.tail v) (exp (r*t) * b) :=
    s.phase_bound.bilinear (hv.clm (X.tailL 3)) (dotCLM _)
  have prod := d.neg.mul s.inv_flux_bound
  simp only [mul_one] at prod
  apply prod.congr
  evt [s.ok, hz] with x he
  rw [s.lens.charts.optical x (.inl rfl), X.dot_tail (conormal _ _ _), he, mul_zero,
    zero_add, conormal, Ray.momentum, cov, X.tail_cons, div_eq_mul_inv]

/-- Apply the forward jet estimates of horizon theory to the outer leg. -/
lemma cost :
    Cost k (fun b => dflow (g .outer) b.1 b.2.1 b.2.2)
      ((birthAt g a q).1, t, (birthAt g a q).2) (exp (r*t)) := by
  have side := s.good.side .outer
  have uc : UCAt k (fun b => dflow (g .outer) b.1 b.2.1 b.2.2)
      ((birthAt g a q).1, t, (birthAt g a q).2) :=
    .of_ev (s.seg.mono fun j => j.flows.dreg_of fun u hu => (side.good _ (j.stays u hu)).smooth)
  refine costMk uc fun w hn hw => ?_
  obtain ⟨μ, hm, growth⟩ := s.growth
  have p := s.birth_pos
  obtain ⟨α, ha, hb⟩ := exists_between (lt_min p (inv_pos.mpr p))
  have fr := s.birth_freq_cv.eventually (Icc_mem_nhds
    (lt_min_iff.mp hb).1 ((lt_inv_comm₀ p ha).mpr (lt_min_iff.mp hb).2))
  obtain ⟨C, hC, bd⟩ := (s.cone.attractor .outer).higher_growth growth hm.1 ha k side
  refine Dom.trans ?_ ((s.age hm.2).pow w.length)
  refine ⟨(∏ i, ‖axis (ℝ × ℝ × Phase 3) (w.get i)‖)*C, ?_⟩
  evt [uc _ hw, fr, s.seg, s.born] with j f seg born
  rw [pds_eq_iter w j, mul_assoc, mul_comm _ (C*_),
    abs_of_pos (by positivity), ← Real.exp_nat_mul, ← mul_assoc _ μ]
  apply (ContinuousMultilinearMap.le_opNorm ..).trans
  refine mul_le_mul_of_nonneg_right (bd _ _ _ f seg ?_ _
    ⟨List.length_pos_iff.mpr hn, by exact_mod_cast hw⟩) (by positivity)
  simpa [Side.sign] using born

end Sample

/-! ## Clearance -/

lemma strip_cv {d : ℋ Emission} {u : ℋ ℝ} {b : ℝ} (hu : Cv u b)
    (hd : Ev (d.2 ∈ shell 3)) (hb : Ev (|u - d.1| ≤ 1)) :
    ∃ p, Cv d p := by
  obtain ⟨v, -, cv⟩ := exists_cv_mem (isCompact_shell _) hd
  obtain ⟨x, -, cx⟩ := exists_cv_mem isCompact_Icc (hb.mono fun h => abs_le.mp h)
  have c := hu.sub cx
  simp only [sub_sub_cancel] at c
  exact ⟨(b-x, v), c.prodMk_nhds cv⟩

/-- Travel fraction b of the way from x to horizon, while
asking that emission time has moved by at most b.
Maximize b; there the absolute emission rate must be ≥ 1. -/
lemma witness (e : Charted g h R a) {x : X 4} (hx : x ∈ Leg.outer.region h) :
    ∃ q : Emission, ∃ v : X 4, Target g h R .outer a q.1 q.2 (x 0) ∧
      |emit g .outer a x - q.1| ≤ 1 ∧ v 0 = 0 ∧ ‖v‖ ≤ gap (h .outer) x ∧
      1 ≤ |fderiv ℝ (emit g .outer a) (hit g .outer a q.1 q.2 (x 0)) v| := by
  have H := e.cone.hor .outer
  let y := X.cons (x 0) (horPos (h .outer) (x 0) (X.tail x))
  have ne := rad_pos.mp (H.high_zero hx.2.le)
  have zero : gap (h .outer) y = 0 := H.gap_pos_eq trivial ne
  let z (b : ℝ) := x + b • (y-x)
  have dz (b) : HasDerivAt z (y-x) b := by
    simpa only [one_smul] using ((hasDerivAt_id' b).smul_const (y-x)).const_add x

  let u := emit g .outer a x
  let S : Set (ℝ × Emission) := {w | w.1 ∈ Icc 0 1 ∧
      root g .outer a (z w.1) w.2 ∧ |u - w.2.1| ≤ w.1}
  have comp : IsCompact S := by
    refine compact_cv fun w hw => ?_
    obtain ⟨b, hb, cb⟩ := exists_cv_mem isCompact_Icc (hw.mono fun h => h.1)
    obtain ⟨q, cq⟩ := strip_cv (cvK u) (hw.mono fun h => h.2.1.1)
      (hw.mono fun h => h.2.2.trans h.1.2)
    exact ⟨(b, q), ⟨hb, e.closed (cb.post (dz b).continuousAt) cq (hw.mono fun h => h.2.1),
      cvLe (cq.fst_nhds.const_sub u).abs cb (hw.mono fun h => h.2.2)⟩, cb.prodMk_nhds cq⟩
  have inhabited : S.Nonempty :=
    ⟨(0, decode g .outer a x), left_mem_Icc.mpr zero_le_one,
      by simpa [z, root, emit, sky] using e.shot hx, by simp [u, emit]⟩
  obtain ⟨⟨b, q⟩, ⟨hb, shot, close⟩, top⟩ := comp.exists_isMaxOn inhabited continuous_fst.continuousOn
  have hz := e.outer_region ⟨q, shot⟩
  have lt : b < 1 := hb.2.lt_of_ne (by
    rintro rfl
    exact hz.2.ne' (by simpa [z] using zero))

  have vt : (y-x) 0 = 0 := sub_eq_zero.mpr (X.cons_zero ..)
  have et : z b 0 = x 0 := by simp only [z, Pi.add_apply, Pi.smul_apply, vt, smul_zero, add_zero]
  refine ⟨q, y-x, et ▸ e.target shot, close.trans hb.2, vt, ?_, ?_⟩
  · let d := gap (h .outer) x
    have eq : x-y = X.cons 0 (d • ang (X.tail x)) := by
      rw [sub_eq_iff_eq_add, ← X.cons_add, zero_add, horPos, X.cons_tail, ← add_smul]
      simp [d, gap, rad]
    rw [norm_sub_rev, eq, X.norm_cons, norm_zero]
    refine max_le hx.2.le ((norm_le_len _).trans ?_)
    rw [len_smul, len_ang ne, abs_of_pos hx.2, mul_one]

  let f := emit g .outer a ∘ z
  have fb : |u - f b| ≤ b := by
    rw [show f b = q.1 from e.emit_eq hz shot]; exact close
  rw [← et, shot.2.2]
  have diff := (e.emit_diff hz (.inl rfl)).hasFDerivAt.comp_hasDerivAt b (dz b)
  refine ge_of_tendsto ((diff.tendsto_slope.mono_left (nhdsGT_le_nhdsNE b)).abs) ?_
  filter_upwards [Ioc_mem_nhdsGT lt,
    (dz b).continuousAt.continuousWithinAt (H.open_gap_pos.mem_nhds hz.2)] with c hc hi
  have cm : c ∈ Icc 0 1 := ⟨hb.1.trans hc.1.le, hc.2⟩
  have ok : z c ∈ Leg.outer.region h :=
    ⟨(tube_convex 1).add_smul_sub_mem hx.1 (H.rad_lt_of_gap zero.le).le cm, hi⟩
  have out : c ≤ |u - f c| :=
    le_of_not_ge fun h => hc.1.not_ge (@top (c, decode g .outer a (z c)) ⟨cm, e.shot ok, h⟩)
  have cp := sub_pos.mpr hc.1
  change 1 ≤ |slope f b c|
  rw [slope_def_field, abs_div, abs_of_pos cp, one_le_div cp, abs_sub_comm]
  linarith only [fb, out, abs_sub_le u (f b) (f c)]

lemma Sample.clearance (s : Sample k g h R a r t q p) :
    ordinary.Dom (exp (-r*t)) (gap (h .outer) (hit g .outer a q.1 q.2 t)) := by
  have ev := s.ok.mono fun x => witness s.lens.charts x.region
  simp only [hit_time] at ev
  simp only [Ev.exists_iff, Ev.and_iff] at ev
  obtain ⟨b, v, ok, thin, z, n, bd⟩ := ev
  obtain ⟨p', cv⟩ := strip_cv (d := b) s.cv.fst_nhds (ok.mono fun x => x.unit) (by
    evt [thin, s.ok] with k x
    rwa [s.lens.charts.emit_hit x] at k)
  have s' : Sample k g h R a r t b p' := ⟨s.toSetup, ok, cv⟩
  have d := s'.optic (Dom.of_le (n.mono fun h => h.trans (le_abs_self _))) z
  simp only [neg_mul, Real.exp_neg]
  dominance only [d, bd]

/-! ## Lower bounds: varying the launch -/

abbrev flight (g : Pair) (a : ℝ → X 3) (y : Emission × ℝ) :=
  phaseAt g a y.1 y.2

/-- Phase variation at fixed end time. -/
abbrev kick (g : Pair) (a : ℝ → X 3) (p : Emission) (b : ℝ) (w : Emission) :=
  fderiv ℝ (flight g a) (p, b) (w, 0)

section
variable {b : ℝ} (x : Target g h R .outer a p.1 p.2 b)
include x

lemma flight_reg : CAt 1 (flight g a) (p, b) := by
  exact CAt.thenPost (x := (p, b))
    (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk (CAt.thenPost contDiffAt_fst x.start_one)))
    (x.run.reg (k := 1) x.window (x.cone.good.of_le (by decide)))

lemma kick_any (w : Emission) :
    Moves (fun q => phaseAt g a q b) p w (phaseAt g a p b) (kick g a p b w) :=
  ((Moves.id p w).pair (.const ..)).trans (.of_diff (flight_reg x).diff1)

lemma kick_move (w : X 3) :
    Moves (fun d => flight g a ((p.1, d), b)) p.2 w (flight g a (p, b)) (kick g a p b (0, w)) :=
  ((Moves.const ..).pair (Moves.id ..)).trans (kick_any x _)

lemma kick_eq (w : X 3) :
    kick g a p b (0, w) = launchJac g .outer p.1 b (start g a p.1 p.2) (liftSky g a p.1 w) :=
  (kick_move x w).eq ((x.start_motion ..).trans (.of_diff (x.run.slice_diff x.window))) EventuallyEq.rfl

lemma kick_ne {w : X 3} (hw : p.2 ⬝ᵥ w = 0) (ne : w ≠ 0) :
    (kick g a p b (0, w)).1 ≠ 0 := by
  intro n
  apply ne (x.rank (.inl rfl) w hw ?_)
  simp only [hit, event, X.tail_cons]
  exact (kick_move x w).fst.velocity.trans n

lemma kick_nonfast {w : X 3} (hw : p.2 ⬝ᵥ w = 0) (ne : w ≠ 0) :
    kick g a p b (0, w) ∉ fast .outer (g .outer) (h .outer) b (phaseAt g a p b) := by
  rw [kick_eq x]
  intro f
  apply ne
  apply x.lift_kernel (u := p.1) hw
  -- Bring variation into level gauge; beacon rank applies.
  obtain ⟨v, lv, ax⟩ := exists_level x.run.nz (liftSky g a p.1 w)
  have eq : v = 0 := by
    refine (slice_rank (x.cone.beacon_diff x.run Leg.outer.side)).mp (x.pass.full_beacon _) v ?_ lv ?_
    · exact (sub_eq_zero.mp (axial_fst ax)).symm
    rw [← x.cone.beacon_eq x.run x.window]
    have ma := (x.run.can x.window).axial_iff.mpr ax
    rw [map_sub] at ma
    have mv := axial_le.mpr
      ((x.cone.attractor .outer).fast_radial b (x.run.len_win x.window) x.good.snd_ne) ma
    exact (Submodule.sub_mem_iff_right _ f).mp mv
  rwa [eq, sub_zero] at ax

lemma kick_path {c : ℝ} (y : Target g h R .outer a p.1 p.2 c) (w : Emission) :
    (fderiv ℝ (dflow (g .outer) b c) (phaseAt g a p b) (kick g a p b w)).1 =
      (kick g a p c w).1 := by
  have fl := (x.run.path x.window y.window).flows
  refine ((kick_any x w).trans (.of_diff fl.diff_dflow)).fst.eq (kick_any y w).fst ?_
  have cont (t : ℝ) : ContinuousAt (fun q => (q.1, t, start g a q.1 q.2)) p :=
    continuousAt_fst.prodMk (continuousAt_const.prodMk x.start_one.continuousAt)
  filter_upwards [(cont b).eventually (x.run.active x.window).near,
    (cont c).eventually (y.run.active y.window).near] with q h j
  have he := congrArg Prod.fst (h.change j); exact he

lemma kick_cv {v : ℋ Emission} {w : Emission} (cq : Cv q p) (ct : Cv t b) (cw : Cv v w) :
    Cv (kick g a q t v) (kick g a p b w) :=
  cv_eval (Cv.post (cq.prodMk_nhds ct) ((flight_reg x).continuousAt_fderiv (by simp)))
    (cw.prodMk_nhds (cvK _))

end

/-- A variation tending on launch to a nonzero angular variation
is still detected in position at late times, with at worst frequency-rate loss. -/
lemma Sample.kick_bound (s : Sample k g h R a r t q p) {v : ℋ Emission} {w : X 3}
    (cw : Cv v (0, w)) (hw : p.2 ⬝ᵥ w = 0) (ne : w ≠ 0) :
    ordinary.Dom (1 : ℋ ℝ) (exp (r*t) * ‖(kick g a q t v).1‖) := by
  let b : ℋ ℝ := (birthAt g a q).1
  have cb : Cv b _ := s.birth_cv.fst_nhds
  by_cases hl : ∀ d : ℝ, Ev (d ≤ t-b)
  · have x : Target g h R .outer a p.1 p.2 (birthAt g a p).1 :=
      ⟨s.lens, s.unit, le_refl (birthAt g a p).1⟩
    have ex : Ev (Target g h R .outer a q.1 q.2 b) := s.ok.mono fun y => ⟨s.lens, y.unit, le_refl b⟩
    obtain ⟨μ, hm, growth⟩ := s.growth
    have seg : Ev (Segment (g .outer) b t (phaseAt g a q b) (tube 1)) := by
      evt [s.ok, ex] with y x
      exact y.run.path x.window y.window
    obtain ⟨c, hc, low⟩ := (s.cone.attractor .outer).not_fast_fst_cv growth cb
      (Cv.post (s.cv.prodMk_nhds cb) (flight_reg x).continuousAt)
      (kick_cv x s.cv cb cw) x.good.snd_ne seg (fun d => by simpa [Side.sign] using hl d)
      (kick_nonfast x hw ne)
    refine Dom.trans ⟨c⁻¹, ?_⟩ ((s.age hm.2).mul_right _)
    evt [low, ex, s.ok] with low x y
    rw [kick_path x y, neg_mul, Real.exp_neg, ← div_eq_mul_inv] at low
    rw [norm_one, le_inv_mul_iff₀ hc, mul_one]
    exact ((div_le_iff₀' (Real.exp_pos _)).mp low).trans (le_abs_self _)
  · obtain ⟨d, n⟩ := not_forall.mp hl
    obtain ⟨_, -, ct⟩ := exists_cv_uIcc cb (cb.add_const d) (z := t) (by
      evt [s.born, Ev.not_iff.mpr n] with h j
      exact Icc_subset_uIcc ⟨h, sub_le_iff_le_add'.mp (le_of_not_ge j)⟩)
    have x : Target g h R .outer a p.1 p.2 _ := ⟨s.lens, s.unit, cvLe cb ct s.born⟩
    have cv := (kick_cv x s.cv ct cw).fst_nhds
    dominance only [s.floor, Cv.lower_dom cv.norm (norm_ne_zero_iff.mpr (kick_ne x hw ne))]

/-! ## Chart estimates -/

abbrev stamp (b : Bool) (z : X 3) : Emission := (z 0, unstereo b (X.tail z))

lemma stamp_reg {j : ℕ∞} (b : Bool) (z : X 3) : CAt j (stamp b) z := by
  unfold CAt stamp
  fun_prop

abbrev legal (g : Pair) (a : ℝ → X 3) (b : Bool) (y : X 4) :=
  y 0 ∈ times g .outer a (y 1) (unstereo b (X.tail (X.tail y)))

/-- A sample in one chart. `X.tail y` encodes launch data. -/
structure Test (k : ℕ) (g : Pair) (h : Side → Horizon) (R : ℝ)
    (a : ℝ → X 3) (r : ℝ) (b : Bool) (y : ℋ (X 4)) (z : X 3) : Prop
    extends Setup k g h R a r where
  ok : Ev (legal g a b y)
  cv : Cv (X.tail y) z

namespace Test

variable {b : Bool} {y : ℋ (X 4)} {z : X 3} (m : Test k g h R a r b y z)

local notation "F" => (param g Leg.outer a b)
local notation "G" => (coord g Leg.outer a b)
local notation "D" => (fderiv ℝ F y)
local notation "W" => (exp (r*y 0))

include m

lemma sample : Sample k g h R a r (y 0) (stamp b (X.tail y)) (stamp b z) :=
  ⟨m.toSetup, m.ok.mono (fun x => ⟨m.lens, (unstereo_mem ..).1, x⟩),
    m.cv.post (stamp_reg (j := k) b z).continuousAt⟩

/-- Forward chart estimates by composition. -/
lemma cost : Cost k F y W := by
  have time : Cost k (fun x => x 0) y 1 :=
    (Drift.id (k := k) (x := y)).clm (ContinuousLinearMap.proj 0)
  have reg := CAt.thenPost (stamp_reg b z) m.sample.reg_birth
  have chip : Cost k (fun x => birthAt g a (stamp b (X.tail x))) y 1 :=
    compCost Dom.refl (Drift.id.clm (X.tailL 3)) (CvJet.fixed reg m.cv).sym.drift
  have path := compCost m.sample.floor (chip.fst.prodMk (time.prodMk chip.snd)) m.sample.cost
  exact ((time.cost fun _ => m.sample.floor).prodMk path.fst).clm
    (X.consEquiv 3).toLinearIsometry.toContinuousLinearMap

lemma patch : Ev (CAt k F y ∧ CAt k G (F y) ∧ (G ∘ F) =ᶠ[𝓝 y] id ∧ (F ∘ G) =ᶠ[𝓝 (F y)] id) := by
  evt [m.ok] with j
  exact m.cone.patch m.lens.line m.good b y (m.line.reg _) j (.inl rfl)

lemma time (v : ℋ (X 4)) : Ev (D v 0 = v 0) := by
  evt [m.patch] with j
  exact ((Moves.of_diff (j.1.diff m.kpos)).apply 0).eq ((Moves.id y v).apply 0)
    (Eventually.of_forall fun _ => hit_time ..)

lemma emission {u : ℋ ℝ} (v : ℋ (X 4)) (hz : Ev (v 0 = 0)) (d : ordinary.Dom (D v) u) :
    ordinary.Dom (v 1) (W * u) := by
  have zero : Ev (D v 0 = 0) := by evt [m.time v, hz] with t h; exact t.trans h
  apply (m.sample.optic d zero).congr
  evt [m.sample.ok, m.patch] with x j
  have diff := m.lens.charts.emit_diff x.region (.inl rfl)
  refine ((Moves.of_diff (j.1.diff m.kpos)).trans (.of_diff diff)).eq
    ((Moves.id y v).apply 1) ?_
  filter_upwards [j.2.2.1] with a he
  change _ = X.tail (id a) 0
  simpa only [comp_apply, coord, X.tail_cons, X.cons_zero] using congrArg (fun x => X.tail x 0) he

/-- At fixed end time the inverse Jacobian costs at most W:
launch variations either have nonzero emission component in the
limit (use optic bound) or tend to pure angular variations. -/
lemma spatial_unit (v : ℋ (X 4)) (hz : Ev (v 0 = 0)) (hn : Ev (‖v‖ = 1)) :
    ordinary.Dom (1 : ℋ ℝ) (W * ‖D v‖) := by
  obtain ⟨d, cv, hd⟩ := cvUnit hn
  have d₁ := cv.post (continuous_apply 1).continuousAt
  have dom : ordinary.Dom (D v) ‖D v‖ := by dominance only
  by_cases h₂ : X.tail d 0 ≠ 0
  · exact (d₁.lower_dom h₂).trans (m.emission v hz dom)

  push Not at h₂
  let w := fun (z : X 3) (v : X 4) => fderiv ℝ (unstereo b) (X.tail z) (X.tail (X.tail v))
  have cw : Cv (w (X.tail y) v) (w z d) :=
    cv_eval (Cv.post (m.cv.post (X.tailL 2).continuous.continuousAt)
      ((contDiff_unstereo (k := 1) b).continuous_fderiv one_ne_zero).continuousAt)
      ((cv.post (X.tailL 3).continuous.continuousAt).post (X.tailL 2).continuous.continuousAt)
  have ne : w z d ≠ 0 := by
    intro n
    have h₁ : d 0 = 0 := cvEqK (cv_time cv) hz
    unfold w at n
    have j := fderiv_stereo_unstereo b (X.tail z) (X.tail (X.tail d))
    rw [n, map_zero] at j
    apply hd
    rw [← X.cons_tail d, h₁, ← X.cons_tail (X.tail d), h₂, ← j, X.cons_zero_zero, X.cons_zero_zero]
  apply (m.sample.kick_bound
    ((show Cv (v 1) 0 from h₂ ▸ d₁).prodMk_nhds cw) (fderiv_unstereo_tan ..) ne).trans
  apply Dom.mul_left
  refine Dom.norm ?_
  -- Identify position component of the kick with the spatial part of D v.
  refine (dom.clm (X.tailL 3)).congr ?_
  evt [hz, m.sample.ok, m.patch] with hz x j
  have i := Moves.id y v
  have ang := i.tail.tail.trans (.of_diff (differentiable_unstereo b _))
  have through := ((i.apply 1).pair ang).pair (i.apply 0)
  rw [hz] at through
  exact (Moves.of_diff (j.1.diff m.kpos)).tail.eq
    (through.trans (.of_diff ((flight_reg x).diff le_rfl))).fst
    (Eventually.of_forall fun _ => X.tail_cons ..)

lemma spatial (v : ℋ (X 4)) (hz : Ev (v 0 = 0)) :
    ordinary.Dom v (W * ‖D v‖) := by
  by_cases e : Ev (v = 0)
  · dominance only [e]
  have n := Ev.not_iff.mpr e
  have d := m.spatial_unit (‖v‖⁻¹ • v)
    (hz.mono fun j => by simp [j])
    (n.mono fun j => norm_smul_inv_norm (𝕜 := ℝ) j)
  simp only [map_smul] at d
  dominance only [d]

/-- Also varying end time; just allow another W to peel off
the end-time variation (we use forward derivative bound). -/
lemma low (v : ℋ (X 4)) :
    ordinary.Dom v (W^2 * ‖D v‖) := by
  have d : ordinary.Dom (D v) ‖D v‖ := by dominance only
  let v₀ : ℋ (X 4) := Pi.single 0 (v 0)
  have d₀ : ordinary.Dom v₀ ‖D v‖ :=
    ((d.clm (ContinuousLinearMap.proj 0)).congr (m.time _)).clm
      (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) 0)
  have s := m.spatial (v-v₀) (by evt []; simp [v₀])
  simp only [map_sub] at s
  have dx : ordinary.Dom (D v₀) ((1 * W) * ‖D v‖) := (m.cost.d1 m.kpos).eval d₀
  dominance only [m.sample.floor, d₀, s, dx]

lemma back : Cost k G (F y) (W^(3*k)) := by
  have eq : Ev (y = G (F y)) := m.patch.mono fun x => x.2.2.1.eq_of_nhds.symm
  refine reverseCost m.sample.floor (m.patch.mono fun x => x.2.2.2) (fun v => ?_)
    (.of_ev (m.patch.mono fun x => x.2.1)) (recenter m.cost eq)
  exact (m.low v).congr_right (by evt [eq]; rw [← eq])

lemma jets (w : List (Fin 4)) (hn : 0 < w.length) (hw : w.length ≤ k) :
    ordinary.Dom (pds w F y) (exp (↑(3*k*k : ℕ) * r * y 0)) ∧
    ordinary.Dom (pds w G (F y)) (exp (↑(3*k*k : ℕ) * r * y 0)) := by
  simp only [mul_assoc (↑(3*k*k : ℕ) : ℝ), Real.exp_nat_mul]
  have n := List.length_pos_iff.mp hn
  have hle : (w.length:ℕ∞) ≤ k := by exact_mod_cast hw
  refine ⟨(charge m.cost w n hle).trans ?_, (charge m.back w n hle).trans ?_⟩
  all_goals dominance only [m.sample.floor, m.hk, hw]

end Test

end Cone.Late

-- end internal

open Set Cone

/-- On exterior legs, horizon clearance costs at most frequency
growth; positive-order chart derivatives grow with universally
controlled exponents. We can use any strict frequency bound r. -/
public theorem exterior_bounds (k : ℕ) (hk : 1 ≤ k) :
    ∃ P > (0:ℝ), ∀ (g : Pair) (h : Side → Horizon) (R : ℝ) (a : ℝ → X 3)
        (lo r M : ℝ),
      ConeTube g h R → Good ((k+2 : ℕ) : ℕ∞) g → IsLine k g R a →
      0 < r → Freq (g .outer) (tube 1) lo r →
      ∃ C > (0:ℝ), ∀ (b : Bool) (y : X 4), ‖X.tail y‖ ≤ M →
        y 0 ∈ times g .outer a (y 1) (unstereo b (X.tail (X.tail y))) →
        let F := param g .outer a b
        let G := coord g .outer a b
        Real.exp (-r * y 0) ≤ C * gap (h .outer) (F y) ∧
        ∀ w : List (Fin 4), 0 < w.length → w.length ≤ k →
          ‖pds w F y‖ ≤ C * Real.exp (P * r * y 0) ∧
          ‖pds w G (F y)‖ ≤ C * Real.exp (P * r * y 0) := /-impl-/
  open Cone.Late in by
  refine ⟨↑(3*k*k : ℕ), by positivity, ?_⟩
  intro g h R a lo r M cone good line pos freq
  have e : Setup k g h R a r :=
    ⟨cone, hk, good.of_le (by simp), line, pos, lo, freq⟩
  obtain ⟨C, big, hi⟩ := Gauge.Dom.exists_big ordinary
  refine Ev.const_iff.mp (.of_ex ⟨|C|, Ev.and ?_ (Filter.eventually_all.mpr fun b => ?_)⟩)
  · exact hi.mono fun h => abs_pos.mpr (one_pos.trans_le h).ne'
  refine Ev.forall_imp.mpr fun y bound => Ev.imp_iff.mpr fun ok => ?_
  dsimp only
  obtain ⟨z, -, cv⟩ := exists_cv_mem (x := X.tail y) (isCompact_closedBall 0 M)
    (bound.mono fun h => by simpa [Metric.mem_closedBall] using h)
  have m : Test k g h R a r b y z := ⟨e, ok, cv⟩
  apply Ev.and
  · have d := m.sample.clearance.factor_big big
    evt [d, m.sample.ok] with d x
    rw [abs_of_pos x.region.2] at d
    exact (le_abs_self _).trans d
  conv => arg 1; ext; enter [w]; rw [forall_comm]
  refine Ev.forall_words fun w hw => ?_
  rw [Ev.imp_iff, Ev.const_iff]
  intro hn
  obtain ⟨f, g⟩ := m.jets w hn hw
  simpa only [Real.abs_exp] using (f.factor_big big).and (g.factor_big big)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
