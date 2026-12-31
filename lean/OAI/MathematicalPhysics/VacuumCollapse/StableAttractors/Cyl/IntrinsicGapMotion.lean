module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthLocal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCourse -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPersist -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPoleTransfer -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthRate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Tether -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthDecay -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

-- internal

/-!
# A gap in ray redshift

For Paper V's intrinsic emitter result, isolate the marked orbit by
its rate (`CourseGap`).

* Reduce to testing on trapped rays avoiding the marking.
* Quantitative repulsion: tiny clearance on such rays (from the
  basin on which we have differential estimates); amplify to
  fixed clearance by the **relative** shadow estimate.
* Thus they limit to avoiding rays of a north-south system,
  i.e. the sink, giving a strict gap in redshift.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Set Filter Ray

/-- Long null segments in the closed unit tube, staying away from the marked orbit
in direction space (position and direction considered together), have higher mean
redshift than its rate κ. The strict margin is independent of the clearance. -/
@[expose] public def AwayGap (g : GField) (m : Orbit) :=
  ∃ u > m.κ, ∀ ρ > 0, ∃ T > 0, ∀ a b z, T ≤ b-a → Segment g a b z (tube 1) →
    (∀ t ∈ Icc a b, ρ ≤ dist (dflow g a t z) (dir (m.p t))) →
    Real.log (factor g a b z) ≤ -u*(b-a)

-- begin internal

open scoped Accelerate FastAdditive

open Topology Tether

namespace GapMotion

/-! ## Fixed geometries -/

variable {g : GField} {N : Orbit} {L a : ℝ} {z : Phase 3}

/-- A trapped ray avoiding a neighborhood of the marking for all time. -/
def Avoids (g : GField) (N : Orbit) (a : ℝ) (z : Phase 3) :=
  Trapped g a z ∧ ∃ ρ > 0, ∀ t, ρ ≤ dist (dflow g a t z) (dir (N.p t))

theorem Avoids.shift (h : Avoids g N a z) (b) : Avoids g N b (dflow g a b z) := by
  obtain ⟨tr, ρ, pos, away⟩ := h
  refine ⟨tr.shift b, ρ, pos, fun t => ?_⟩
  rw [(tr.2 b).flows.dflow_change (tr.2 t).flows]
  exact away t

/-- Good steps on avoiding rays suffice: apply the frequency window
criterion with a phase-space restriction, freezing at shifted copies of g. -/
theorem of_test (good : GoodSide 2 .inner g) (lp : 0 < L) (per : Periodic g L)
    (o : IsOrbit g L N) {lo u : ℝ} (gap : N.κ < u)
    (step : ∀ a z, Avoids g N a z → FreqTest g lo (-u) a z) :
    AwayGap g N := by
  refine ⟨u, gap, fun ρ pos => ?_⟩
  let p : Region := fun a z => ρ ≤ dist z (dir (N.p a))
  obtain ⟨δ, dp, C, est⟩ :=
    freq_estimate (g := g) (fun t => lo*t) (fun t => -u*t) p (by
      intro t
      obtain ⟨k, a, ht⟩ := exists_cv_mod t lp
      refine ⟨_, a, ht, g, p, lo, -u, per.ray good k, ?_, freeze_linear cv_const,
        freeze_linear cv_const, fun z tr stay => step _ _ ⟨tr, ρ, pos, stay⟩⟩
      intro s b w w₀ hs hw h
      have c := (hs.post (continuousOn_univ.mp o.sol.continuousOn).continuousAt).post
        (dir_reg (Ray.freq_pos.mp (o.freq_pos b))).continuousAt
      have d : Cv (dir (N.p s)) (dir (N.p b)) := by
        refine c.congr_ev (.all ?_)
        intro
        simpa only [zsmul_eq_mul] using o.periodic.sub_zsmul_eq (x := s) k
      exact ge_of_tendsto (hw.dist d) h)
  refine ⟨max 1 (C/δ), lt_max_of_lt_left zero_lt_one, fun a b z dur seg away => ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.mp dur
  have ab := sub_nonneg.mp (zero_le_one.trans h1)
  rw [← uIcc_of_le ab] at away
  refine (Ev.const_iff.mp est a b z ab seg away).2.trans ?_
  rw [← mul_sub, sub_add]
  exact sub_le_self _ (sub_nonneg.mpr ((div_le_iff₀' dp).mp h2))

/-- North-south systems with trapped rays on the horizon: an avoiding
trajectory has to be the sink generator. -/
theorem Avoids.sink {h : Horizon} {S : Orbit} (tr : Avoids g N a z)
    (cy : HorCycle .inner g L h) (attr : Attracts .inner g h)
    (ns : NorthSouth g L h N S) :
    z = dir (S.p a) := by
  obtain ⟨θ, mem, rfl⟩ := tr.1.lift cy attr
  rw [(ns.liftS a).2]
  suffices θ = S.ang a by rw [this]
  by_contra ne
  let t (n : ℕ) := a - n • L
  have past : Tendsto t atTop atBot := by
    simp only [t, sub_eq_add_neg, nsmul_eq_mul]
    exact tendsto_atBot_add_const_left _ _ (tendsto_neg_atBot_iff.mpr (tendsto_multiples cy.pos))
  have ang : Tendsto (fun n => horFlow .inner g h a (t n) θ) atTop (𝓝 (N.ang a)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [Function.comp_def, t, ns.north.ang_periodic.sub_nsmul_eq] using
      (ns.emanate a θ mem ne).comp past
  have cont : ContinuousAt (horLift .inner h a) (N.ang a) :=
    (cy.h2.reg_lift (j := 1) le_rfl (mem_univ a)
      (ne_zero_of_mem_shell (ns.liftN a).1)).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨ρ, pos, away⟩ := tr.2
  apply pos.not_ge
  apply ge_of_tendsto (tendsto_iff_dist_tendsto_zero.mp (cont.tendsto.comp ang))
  refine Eventually.of_forall fun n => ?_
  have per : Function.Periodic (horLift .inner h) L := cy.horPeriodic.lift _
  have q := away (t n)
  rwa [cy.h2.dflow_lift cy.g2 _ _ (ne_zero_of_mem_shell mem), per.sub_nsmul_eq n,
    ns.north.periodic.sub_nsmul_eq n, (ns.liftN a).2] at q

/-- An avoiding trajectory cannot visit a backwards contracting basin:
else compare it to N after an arbitrarily long span. -/
theorem Avoids.excludes (tr : Avoids g N a z) {r v B : ℝ} (neg : v < 0)
    (o : IsOrbit g L N)
    (basin : Tether.Basin .inner (directions g) (base N.p) r v B) :
    r < dist z (dir (N.p a)) := by
  obtain ⟨ρ, pos, away⟩ := tr.2
  by_contra! small
  obtain ⟨t, ht, low⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (eventually_small_exp neg (B * dist z (dir (N.p a))) pos)).exists
  have eq : Side.inner.sign * (a-t-a) = t := by
    rw [Side.sign, neg_one_mul, neg_sub, sub_sub_cancel]
  have bound := basin a (a-t) (by rwa [eq])
  have le := bound.lip (regular_directions g) (Metric.mem_closedBall.mpr small)
    (Metric.mem_closedBall_self (dist_nonneg.trans small))
  apply low.not_ge
  rw [eq, mul_right_comm] at le
  refine (away (a-t)).trans ?_
  rw [← o.dflow a]
  exact le

/-- Amplify an exclusion radius: if we can already avoid radius l > 0,
and any closer-than-c pass could halve its distance in one step, then
we avoid radius c. Used to go from an infinitesimal to a standard bound. -/
theorem amplify {d : ℝ → Phase 3 → ℝ} {l c : ℝ} (pos : 0 < l)
    (floor : ∀ a z, Avoids g N a z → l ≤ d a z)
    (step : ∀ a z, Avoids g N a z → d a z ≤ c → ∃ b, d b (dflow g a b z) ≤ d a z/2) :
    ∀ a z, Avoids g N a z → c ≤ d a z := by
  intro a z h
  refine step_induction (half_pos pos) (Function.uncurry d)
    (P := fun p => Avoids g N p.1 p.2 → c ≤ d p.1 p.2) ?_ (a, z) (floor a z h) h
  rintro ⟨t, w⟩ lb ih tr
  by_contra! small
  obtain ⟨b, hb⟩ := step t w tr small.le
  have drop : d b (dflow g t b w) ≤ d t w - l/2 := by
    apply hb.trans
    rw [← sub_half (d t w)]
    exact sub_le_sub_left (div_le_div_of_nonneg_right lb zero_le_two) _
  have ge := ih (b, _) (floor _ _ (tr.shift b)) drop (tr.shift b)
  exact small.not_ge (ge.trans (drop.trans (sub_le_self _ (half_pos pos).le)))

end GapMotion

/-! ## Setup for the gap theorem

* g: course metric of period L with marked orbit N.
* f: moving reference with its own marking m. We measure distances to
  its trajectory in direction space, `base m.z`.
* Limiting optical geometry: G₀ (only using its interior), with period Δ
  and marking m₀. Strong comparison of f with this on all windows
  centered mod Δ. (For clearance we don't yet need full station
  hypotheses: good₀ and what's in `spot` suffice on G₀.)
* The scale r: as at `Spot` in Course; we have derivative comparisons
  for g near the marking at this scale. And N traces m to o(r).
* Additional input `shadow`: on bounded windows, trapped rays of g
  can also be compared to f, with same initial condition. Crucially the
  error in phase space is o(r+d) for d initial distance to the base.
-/

variable {g : ℋ GField} {L r : ℋ ℝ} {N : ℋ Orbit}
    {G₀ : Pair} {Δ : ℝ} {H₀ : Side → Horizon} {m₀ : Mark} {M : ℕ} {α : ℝ}
    {f : ℋ GField} {m : ℋ Mark}
    (st : StationOpt M α Δ G₀ H₀ m₀) (big : 100 ≤ M)
    (good₀ : GoodSide 2 .inner (G₀ .inner))
    (mk : Ev (IsOrbit f Δ m.orbit))
    (good : Ev (GoodSide 2 .inner f))
    (met : ∀ k : ℋ ℤ, MetCmp 2 f (k*Δ) (G₀ .inner))
    (tile : Ev (Tiled L Δ))
    (spot : Spot g L (G₀ .inner) Δ m₀ m.z r)
    (tr : Traces g L m.z r N)
    (shadow : ∀ {a b : ℋ ℝ} {z : ℋ (Phase 3)}, Ev (Trapped g a z) →
      ordinary.Dom (b-a) 1 →
      Ev (Segment f a b z (tube 1)) ∧
        Cv ((r + dist z (dir (m.z a)))⁻¹ • (flow g 0 a b z - flow f 0 a b z)) 0)

namespace GapMotion

/-! ## Uniform clearance on trapped rays -/

include spot tr in
/-- Avoidance forces clearance ≳ r: a trapped ray getting closer to
the reference base would enter the basin around the marked orbit. -/
theorem floor :
    ∃ δ > (0 : ℝ), Ev (∀ a z, Avoids g N a z → δ*r ≤ dist z (base m.z a)) := by
  obtain ⟨δ, pos, v, neg, B, _, basin⟩ := spot.guide.stable (z := base N.p) tr.tight
  refine ⟨δ/2, half_pos pos, Ev.forall_iff.mpr fun a => ?_⟩
  evt [basin, tr.orbit, tr.tight a _ (half_pos pos)] with basin o near
  intro z h
  have q := (h.excludes neg o basin).le.trans (dist_triangle _ (base m.z a) _)
  rw [dist_comm] at near
  rw [← add_halves δ, add_mul] at q
  exact le_of_add_le_add_right (q.trans (add_le_add le_rfl near))

variable {a b : ℋ ℝ} {z : ℋ (Phase 3)} {k : ℋ ℤ} {a₀ b₀ : ℝ} {z₀ : Phase 3}

include good₀ good met in
/-- Comparison on reference segments with converging initial data
and duration (after removing an integer multiple of Δ from both times). -/
theorem freeze (ha : Cv (a-k*Δ) a₀) (hb : Cv (b-k*Δ) b₀) (hz : Cv z z₀)
    (hn : z₀.2 ≠ 0) (seg : Ev (Segment f a b z (tube 1))) :
    Segment (G₀ .inner) a₀ b₀ z₀ (tube 1) ∧
    Cv (flow f 0 a b z) (flow (G₀ .inner) 0 a₀ b₀ z₀) ∧
    Cv ‖fderiv ℝ (dflow f a b) z‖ ‖fderiv ℝ (dflow (G₀ .inner) a₀ b₀) z₀‖ := by
  obtain ⟨s, p, d, _⟩ := MetCmp.segment (k := 1) (met k) good good₀ ha hb hz hn seg
  exact ⟨s, p.val, (d.right.right.fderiv_cv le_rfl).norm⟩

include good₀ mk good met spot in
/-- For a backward span with enough limiting contraction, the reference
direction flow contracts toward its base at any infinitesimal distance. -/
theorem reference_step (ha : Cv (a-k*Δ) a₀) (hb : Cv (b-k*Δ) b₀) (ba : Ev (b ≤ a))
    (cheap : ‖fderiv ℝ (dflow (G₀ .inner) a₀ b₀) (dir (m₀.ray a₀))‖ < 1/4)
    (small : Cv (dist z (base m.z a)) 0) :
    Ev (dist (dflow f a b z) (base m.z b) ≤ 1/4 * dist z (base m.z a)) := by
  have bound : Ev (Tether.Bound (directions f) (base m.z) (dist z (base m.z a)) a b (1/4)) := by
    refine Ev.forall_iff.mpr fun w => Ev.imp_iff.mpr fun mem => ?_
    have near := tight_cv small mem (spot.base_near ha)
    have clear := spot.ray_clear a₀
    have seg : Ev (Segment f a b w (tube 1)) := by
      evt [good, ba, clear.ev near] with h ba c
      exact h.segment le_rfl c.1 (c.2.2.le.trans (by norm_num)) (by
        rwa [Side.sign, neg_one_mul, neg_sub, sub_nonneg])
    have low := cv_lt (freeze good₀ good met ha hb near clear.1 seg).2.2 cheap
    exact (seg.and low).mono fun h => ⟨h.1.flows, h.2.le⟩
  evt [bound, mk]
  have e : dflow f a b (base m.z a) = base m.z b := by
    simpa only [Mark.orbit, Mark.ray, dir_dil (Real.exp_pos _), base] using mk.dflow a b
  rw [← e]
  exact bound.lip (regular_directions f) (Metric.mem_closedBall.mpr le_rfl)
    (Metric.mem_closedBall_self dist_nonneg)

/-- The relative error is o(d) above the floor. -/
theorem tighter {r d : ℋ ℝ} {δ : ℝ} {x y : ℋ (Phase 3)}
    (rp : Ev (0 < r)) (pos : 0 < δ) (lb : Ev (δ*r ≤ d))
    (h : Cv ((r+d)⁻¹ • (x-y)) 0) :
    Tighter d x y := by
  intro ε ep
  have pos' := add_pos (inv_pos.mpr pos) zero_lt_one
  evt [rp, lb, cv_lt h.norm (b := ε / (δ⁻¹ + 1)) (by rw [norm_zero]; exact div_pos ep pos')]
    with rp lb low
  have s := add_pos rp ((mul_pos pos rp).trans_le lb)
  have le : r + d ≤ (δ⁻¹ + 1)*d := by
    rw [add_mul, one_mul]
    exact add_le_add ((le_inv_mul_iff₀ pos).mpr lb) le_rfl
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr s),
    inv_mul_lt_iff₀ s, ← dist_eq_norm] at low
  calc
    _ ≤ (r+d) * (ε / (δ⁻¹ + 1)) := low.le
    _ ≤ ((δ⁻¹ + 1)*d) * (ε / (δ⁻¹ + 1)) := mul_le_mul_of_nonneg_right le (div_pos ep pos').le
    _ = ε*d := by rw [mul_right_comm, mul_div_cancel₀ _ pos'.ne']

include good₀ mk good met spot shadow in
/-- If the distance d to base is infinitesimal but above the floor, there is a
step, on a fixed-size window, at least halving d. -/
theorem shorten (trap : Ev (Trapped g a z)) {δ : ℝ} (pos : 0 < δ)
    (lb : Ev (δ*r ≤ dist z (base m.z a))) (small : Cv (dist z (base m.z a)) 0) :
    Ev (∃ b, dist (dflow g a b z) (base m.z b) ≤ dist z (base m.z a) / 2) := by
  obtain ⟨v, lt, neg⟩ := exists_between (neg_lt_zero.mpr spot.mark.ordered.pos)
  obtain ⟨B, decay⟩ := spot.mark.backward spot.dom lt
  obtain ⟨D, ge, low⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (eventually_small_exp neg B (ε := 1/4) (by norm_num))).exists
  let b : ℋ ℝ := a + -D
  obtain ⟨k, a₀, ha⟩ := exists_cv_mod a spot.dom.pos
  have len : Cv (b-a) (-D) := by simp only [b, add_sub_cancel_left]; exact cv_const
  have hb := cv_slide ha len
  have ref := reference_step good₀ mk good met spot ha hb
    (.all (add_le_of_nonpos_right (neg_nonpos.mpr ge)))
    ((decay _ _ (add_le_of_nonpos_right (neg_nonpos.mpr ge))).trans_lt
      (by simpa only [sub_add_cancel_left, neg_neg] using low))
    small
  obtain ⟨seg, miss⟩ := shadow trap len.dom
  obtain ⟨s, cv, _⟩ := freeze good₀ good met ha hb
    (tight_cv small (.all le_rfl) (spot.base_near ha)) (spot.ray_clear a₀).1 seg
  -- The shadow error in direction, still o(d) by regularity
  -- of normalization near the limiting flow endpoint:
  have tighter := (tighter spot.pos pos lb miss).map small cv
    (dir_reg (freq_pos.mp s.flows.freq_pos))
  evt [ref, tighter (1/4) (by norm_num)] with ref tight
  exact ⟨b, (dist_triangle _ _ _).trans ((add_le_add tight ref).trans_eq (by ring))⟩

include good₀ mk good met spot tr shadow in
/-- On avoiding rays we have a fixed clearance from the reference base. -/
theorem clearance :
    ∃ c > (0 : ℝ), Ev (∀ a z, Avoids g N a z → c ≤ dist z (base m.z a)) := by
  obtain ⟨δ, pos, floor⟩ := floor spot tr
  -- For any positive infinitesimal cutoff, the halving step works on all avoiding
  -- rays within the cutoff, hence they stay outside. By underspill we get a standard
  -- cutoff.
  suffices ∃ K ≥ (1 : ℝ), Ev (∀ a z, Avoids g N a z → K⁻¹ ≤ dist z (base m.z a)) from
    let ⟨_, ge, h⟩ := this; ⟨_, inv_pos.mpr (zero_lt_one.trans_le ge), h⟩
  refine underspill 1 (fun K huge => ?_)
  let d : ℋ (ℝ → Phase 3 → ℝ) := fun t w => dist w (base m.z t)
  have step : Ev (∀ t w, Avoids g N t w → d t w ≤ K⁻¹ →
      ∃ b, d b (dflow g t b w) ≤ d t w/2) := by
    refine Ev.forall_iff.mpr fun t => Ev.forall_iff.mpr fun w =>
      Ev.imp_iff.mpr fun h => Ev.imp_iff.mpr fun small =>
        shorten good₀ mk good met spot shadow (h.mono fun x => x.1) pos ?_ ?_
    · exact (floor.and h).mono fun e => e.1 _ _ e.2
    · exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) small
        (tendsto_inv_atTop_zero.comp huge)
  evt [spot.pos, floor, step] with rp lb step
  exact amplify (d := d) (mul_pos pos rp) lb step

/-! ## Redshift on trapped rays away from the marking -/

include good₀ good met spot shadow in
/-- Trapped rays freeze to the limiting geometry on bounded windows,
with frequency comparison. Only o(1) shadow error needed here. -/
theorem window (ha : Cv (a-k*Δ) a₀) (hb : Cv (b-k*Δ) b₀)
    (trap : Ev (Trapped g a z)) (hz : Cv z z₀) (hn : z₀.2 ≠ 0) :
    Segment (G₀ .inner) a₀ b₀ z₀ (tube 1) ∧
    Cv (dflow g a b z) (dflow (G₀ .inner) a₀ b₀ z₀) ∧
    Cv (Real.log (factor g a b z)) (Real.log (factor (G₀ .inner) a₀ b₀ z₀)) := by
  have len : Cv (b-a) (b₀-a₀) := by simpa only [sub_sub_sub_cancel_right] using hb.sub ha
  obtain ⟨seg, miss⟩ := shadow trap len.dom
  obtain ⟨s, cv, _⟩ := freeze good₀ good met ha hb hz hn seg
  have out := freq_pos.mp s.flows.freq_pos
  have h : Cv (flow g 0 a b z) (flow (G₀ .inner) 0 a₀ b₀ z₀) := by
    have t := ((spot.small.add (hz.dist (spot.base_near ha))).smul miss).add cv
    rw [smul_zero, zero_add] at t
    apply Cv.congr_ev t
    evt [spot.pos] with rp
    unfold base
    rw [smul_inv_smul₀ (by positivity), sub_add_cancel]
  exact ⟨s, h.post (dir_reg out).continuousAt,
    ((h.post (freq_reg out).continuousAt).div (hz.post (freq_reg hn).continuousAt)
      (freq_pos.mpr hn).ne').log s.flows.factor_pos.ne'⟩

end GapMotion

open GapMotion

include st big mk good met tile spot tr shadow in
/-- The gap in the course geometry, from relative shadowing on trapped rays. -/
theorem CourseGap : Ev (AwayGap g N) := by
  have cy := st.cycle big .inner
  obtain ⟨c, pos, clear⟩ := clearance cy.g2 mk good met spot tr shadow
  obtain ⟨S, ns, k⟩ := st.ns
  have less : m₀.v.κ < S.κ :=
    (le_add_of_nonneg_right (by positivity)).trans_lt k.1
  obtain ⟨u, left, right⟩ := exists_between less
  obtain ⟨lo, low⟩ := exists_lt (-S.κ)
  suffices Ev (∀ a z, Avoids g N a z → FreqTest g lo (-u) a z) by
    have lp : Ev (0 < L) := tile.mono fun ⟨_, n, e⟩ =>
      e.symm ▸ mul_pos (Nat.cast_pos.mpr n) st.pos
    evt [spot.good, lp, spot.per, tr.orbit, cv_lt (spot.rate tr tile) left, this]
      with h p q o r step
    exact of_test h p q o r step
  refine Ev.forall_iff.mpr fun a => Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun h => ?_
  -- Center mod Δ. The ray limits to one avoiding the north pole, so to the sink.
  obtain ⟨j, a₀, ha⟩ := exists_cv_mod a st.pos
  have trap := h.mono fun a => a.1
  obtain ⟨z₀, unit, hz⟩ := seg_cv (t := a) (u := a) (z := z) (g := g)
    (trap.mono fun t => ⟨t.1, t.2 _⟩)
  have view {b : ℋ ℝ} {b₀} (hb : Cv (b-j*Δ) b₀) :=
    window cy.g2 good met spot shadow ha hb trap hz
      (freq_pos.mp (by rw [unit]; exact zero_lt_one))
  have away : Avoids (G₀ .inner) m₀.orbit a₀ z₀ := by
    refine ⟨⟨unit, fun b₀ => (view (cv_from ha b₀)).1⟩, c, pos, fun b₀ => ?_⟩
    have hb := cv_from ha b₀
    exact ge_of_tendsto ((view hb).2.1.dist (spot.base_near hb))
      ((h.and clear).mono fun e => e.2 _ _ (e.1.shift _))
  have sink := away.sink cy (st.attracts _) ns
  -- A single Δ step works.
  have hb : Cv (a+Δ-j*Δ) (a₀+Δ) := by
    simp only [add_sub_right_comm _ Δ]
    exact ha.add_const _
  have succeeds := (view hb).2.2.ev (p := fun v => v ∈ Ioo (lo*Δ) (-u*Δ)) (isOpen_Ioo.mem_nhds (by
    rw [sink, ns.south.log_period]
    exact ⟨mul_lt_mul_of_pos_right low st.pos, mul_lt_mul_of_pos_right (neg_lt_neg right) st.pos⟩))
  evt [succeeds]
  refine ⟨a+Δ, lt_add_of_pos_right _ st.pos, ?_⟩
  rw [add_sub_cancel_left]
  exact succeeds

-- end internal

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
