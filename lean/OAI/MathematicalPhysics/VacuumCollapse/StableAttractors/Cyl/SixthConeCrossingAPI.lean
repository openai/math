module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCrossing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePass
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCommon -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthConeTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalSolve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthBarrier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Interior H crossings for rays visiting the inside

For V B3.4. A visit implies a unique H crossing (use that the only
trapped rays are generators, and the barrier property of H). The label
of the crossing point is the data of which generator it is on
(`graphLabel`/`graphEvent` only on H, `hLabel` from any slice).
We show: on sky variations, in fact on all contact variations,
the infinitesimal label sees exactly what the position in the
fixed crossing slice sees.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open scoped Est

open Ray Set Filter Topology Function

open scoped Accelerate FastAdditive

/-- The ray visits the open inside of H. -/
@[expose] public def Visit (g : Pair) (h : Side → Horizon) (t : ℝ) (z : Phase 3) : Prop :=
  ∃ u, Segment (g .inner) t u z (tube 1) ∧ gap (h .inner) (event u (flow (g .inner) 0 t u z)) < 0

variable {g : Pair} {h : Side → Horizon} {t : ℝ} {z : Phase 3}

public lemma GoodSide.failure_rim {s : Side} {G : GField} {a b : ℝ}
    (hg : GoodSide 2 s G) (hx : len z.1 ≤ 1) (hz : z.2 ≠ 0)
    (hf : ¬ Segment G a b z (tube 1)) :
    ∃ u ∈ uIcc a b, Segment G a u z (tube 1) ∧ len (flow G 0 a u z).1 = 1 := /-impl-/
  hg.rim_of_failure hx hz hf

public lemma BiAttractor.exits_of (hc : BiAttractor g h) (hx : len z.1 < 0.5)
    (hz : z.2 ≠ 0) (hn : (t, dir z) ∉ horSet .inner (h .inner)) :
    Exits g t z := /-impl-/ by
  by_contra hf
  refine hn ((hc.attractor .inner).attracts.mem_of_trapped (hc.hor₂ _) (fun b _ => ?_))
  by_contra he
  obtain ⟨u, _, s, r⟩ := (hc.side₂ .inner).rim_of_failure (hx.le.trans half_mem.2) hz he
  exact hf (RimCross.ride (t := u) ⟨hc.met₃, one_mem.1, hx, s, r⟩).exits

public lemma BiAttractor.exits (hc : BiAttractor g h) (hx : gap (h .inner) (event t z) < 0)
    (hz : z.2 ≠ 0) : Exits g t z := /-impl-/
  hc.exits_of ((hc.hor _).low_half hx.le) hz (mt (hc.hor _).on_graph hx.ne)

public lemma Central.visit {R : ℝ} {l : Leg} (hz : Central g l R t z) (hc : ConeTube g h R) :
    Visit g h t z := /-impl-/ by
  obtain ⟨u, _, s, hx⟩ := hz
  exact ⟨u, s, hc.low hx.le⟩

-- begin internal

/-! ## Generator label parametrization -/

variable {x : X 4}

def graphLabel (g : Pair) (h : Side → Horizon) (x : X 4) :=
  horFlow .inner (g .inner) (h .inner) (x 0) 0 (X.tail x)

lemma BiAttractor.graphLabel_reg (hc : BiAttractor g h) (hx : 0 < rad x) :
    CAt 9 (graphLabel g h) x := by
  have c : CAt 9 (fun x => (x 0, (0:ℝ), X.tail x)) x := by est
  exact CAt.thenPost c ((hc.hor .inner).reg_flow_high (hc.good.side _)
    (by decide) le_rfl _ _ (rad_pos.mp hx))

def graphEvent (g : Pair) (h : Side → Horizon) (p : ℝ × X 3) :=
  track (g .inner) 0 (horLift .inner (h .inner) 0 p.2) p.1

namespace BiAttractor
variable (hc : BiAttractor g h)
include hc

lemma graph_decode (hx : gap (h .inner) x = 0) :
    graphEvent g h (x 0, graphLabel g h x) = x := by
  have hh := hc.hor₂ .inner
  have hg := hc.side₂ .inner
  have h0 := rad_pos.mp (hh.high_zero hx.ge)
  have he := hh.dflow_lift hg 0 (x 0)
    (ne_zero_of_mem_shell (hh.flow_mem hg (x 0) 0 h0))
  rw [hh.flow_trans hg _ _ _ h0, hh.flow_self trivial h0, hh.lift_ang] at he
  refine (congrArg (event (x 0)) he).trans ?_
  change X.cons (x 0) (horPos _ _ _) = x
  rw [hh.pos_eq trivial hx]
  exact X.cons_tail x

private lemma graph_velocity (t : ℝ) {θ : X 3} (hn : θ ≠ 0) (r : ℝ) :
    ∃ v, Moves (graphEvent g h) (t, θ) (r, 0) (graphEvent g h (t, θ)) (r • v) ∧
      Future (g .inner (graphEvent g h (t, θ))) dtCov v ∧ v 0 = 1 := by
  have hh := hc.hor₂ .inner
  have sf := (hh.segment_lift (hc.side₂ _) 0 t hn).flows
  have hr := hh.reg_lift (j := 1) le_rfl (mem_univ 0) hn
  refine ⟨_, ?_, sf.good.lightlike.future, rfl⟩
  have m := Moves.id (t, θ) (r, (0:X 3))
  have m0 := Moves.const (t, θ) (r, (0:X 3)) (0:ℝ)
  have ml := (m0.pair m.snd).trans (.zero hr.diff1)
  have mf := (m0.pair (m.fst.pair ml)).trans (.of_diff sf.reg.diff1)
  rw [sf.fderiv_all, zero_smul, sub_self, map_zero, add_zero] at mf
  refine (m.fst.cons mf.fst).change rfl ?_
  rw [event, ← X.cons_smul, mul_one]
  rfl

end BiAttractor

-- end internal

/-! ## Crossing -/

namespace Visit

variable (hz : Visit g h t z) (hc : BiAttractor g h)
include hz hc

-- begin internal

variable {a b : ℝ}

omit hc in
lemma restart (s : legSeg g t z a) : Visit g h a (legIn g t z a) := by
  obtain ⟨u, seg, hu⟩ := hz
  refine ⟨u, s.change seg, ?_⟩
  rwa [legIn, s.flows.flow_change seg.flows]

lemma nongenerator : (t, dir z) ∉ horSet .inner (h .inner) := by
  intro hh
  have h0 := (hc.hor .inner).on_graph hh
  obtain ⟨u, s, hu⟩ := hz
  apply hu.ne
  rcases eq_or_ne t u with rfl|hne
  · rwa [flow_self]
  · exact ((hc.hor₂ _).barrier_segment (hc.side₂ _) s hne h0).mpr hh

lemma crossing_exists :
    ∃ u, legSeg g t z u ∧ gap (h .inner) (track (g .inner) t z u) = 0 := by
  obtain ⟨a, s, ha⟩ := hz
  let w := legIn g t z a
  have r : Ride g a w := ⟨hc.exits ha s.flows.good.snd_ne, hc.met₃⟩
  let f := track (g .inner) a w
  have hh := hc.hor .inner
  have hF := (isPreconnected_Icc (a := a) (b := endTime g a w)).image f
    (fun _ hb => (track_deriv (r.inner.mpr hb.2).flows).continuousAt.continuousWithinAt)
  -- Must hit H in between, as gap has open sign sets (may not be continuous).
  obtain ⟨u, hu, he⟩ : ∃ u ∈ Icc a (endTime g a w), gap (h .inner) (f u) = 0 := by
    by_contra! n
    obtain ⟨x, -, hx, h'⟩ := hF _ _ hh.open_gap_neg hh.open_gap_pos (by
      rintro _ ⟨b, hb, rfl⟩; exact lt_or_gt_of_ne (n b hb))
      ⟨_, mem_image_of_mem _ (left_mem_Icc.mpr r.top.lt.le),
        show gap _ _ < 0 by unfold f track; rw [flow_self]; exact ha⟩
      ⟨_, mem_image_of_mem _ (right_mem_Icc.mpr r.top.lt.le), hh.over_pos r.top.over.1⟩
    exact (show gap (h .inner) x < 0 from hx).not_gt h'
  have su := r.inner.mpr hu.2
  refine ⟨u, s.trans su, ?_⟩
  rw [track, ←s.flows.flow_trans su.flows]
  exact he

lemma cross_test (sa : legSeg g t z a) (ha : gap (h .inner) (track (g .inner) t z a) = 0)
    (sb : legSeg g t z b) (hne : a ≠ b) :
    0 < (b-a) * gap (h .inner) (track (g .inner) t z b) := by
  have h := segment_cross_sign (hc.hor₂ .inner) (hc.side₂ _) ha
    ((hz.restart sa).nongenerator hc) (sa.change sb) hne
  rwa [track, sa.flows.flow_change sb.flows, Side.sign, neg_one_mul,
    neg_mul, neg_lt_zero] at h

lemma crossing_eq (s : legSeg g t z a) (ha : gap (h .inner) (track (g .inner) t z a) = 0) :
    hTime g h t z = a :=
  IsLeast.csInf_eq ⟨⟨s, ha⟩, by
    rintro b ⟨sb, hb⟩
    by_contra! h
    exact (right_ne_zero_of_mul (hz.cross_test hc s ha sb h.ne').ne') hb⟩

lemma crossing : legSeg g t z (hTime g h t z) ∧ gap (h .inner) (hEvent g h t z) = 0 := by
  obtain ⟨u, s, hu⟩ := hz.crossing_exists hc
  rw [hEvent, hz.crossing_eq hc s hu]
  exact ⟨s, hu⟩

lemma zero : gap (h .inner) (hEvent g h t z) = 0 := (hz.crossing hc).2

-- end internal

public lemma crosses : Segment (g .inner) t (hTime g h t z) z (tube 1) := /-impl-/
  (hz.crossing hc).1

section

variable {u : ℝ} (hs : Segment (g .inner) t u z (tube 1))
include hs

public lemma gap_eq :
    gap (h .inner) (event u (flow (g .inner) 0 t u z)) = 0 ↔ u = hTime g h t z := /-impl-/
  ⟨fun ha => (hz.crossing_eq hc hs ha).symm, fun ha => ha.symm ▸ (hz.zero hc)⟩

public lemma gap_lt :
    gap (h .inner) (event u (flow (g .inner) 0 t u z)) < 0 ↔ u < hTime g h t z := /-impl-/ by
  rcases eq_or_ne u (hTime g h t z) with rfl|ha
  · exact iff_of_false (not_lt.mpr (hz.zero hc).ge) (lt_irrefl _)
  rcases mul_pos_iff.mp (hz.cross_test hc (hz.crosses hc) (hz.zero hc) hs ha.symm) with h|h
  · exact iff_of_false h.2.not_gt (sub_pos.mp h.1).not_gt
  · exact iff_of_true h.2 (sub_neg.mp h.1)

public lemma hTime_flow :
    hTime g h u (flow (g .inner) 0 t u z) = hTime g h t z := /-impl-/
  (hz.restart hs).crossing_eq hc (hs.change (hz.crosses hc))
    (by rw [track, hs.flows.flow_change (hz.crosses hc).flows]; exact (hz.zero hc))

public lemma hLabel_flow :
    hLabel g h u (flow (g .inner) 0 t u z) = hLabel g h t z := /-impl-/ by
  unfold hLabel hEvent
  rw [hz.hTime_flow hc hs, hs.flows.flow_change (hz.crosses hc).flows]

end

-- begin internal

lemma high : 0 < rad (hEvent g h t z) :=
  (hc.hor _).high_zero (hz.zero hc).ge

lemma gap_reg : CAt 10 (gap (h .inner)) (hEvent g h t z) :=
  (hc.hor _).reg_gap trivial (hz.high hc)

lemma transverse : 0 < fderiv ℝ (gap (h .inner)) (hEvent g h t z)
    (blade (g .inner) (hTime g h t z) (legIn g t z (hTime g h t z))) := by
  have h := (hc.hor₁ .inner).barrier_transverse (hc.side₁ _)
    (hz.crosses hc).flows.good.snd_ne trivial (hz.zero hc)
    ((hz.restart (hz.crosses hc)).nongenerator hc)
  rwa [Side.sign, neg_one_mul, neg_lt_zero] at h

-- end internal

public lemma crossing_deriv :
    0 < deriv (fun u => gap (h .inner) (event u (flow (g .inner) 0 t u z))) (hTime g h t z) := /-impl-/
  (hz.transverse hc).trans_eq (((hz.gap_reg hc).diff (by decide)).hasFDerivAt.comp_hasDerivAt _
    (track_deriv (hz.crosses hc).flows)).deriv.symm

public lemma hLabel_mem : hLabel g h t z ∈ shell 3 := /-impl-/
  (hc.hor₂ .inner).flow_mem (hc.side₂ _) _ _ (rad_pos.mp (hz.high hc))

/-! ## Regularity -/

variable (ht : len z.1 < 1)
include ht

-- begin internal

omit ht in
lemma track_reg :
    CAt 9 (fun p => track (g .inner) p.1.1 p.1.2 p.2) ((t, z), hTime g h t z) := by
  have c : CAt 9 (fun p => (p.1.1, p.2, p.1.2)) ((t, z), hTime g h t z) := by est
  have f := CAt.thenPost c (segment_reg (hz.crosses hc) (hc.good.side _))
  exact CAt.thenPost (contDiffAt_snd.prodMk f) ((event_reg _ _).lower le_top)

-- end internal

public lemma eventually :
    ∀ᶠ p in 𝓝 (t, z), Visit g h p.1 p.2 := /-impl-/ by
  obtain ⟨a, s, ha⟩ := hz
  have h0 : Tendsto (fun p : ℝ × Phase 3 => (p.1, a, p.2)) (𝓝 (t, z)) (𝓝 (t, a, z)) :=
    continuousAt_fst.prodMk_nhds (tendsto_const_nhds.prodMk_nhds continuousAt_snd)
  have h1 := s.flows.reg.continuousAt.tendsto.comp h0
  have h2 := (event_reg a _).continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds h1)
  have hh := hc.hor .inner
  filter_upwards [h0.eventually s.flows.eventually,
    h2.eventually (hh.open_gap_neg.eventually_mem ha),
    (continuous_len.continuousAt.comp continuousAt_snd.fst).eventually (gt_mem_nhds ht)]
    with p sf hp hx
  exact ⟨a, seg_of_ends (hc.side₂ _) le_rfl sf hx.le (hh.rad_lt_of_gap hp.le).le, hp⟩

public lemma hTime_reg : CAt 9 (fun p => hTime g h p.1 p.2) (t, z) := /-impl-/ by
  have c := CAt.thenPost (hz.track_reg hc) ((hz.gap_reg hc).lower (by decide))
  obtain ⟨τ, cτ, hτ, he, -⟩ := c.implicit_solution (by decide)
    (invertible_real (hz.crossing_deriv hc).ne')
  have hcv : Tendsto τ (𝓝 (t, z)) (𝓝 (hTime g h t z)) := hτ ▸ cτ.continuousAt
  apply cτ.congr
  filter_upwards [he, hz.eventually hc ht, (continuousAt_fst.prodMk_nhds
    (hcv.prodMk_nhds continuousAt_snd)).eventually (hz.crosses hc).flows.eventually] with p hp dp sf
  have hz := hp.trans (hz.zero hc)
  exact dp.crossing_eq hc (seg_of_ends (hc.side₂ _) le_rfl sf (dp.crosses hc).start
    ((hc.hor _).rad_lt_of_gap hz.le).le) hz

public lemma hLabel_reg :
    CAt 9 (fun p => hLabel g h p.1 p.2) (t, z) := /-impl-/ by
  exact CAt.thenPost (CAt.thenPost (contDiffAt_id.prodMk (hz.hTime_reg hc ht)) (hz.track_reg hc))
    (hc.graphLabel_reg (hz.high hc))

/-! ## Rank -/

variable {v : Phase 3}

-- begin internal

lemma hLabel_fixed : DifferentiableAt ℝ (hLabel g h t) z := by
  have c : CAt 9 (fun z => (t, z)) z := by est
  exact (CAt.thenPost c (hz.hLabel_reg hc ht)).diff (by decide)

/-- If the infinitesimal crossing event moves along the traveling ray,
it does not move at all by transversality, so neither does its label.
Conversely, at stationary generator label the crossing event can only
move along the generator. Orthogonality then forces motion along
the traveling ray too. -/
private lemma motion_iff {r : ℝ} {V : X 4}
    (mt : Moves (hTime g h t) z v (hTime g h t z) r)
    (me : Moves (hEvent g h t) z v (hEvent g h t z) V)
    (ho : conormal (g .inner) (hTime g h t z) (legIn g t z (hTime g h t z)) ⬝ᵥ V = 0) :
    fderiv ℝ (hLabel g h t) z v = 0 ↔
      V = r • blade (g .inner) (hTime g h t z) (legIn g t z (hTime g h t z)) := by
  have near := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hz.eventually hc ht)
  have hdecode {z} (dz : Visit g h t z) :
      graphEvent g h (hTime g h t z, hLabel g h t z) = hEvent g h t z := by
    have q := hc.graph_decode (dz.zero hc)
    unfold graphLabel hEvent event at q
    simp only [X.cons_zero] at q
    exact q
  constructor
  · intro hl
    have ml := (Moves.of_diff (hz.hLabel_fixed hc ht)).change rfl hl
    obtain ⟨w, mw, hw, h1⟩ := hc.graph_velocity (hTime g h t z)
      (ne_zero_of_mem_shell (hz.hLabel_mem hc)) r
    have hv := ((mt.pair ml).trans mw).eq me (near.mono fun _ dz => hdecode dz)
    rw [hdecode hz] at hw
    rw [←hv, dotProduct_smul, smul_eq_mul] at ho
    rw [←hv]
    rcases mul_eq_zero.mp ho with hr|e
    · simp [hr]
    · rw [Blade.eq (hz.crosses hc).flows.good hw h1 e]
  · rintro rfl
    have hd := (me.trans (.of_diff ((hz.gap_reg hc).diff (by decide)))).eq
      (Moves.const z v 0) (near.mono fun _ dz => (dz.zero hc))
    rw [map_smul, smul_eq_mul] at hd
    have hr := (mul_eq_zero.mp hd).resolve_right (hz.transverse hc).ne'
    exact ((me.change rfl (by rw [hr, zero_smul])).trans
      (.zero ((hc.graphLabel_reg (hz.high hc)).diff (by decide)))).velocity

-- end internal

public lemma kernel (hv : taut z v = 0) :
    fderiv ℝ (hLabel g h t) z v = 0 ↔
      (fderiv ℝ (flow (g .inner) 0 t (hTime g h t z)) z v).1 = 0 := /-impl-/ by
  let b := hTime g h t z
  let r := fderiv ℝ (hTime g h t) z v
  let w := fderiv ℝ (fun q => flow (g .inner) 0 q.1 q.2.1 q.2.2) (t, b, z) (0, r, v)
  have hf := (hz.crosses hc).flows
  have mt : Moves (hTime g h t) z v b r := by
    have mi : CAt 9 (fun y => (t, y)) z := by est
    exact .of_diff ((CAt.thenPost mi (hz.hTime_reg hc ht)).diff (by decide))
  have mf := ((Moves.const z v t).pair (mt.pair (.id ..))).trans (.of_diff hf.reg.diff1)
  have me : Moves (hEvent g h t) z v (hEvent g h t z) (event r w) := mt.cons mf.fst
  have ho : conormal (g .inner) b (legIn g t z b) ⬝ᵥ event r w = 0 := by
    rw [←theta_eq]
    exact (hf.ext_contact 0 r v).trans (by simp [theta, hv])
  rw [hz.motion_iff hc ht mt me ho]
  dsimp only [w, b]
  rw [hf.fderiv_all, zero_smul, sub_zero, event, blade, event, ←X.cons_smul, mul_one]
  rw [Prod.fst_add, Prod.smul_fst]
  have hi : Injective (X.cons r : X 3 → X 4) := fun _ _ e => congrArg X.tail e
  rw [hi.eq_iff, add_eq_left]

public lemma hLabel_rank :
    SkyRank (fun p => hLabel g h t (z.1, p)) z.2 ↔
      SkyRank (fun p => (flow (g .inner) 0 t (hTime g h t z) (z.1, p)).1) z.2 := /-impl-/ by
  have df := (hz.crosses hc).flows.differentiableAt
  rw [slice_rank (hz.hLabel_fixed hc ht), slice_rank df.fst]
  refine forall_congr' fun v => imp_congr_right fun he => imp_congr_right fun _ => ?_
  rw [hz.kernel hc ht ((lag_vert z).contact v he), (Moves.of_diff df).fst.velocity]

public lemma avoid (B : Set (X 3)) (hb : B.Finite) :
    ∃ᶠ z' in 𝓝 z, hLabel g h t z' ∉ B := /-impl-/ by
  refine avoid_finite_of_fderiv_ne (fun he => ?_) hb
  have can := rayJac_can (hz.crosses hc).flows
  obtain ⟨x, hx, hn⟩ := exists_ortho (legIn g t z (hTime g h t z)).2
  obtain ⟨v, hv⟩ := can.surj (x, 0)
  have htau : taut z v = 0 := by rw [←can.taut, hv]; exact hx
  have hw := (hz.kernel hc ht htau).mp (by rw [he]; rfl)
  rw [hv] at hw
  exact hn hw

end Visit

public lemma Exits.through_shift {u : ℝ} (he : Exits g u z) (hg : Good 3 g) {L : ℝ}
    (hi : Periodic (g .inner) L) (ho : Periodic (g .outer) L) (s : Side) (t : ℝ) :
    through g s (u + L) (t + (if s = .inner then L else -L)) z = through g s u t z := /-impl-/ by
  rw [show (if s = .inner then L else -L) = offset s L by cases s <;> rfl]
  exact Ride.through_shift ⟨he, hg⟩ hi ho

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
