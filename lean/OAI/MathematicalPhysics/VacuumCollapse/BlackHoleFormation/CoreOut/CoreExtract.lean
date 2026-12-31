module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut.CoreContract
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Cap.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Wrap

/-!
# Extracting a calibrated core row

After station choice (with spliced launch centers and wrapped cap) and
choice of a short stride (large enough for the station tests), probe all
the input and repair choices. This uses the reflecting seed extraction:
in particular, its topology argument lifting the sequential lower
hemicontinuity of the fold repair to the stronger perturbation property.

Here we set up the chamber certificate and carry the law, and extract
the matched asymptotically flat leg from the resting probe. Finally
relabel the replies with the parameters of the law.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut

set_option autoImplicit false

noncomputable section

section
open SmoothBranching

open Filter SmoothBranching.ADS SmoothBranching.ADS.Star SmoothBranching.World SmoothBranching.World.Panel
open scoped ContDiff Matrix.Norms.Elementwise

/-! ## Actual cores -/

/-- Placeholders until the final labeling. -/
@[instance_reducible, expose] public def start : EmitterStart := ⟨0, 0⟩

section
open SmoothBranching.Closed SmoothBranching.Merger
open scoped SmoothBranching.Assembly.Merger

public theorem certified
    [SurfaceAPI] [SecondAPI] [Lor.PathTheory] [CurvatureAPI]
    [ECore] [Run] [BaseStation] [BaseOK] [Stride] [BiGauge]
    [IField] [EField] [EmitterStart] [Passage] [Folds] [WideTrims]
    [LocalInput] [EShallow] [WeakPassage] [Stamps]
    [Tip.Ready] [Network] :
    ActualGood := by
  constructor
  obtain ⟨_, _, _, rep⟩ := WeakPassage.repair
  filter_upwards [LocalInput.ev, EShallow.reg, WeakPassage.valid, rep.vac,
    WeakPassage.smooth_repaired, Stamps.late, Tip.Ready.ready,
    Network.moves, Network.tubes] with n hv hr hg hrp hs stamp ht moves tubes
  have hb := hg.1.of_le
    (j := ((Run.r + 1 : ℕ) : ℕ∞ω)) (Nat.cast_le.mpr (by unfold Run.seamOrder; omega))

  change Cert Run.r (actual n)
  refine {
    toClean := clean_of_stamp rfl rep.pos hb hv stamp (Stamps.eq _)
    fills := ⟨_, _, ?_, Stamps.eq _, stamp.wider⟩
    null_ge := hg.2.2.1
    reg_ge := fun p _ => ⟨hr.1.contDiffAt.of_le (by
      exact_mod_cast (show 3 ≤ Merger.order Run.r by unfold Merger.order; omega)),
      .of_forall hr.2⟩
    brief := hg.2.2.2
    agrees := fun p hp hgap => hrp.eq (hp.1.trans_lt (half_pos Chambers.o_pos)) (by
      rw [Repair.Setup.depth_eq]; exact (min_le_left ..).trans hgap)
    smooth := fun p hp => hs p hp
    tip := ht
    chatter := ⟨Chambers.period_pos, moves.1, moves.2, tubes.1, tubes.2⟩
  }
  refine { stamp.fills with region := fun p hp => ?_ }
  have le : (Run.r : ℕ∞ω) + 1 ≤ ((Run.r + 9900 : ℕ) : ℕ∞ω) := by
    exact_mod_cast (show Run.r + 1 ≤ Run.r + 9900 by omega)
  exact (stamp.fills.region p hp).mono fun _ h => ⟨h.1.of_le le, h.2⟩

end

@[instance_reducible, expose] public def payload [Pattern] [RowPlan] : Payload :=
  ⟨fun n c => ∃ T x decay, c.T ≤ T ∧ Pattern.holds (RowPlan.code n) {c with T, x, decay}⟩

attribute [local instance] payload

public theorem payload_ok [Pattern] [RowPlan] [ECore] [Run] [Chambers] [EmitterStart]
    [Closed.Passage] [Folds] [PlanOK] :
    ActualPayload :=
  ⟨PlanOK.ev⟩

/-! ## Reading the cap -/

lemma leg_exists [Attach.WrapAPI] {k : ℕ} {c : Core} {p : Star.Cap.Pattern}
    (ready : Star.Cap.Ready k c p) :
    ∃ (leg : Leg) (mass : ℝ), leg.Valid k ∧ leg.Match c mass := by
  obtain ⟨a, v, K, h, _, ok, _⟩ :=
    Attach.WrapAPI.wrap (k := k) (ready.wrapped (by omega)) one_pos
  obtain ⟨l, _, _, pr⟩ := ready.readout (a := a) (c' := v) (K := K) (h := h)
    (r := k + 13000) (by omega) ok
  exact ⟨l, _, pr.valid, pr.matched⟩

/-! ## Setting the labels -/

lemma relabel [Pattern] {k : ℕ} {row : Row} (hv : row.Valid k)
    (hr : Responsive row.toOffer (k + 50000)) (p : Pattern.Code)
    (ok : ∀ c, row.reply c →
      ∃ T x decay, c.T ≤ T ∧ Pattern.holds p {c with T, x, decay}) :
    Achieved k := by
  choose! T x d h using ok
  let mark (c : Core) := {c with T := T c, x := x c, decay := d c}
  let out : Row := { row with
    sample := mark row.sample
    reply := fun c => ∃ c₀, row.reply c₀ ∧ mark c₀ = c }
  have offer : out.toOffer.Valid (k + 50000) := {
    sample := ⟨_, hv.sample, rfl⟩
    zero := hv.zero
    good := by
      rintro _ ⟨c, hc, rfl⟩
      exact (hv.cert hc).relabel _ _ _ (h _ hc).1
    perturb := by
      rintro ι l _ ⟨c, hc, rfl⟩ u hl hu ht
      obtain ⟨f, hf, hft⟩ := hv.perturb hc hl hu ht
      exact ⟨fun i => mark (f i), hf.mono fun i hi => ⟨⟨_, hi.1, rfl⟩, hi.2⟩,
        hft.margin, hft.sec, hft.fold⟩
  }
  refine ⟨out, p, ⟨offer, hv.leg, ?_⟩, ?_, ?_⟩
  · obtain ⟨hp, hs, hl, hf, hm⟩ := hv.sample_match
    exact ⟨hp, hs, hl, hf, hm⟩
  · intro c hc ht
    choose f hf he using hc
    simp only [← he] at ht ⊢
    exact hr f hf ht
  · rintro _ ⟨c, hc, rfl⟩
    exact (h _ hc).2

open SmoothBranching.Merger

lemma responsive [Target] [IZone] [AWorker] [Core.AngleOK]
    {o : Offer} (h : o.Valid Target.r) (hl : o.Linked) : Responsive o Target.r := by
  obtain ⟨f, hf, he⟩ := hl
  intro c hc ht
  have eqn i := (hf _ (hc i)).2
  simp only [eqn, (hf _ h.sample).2]
  exact Core.AngleOK.varies (hf _ h.sample).1 (fun i => (hf _ (hc i)).1) (he c hc ht)

open scoped SmoothBranching.Assembly.Target in
/-- Read out a sufficiently late resting launch with persistence for all
choices. -/
public theorem launchWin [Pattern] [RowPlan] [Attach.WrapAPI] [ECore] [Run] [LaunchBase]
    [Chambers] [EmitterStart] [Closed.Passage] [Folds] [Centered]
    [IZone] [AWorker] [Core.AngleOK] [Offers] [Star.Cap.Issue] :
    LaunchWin := by
  obtain ⟨n, ⟨o, sample, valid, linked, ok⟩, p, hp⟩ := (Offers.ev.and Star.Cap.Issue.ev).exists
  obtain ⟨leg, mass, hv, hm⟩ := leg_exists hp
  rw [← sample] at hm
  have h : afOrder + 50000 = Run.r :=
    Nat.sub_add_cancel (le_trans (by decide) Centered.high)
  have row : (Row.mk o leg mass).Valid afOrder := ⟨h.symm ▸ valid, hv, hm⟩
  have hr : Responsive o (afOrder + 50000) := h.symm ▸ responsive valid linked
  exact ⟨relabel row hr (RowPlan.code n) ok⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance]
  BlackHoleFormation.CoreOut.kit BlackHoleFormation.CoreOut.kitClean
  BlackHoleFormation.CoreOut.start BlackHoleFormation.CoreOut.certified
  BlackHoleFormation.CoreOut.payload BlackHoleFormation.CoreOut.payload_ok BlackHoleFormation.CoreOut.launchWin

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut
