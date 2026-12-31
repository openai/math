module

public import OAI.Analysis.AsymptoticField.SpacetimeFrames
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Climate
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Timing
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Definition
public import OAI.Analysis.AsymptoticField.ChangeOfChart

/-!
# Elementary desk calculations

After-sets are clopen and unions of day-clouds (the billed time neighborhoods).
On the active suffix the main ledger restricts to a product workspace. Roofs,
used as late supports, are relatively closed. Early sky colors operate within era.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

lemma four : (1 : ℝ) < 4 ∧ (4 : ℝ) ≤ Real.exp 3 :=
  ⟨by norm_num, (by norm_num : (4 : ℝ) = 3 + 1).trans_le (Real.add_one_le_exp _)⟩

section Tier
variable [Params]

lemma Tier.H_pos (s : Tier) : 0 < s.H := Real.exp_pos _

variable [HarmonicTransfer.FarApart]

lemma Tier.H_Z (s : Tier) : s.H ≤ s.Z := by ratify s []
lemma Tier.H_payZ (s : Tier) : s.H ≤ s.payZ := by ratify s []

lemma Tier.petty_hi (s : Tier) : petty ≤ s.G := by ratify s

lemma Tier.G_large (s : Tier) : 4 < s.G := by
  ratify s [four]
end Tier

variable [Scale] [p : Params]

abbrev margin := Real.exp (-p.B 302.5)

lemma mem_after {a t} : t ∈ after a ↔ Fringe margin a t := Fringe.rev.symm

lemma openRep_after (a) : OpenRep (after a) :=
  (ext fun _ => mem_after).symm ▸ Fringe.openRep_right (Real.exp_pos _) a

lemma closed_after (a) : IsClosed (after a) := by
  rw [← isOpen_compl_iff]
  refine Metric.isOpen_iff.mpr fun t ht =>
    ⟨margin, Real.exp_pos _, fun s hs ha =>
      ht (mem_after.mpr ((mem_after.mp ha).trans (Fringe.ball ?_)))⟩
  rw [← dist_eq_norm]
  exact hs

lemma after_upper {a} : IsUpperSet (after a) :=
  fun _ _ h hx => mem_after.mpr ((mem_after.mp hx).trans_le h)

lemma tick_pos : 0 < tick := cpowN_pos _

lemma tick_low {a t} [HarmonicTransfer.FarApart] (ht : t ∈ after (a + tick)) : a < t :=
  (mem_after.mp ht).lower (lt_add_of_pos_right _ tick_pos)
    (by rw [add_sub_cancel_left]; trop [])

namespace ProbeBudget

variable {d : ProbeBudget} {s t : 𝓡}

/-- Active part of workspace (as used also for paid). -/
abbrev floorplan (d : ProbeBudget) := d.D ∩ (d.active ×ˢ univ)

/-- Main ledger restricted to active times. -/
abbrev daybook (d : ProbeBudget) := d.L.restrict d.floorplan

lemma act_le_start (d : ProbeBudget) : d.act ≤ d.taperStart :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) tick_pos.le)

lemma start_le_done (d : ProbeBudget) : d.taperStart ≤ d.done :=
  add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) tick_pos.le) _

lemma late_active : d.late ⊆ d.active :=
  fun _ h => mem_after.mpr ((mem_after.mp h).of_le d.act_le_start)

lemma active_upper : IsUpperSet d.active := after_upper

lemma late_upper : IsUpperSet d.late := after_upper

lemma done_late : d.done ∈ d.late := .inl d.start_le_done

lemma closed_late (d : ProbeBudget) : IsClosed d.late := closed_after _

lemma closed_county {d : ProbeBudget} {K : Set AsymptoticVector3} (h : IsClosed K) :
    IsClosed (d.late ×ˢ K) := d.closed_late.prod h

lemma closed_active (d : ProbeBudget) : IsClosed d.active := closed_after _

namespace Timing
variable (h : d.Timing)
include h

lemma pier_act : d.pier < d.act := (lt_add_of_pos_right _ tick_pos).trans_le h.act

lemma before : d.launch ≤ d.act := h.pier.trans h.pier_act.le

lemma ord : d.U.OrdConnected :=
  ⟨fun s hs _ ht _ hu => h.final s hs _ (Ports.hours_ord.out (h.hours hs) (h.hours ht) hu) hu.1⟩

lemma reach (ht : t ∈ d.U) (hs : d.Reaches s t) : s ∈ d.U :=
  h.ord.uIcc_subset h.start ht hs

lemma days_ord : d.days.OrdConnected := h.ord.inter after_upper.ordConnected

lemma mem_through (ht : d.launch ≤ t) (he : t ≤ 1) : t ∈ d.U :=
  h.final _ h.start _ (Ports.hours_ord.out (h.hours h.start) Ports.one_mem_hours ⟨ht, he⟩) ht

lemma act_days : d.act ∈ d.days :=
  ⟨h.mem_through h.before (h.endAct.trans (by norm_num)), .inl le_rfl⟩

lemma pier_mem : d.pier ∈ d.U := h.ord.out h.start h.act_days.1 ⟨h.pier, h.pier_act.le⟩

variable [HarmonicTransfer.FarApart]

lemma done_le : d.done ≤ 0.5 := by
  have small : Fringe 1 d.done d.act :=
    .ball (by
      rw [done, add_sub_cancel_left, norm_mul, show ‖(3 : 𝓡)‖ = 1 by norm_num]
      trop [])
  exact ((small.trans_le h.endAct).upper (by norm_num) (by norm_num)).le

lemma done_mem : d.done ∈ d.U :=
  h.mem_through (h.before.trans (d.act_le_start.trans d.start_le_done))
    (h.done_le.trans (by norm_num))

lemma done_days : d.done ∈ d.days := ⟨h.done_mem, late_active done_late⟩

lemma pier_active (ht : t ∈ d.active) : d.pier < t :=
  tick_low (mem_after.mpr ((mem_after.mp ht).of_le h.act))

lemma norm (ht : t ∈ d.U) : ‖t‖ ≤ 1 := Ports.norm_hours (h.hours ht)

lemma norm_sub (hs : s ∈ d.U) (ht : t ∈ d.U) : ‖s - t‖ ≤ 1 := by
  trop [h.norm hs, h.norm ht]

lemma span (ht : t ∈ Ports.hours) : d.clock.span t ≤ (d.tier.smooth ^ 32)⁻¹ :=
  (h.dial.span_le t).trans (by ratify d.tier [h.gap, Ports.reach_le_one ht, Ports.reach_pos t])

lemma margin_clock (ht : t ∈ d.U) : d.clock.span t < margin :=
  (h.span (h.hours ht)).trans_lt (by ratify d.tier [])

lemma same_after (ht : t ∈ d.U) (hs : d.clock.same t s) (a) :
    s ∈ after a ↔ t ∈ after a := by
  rw [mem_after, mem_after]
  have small := lt_of_le_of_lt hs (h.margin_clock ht)
  exact ⟨fun h => h.trans (.ball small), fun h => h.trans (.ball' small)⟩

lemma same_active (ht : t ∈ d.U) (hs : d.clock.same t s) :
    s ∈ d.active ↔ t ∈ d.active := h.same_after ht hs _

lemma same_late (ht : t ∈ d.U) (hs : d.clock.same t s) :
    s ∈ d.late ↔ t ∈ d.late := h.same_after ht hs _

end Timing

namespace Climate
variable (h : d.Climate) {q : ST} {x : AsymptoticVector3}
include h

lemma op : OpenRep d.D := h.layout.inlage.op
lemma open_U : OpenRep d.U := h.layout.inlage.op_base
lemma ok : d.L.OK := h.layout.ok
lemma clock : d.clock.OK := h.ok.clock
lemma time (hq : q ∈ d.D) : q.1 ∈ d.U := h.ok.time hq
lemma sub : d.K ⊆ d.D := h.layout.inlage.sub
lemma move : MovingDomain.Move d.D d.Y := h.ribbon.move

lemma open_days : OpenRep d.days := h.open_U.inter (openRep_after _)

lemma era_sub (ht : t ∈ d.U) : d.era ⊆ MovingDomain.fibre d.D t :=
  (h.layout.increase t ht _ left_mem_uIcc).1

lemma floor_eq : d.floorplan = d.days ×ˢ d.omega :=
  ext fun (t, _) =>
    ⟨fun hq =>
      ⟨⟨h.time hq.1, hq.2.1⟩, h.layout.sub t (h.time hq.1) hq.1⟩,
      fun hq => ⟨(h.layout.omega t hq.1).1.ge hq.2, hq.1.2, mem_univ _⟩⟩

lemma day_mem (ht : t ∈ d.days) (hx : x ∈ d.omega) : (t, x) ∈ d.floorplan :=
  h.floor_eq.ge ⟨ht, hx⟩

lemma days (hq : q ∈ d.floorplan) : q.1 ∈ d.days := (h.floor_eq.le hq).1

lemma open_fibre (t) : OpenRep (MovingDomain.fibre d.D t) :=
  h.op.preimage (f := Prod.mk t) (by fun_prop)

lemma open_era : OpenRep d.era := h.open_fibre _

lemma open_omega : OpenRep d.omega := h.open_fibre _

lemma open_floor : OpenRep d.floorplan :=
  h.floor_eq.symm ▸ h.open_days.prod h.open_omega

lemma body_omega : d.body ⊆ d.omega := fun _ hx => h.sub (h.layout.body hx)

lemma body_K (ht : t ∈ d.days) : d.body ⊆ MovingDomain.fibre d.K t :=
  h.layout.body.trans (h.layout.omega t ht).2.ge

lemma roof_of_floor (hq : q ∈ d.D) (hf : q ∈ d.floor) : q ∈ d.roof :=
  ⟨h.body_K ⟨h.time hq, late_active hf.1⟩ hf.2, hf.1, mem_univ _⟩

lemma closed_floor : IsClosed d.floor := closed_county h.layout.closed

lemma diff_roof : IsOpen (d.D \ d.roof) := by
  rw [roof, sdiff_inter]
  exact h.layout.complement.union
    (h.op.isOpen.sdiff (closed_county isClosed_univ))

lemma roof {Y : Type} [Zero Y] {f : ST → Y} (hi : MovingDomain.Inside d.D d.floor f) :
    MovingDomain.Inside d.D d.roof f :=
  fun _ hp hx => h.roof_of_floor hp (hi hp hx)

section
variable [HarmonicTransfer.FarApart]

lemma early {t} (ht : t ≤ d.pier) : t ∉ d.active :=
  fun ha => ht.not_gt (h.timing.pier_active ha)

omit h in
lemma before_act {t} (ht : t ≤ d.act) : t ∉ d.late := by
  intro hl
  apply ht.not_gt (tick_low _)
  exact mem_after.mpr ((mem_after.mp hl).of_le
    (add_le_add_right (le_mul_of_one_le_left tick_pos.le (by norm_num)) _))

lemma launch_early : d.launch ∉ d.active := h.early h.timing.pier

lemma reached_early {s t} (ht : t ∉ d.late) (hs : d.Reaches s t) : s ∉ d.late := by
  intro hl
  rcases le_total d.launch t with e | e
  · exact ht (late_upper ((uIcc_of_le e).le hs).2 hl)
  · exact h.launch_early (late_active (late_upper ((uIcc_of_ge e).le hs).2 hl))

lemma span (ht : t ∈ d.U) : d.clock.span t ≤ (d.tier.smooth ^ 32)⁻¹ :=
  h.timing.span (h.timing.hours ht)

lemma same_days (ht : t ∈ d.days) (hs : d.clock.same t s) : s ∈ d.days :=
  ⟨h.clock.mem ht.1 hs, (h.timing.same_active ht.1 hs).mpr ht.2⟩

lemma day_clock : (d.clock.restrict d.days).OK :=
  h.clock.restrict h.open_days inter_subset_left h.same_days

lemma daybook_ok : d.daybook.OK :=
  { h.ok with
    time := fun hq => h.time hq.1
    mem := fun hq hqr =>
      ⟨h.ok.mem hq.1 hqr, (h.same_days (h.days hq) hqr.1).2, mem_univ _⟩ }

lemma daybook_eq (ht : t ∈ d.days) :
    d.daybook.day t = d.L.day t := by
  have same : (d.daybook.day t).dom = (d.L.day t).dom :=
    ext fun _ => ⟨fun h => ⟨h.1.1, h.2⟩,
      fun hq => ⟨⟨hq.1, (h.same_days ht hq.2).2, mem_univ _⟩, hq.2⟩⟩
  exact congrArg (Ledger.mk d.clock d.L.cap) same

lemma z_lb (ht : t ∈ d.U) : d.tier.H ≤ d.z t :=
  d.tier.H_payZ.trans (h.layout.z_lb t ht)

lemma daybook_paid : d.daybook.sheet.Sub d.paid := by
  have aux (a b : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
      (e : ∀ q ∈ d.floorplan, ∀ v, ‖b q.1 v‖ ≤ ‖a q.1 v‖) :
      (Ledger.mk d.clock a d.floorplan).sheet.Sub
        (Ledger.mk d.clock b d.floorplan) :=
    ⟨subset_rfl, fun hp _ hv => hv.imp_right fun hs => ⟨hs.1, (e _ hp _).trans_lt hs.2⟩⟩
  exact aux (fun t => cap d.tier.H (d.z t)) (fun _ => cap d.tier.H d.tier.payZ)
    fun _ hp => cap_mono d.tier.H_pos d.tier.H_payZ (h.layout.z_lb _ (h.time hp.1))

end

lemma body_inset : MovingDomain.Inset d.omega d.body :=
  (h.layout.inlage.slice _).right h.layout.body

lemma body_inlage : MovingDomain.Inlage d.days d.floorplan (d.days ×ˢ d.body) :=
  h.floor_eq.symm ▸ Inlage.prod h.open_days h.open_omega h.body_inset

variable {k : Sky AsymptoticVector3}

lemma epoch : Epoch d.eraLedger d.launch d.pier d.stars := h.layout.epoch

lemma fit (hk : k ∈ d.stars) : k.Fit d.L :=
  { h.epoch.fit hk with
    ok := h.ok
    sub := fun _ hq =>
      let he := (h.epoch.fit hk).sub hq
      h.era_sub he.1 he.2 }

lemma sky_dom (hk : k ∈ d.stars) : k.dom = d.era :=
  (h.epoch.dom hk).trans (MovingDomain.fibre_prod_of_mem h.timing.start _)

lemma sky_eq (hk : k ∈ d.stars) (ht : t ∈ k.color.period) : MovingDomain.fibre d.D t = k.dom :=
  (h.layout.sky k hk t ht).trans (h.sky_dom hk).symm

lemma sky_time (hk : k ∈ d.stars) (ht : t ∈ k.color.period) : t ≤ d.pier :=
  ht.2.trans (h.epoch.gate hk)

lemma no_sky (nK : d.tier ≠ .K) : d.stars = ∅ := (h.layout.nonK nK).1

lemma starry {E : Type} [AddCommGroup E] [Module 𝓡 E] (nK : d.tier ≠ .K)
    {f : ST → E} : d.Starry f := fun _ h' => ((h.no_sky nK).le h').elim

lemma pet_eq (nK : d.tier ≠ .K) (ht : t ∈ d.U) : (Ledger.pet d.L) t = (Ledger.pet d.L) d.launch := by
  rcases h.epoch.dichotomy ht with e | e
  · exact e
  rcases h.epoch.jump with j | ⟨k, hk, -⟩
  · exact e.trans j.symm
  · exact ((h.no_sky nK).le hk).elim

lemma fiber_era (nK : d.tier ≠ .K) (ht : t ∈ d.U) : MovingDomain.fibre d.D t = d.era :=
  (congrArg (MovingDomain.fibre · t) (h.layout.nonK nK).2.1).trans
    (MovingDomain.fibre_prod_of_mem ht _)

lemma fiber_K (nK : d.tier ≠ .K) (ht : t ∈ d.U) :
    MovingDomain.fibre d.K t = MovingDomain.fibre d.K d.launch :=
  (congrArg (MovingDomain.fibre · t) (h.layout.nonK nK).2.2).trans
    (MovingDomain.fibre_prod_of_mem ht _)

lemma span_positive (ht : t ∈ d.U) : 0 < d.clock.span t := h.clock.pos ht

end Climate

end ProbeBudget

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
