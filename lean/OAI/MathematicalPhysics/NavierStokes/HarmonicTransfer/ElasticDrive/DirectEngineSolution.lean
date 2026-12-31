module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoreActive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.InnerPressureAndFaces
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayoutElasticDrive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DomainExtensionAndAgreement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.MomentEstimatesForBankStep
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrialLink
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingularBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.FastRig


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.ElasticDrive
open Analysis.AsymptoticField Packet Ride Filter
open scoped Topology FastPack Pointwise

namespace Iteration

variable [Scale]

/-! ## The direct solution

We solve via the analytic contraction theorem for a rigid analytic
update strictly into its box. It also yields rigid analyticity of
the fixed point with respect to inputs. We put the solved rows back
into a state at the end of the file. -/

private theorem shrink : ‖(D : 𝓡)⁻¹‖ < 1 := by tfast

section

variable [Elastic] {μ : Bool} {w : Width} {i : Input}

private theorem trial (h : Direct μ w) (hi : i.OK w) {r : Rows} (hr : r.Box μ w) :
    (stateOf μ i r).Trial μ w :=
  ⟨h, hi, hr, rfl⟩

private theorem rig_state [ElasticLaw] (h : Direct μ w) :
    RigOn (Function.uncurry (stateOf μ)) ({i | i.OK w} ×ˢ {r | r.Box μ w}) := by
  have a := RigOn.id (s := {i : Input | i.OK w} ×ˢ {r : Rows | r.Box μ w})
  exact a.fst.prodMk (a.snd.prodMk
    ((ElasticLaw.rig h).comp (a.snd.apply .spin).fst
      (fun _ hx => ⟨_, hx.2 .spin, rfl⟩)))

variable [Base] [GratingSpectrum] [Vacuum] [Solver]

/-- Update the two rows simultaneously. -/
private def step (μ : Bool) (i : Input) (r : Rows) : Rows :=
  (stateOf μ i r).output μ

/-- The fixed point really is a limit starting at zero. Used again
for high wake regularity; see `invariant`. -/
private class Convergence [DirectMap] : Prop where
  boxed {μ : Bool} {w : Width} {s : State} (h : s.Trial μ w) : (s.output μ).Box μ w
  tendsto {μ : Bool} {w : Width} {s : State} (hs : s.Core μ w) :
    Tendsto (fun n => (step μ s.input)^[n] 0) atTop (𝓝 s.rows)

section

variable [ActiveLaw]

private theorem rig_output [SolverLaw] [ExteriorPotential.API] [BoreLaw] [ElasticLaw]
    (h : Direct μ w) :
    RigOn (fun s => s.output μ) {s : State | s.Trial μ w} := by
  let S := {s : State | s.Trial μ w}
  refine RigOn.pi fun b => ?_
  have hx : RigOn (fun s => s.kit b) S :=
    (Drive.rig_kit b).comp_image (State.rig_drive
      (fun s hs => (State.Trial.bore hs).edge.valid) b)
  have ready : ∀ s ∈ S, Ready μ w (majorant b) (s.kit b) :=
    fun _ hs => (ActiveLaw.good hs b).ready
  have hr : RigOn (fun s => s.run μ b) S :=
    (SolverLaw.rig h (majorant b)).comp hx ready
  have ha := Kit.rig_rr hx hr (fun _ hs => (ready _ hs).near)
  have hm := Kit.rig_m hx hr
  have hu := Kit.rig_u hx hr
  exact (Asymptotic.RigOn.pmap (Asymptotic.RigOn.psub hm (RigOn.const _)) _).prodMk
    ((Asymptotic.RigOn.pmap
      (Asymptotic.RigOn.psub (Asymptotic.RigOn.pmul hm hu) (RigOn.const _)) _).prodMk
      (Asymptotic.RigOn.pneg (Asymptotic.RigOn.pmap
        (Asymptotic.RigOn.pmap (Asymptotic.RigOn.pmul hm ha) _) _)))

variable [GrateGood]

private theorem strict {s : State} (h : s.Trial μ w) :
    s.output μ ∈ (D : 𝓡)⁻¹ • {r : Rows | r.Box μ w} :=
  ⟨_, (fun b => (h.tick b).strict), inv_smul_smul₀ (by tfast) _⟩

private theorem output_box {s : State} (h : s.Trial μ w) : (s.output μ).Box μ w :=
  (Rows.isBox_box μ w).smul_subset shrink.le (strict h)

private def fixedRows (μ : Bool) (i : Input) := boxLimit (step μ i)

private theorem solution [SolverLaw] [ExteriorPotential.API] [BoreLaw] [ElasticLaw]
    (h : Direct μ w) :
    RigOn (fixedRows μ) {i | i.OK w} ∧
    ∀ i, i.OK w → (fixedRows μ i).Box μ w ∧
      step μ i (fixedRows μ i) = fixedRows μ i ∧
      Tendsto (fun n => (step μ i)^[n] 0) atTop (𝓝 (fixedRows μ i)) := by
  have hb := Rows.isBox_box μ w
  have rig := (rig_output h).comp (rig_state h) (fun _ hz => trial h hz.1 hz.2)
  obtain ⟨hr, hs⟩ := hb.boxLimit_spec (step μ) rig shrink
    (fun _ hi _ hj => strict (trial h hi hj))
  refine ⟨hr, fun _ hi => ?_⟩
  obtain ⟨hb', he, ht⟩ := hs _ hi
  exact ⟨hb.smul_subset shrink.le hb', he, ht _ hb.zero⟩

end

variable [DirectMap] [Convergence] {μ' : Bool} {w' : Width} {s s' : State}

/-- Follow two runs. -/
private theorem together (h : s.Core μ w) (h' : s'.Core μ' w')
    (P : Mom → Mom → Prop) (h0 : P 0 0)
    (lim : ∀ {f g : ℕ → Mom} {a b}, Tendsto f atTop (𝓝 a) → Tendsto g atTop (𝓝 b) →
      (∀ n, P (f n) (g n)) → P a b)
    (advance : ∀ {x y : State}, x.Trial μ w → y.Trial μ' w' →
      x.input = s.input → y.input = s'.input →
      (∀ b, P (x.rows b) (y.rows b)) →
      ∀ b, P (x.output μ b) (y.output μ' b)) :
    ∀ b, P (s.rows b) (s'.rows b) := by
  have iter (n) :
      let r := (step μ s.input)^[n] 0
      let r' := (step μ' s'.input)^[n] 0
      r.Box μ w ∧ r'.Box μ' w' ∧ ∀ b, P (r b) (r' b) := by
    induction n with
    | zero => exact ⟨(Rows.isBox_box _ _).zero, (Rows.isBox_box _ _).zero, fun _ => h0⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have a := trial h.trial.direct h.trial.input ih.1
      have a' := trial h'.trial.direct h'.trial.input ih.2.1
      exact ⟨Convergence.boxed a, Convergence.boxed a', advance a a' rfl rfl ih.2.2⟩
  exact fun b => lim (tendsto_pi_nhds.mp (Convergence.tendsto h) b)
    (tendsto_pi_nhds.mp (Convergence.tendsto h') b) (fun n => (iter n).2.2 b)

private theorem invariant (hs : s.Core false .narrow) (hf : s.feed = 0) : s.Induction :=
  fun P h0 lim advance =>
    together hs hs (fun m _ => P m) h0 (fun t _ => lim t)
      (fun a _ e _ => advance a ((congrArg Input.feed e).trans hf))

end

/-! ## Propagate the two agreement properties

Pass local agreements from the kinetic solver (`Ride.Linked`)
to agreements of reported moment fields. Then use `together`.
This allows comparison even between two masking choices, or
upstream of the core even between two grating choices (where the
incoming and solution particle densities need not agree, only the
moments). -/

section

/-- Complete speed moments agree on the precore if particle data agree
there outside the high labels. -/
private theorem pre_int {w w'} {f g : Qpkt} (h : PreRest f g)
    (hf : CompactSym w f) (hg : CompactSym w' g) :
    Agree (Column precore) (intQ f) (intQ g) := by
  have hs := Agree.intQ h
  simp only [ContinuousLinearMap.map_sub, vert_intQ.kp] at hs
  simpa only [sub_add_cancel] using hs.add (hf.intQ.no_k.trans hg.intQ.no_k.symm)

private theorem match_limit {f g : ℕ → Mom} {a b} {Z} (t : Tendsto f atTop (𝓝 a))
    (t' : Tendsto g atTop (𝓝 b)) (h : ∀ n, (f n).Match Z (g n)) :
    a.Match Z b :=
  ⟨Agree.limit t.fst_nhds t'.fst_nhds (fun n => (h n).n),
    Agree.limit t.snd_nhds.fst_nhds t'.snd_nhds.fst_nhds (fun n => (h n).j),
    Agree.limit t.snd_nhds.snd_nhds t'.snd_nhds.snd_nhds (fun n => (h n).g)⟩

variable [Base]

section Report

variable {m u a m' u' a' : Qpkt}

private theorem report_match {Z} (hz : ZStable Z)
    (hm : Agree (Column Z) (intQ m) (intQ m'))
    (hj : Agree (Column Z) (intQ (m * u)) (intQ (m' * u')))
    (ha : Agree (Column Z) (intQ (m * a)) (intQ (m' * a'))) (b : Bank) :
    (report b m u a).Match Z (report b m' u' a') := by
  unfold report
  simp only [ContinuousLinearMap.map_sub]
  exact ⟨hm.sub (.refl _ _), hj.sub (.refl _ _), (ha.red hz.column).neg⟩

private theorem report_congr {Z} (hz : ZStable Z)
    (hm : Agree (Column Z) m m') (hu : Agree (Column Z) u u')
    (ha : Agree (Column Z) a a') (b : Bank) :
    (report b m u a).Match Z (report b m' u' a') :=
  report_match hz hm.intQ (hm.mul hu).intQ (hm.mul ha).intQ b

end Report

section Bundle

variable {x x' : Kit Qpkt} {r r' : Run Qpkt}

private theorem linked_front
    (hr : Linked AtFront AtFront x x' r r') (b : Bank) :
    (report b (x.m r) (x.u r) (x.rr r)).Match front
      (report b (x'.m r') (x'.u r') (x'.rr r')) :=
  report_congr stable_front (hr.kit.m₀.add hr.dm)
    (((Agree.refl _ _).add hr.kit.b₀).add hr.du) hr.rr b

private theorem linked_pre
    {μ w M μ' w' M'}
    (h : Ride.Good μ w M x r) (h' : Ride.Good μ' w' M' x' r')
    (hr : Linked Pre PreRest x x' r r') (b : Bank) :
    (report b (x.m r) (x.u r) (x.rr r)).Match precore
      (report b (x'.m r') (x'.u r') (x'.rr r')) := by
  have sm := h.compact_m
  have sm' := h'.compact_m
  have hm : PreRest (x.m r) (x'.m r') := PreRest.add hr.kit.m₀ hr.dm
  have hu : Pre (x.u r) (x'.u r') := (Pre.speed.add hr.kit.b₀).add hr.du
  exact report_match stable_precore (pre_int hm sm sm')
    (pre_int (PreRest.mul hm hu) (sm.mul h.compact_u) (sm'.mul h'.compact_u))
    (pre_int (PreRest.mul hm hr.rr) (sm.mul h.rr_sym) (sm'.mul h'.rr_sym)) b

end Bundle

variable [Elastic] [GratingSpectrum] [Vacuum] [Solver]
  {μ μ' : Bool} {w w' : Width} {s s' : State}

variable [DirectMap] [Convergence]

/-- Abstracting the choice of region, prove locality by comparison at
each iterate. -/
private theorem locality (Z : Set 𝓡)
    (h : s.Core μ w) (h' : s'.Core μ' w')
    (hf : s.feed = s'.feed)
    (hk : Agree (Column Z) s.Pk s'.Pk)
    (hel : ∀ {m m' : Mom}, m.Box μ w → m'.Box μ' w' →
      Agree (Column Z) m.n m'.n →
      Agree (Column Z) (Elastic.response μ m.n) (Elastic.response μ' m'.n))
    (hout : ∀ {x y : State}, x.Trial μ w → y.Trial μ' w' → x.Match Z y →
      x.gr = s.gr → y.gr = s'.gr →
      (x.output μ).Match Z (y.output μ')) :
    s.Match Z s' := by
  have link {x y : State} (a : x.Trial μ w) (a' : y.Trial μ' w')
      (i : x.input = s.input) (i' : y.input = s'.input)
      (hr : x.rows.Match Z y.rows) : x.Match Z y := by
    constructor
    · change x.input.feed = y.input.feed
      rw [i, i']
      exact hf
    · change Agree _ x.input.Pk y.input.Pk
      rw [i, i']
      exact hk
    · exact hr
    · rw [a.elastic_eq, a'.elastic_eq]
      exact hel (a.rows _) (a'.rows _) (hr _).n
  refine link h.trial h'.trial rfl rfl (together h h' (Mom.Match Z)
    ⟨.refl _ _, .refl _ _, .refl _ _⟩ match_limit ?_)
  intro x y a a' i i' hr
  exact hout a a' (link a a' i i' hr) (congrArg Input.gr i) (congrArg Input.gr i')

variable [ActiveLaw] [ElasticLaw]

private theorem coreLocality : CoreLocality where
  front h h' hi := by
    apply locality _ h h' (congrArg Input.feed hi) (.of_eq (congrArg Input.Pk hi))
      (ElasticLaw.front h.trial.direct h'.trial.direct)
    intro x y a a' hm h₁ h₂ b
    have hg : x.gr = y.gr := h₁.trans ((congrArg Input.gr hi).trans h₂.symm)
    exact linked_front (ActiveLaw.front a a' hm hg b) b
  precore h h' hf hg := by
    apply locality _ h h' hf _ (ElasticLaw.precore h.trial.direct h'.trial.direct)
    · intro x y a a' hm h₁ h₂ b
      have he : x.gr.part Label.isD = y.gr.part Label.isD := by rw [h₁, h₂, hg]
      exact linked_pre (ActiveLaw.good a b) (ActiveLaw.good a' b)
        (ActiveLaw.pre a a' hm he b) b
    · change Agree _ (Input.Pk _) (Input.Pk _)
      rw [← h.trial.input.kp, ← h'.trial.input.kp]
      exact h.trial.input.Pk.macro.no_k.trans h'.trial.input.Pk.macro.no_k.symm

end

/-! ## Nominal invariants

When we run the narrow unmasked engine with no feed, the solution
minus the free background is confined to axial scale T. Also vertical
derivative rates are retained. Neither is built into the box. -/

section

open EquippedProof (beyond stable_beyond forces)

section Support

variable [Vacuum] [ExteriorPotential.API]

open ContinuousLinearMap renaming map_zero → lzero

open State in
private theorem undisturbed (b) :
    ExteriorPotential.Valid ((0 : State).iY) ∧ (0 : State).dY b = 0 ∧ (0 : State).p b = 0 := by
  have n (k) : ((0 : State).rows k).n = 0 := rfl
  have g (k) : ((0 : State).rows k).g = 0 := rfl
  have N' : N 0 = 0 := by simp only [N, n, lzero, add_zero]
  have j (b) : ((0 : State).rows b).j = 0 := rfl
  have j' : flux 0 = 0 := by simp only [flux, j, lzero, add_zero]
  have v : ExteriorPotential.Valid (iY 0) := by
    rw [BoreBounds.iY_eq, diY, N', show ((0 : State).feed).iY = 0 from rfl, sub_zero, add_zero]
    exact ExteriorPotential.valid_half
  have f : iF 0 = 0 := by
    simp only [iF, j', N', lzero, smul_zero, add_zero, sub_zero]; rfl
  have k : bore 0 = 0 := by
    simp only [bore, dip, f, (ExteriorPotential.all_zero v).pressure,
      show (0 : State).feed.ip = 0 from rfl, show (0 : State).Pk = 0 from rfl,
      add_zero, lzero, sub_zero]
  have e : elastic 0 = 0 := rfl
  refine ⟨v, ?_, ?_⟩
  · simp only [dY.eq_def, n, lzero, add_zero]
    cases b <;> exact sub_zero _
  · simp only [p.eq_def, k, g, e, lzero, add_zero]
    cases b <;> exact add_zero _

variable [Elastic] [ExteriorPotential.Join] [ElasticLaw] [BoreLaw] {s : State}

/-- Vanishing on both ends, by comparison with zero. -/
private theorem support [Base] [GratingSpectrum] [GrateGood] [Solver] [SolverLaw] [ActiveLaw]
    (hs : s.Trial false .narrow) (hf : s.feed = 0)
    (hr : ∀ b, (s.rows b).Match beyond 0) (b) :
    (s.output false b).Match beyond 0 ∧
    Agree (Column beyond) (s.dY b) 0 ∧ Agree (Column beyond) (s.p b) 0 ∧
    (s.run false b).All Short := by
  -- The drive returns to zero on `beyond`.
  have h : s.Match beyond 0 := by
    refine ⟨hf, ?_, hr, ?_⟩
    · change Agree _ s.input.Pk _
      rw [← hs.input.kp]
      exact hs.input.Pk.macro.no_k_on fun _ hz =>
        lt_of_le_of_lt (show _ ≤ ‖emissionTimescale‖ by tfast) hz
    · rw [hs.elastic_eq]
      exact ElasticLaw.short (hs.rows _) (hr _).n
  obtain ⟨v, y₀, p₀⟩ := undisturbed b
  have y := (h.dY b).trans (.of_eq y₀)
  have p := (h.p stable_beyond hs.bore.edge.valid v b).trans (.of_eq p₀)
  have hi : Short ((s.drive b).injection b) := by
    cases b
    · have k := (GrateGood.compile hs.input.gr.toGrateShape).inject
      exact fun i u hu hz => not_ne_iff.mp fun hi => (k.width i u hu hi).not_gt hz
    · exact Agree.refl _ _
  -- On this region the particles stay free.
  let x := s.kit b
  let r := s.run false b
  have a : Short x.dY := y.liftQ.trans (.of_eq liftQ.map_zero)
  obtain ⟨z, c⟩ := forces p
  obtain ⟨run, acc⟩ := SolverLaw.short hs.direct (ActiveLaw.good hs b).ready a z c
  refine ⟨?_, y, p, run⟩
  have m : Agree (Column beyond) (x.m r) (Base.m b) :=
    (((Agree.refl _ _).add hi).add run.dm).trans (.of_eq (by simp only [add_zero]))
  have u : Agree (Column beyond) (x.u r) Compact.speed :=
    ((Agree.refl _ (Compact.speed + 0)).add run.du).trans (.of_eq (by simp only [add_zero]))
  have free : report b (Base.m b) Compact.speed 0 = 0 := by
    simp only [report, sub_self, mul_zero, lzero, neg_zero]
    rfl
  rw [← free]
  exact report_congr stable_beyond m u acc b

end Support

private def Rated (m : Mom) := m.n.YRate ∧ m.g.YRate

private theorem rated_limit {f : ℕ → Mom} {m}
    (t : Tendsto f atTop (𝓝 m)) (h : ∀ n, Rated (f n)) :
    Rated m :=
  ⟨(isClosed_rate yRateOK).mem_of_tendsto t.fst_nhds (Eventually.of_forall fun n => (h n).1),
    (isClosed_rate yRateOK).mem_of_tendsto t.snd_nhds.snd_nhds
      (Eventually.of_forall fun n => (h n).2)⟩

variable [Elastic] [ElasticLaw] [Vacuum] [Base] [Challenge] [KPop] [DPop] [BaseLaw]
  [GratingSpectrum] [GrateGood] [Solver] [SolverLaw] [ActiveLaw]
  {s : State}

/-- Vertical derivative rate. No need to track this on the axial flux
moment as it affects the drive only through the bore pressure. -/
private theorem rates (hs : s.Trial false .narrow) (hf : s.feed = 0)
    (hr : ∀ b, Rated (s.rows b)) (b) :
    Rated (s.output false b) ∧
    (s.dY b).YRate ∧ (s.p b).YRate ∧ (s.kit b).All Qpkt.YRate ∧
    (s.run false b).All Qpkt.YRate ∧ (s.spin b).YRate := by
  have y : (s.dY b).YRate := by
    rw [State.dY.eq_def, hf]
    refine Rate.sub .zero ?_
    cases b
    · exact (yrate_liftY _).add ((hr _).1.uppY _)
    · exact (hr _).1.uppY _
  have e : s.elastic.YRate := by
    rw [hs.elastic_eq]
    exact ElasticLaw.y_rate (hs.rows _) (hr _).1
  have p : (s.p b).YRate := by
    rw [State.p.eq_def, hf]
    refine (Rate.zero.add (yrate_liftY _)).add ?_
    cases b
    · exact (hr _).2.priY
    · exact ((yrate_liftY _).add (hr _).2.priY).add e
  have i : Qpkt.YRate ((s.drive b).injection b) := by
    cases b
    · exact GrateGood.feed_rate _
    · exact Rate.zero
  have m₀ := BaseLaw.m_YRate b
  have x : (s.kit b).All Qpkt.YRate :=
    ⟨Rate.zero, Rate.zero, m₀.add i, (BaseLaw.Yref_YRate b).liftQ, Rate.zero,
      y.liftQ, (p.liftQ.gz qyRateOK).neg, p.liftQ.da.neg, Rate.zero⟩
  have w := (ActiveLaw.good hs b).ready
  obtain ⟨run, acc⟩ := SolverLaw.y_rate hs.direct w x
  have m := x.m₀.add run.dm
  refine ⟨⟨(m.sub m₀).intQ, ((m.mul acc qyRateOK).intQ.red yRateOK).neg⟩, y, p, x, run, ?_⟩
  have a := x.Y₀.add x.dY
  rw [State.spin, Kit.s, two_mul]
  exact (a.add a).mul (x.v₀.add run.dv) qyRateOK

private theorem regular [ExteriorPotential.API]
    [ExteriorPotential.Join] [BoreLaw] [DirectMap] [Convergence]
    (hs : s.Core false .narrow) (hf : s.feed = 0) (b) : s.Regular b := by
  have short := invariant hs hf (fun m => m.Match beyond 0)
    ⟨.refl _ _, .refl _ _, .refl _ _⟩ (fun t => match_limit t tendsto_const_nhds)
    (fun t e h i => (support t e h i).1)
  have rated := invariant hs hf Rated ⟨.zero, .zero⟩ rated_limit
    (fun t e h i => (rates t e h i).1)
  obtain ⟨_, y, p, x, r, spin⟩ := rates hs.trial hf rated b
  obtain ⟨_, y', p', r'⟩ := support hs.trial hf short b
  exact ⟨y, p, x, r, spin, y', p', r'⟩

end
end Iteration

/-! ## Putting it together -/

open Iteration

public theorem buildDirect :
    WStep (SolverLaw ExteriorPotential.API BoreLaw ElasticLaw ActiveLaw ExteriorPotential.Join
      GrateGood BaseLaw)
      (DirectMap ActiveCore CoreLocality : CoreLaw) := by
  filter_upwards
  intros
  let d : DirectMap := ⟨fun μ i => stateOf μ i (fixedRows μ i)⟩
  have cv : Convergence := by
    refine ⟨output_box, ?_⟩
    intro μ w s hs
    rw [← hs.eq]
    exact ((solution hs.trial.direct).2 s.input hs.trial.input).2.2
  have ac : ActiveCore := by
    constructor
    · intro μ w s hs
      rw [← hs.eq]
      exact ((solution hs.trial.direct).2 s.input hs.trial.input).2.1
    · exact invariant
    · exact regular
  refine ⟨d, ac, coreLocality, ?_⟩
  constructor
  · intro μ w h i hi
    exact ⟨rfl, trial h hi ((solution h).2 i hi).1, rfl⟩
  · intro μ w h
    have hd := (rig_state h).comp (RigOn.id.prodMk (solution h).1)
      (fun _ hi => ⟨hi, ((solution h).2 _ hi).1⟩)
    exact hd
  · intro μ w s hs b
    rw [← ActiveCore.output hs]
    exact (hs.trial.tick b).cont
  · intro μ w s hs b
    rw [← ActiveCore.output hs]
    exact (hs.trial.tick b).n_plate

end HarmonicTransfer.ElasticDrive

end

end OAI.MathematicalPhysics.NavierStokes
