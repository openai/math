module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Graf.DAGRiders
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Graf.DAGWall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Intrinsic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCountable

/-!
# Graph transfer

Calibration consequences; persistence of crossing projection; strong
transfer. Completes `GraphPersistenceAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Graf

set_option autoImplicit false

@[expose] public section
noncomputable section

open Bichar hiding Phase
open Ultra
open Code Geometry Filter Set Topology
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

local notation "Dir" => Bichar.Phase

section

/-! ## Calibration -/

variable {c : Circuit} {P R : ℝ} {g : Met} {h : Sheet} {p : Program}
    {src sink : ℝ → V 3} {j : Job} {w : Cord} {i : Terminal} {x : Socket}

/-- Nonempty fiber of the regular projection at a direction. -/
def Clear (P : ℝ) (g : Met) (b : Dir) (s : End) (t : ℝ) (e : Dir) : Prop :=
  ∃ (C : Cell) (a : Address),
    C.Pinned P g ∧ C.dir 0 = b ∧ a.Visible C P g s ∧
      a.x.1 = t ∧ a.direction C P g s = e

lemma Clear.peel [EndAPI] {b : Dir} {s : End} {t : ℝ} {e : Dir}
    (h : Clear P g b s t e) :
    Peeled g s b t e ∧ rad e.2 = 1 := by
  obtain ⟨_, _, hc, hb, ha, rfl, rfl⟩ := h
  exact ⟨ha.valid.toPeel ⟨hc, hb⟩, ha.valid.good.lives.rad_pRay⟩

lemma calibration [EndAPI] (m : IsMarked j g p) :
    Boxed j.c j.P g p.bridge ∧ RayMarks j.c j.P g p ∧
      ∀ x ∈ j.c.sockets, Clear j.P g (p.bridge (x.bridge j.c)) x.side
        (p.time x.cord) (p.ray x.cord) := by
  obtain ⟨_, hv⟩ := m.job.2
  obtain ⟨z, r, cal, rep⟩ := m.realized
  obtain ⟨rates, hs⟩ := cal.red
  rw [rep.source] at hs
  have cells n (hn : n ∈ j.c.nodes) : (r.cell n).About j.P g (p.bridge n) :=
    ⟨⟨cal.cell n hn, cal.zero n hn, hs.periodic⟩, rep.bridge n hn⟩
  have times w (hw : w ∈ j.c.cords) : cordTime z w = p.time w := by
    cases w with
    | arm a =>
      exact rep.compatible (.gateTime _) (j.mem_keys.mpr (.inr
        (j.c.mem_arms.mp (j.c.arm_mem_cords.mp hw)).1)) not_false
    | link l =>
      exact rep.compatible (.linkTime _) (j.mem_keys.mpr (.inl (j.c.link_mem_cords.mp hw)))
        not_false
  have expr w : (r.sample j g z).event w 0 = cordTime z w := by
    cases w with
    | arm a =>
      change gateAt _ _ _ _ _ = _
      unfold gateAt
      split <;> rfl
    | link => rfl
  have at_time x (hx : x ∈ j.c.sockets) :
      (r.address x).x.1 = p.time x.cord := by
    exact (congrFun (cal.event x hx) 0).trans
      ((expr x.cord).trans (times _ (j.c.mem_sockets.mp hx)))
  have clear x (hx : x ∈ j.c.sockets) :
      Clear j.P g (p.bridge (x.bridge j.c)) x.side (p.time x.cord) (p.ray x.cord) := by
    have b := cells _ (hv.valid.socket_bridge hx)
    exact ⟨_, _, b.toPinned, b.center, (cal.reads x hx).visible, at_time x hx, rep.ray x hx⟩
  have event a (ha : a ∈ j.c.arms) :
      p.event (.arm a) = gateAt g z r.source a.gate := by
    let x := Socket.arm a
    have hx := j.c.arm_mem_sockets.mpr ha
    change p.event x.cord = _
    rw [Program.event, ← rep.ray x hx, ← at_time x hx]
    exact cal.event x hx
  refine ⟨fun n hn => ⟨_, cells n hn⟩, ⟨fun n hn => (cells n hn).closedRay.toRoundTrip,
    ?_, hs.lives, hs.fixed, ?_, fun x hx => (clear x hx).peel.1, ?_, ?_⟩, clear⟩
  · simpa only [hs.fixed] using hs.lives.rad_pRay
  · rintro (a|l) hw
    · exact (clear (.arm a) (j.c.mem_sockets.mpr hw)).peel.2
    · exact (clear (.link l .stable) (j.c.mem_sockets.mpr hw)).peel.2
  · exact fun a ha a' ha' he => by rw [event a ha, event a' ha', he]
  · intro i hi he
    have h : p.event (inCord i) = gateAt g z r.source i.gate :=
      event _ (j.c.into_mem_arms.mpr hi)
    have ht : z (.gateTime i.gate) = _ := times _ (in_cord hi)
    rw [gateAt, ite_eq_left he, rep.source, ht] at h
    simpa only [Program.event, Frame.point, sp_tx] using! congrArg sp h

lemma protected_gap [DAGAPI] (d : MarkedGeo c P R g h src sink p)
    {y} (hy : y ∈ protectedRays c g p) :
    h.gap y ≤ 0 := by
  simp only [protectedRays, mem_union, mem_iUnion] at hy
  rcases hy with ((⟨t, rfl⟩|⟨n, hn, t, rfl⟩)|⟨x, hx, t, ht, rfl⟩)
  · change h.gap (tx t (pRay g 0 p.source t).1) ≤ _
    rw [(d.red_all t).2]
    exact (d.dag.setting.valid.gap_pt _ _).le
  · exact (d.dag.inside n hn t).le
  · apply (d.socket hx).gap
    revert ht
    change 0 ≤ signed x.side (t - p.time x.cord) → _
    cases x.side <;> simp [signed]

/-! ## Projection across representations -/

section
variable [TransferAPI] {b e : Dir} {s : End} {t : ℝ}

lemma Clear.rep (h : Clear P g b s t e)
    {m : ℕ} {C : Cell} (hc : C.About (m * P) g b) : Clear (m * P) g b s t e := by
  obtain ⟨_, _, hp, hb, ha, rfl, rfl⟩ := h
  obtain ⟨_, T⟩ := hp.transfer hc.toPinned (hb.trans hc.center.symm) m rfl
  obtain ⟨_, M⟩ := T.left ha.valid
  exact ⟨_, _, hc.toPinned, hc.center, (T.agreement M).visible.mp ha, M.time.symm, M.direction.symm⟩

lemma rep (hc : ClearCrossing c P g h p) (hv : c.Valid)
    {m : ℕ} (hb : Boxed c (m * P) g p.bridge) :
    ClearCrossing c (m * P) g h p := by
  intro i hi he
  obtain ⟨_, hc'⟩ := hb _ (hv.socket_bridge (in_socket hi))
  exact Clear.rep (hc i hi he) hc'

lemma Clear.visible (h : Clear P g b s t e)
    {C : Cell} {a : Address} (hc : C.About P g b) (ha : a.Valid C P g s)
    (ht : a.x.1 = t) (he : a.direction C P g s = e) : a.Visible C P g s := by
  obtain ⟨_, _, hp, hb, hv, rfl, rfl⟩ := h
  obtain ⟨_, T⟩ := hp.transfer hc.toPinned (hb.trans hc.center.symm) 1 (by simp)
  exact (T.agreement ⟨hv.valid, ha, ht.symm, he.symm⟩).visible.mp hv

lemma Clear.late [EndAPI] (h : Clear P g b s t e)
    {C : Cell} (hc : C.About P g b) :
    ∀ᶠ k in s.towards, let a := C.decode P g s k t e
      a.Visible C P g s ∧ a.direction C P g s = e := by
  filter_upwards [h.peel.1.late_valid hc] with k hk
  have he := hk.2.trans (normed_eq h.peel.2)
  exact ⟨h.visible hc hk.1 rfl he, he⟩

end

lemma clear [DAGAPI] [EndAPI] (hc : ClearCrossing j.c j.P g h p)
    (d : MarkedGeo j.c j.P R g h src sink p) (hm : IsMarked j g p)
    (hi : i ∈ j.c.terms) :
    Clear j.P g (p.bridge (j.c.tip i)) .unstable
      (p.crossTime g h i) (p.along g (inCord i) (p.crossTime g h i)) := by
  by_cases he : i.gate.kind = .write
  · have hs : p.along g (inCord i) (p.gateTime i.gate) = _ := (d.cord (in_cord hi)).self
    rw [(d.behavior hi).write he, hs]
    exact (calibration hm).2.2 _ (in_socket hi)
  · exact hc i hi he

end
section

variable {c : Circuit} {P R : ℝ} {g : Met} {h : Sheet} {B : Node → Dir}
  {g' : Hy Met} {h' : Hy Sheet}

/-! ## Building cells under high convergence -/

lemma Neighbor.plot (n : Neighbor P R g h g' h') {k : ℕ∞ω} {z}
    (hz : rad (sp z) < R) (m : TendsCAt k uf @g' g z) :
    PlotAt k uf (fun i (_ : ℝ) => @g' i) (fun _ => g) (0, z) :=
  plotAt_dummy m (n.env.setup.regular _ ⟨rad_nonneg _, hz.le⟩) (n.reg hz) 0

abbrev room (R : ℝ) : Set (V 4) := {z | rad (sp z) < R}

lemma room_open : IsOpen (room R) :=
  isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

lemma room_through (d : DAG c P R g h B) {x} (hx : x ∈ c.nodes) :
    Through g (room R) 0 (B x) P := by
  refine ⟨(d.bridge _ hx).lives, fun t _ => ?_⟩
  simpa only [room, mem_ofPred, sp_tx] using! gap_position d.setting (d.inside _ hx t).le

def Matched (P : ℝ) (g : Met) (b : Dir) (g' : Hy Met) (b' : Hy Dir) : Prop :=
  ∃ (C : Cell) (C' : Hy Cell), C.About P g b ∧ Ev (C'.About P g' b') ∧
    TendsBox 2 uf @C' C

lemma Neighbor.match_high [BridgeAPI] [CellAPI] [Skill] [SkillAPI]
    (n : Neighbor P R g h g' h') (d : DAG c P R g h B) (hb : Boxed c P g B)
    {x} (hx : x ∈ c.nodes) (high : BridgeHigh P g (B x) g')
    {b' : Hy Dir} (hr : Ev (RoundTrip P g' b')) (ht : Near (𝓝 (B x)) b') :
    Matched P g (B x) g' b' := by
  obtain ⟨D, f⟩ := hb x hx
  obtain ⟨U, u, m⟩ := high
  have th : Through g (interior (U ∩ room R)) 0 (B x) P := by
    rw [interior_inter, room_open.interior_eq]
    exact ⟨u.lives, fun t ht => ⟨u.mem t ht, (room_through d hx).mem t ht⟩⟩
  have atb := f.valid.bridge f.zero
  rw [f.center] at atb
  obtain ⟨s, w, -, -, -, hs, -, pass, eq, z⟩ := SkillAPI.build 2 atb
    (tests := univ) (by simp) (u.mono fun _ hu =>
      (m _ (interior_subset hu)).contDiffAt.of_le (show 60 ≤ _ from by decide)) th univ_mem
  have a : (s.cell g).About P g (B x) := ⟨⟨w.valid pass, z, d.per⟩, eq⟩
  obtain ⟨-, hp, box⟩ := w.plot (G := fun i (_ : ℝ) => @g' i) (G₀ := fun _ => g)
    le_rfl pass fun _ hz => n.plot (hs hz).2 ((m _ (hs hz).1).of_le (by decide))
  refine ⟨_, s.cell g', a, ?_, box.boxAt⟩
  have pb : Ev (s.pass g') := (tendsto_id.prodMk tendsto_const_nhds).eventually hp
  have ib : Ev ((s.cell g').inside b') :=
    (tendsto_id.prodMk ht.tendsto).eventually
      ((box.boxAt.convergence a.valid).inside (center_inside a))
  filter_upwards [pb, ib, hr, n.setup] with _ p i r s₀
  have v := w.valid p
  obtain ⟨z, e⟩ := v.of_fixed i r.fixed
  exact ⟨⟨v, z, metric_periodic s₀.setting⟩, e.symm.trans (normed_eq r.unit)⟩

lemma Matched.test [DiskPastAPI] [EndAPI] [CellAPI] [TailAPI] {b : Dir} {b' : Hy Dir}
    (m : Matched P g b g' b') (n : Neighbor P R g h g' h') :
    LocalBridge P R g b g' b' := by
  obtain ⟨_, _, hc, hc', t⟩ := m
  exact n.cells hc hc' t

/-! ## Projection persistence -/

lemma event_convergence [CellAPI] (n : Neighbor P R g h g' h')
    {C : Cell} {C' : Hy Cell} (hc : C.Valid P g) (box : TendsBox 1 uf @C' C)
    {a : Address} {s : End} (ha : a.Good C P g s)
    (m : Along g (a.i * P) (a.start C s) a.x.1
      (fun z => rad (sp z) < R ∧ TendsCAt 2 uf @g' g z)) :
    TendsCAt 1 uf (fun i x => (Address.mk a.i x).event (@C' i) P (@g' i) s)
      (fun x => (Address.mk a.i x).event C P g s) a.x := by
  have t := (ha.lives.tends (gi := @g') le_rfl (by decide) (fun u hu => (m u hu).2)
    (fun u hu => n.reg (m u hu).1)).1
  have hb : ‖s.embed a.x.2‖ ≤ C.win.outer := by
    rw [End.norm_embed]
    exact (ha.bound.trans hc.chart.larger).le
  have d := tendsCAt_id (x := a.x) (l := (uf : Filter UIdx)) (n := 1)
  have start := (d.snd.post s.embed.contDiff.contDiffAt).andThen
    ((box.convergence hc).dir hb)
  have traj := ((tendsCAt_const (tendsto_const_nhds (x := a.i * P))).prodMk
    (start.prodMk d.fst)).andThen t
  exact (d.fst.prodMk traj.fst).post (txCLE 3).contDiff.contDiffAt

lemma bij_near {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {L : E →L[ℝ] F} (h : Function.Bijective L) :
    ∀ᶠ (M : E →L[ℝ] F) in 𝓝 L, Function.Bijective M := by
  apply (ContinuousLinearEquiv.isOpen.eventually_mem (x := L) ?_).mono
  · rintro _ ⟨e, rfl⟩; exact e.bijective
  · exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h.1)
      (LinearMap.range_eq_top.mpr h.2), rfl⟩

lemma Clear.moves [DiskPastAPI] [EndAPI] [TransferAPI] [CellAPI] [TailAPI]
    (n : Neighbor P R g h g' h') {b : Dir} {b' : Hy Dir}
    (cells : Matched P g b g' b')
    {t : ℝ} {e : Dir} (hc : Clear P g b .unstable t e)
    {t' : Hy ℝ} {e' : Hy Dir}
    (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e')
    (hs : Ev (e' ∈ seamSet R))
    (bundle : Bundle P .unstable uf @g' @t' @e' b)
    (m : ∀ v ≤ t, let x := (pRay g t e v).1
      rad x < R ∧ TendsCAt 2 uf @g' g (tx v x)) :
    Ev (Clear P g' b' .unstable t' e') := by
  obtain ⟨C, C', c, c', box⟩ := cells
  have box := box.of_le (show 1 ≤ _ from by decide)
  obtain ⟨k, ha, kt⟩ := ((hc.late c).and
    ((tendsto_seams .unstable n.pos).eventually (eventually_le_atBot t))).exists
  let a := C.decode P g .unstable k t e
  have v : a.Visible C P g .unstable := ha.1
  have f := c.valid.facts.good v.valid.good
  have seam : pRay g t e (k * P) = a.start C .unstable := by
    exact (congrArg (fun y => pRay g t y (k * P)) ha.2.symm).trans f.seam
  obtain ⟨th, path⟩ := n.stay ht (.const (k * P)) he hs
    (fun u hu => (m u (hu.2.trans kt)).1)
  rw [seam] at path
  rw [← c.center] at bundle
  have rep := c.toPinned.of_bundle v.valid.stays
    (c'.mono fun h => h.toPinned) box bundle (th.mono fun h => h.lives) path.tendsto
  let a' : Hy Address := C'.decode P g' .unstable k t' e'
  have ta : Near (𝓝 a.x) a'.x := by
    have coords := (box.convergence c.valid).coords f.start
    rw [← seam] at coords path
    exact ht.tendsto.prodMk_nhds ((End.project .unstable).continuous.continuousAt.tendsto.comp
      (coords.tendsto.comp (tendsto_id.prodMk path.tendsto)))
  have event := event_convergence n c.valid box v.valid.good (by
    intro u hu
    have hu' : u ∈ uIcc (k * P) t := hu
    rw [uIcc_of_le kt] at hu'
    have ls := v.valid.good.lives
    have pos : (ray g (a.i * P) (a.start C .unstable) u).1 = (pRay g t e u).1 := by
      have eq := ls.p_comp (ls.sub hu)
      change pRay g t (a.direction C P g .unstable) u = _ at eq
      rw [show a.direction .. = e from ha.2] at eq
      rw [eq]
      rfl
    rw [event, pos, sp_tx]
    exact m u hu'.2)
  have jac := ((event.tendsto_fderiv le_rfl).comp (tendsto_id.prodMk ta.tendsto)).eventually
    (bij_near v.jac)
  filter_upwards [c', rep, hs, jac] with _ d h r j
  exact ⟨_, _, d.toPinned, d.center, ⟨h.2.2 v.valid, j⟩, rfl, h.2.1.trans (normed_eq r.2)⟩

variable {p : Program} {src sink : ℝ → V 3}

lemma cross_rad [DAGAPI] (d : MarkedGeo c P R g h src sink p) {i}
    (hi : i ∈ c.terms) {t} (ht : t ≤ p.crossTime g h i) :
    rad (p.along g (inCord i) t).1 < R := by
  apply gap_position d.dag.setting (t := t)
  rcases ht.lt_or_eq with ht|rfl
  · exact ((d.behavior hi).gap_before ht).le
  · exact (d.behavior hi).crossing.gap.le

lemma cross_state [DAGAPI] [EndAPI] (d : MarkedGeo c P R g h src sink p) {i}
    (hi : i ∈ c.terms) :
    let t := p.crossTime g h i
    let e := p.along g (inCord i) t
    e ∈ seamSet R ∧ EndsAt g .unstable (p.bridge (c.tip i)) t e := by
  have l := (d.behavior hi).crossing.lives
  exact ⟨⟨(cross_rad d hi le_rfl).le, l.rad_pRay⟩,
    (d.marks.socket _ (in_socket hi)).toEndsAt.along l⟩

variable [Skill] [SkillAPI] [BridgeAPI] [CellAPI] [TailAPI] [TransferAPI]
    [DiskPastAPI] [DAGAPI] [EndAPI]
    [Sheet.RayAPI] [Sheet.LabelAPI] [Sheet.GentleLowAPI] [Sheet.BasinAPI]

theorem move_high {src' sink' : Hy (ℝ → V 3)} {p' : Hy Program}
    (d : MarkedGeo c P R g h src sink p)
    (b : Boxed c P g p.bridge)
    (n : Neighbor P R g h g' h')
    (poles : MovesPoles P src sink uf @g' @h' @src' @sink')
    (marks : MovesMarks c P p uf @g' @p')
    (high : ∀ x ∈ c.nodes, BridgeHigh P g (p.bridge x) g') :
    GeoContinues c P R g h p uf @g' @h' @src' @sink' @p' ∧
      (ClearCrossing c P g h p → LogicStrong c g h p g' →
        Ev (ClearCrossing c P g' h' p')) := by
  have cells x (hx : x ∈ c.nodes) : Matched P g (p.bridge x) g' (p'.bridge x) :=
    n.match_high d.dag b hx (high x hx)
      (marks.bridges.trip.mono fun _ h => h x hx) (marks.bridge x hx)
  have a := ink d b n poles marks (fun x hx => (cells x hx).test n)
  have m := a.moves
  refine ⟨m, fun hc logic => ?_⟩
  refine (eventually_all_finset _).mpr fun i hi => ?_
  by_cases he : i.gate.Emits
  swap
  · exact Eventually.of_forall fun _ h => (he h).elim
  have hx : c.tip i ∈ c.nodes := d.valid.socket_bridge (in_socket hi)
  have hs := m.geo.mono fun _ d => (cross_state d hi).1
  have ht := m.crossTime i hi
  have hv := m.crossing i hi
  have bundle := a.trial.bundle ht hv hs hx
    (m.geo.mono fun _ d => (cross_state d hi).2) (cross_state d hi).2
  refine Eventually.mono (Clear.moves n (cells _ hx) (hc i hi he) ht hv hs bundle ?_) fun _ h _ => h
  intro v hv
  have path := d.behavior hi
  rw [Program.along, path.crossing.lives.p_comp (path.through hv).lives]
  exact ⟨cross_rad d hi hv, logic i hi he v hv⟩

end
open SmoothBranching.Extensions

/-! ## Strong convergence -/

variable {c : Circuit} {P R : ℝ} {g : Met} {h : Sheet} {B : Node → Dir}
    {src sink : ℝ → V 3} {p : Program}

/-- On every sample of a coarsening. -/
def Samples {ι : Type} (l : Filter ι) (p : (u : Hy ι) → Prop) : Prop :=
  Coarsens l (fun L => ∀ u : Hy ι, Near L u → p u)

variable {ι : Type} {l : Filter ι}

lemma Samples.mono {p q : (u : Hy ι) → Prop} (h : Samples l p)
    (f : ∀ u : Hy ι, p u → q u) : Samples l q :=
  Coarsens.mono h fun _ hp u hu => f u (hp u hu)

lemma Samples.and {p q : (u : Hy ι) → Prop} (hp : Samples l p) (hq : Samples l q) :
    Samples l (fun u => p u ∧ q u) :=
  (Coarsens.and hp hq).mono fun _ h u hu => ⟨h.1 u hu, h.2 u hu⟩

lemma sample_event {p : ι → Prop} (h : ∀ᶠ i in l, p i) : Samples l (fun u => Ev (p u)) :=
  h.coarsen.mono fun _ h _ hu => hu.ev h

lemma sample_motion {α : Type} {f : ι → α} {k : Filter α} [k.IsCountablyGenerated]
    (h : Tendsto f l k) : Samples l (fun u => Near k (f u)) :=
  h.coarsen.mono fun _ h _ hu => hu.map h

lemma sample_motions {α β : Type} {f : β → ι → α} {x : β → α} {s : Finset β}
    [TopologicalSpace α] [FirstCountableTopology α]
    (h : ∀ b ∈ s, Tendsto (f b) l (𝓝 (x b))) :
    Samples l (fun u => ∀ b ∈ s, Near (𝓝 (x b)) (f b u)) := by
  have hc : Coarsens l (fun L => ∀ b : {b // b ∈ s}, Tendsto (f b) L (𝓝 (x b))) :=
    Coarsens.all (fun b => (h _ b.2).coarsen)
  exact hc.mono fun _ hc _ hu b hb => hu.map (hc ⟨b, hb⟩)

lemma sample_strong {g' h'} (m : GraphStrong P R g h l g' h') :
    Samples l (fun u => GraphStrong P R g h uf (g' ∘ @u) (h' ∘ @u)) :=
  (m.setup.coarsen.and (m.metric.coarsen.and m.sheet.coarsen)).mono fun _ d _ hu =>
    ⟨hu.ev d.1, fun x hx => (d.2.1 x hx).reindex hu.tendsto,
      fun x hx => (d.2.2 x hx).reindex hu.tendsto⟩

lemma sample_bridges {g' B'} (m : MovesBridges c P B l g' B') :
    Samples l (fun u => MovesBridges c P B uf (g' ∘ @u) (B' ∘ @u)) :=
  ((sample_event m.trip).and (sample_motions m.bridge)).mono fun _ h => ⟨h.1, h.2⟩

lemma sample_poles {g' h' src' sink'} (m : MovesPoles P src sink l g' h' src' sink') :
    Samples l (fun u =>
      MovesPoles P src sink uf (g' ∘ @u) (h' ∘ @u) (src' ∘ @u) (sink' ∘ @u)) :=
  ((sample_event m.poles).and ((sample_motion m.src_zero).and
    (sample_motion m.sink_zero))).mono fun _ h => ⟨h.1, h.2.1, h.2.2⟩

lemma sample_marks {g' p'} (m : MovesMarks c P p l g' p') :
    Samples l (fun u => MovesMarks c P p uf (g' ∘ @u) (p' ∘ @u)) :=
  ((sample_event m.marks).and ((sample_motion m.source).and ((sample_motions m.bridge).and
    ((sample_motions m.time).and (sample_motions m.ray))))).mono fun _ h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

lemma Samples.event {p : ι → Prop} (h : Samples l (fun u => Ev (p u))) :
    ∀ᶠ i in l, p i := by
  obtain ⟨_, _, hl, h⟩ := Coarsens.exists h
  exact (eventually_iff_near.mpr h).filter_mono hl

lemma Samples.tendsto {α : Type} {f : ι → α} {k : Filter α}
    (h : Samples l (fun u => Near k (f u))) : Tendsto f l k := by
  obtain ⟨_, _, hl, h⟩ := Coarsens.exists h
  exact (tendsto_iff_near.mpr h).mono_left hl

lemma Samples.bundle {g' : ι → Met} {t' : ι → ℝ} {e' : ι → Dir} {s : End} {b : Dir}
    (h : Samples l (fun u => Bundle P s uf (g' ∘ @u) (t' ∘ @u) (e' ∘ @u) b)) :
    Bundle P s l g' t' e' b := by
  intro U hU
  let p (r : ℝ) (i : ι) := ∀ j : ℤ, r ≤ signed s j →
    Lives (g' i) (t' i) (e' i) (j * P) ∧ pRay (g' i) (t' i) (e' i) (j * P) ∈ U
  have mono i {r r'} (le : r ≤ r') : p r i → p r' i := fun h j hj => h j (le.trans hj)
  obtain ⟨L, _, hl, h⟩ := Coarsens.exists h
  obtain ⟨n, S, hS, pS⟩ := uniformize_near (l := L) (fun n i => p n i)
    (.of_forall fun i _ _ le => mono i (by exact_mod_cast le))
    (fun u hu => by
      obtain ⟨r, hr⟩ := h u hu U hU
      obtain ⟨n, hn⟩ := exists_nat_gt r
      exact ⟨n, hr.mono fun _ => mono _ hn.le⟩)
  exact ⟨n, mem_of_superset (hl hS) (fun i hi => ev_const.mp pS i hi)⟩

lemma Samples.geo {g' : ι → Met} {h' : ι → Sheet} {src' sink' : ι → ℝ → V 3}
    {p' : ι → Program}
    (s : Samples l (fun u => GeoContinues c P R g h p uf (g' ∘ @u) (h' ∘ @u)
      (src' ∘ @u) (sink' ∘ @u) (p' ∘ @u))) :
    GeoContinues c P R g h p l g' h' src' sink' p' where
  geo := Samples.event (s.mono fun _ r => r.geo)
  crossTime a ha := Samples.tendsto (s.mono fun _ r => r.crossTime a ha)
  crossing a ha := Samples.tendsto (s.mono fun _ r => r.crossing a ha)
  socket x hx := Samples.bundle (s.mono fun _ r => r.socket x hx)

section
variable {g' : Hy Met} {h' : Hy Sheet}
    (m : GraphStrong P R g h uf @g' @h')
include m

lemma high (d : DAG c P R g h B) (x) (hx : x ∈ c.nodes) : BridgeHigh P g (B x) g' :=
  ⟨room R, by rw [room_open.interior_eq]; exact room_through d hx,
    fun z hz => m.metric z ⟨rad_nonneg _, le_of_lt hz⟩⟩

lemma logic [DAGAPI] (d : MarkedGeo c P R g h src sink p) : LogicStrong c g h p g' :=
  fun _ hi _ _ ht => (m.metric _ (disk.mpr (cross_rad d hi ht).le)).of_le (by decide)

lemma matched_trial [DiskPastAPI] [EndAPI] [CellAPI] [TailAPI] [Skill] [SkillAPI] [BridgeAPI]
    {B' : Hy (Node → Dir)}
    (d : DAG c P R g h B) (b : Boxed c P g B)
    (moves : MovesBridges c P B uf @g' @B') :
    Trial c P R g h B g' h' B' ∧ Ev (Boxed c P g' B') := by
  have n : Neighbor P R g h g' h' := m.neighbor d.setup
  have cells x (hx : x ∈ c.nodes) : Matched P g (B x) g' (B' x) :=
    n.match_high d b hx (high m d x hx)
      (moves.trip.mono fun _ h => h x hx) (moves.bridge x hx)
  refine ⟨⟨d, b, n, moves, fun x hx => (cells x hx).test n⟩,
    (eventually_all_finset _).mpr fun x hx => ?_⟩
  obtain ⟨_, _, -, c', -⟩ := cells x hx
  exact Eventually.mono c' fun _ h => ⟨_, h⟩
end

variable [Skill] [SkillAPI] [BridgeAPI] [CellAPI] [TailAPI] [TransferAPI]
    [DiskPastAPI] [DAGAPI] [EndAPI]
    [Sheet.RayAPI] [Sheet.LabelAPI] [Sheet.GentleLowAPI] [Sheet.BasinAPI]

omit [TransferAPI] [DAGAPI] in
theorem strong {g' h' B'} (d : DAG c P R g h B) (b : Boxed c P g B)
    (m : GraphStrong P R g h l g' h') (hb : MovesBridges c P B l g' B') :
    (∀ᶠ i in l, DAG c P R (g' i) (h' i) (B' i)) ∧
      (∀ᶠ i in l, Boxed c P (g' i) (B' i)) ∧
      (Isolated c g B → ∀ᶠ i in l, Isolated c (g' i) (B' i)) := by
  have s : Samples l (fun u => Trial c P R g h B (g' u) (h' u) (B' u) ∧
      Ev (Boxed c P (g' u) (B' u))) :=
    ((sample_strong m).and (sample_bridges hb)).mono fun _ h => matched_trial h.1 d b h.2
  exact ⟨Samples.event (s.mono fun _ r => r.1.persist),
    Samples.event (s.mono fun _ r => r.2),
    fun h => Samples.event (s.mono fun _ r => r.1.isolation h)⟩

theorem move_strong {g' h' src' sink' p'} (d : MarkedGeo c P R g h src sink p)
    (b : Boxed c P g p.bridge)
    (m : GraphStrong P R g h l g' h')
    (poles : MovesPoles P src sink l g' h' src' sink')
    (marks : MovesMarks c P p l g' p') :
    GeoContinues c P R g h p l g' h' src' sink' p' ∧
      (ClearCrossing c P g h p → ∀ᶠ i in l, ClearCrossing c P (g' i) (h' i) (p' i)) := by
  have s : Samples l (fun u =>
      GeoContinues c P R g h p uf (g' ∘ @u) (h' ∘ @u) (src' ∘ @u) (sink' ∘ @u) (p' ∘ @u) ∧
      (ClearCrossing c P g h p → Ev (ClearCrossing c P (g' u) (h' u) (p' u)))) :=
    ((sample_strong m).and ((sample_poles poles).and (sample_marks marks))).mono fun _ h =>
      let r := move_high d b (h.1.neighbor d.dag.setup) h.2.1 h.2.2 (high h.1 d.dag)
      ⟨r.1, fun hc => r.2 hc (logic h.1 d)⟩
  exact ⟨Samples.geo (s.mono fun _ r => r.1),
    fun hc => Samples.event (s.mono fun _ r => r.2 hc)⟩

theorem makeGraphPersistenceAPI : GraphPersistenceAPI where
  through n _ _ _ _ _ _ := Neighbor.limit n
  approaches n _ _ _ _ := Neighbor.approach n
  source n _ _ _ _ hp hm _ := (Compass.mk n hp hm).align
  cells n _ _ _ _ := Neighbor.cells n
  high n d b hx h _ hr ht :=
    let cells := Neighbor.match_high n d b hx h hr ht
    ⟨cells.test n, cells⟩
  trial := trial
  trial_strong d b m h := (matched_trial m d b h).1
  persist d := Trial.persist d
  isolation d := Trial.isolation d
  past d _ _ _ _ ht he hs _ := Trial.past d ht he hs
  future d _ _ _ _ ht he hs _ := Trial.future d ht he hs
  connector d _ _ _ _ ht he hs _ _ := Trial.connector d ht he hs
  bundle d _ _ _ _ ht he hs _ _ := Trial.bundle d ht he hs
  move d b n p m t := (ink d b n p m t).moves
  move_high := move_high
  strong := strong
  move_strong := move_strong
  boxed h := (calibration h).1
  rayMarks h := (calibration h).2.1
  protected_gap d _ := protected_gap d
  rep hc hv _ _ := rep hc hv
  visible hc d hm _ hi _ _ := (clear hc d hm hi).visible
  late_visible hc d hm _ hi _ := (clear hc d hm hi).late

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.Graf.makeGraphPersistenceAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Graf
