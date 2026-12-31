module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark.Motion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark.Frames

/-!
# Locality of readings and changes of realization

See Hb3, Hb6. Completes the proofs of the
two contracts in `MarkAPI`.

* Locality (including privacy under quiet perturbations).
* Change of realization; intrinsic readings and spin.
* Recovery/persistence and building mark kits.
* Repetition and locality of marking.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark

set_option autoImplicit false

noncomputable section
section
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Matrix Code
open scoped Topology
open scoped ContDiff Matrix.Norms.Elementwise
open Bichar hiding Phase

set_option genSizeOf false
set_option genInjectivity false
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix
open MarkKit

variable {k : MarkKit} {j : Job} {U : Set (V 4)} {m : ℕ} {g g' : Met}
  {z z' : Knob → ℝ} {u u' : Node → ℝ} {p : Program}

/-! ## Literal independence -/

lemma aux (k : MarkKit) (j : Job) (g u) {z z'}
    (hz : ∀ i : Knob, ¬ i.localChart → z i = z' i) :
    k.scan j g z u = k.scan j g z' u ∧
      k.sample j g z' u = {k.sample j g z u with z := z'} ∧
      k.linkSpin j g z' u = k.linkSpin j g z u := by
  have hlt e := hz (.linkTime e) id
  have hlp e i := hz (.linkPos e i) id
  have hgt a := hz (.gateTime a) id
  have hgp a i := hz (.gatePos a i) id
  have hspeed n := hz (.speed n) id
  have hoff n b := hz (.offset n b) id
  have hf : rawFrame z = rawFrame z' := by ext; exact hz _ id
  have hi : rawInit z = rawInit z' := funext fun _ => funext fun _ => hz _ id
  have hl : linkEvent z = linkEvent z' := by funext; simp only [linkEvent, hlt, hlp]
  have hg e : gateAt g z e = gateAt g z' e := by
    funext; simp only [gateAt, logicEvent, hgt, hgp]
  have he e : eventAt g z e = eventAt g z' e := by
    funext w; cases w <;> simp only [eventAt, hg, hl]
  have hop : opening z u = opening z' u := by funext; simp only [opening, hoff]
  have hw : withClock j.P z = withClock j.P z' := by
    funext; simp only [withClock, hspeed, hoff]
  have hs : k.scan j g z u = k.scan j g z' u := by simp only [scan, he, hop]
  have hv e : writePhase j g z e = writePhase j g z' e := by
    funext; simp only [writePhase, hg, hf]
  have hscale e : gateScale g z e = gateScale g z' e := by
    funext; simp only [gateScale, hg, hf]
  have hframe e : gateFrame g z e = gateFrame g z' e := by
    funext
    simp only [gateFrame, hg, hf, hgt, redScreen, seedScreen, hz .initTime id, hi]
  refine ⟨hs, ?_, ?_⟩
  · simp only [sample, Readout.sample, hs, hw, hv, hscale, hframe, hg]
  · funext; simp only [linkSpin, Readout.linkSpin, hs, hl]

/-! ## Acceptance/locality with fixed footprint -/

lemma Same.agrees {s s' : Sample} (h : Same s s' j)
    (hg : ∀ w ∈ j.c.cords, s.g =ᶠ[𝓝 (s.event w)] s'.g)
    (hu : ∀ x ∈ j.c.sockets, SameAt s s' x) :
    s.Agrees s' j :=
  ⟨h.knob, h.rate, h.gate, h.scale, h.frame, hg, hu, h.v⟩

section
variable [Frame.ReadingAPI]

lemma Overlay.same {j'} {r r' : Readout}
    (h : Overlay j j' g g' r.source r'.source z z')
    (hr : ∀ n ∈ j.c.nodes, (r.sample j g z).rate n = (r'.sample j' g' z').rate n) :
    Same (r.sample j g z) (r'.sample j' g' z') j where
  knob := h.knob
  gate _ := h.gate
  rate := hr
  scale _ := h.scale
  frame _ := h.frame
  g _ ha := h.at_gate (at_logic ha)
  v ht _ := h.write ht

lemma kit_same {j'} (h : Overlay j j' g g' (k.source j g) (k.source j' g') z z')
    (hr : ∀ n ∈ j.c.nodes, (k.sample j g z u).rate n = (k.sample j' g' z' u').rate n) :
    Same (k.sample j g z u) (k.sample j' g' z' u') j :=
  Overlay.same h hr

variable [CellAPI]

lemma restrict
    (hw : k.Works j m) (ha : k.Accepts j U g z u)
    (hz : EqOn z z' ↑j.keys) (hu : EqOn u u' ↑j.c.nodes)
    (ht : Twins j j g g' (k.source j g) (k.source j g'))
    (hs : Frame.Safe j.P g' k.seed (k.source j g') (interior U))
    (hg : ∀ y ∈ interior U, g =ᶠ[𝓝 y] g') :
    k.Accepts j U g' z' u' ∧ k.Matches j g g' z z' u u' := by
  have hp := prep hw ha
  have H : Overlay j j g g' (k.source j g) (k.source j g') z z' :=
    ⟨ht, fun _ h _ => hz h, fun _ h => hg _ (hp.logic_mem h)⟩
  have hb n hn := (hw.setting n hn).localized (hp.bridges.pass n hn)
    (fun _ hy => hg _ (hp.bridges.keep n hn hy))
  have cell n hn := (hb n hn).2
  have off n (hn : n ∈ j.c.nodes) s := hz (show Knob.offset n s ∈ j.keys from ak_offset hn _)
  have op n (hn : n ∈ j.c.nodes) : opening z u n = opening z' u' n := by
    simp only [opening, off n hn, hu hn]
  have comp x (hx : x ∈ j.c.sockets) :
      ReaderCompare (k.reader x) (k.socketCell j g x) j.P g x.side (center k j g z x.cord)
        (interior U) (k.socketCell j g' x) g' (center k j g' z' x.cord) :=
    reader_compare (hp.valid hx) (hp.reader x hx) (hp.within x hx)
      (cell _ (hp.node hx)) (H.event (cord hx)) hg
  have pp : Prep k j U g' z' u' := {
    works := hp.works
    bridges := ⟨fun n hn => (hb n hn).1, hp.bridges.keep⟩
    safe := hs
    red := ht.present'
    frames := H.ok hp.frames
    speed n hn := by rw [← H.knob.speed hn]; exact hp.speed n hn
    range n hn := by
      simpa only [InRange, hu hn, op n hn, off n hn] using hp.range n hn
    reader x hx := (comp x hx).pass
    within x hx := (comp x hx).within }
  have hsamp : (k.sample j g z u).Agrees (k.sample j g' z' u') j := by
    refine (kit_same H ?_).agrees (fun _ h => hg _ (hp.event_mem h)) ?_
    · intro n hn
      exact congrArg (fun c : Cell => c.chart.exponent / j.P) (cell n hn)
    · intro x hx
      unfold SameAt; rw [event_center]
      simp only [sample, scan, Readout.sample, op _ (hp.node hx)]
      filter_upwards [(comp x hx).phase (opening z' u' (x.bridge j.c))] with y hy
      rw [hy]; simp only [withClock, off _ (hp.node hx), H.knob.speed (hp.node hx)]
  refine ⟨pp.accepts (agrees_margins hsamp ha.valid.margins), {
    sample := hsamp
    cell := cell
    detune n hn := by rw [detune, detune, cell n hn]
    source := ht.source
    red := ht.red
    address x hx := (comp x hx).address
    direction x hx := (comp x hx).direction
    linkSpin := ?_
    eval hv _ h := agrees_eval hsamp hv h }⟩
  intro e he
  have sc x hx : (k.scan j g z u).screen j g x = (k.scan j g' z' u').screen j g' x :=
    (comp x hx).screen
  have me : linkEvent z e ∈ interior U :=
    hp.center_mem (j.c.link_mem_cords.mpr he)
  unfold linkSpin Readout.linkSpin
  rw [(hg _ me).self_of_nhds, H.knob.link he, sc _ (link_socket he _), sc _ (link_socket he _)]

lemma inactive {j : Job} {k : MarkKit} {m U g z z' u u'}
    (hw : k.Works j m) (ha : k.Accepts j U g z u)
    (hz : EqOn z z' ↑j.keys) (hu : EqOn u u' ↑j.c.nodes) :
    k.Accepts j U g z' u' ∧ k.Matches j g g z z' u u' :=
  restrict hw ha hz hu (.refl (prep hw ha).red) ha.safe (fun _ _ => .rfl)

variable [Frame.IntrinsicAPI]

lemma localized {j : Job} {k : MarkKit} {m U g g' z u}
    (hw : k.Works j m) (ha : k.Accepts j U g z u)
    (hr : j.tier = .top → Frame.RayReg j.P g (k.source j g) j.loss)
    (hp : Function.Periodic g' (tx j.P 0)) (hg : EqOn g g' (interior U)) :
    k.Accepts j U g' z u ∧ k.Matches j g g' z z u u := by
  have he y (hy : y ∈ interior U) : g =ᶠ[𝓝 y] g' :=
    (isOpen_interior.eventually_mem hy).mono fun _ h => hg h
  have red := (prep hw ha).red
  obtain ⟨hit, heq, -⟩ := (ha.safe.hit red).congr hp he
  exact restrict hw ha (eqOn_refl ..) (eqOn_refl ..)
    (.agree heq.symm red hr hp (fun t ht => he _ (ha.safe.through.mem t (Icc_subset_uIcc ht))))
    hit.safe he

end

lemma mount_congr {j : Job} {k : MarkKit} {m U g g' z z' p}
    (_hw : k.Works j m) (ha : k.Mounted j U g z p)
    (ha' : k.Accepts j U g' z' 0) (he : k.Matches j g g' z z' 0 0) :
    k.Mounted j U g' z' p where
  accepts := ha'
  calibrated := ⟨ha'.valid,
    fun n hn => (he.detune n hn).symm.trans (ha.calibrated.zero n hn),
    fun r hr => (he.eval (eqOn_refl ..) hr).symm.trans (ha.calibrated.rows r hr)⟩
  represents := {
    compatible := (same he.sample).knob.symm.trans ha.represents.compatible
    source := he.source.symm.trans ha.represents.source
    ray x hx := (he.direction x hx).symm.trans (ha.represents.ray x hx)
    bridge n hn := by
      change ((k.setting n).cell g').dir 0 = _
      rw [← he.cell n hn]; exact ha.represents.bridge n hn }

/-! ## Quiet perturbations -/

lemma time_mem (ho : Ordered j z) {w} (hw : w ∈ j.c.cords) :
    cordTime z w ∈ Ioo 0 j.P := by
  cases w with
  | arm => exact ho.gates _ (at_arm (j.c.arm_mem_cords.mp hw))
  | link => exact ho.links _ (j.c.link_mem_cords.mp hw)

lemma seam_after (hw : k.Works j m) (ha : k.Accepts j U g z u)
    {x} (hx : x ∈ j.c.sockets) :
    0 ≤ signed x.side ((k.reader x).i * j.P - center k j g z x.cord 0) := by
  have ht : center k j g z x.cord 0 ∈ Ioo 0 j.P := by
    rw [← event_center (u := u), sample, event_time]
    exact time_mem ha.valid.margins.ordered (cord hx)
  have hdp : j.P ≤ (k.depth : ℝ) * j.P :=
    le_mul_of_one_le_left hw.job.1.le (by exact_mod_cast le_trans (by decide) hw.depth)
  rw [hw.seam x hx]
  cases x.side
  · simpa [signed, seam] using ht.2.le.trans hdp
  · simp [signed, seam]; exact add_nonneg ht.1.le (hw.job.1.le.trans hdp)

structure QuietBridge (c c' : Cell) (P : ℝ) (g g' : Met) : Prop where
  pinned : c'.Pinned P g'
  dir : c.dir 0 = c'.dir 0
  rate : c.chart.exponent = c'.chart.exponent
  through : Through g {z | g =ᶠ[𝓝 z] g'} 0 (c.dir 0) P

lemma uses {W} {r : Row} (h : r.shielded W) : Uses W r := by cases r <;> exact h

section

variable [CellAPI] [BridgeAPI]

lemma quietBridge {ι : Type} {j : Job} {k : MarkKit} {m U} {l : Filter ι}
    {g : ι → Met} {g₀ z p}
    (hw : k.Works j m) (hm : k.Mounted j U g₀ z p)
    (hg : TendsMetric j j.loss (interior U) l g g₀)
    (hq : ∀ᶠ i in l, ∀ n ∈ j.c.nodes, ∀ t ∈ Icc 0 j.P,
      g₀ =ᶠ[𝓝 (p.bridgePoint g₀ n t)] g i) :
    ∀ᶠ i in l, ∀ n ∈ j.c.nodes,
      QuietBridge ((k.setting n).cell g₀) ((k.setting n).cell (g i)) j.P g₀ (g i) := by
  have HD : Drift k j U l g g₀ (fun _ => z) z p :=
    ⟨hw.of_le (Nat.zero_le _), hm, hg, fun _ _ => tendsto_const_nhds⟩
  rw [eventually_all_finset]
  intro n hn
  have br := (HD.valid₀ hn).bridge (hm.calibrated.zero n hn)
  filter_upwards [HD.pin hn tendsto_const_nhds, HD.valid hn, hg.eventuallyPeriodic, hq]
    with i hpin hv hp hquiet
  have hth : Through g₀ {z | g₀ =ᶠ[𝓝 z] g i} 0 (((k.setting n).cell g₀).dir 0) j.P := by
    refine ⟨br.lives, fun t ht => ?_⟩
    rw [uIcc_of_le hw.job.1.le] at ht
    rw [HD.bridge₀ hn]
    exact hquiet _ hn _ ht
  have br' := br.congr hth
  rw [← HD.bridge₀ hn] at hpin
  obtain ⟨hz,he⟩ := hpin br'.unit br'.fixed
  refine ⟨⟨hv,hz,hp⟩, he.symm, br'.exponent ?_, hth⟩
  rw [← he]; exact hv.bridge hz

variable [TransferAPI] [TailAPI]
  [Frame.ReadingAPI] [Frame.ZoomAPI] [Frame.IntrinsicAPI] [FramesAPI]

lemma privacy {ι : Type} {j : Job} {k : MarkKit} {m U} {l : Filter ι}
    {g : ι → Met} {g₀ z p W}
    (hw : k.Works j m) (hm : k.Mounted j U g₀ z p)
    (hg : TendsMetric j j.loss (interior U) l g g₀)
    (hq : ∀ᶠ i in l, Quiet j p W g₀ (g i)) :
    ∀ᶠ i in l, k.Private j W g₀ (g i) z := by
  have HD : Drift k j U l g g₀ (fun _ => z) z p :=
    ⟨hw.of_le (Nat.zero_le _), hm, hg, fun _ _ => tendsto_const_nhds⟩
  have Esrc : k.source j g₀ = p.source := hm.represents.source
  have hov : ∀ᶠ i in l,
      Overlay j j g₀ (g i) (k.source j g₀) (k.source j (g i)) z z := by
    rw [Esrc]
    have reg : Frame.RayReg j.P g₀ p.source j.loss := by
      rw [← Esrc]
      exact fun t ht =>
        (hg.tends _ (hm.accepts.safe.through.mem t (Icc_subset_uIcc ht))).contDiffAt
    filter_upwards [HD.capture_source tendsto_const_nhds, hg.eventuallyPeriodic, hq]
      with i hc hp hquiet
    have t := Twins.agree rfl HD.cert.red (fun _ => reg) hp hquiet.red
    rw [hc t.present'.fixed]
    exact ⟨t, fun _ _ _ => rfl,
      fun _ ha => HD.cert.knob.logic ha ▸ hquiet.logic _ ha⟩
  have hb := quietBridge hw hm hg (hq.mono fun _ h => h.bridges)
  have hs : ∀ᶠ i in l, ∀ x ∈ j.c.sockets, x ∈ W →
      SameAt (k.sample j g₀ z 0) (k.sample j (g i) z 0) x := by
    rw [eventually_all_finset]
    intro x hx
    refine eventually_all.mpr fun hxW => ?_
    have hn := HD.cert.node hx
    have hraw : ∀ᶠ i in l,
        (k.reader x).phase (k.socketCell j g₀ x) j.P g₀ x.side 0
          =ᶠ[𝓝 (center k j g₀ z x.cord)] (k.reader x).phase (k.socketCell j (g i) x) j.P (g i) x.side 0 :=
      reader_privacy (HD.cert.pinned hx) (hm.accepts.reader x hx)
        (seam_after hw hm.accepts hx) (HD.cell hn) (by
          filter_upwards [hb, hov, HD.accepts, hq] with i b o a q
          have ev : center k j g₀ z x.cord = center k j (g i) z x.cord := o.event (cord hx)
          exact ⟨(b _ hn).pinned, ev ▸ a.reader x hx, (b _ hn).dir,
            rfl, rfl, (b _ hn).through, (HD.cert.half hx).mpr
              (half_of (mounted hw hm) hx (q.socket x hx hxW))⟩)
    filter_upwards [hraw] with i hi
    unfold SameAt; rw [event_center]
    simp only [sample, Readout.sample, scan, opening_zero, Pi.zero_apply]
    filter_upwards [hi] with y hy
    rw [hy]
  filter_upwards [hov, hb, hs] with i o b s
  have sameData : Same (k.sample j g₀ z 0) (k.sample j (g i) z 0) j :=
    kit_same o (fun n hn => congrArg (· / j.P) (b n hn).rate)
  exact {
    detune n hn := (b n hn).pinned.zero
    bridge n hn := (b n hn).dir.symm
    rate n hn := (sameData.rate n hn).symm
    source := o.source.symm
    red := o.red.symm
    gate _ ha := (o.gate ha).symm
    frame _ ha := (o.frame ha).symm
    v ht _ ha := (o.write ht ha).symm
    U x hx hxW := Filter.EventuallyEq.symm (s x hx hxW)
    eval _ hr h := (sameData.eval s (eqOn_refl ..) hr (uses h)).symm }

end

/-! ## Changing realization

Take a program. Suppose we have its original realization and a new
preparation. Both have the program rays, but may be read with different
cells, wings, seam depths and even echo period. Both have vanishing
detuning. Assume the offsets have been adjusted by centering one reading
on each side of each bridge (among socket readings there, if any).

Then all active sample data agree between the two (except the offsets
themselves). In particular if the new preparation is in the form of
a mark kit it mounts the program too.

This is `Overprint.agrees`. It is where intrinsic slot transfer
(Hb3.3) pays off: the phase reading is determined as a germ.

On spins (Hb6.4): even though screens are not determined between
realizations, on each bridge side *with a common seam convention*
they have one rotational ambiguity across sockets. Here we use
that the readings being compared occur at equal phase values.
As a result, separation of spins between links joining the same
bridges is well-defined.
-/

/-- Job with another echo period. -/
def stretch (j : Job) (P : ℝ) := {j with P}

def Multiple (j : Job) (P : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ P = n * j.P

variable {r r' : Readout} {n : Node} {s : End} {x : Socket} {P : ℝ}

lemma multiple_self (j : Job) : Multiple j j.P :=
  ⟨1, Nat.one_pos, by simp⟩

lemma Multiple.le (h : Multiple j P) (hj : j.Good) : j.P ≤ P := by
  obtain ⟨k,hk,rfl⟩ := h
  exact le_mul_of_one_le_left hj.1.le (by exact_mod_cast hk)

lemma Multiple.good (h : Multiple j P) (hj : j.Good) : (stretch j P).Good :=
  ⟨lt_of_lt_of_le hj.1 (h.le hj), hj.2⟩

lemma Multiple.margins (h : Multiple j P) (hj : j.Good) {q : Sample} (m : q.Margins j) :
    q.Margins (stretch j P) :=
  ⟨m.speed,{
    gates _ ha := Ioo_subset_Ioo le_rfl (h.le hj) (m.ordered.gates _ ha)
    links _ he := Ioo_subset_Ioo le_rfl (h.le hj) (m.ordered.links _ he)
    ordered := m.ordered.ordered
    unique := m.ordered.unique
    apart := m.ordered.apart }, m.link,m.fold⟩

lemma rate_eq [BridgeAPI] {P P' : ℝ} {c c' : Cell}
    (hc : c.Pinned P g) (hc' : c'.Pinned P' g) (he : c.dir 0 = c'.dir 0)
    {n : ℕ} (hn : 0 < n) (hp : P' = n * P) :
    c.chart.exponent / P = c'.chart.exponent / P' := by
  subst P'
  have h := (hc.valid.bridge hc.zero).multiple hc.per hn
  rw [he] at h
  rw [Chart.exponent, Chart.exponent, ← h.exponent (hc'.valid.bridge hc'.zero),
    exponent_pow, mul_div_mul_left _ _ (by exact_mod_cast hn.ne')]

structure OnSide (c : Circuit) (n : Node) (s : End) (x : Socket) : Prop where
  mem : x ∈ c.sockets
  node : x.bridge c = n
  side : x.side = s

def Socked (c : Circuit) (n : Node) (s : End) : Prop :=
  ∃ x, OnSide c n s x

lemma socked {c : Circuit} (hx : x ∈ c.sockets) : Socked c (x.bridge c) x.side :=
  ⟨x,hx,rfl,rfl⟩

def Socked.one {c} (h : Socked c n s) := h.choose

lemma Socked.spec {c} (h : Socked c n s) : OnSide c n s h.one := h.choose_spec

lemma Socked.node {c : Circuit} (h : Socked c n s) (ho : c.Valid) : n ∈ c.nodes :=
  h.spec.node ▸ ho.socket_bridge h.spec.mem

/-- Center the clock on this socket. -/
def Centered (r : Readout) (j : Job) (z : Knob → ℝ) (p : Program) (x : Socket) : Prop :=
  r.raw x (p.event x.cord) + j.P * z (.offset (x.bridge j.c) x.side) = 0

lemma Cert.centered (h : Cert r j g z p) (hx : x ∈ j.c.sockets) : Centered r j z p x := by
  have he := socket_zero h.job h.cal.rows hx
  rw [h.event (cord hx)] at he
  exact (mul_eq_zero.mp he).resolve_left (h.basic.speed _ (h.node hx)).ne'

lemma Cert.label (h : Cert r j g z p) (hx : x ∈ j.c.sockets) :
    (r.address x).value (r.socketCell j x) j.P x.side 0 =
      -(j.P * z (.offset (x.bridge j.c) x.side)) := by
  have he : r.raw x ((r.address x).event (r.socketCell j x) j.P g x.side) = _ :=
    (h.reads hx).agree.self_of_nhds
  rw [h.at_event hx] at he
  exact he.symm.trans (eq_neg_of_add_eq_zero_left (h.centered hx))

/-- Pending checking calibration; one socket centered per side. -/
structure Print (r : Readout) (j : Job) (g : Met) (z : Knob → ℝ) (p : Program) : Prop where
  basic : r.Basic j g z 0
  rep : r.Represents j g z p
  zero : ∀ n ∈ j.c.nodes, (r.cell n).chart.d = 0
  anchor : ∀ {n s} (h : Socked j.c n s), Centered r j z p h.one

lemma Cert.toPrint (h : Cert r j g z p) : Print r j g z p :=
  ⟨h.basic,h.rep,h.cal.zero,fun hh => h.centered hh.spec.mem⟩

lemma Print.pinned (h : Print r j g z p) (hn : n ∈ j.c.nodes) :
    (r.cell n).Pinned j.P g :=
  ⟨h.basic.cell n hn,h.zero n hn,h.basic.periodic⟩

lemma Print.reads (h : Print r j g z p) (hx : x ∈ j.c.sockets) :
    (r.address x).Reads (r.socketCell j x) j.P g x.side 0 (r.raw x) := by
  simpa only [opening_zero, Pi.zero_apply] using h.basic.reads x hx

structure Overprint (r r' : Readout) (j : Job) (P : ℝ) (g : Met)
    (z z' : Knob → ℝ) (p : Program) : Prop where
  multiple : Multiple j P
  left : Cert r j g z p
  right : Print r' (stretch j P) g z' p

namespace Overprint

local notation "j'" => stretch j P

variable (h : Overprint r r' j P g z z' p)
include h

lemma knob : KnobEq j z z' :=
  h.left.knob.trans (show KnobEq j z' p.knob from h.right.rep.compatible).symm

lemma dir (hn : n ∈ j.c.nodes) : (r.cell n).dir 0 = (r'.cell n).dir 0 :=
  (h.left.rep.bridge n hn).trans (h.right.rep.bridge n hn).symm

lemma rate [BridgeAPI] (hn : n ∈ j.c.nodes) :
    (r.sample j g z).rate n = (r'.sample j' g z').rate n :=
  let ⟨_,hk,hP⟩ := h.multiple
  rate_eq (h.left.cal.pinned hn) (h.right.pinned hn) (h.dir hn) hk hP

lemma transfer [TransferAPI] (hn : n ∈ j.c.nodes) :
    ∃ d, (r.cell n).Transfer j.P (r'.cell n) P g d :=
  let ⟨_,_,hP⟩ := h.multiple
  (h.left.cal.pinned hn).transfer (h.right.pinned hn) (h.dir hn) _ hP

lemma pair (hx : x ∈ j.c.sockets) :
    (r.address x).Match (r'.address x) x.side (r.socketCell j x) j.P g
      (r'.socketCell j x) P g :=
  ⟨(h.left.visible hx).valid, (h.right.reads hx).visible.valid,
    (h.left.time hx).trans (address_time_eq h.right.basic h.right.rep hx).symm,
    (h.left.ray hx).trans (h.right.rep.ray x hx).symm⟩

section
variable [CellAPI]

lemma raw {d} (hx : x ∈ j.c.sockets)
    (t : (r.socketCell j x).Transfer j.P (r'.socketCell j x) P g d) :
    r'.raw x =ᶠ[𝓝 (p.event x.cord)] fun y => r.raw x y + d := by
  have w : Checked r' j' g z' 0 := ⟨h.multiple.good h.left.job,h.right.basic⟩
  rw [← h.left.at_event hx, (h.pair hx).event]
  exact ((w.valid hx).facts.visible (h.right.reads hx).visible).equal (h.right.reads hx)
    ((t.agreement (h.pair hx)).reads.mp (h.left.reads hx))

lemma constant (hs : Socked j.c n s) {d}
    (t : (r.cell n).Transfer j.P (r'.cell n) P g d) :
    j.P * z (.offset n s) = d + P * z' (.offset n s) := by
  have e₁ := h.left.centered hs.spec.mem
  have e₂ := h.right.anchor hs
  change r'.raw hs.one (p.event hs.one.cord) + P * z' (.offset (hs.one.bridge j.c) hs.one.side) = 0 at e₂
  have tr : (r.socketCell j hs.one).Transfer j.P (r'.socketCell j hs.one) P g d := by
    rw [Readout.socketCell, Readout.socketCell, hs.spec.node]; exact t
  rw [(h.raw hs.spec.mem tr).self_of_nhds, hs.spec.node, hs.spec.side] at e₂
  rw [Centered, hs.spec.node, hs.spec.side] at e₁
  linear_combination e₁ - e₂

variable [TransferAPI]

lemma phase (hx : x ∈ j.c.sockets) :
    SameAt (r.sample j g z) (r'.sample j' g z') x := by
  have hn := h.left.node hx
  obtain ⟨d,t⟩ := h.transfer hn
  rw [SameAt, h.left.event (cord hx)]
  filter_upwards [h.raw hx t] with y hy
  change withClock j.P z _ _ _ = withClock P z' (x.bridge j.c) x.side _
  rw [hy, withClock, withClock, h.constant (socked hx) t, h.knob.speed hn, add_assoc]

variable [Frame.ReadingAPI] [BridgeAPI]

lemma agrees (ht : Twins j j' g g p.source p.source) :
    (r.sample j g z).Agrees (r'.sample j' g z') j := by
  have ho : Overlay j j' g g r.source r'.source z z' := by
    rw [h.left.rep.source, h.right.rep.source]
    exact ⟨ht,h.knob,fun _ _ => .rfl⟩
  exact (ho.same (fun _ => h.rate)).agrees (fun _ _ => .rfl) (fun _ => h.phase)

lemma cert (ht : Twins j j' g g p.source p.source) :
    Cert r' j' g z' p := by
  have e := h.agrees ht
  have m := h.multiple.margins h.left.job (agrees_margins e h.left.cal.margins)
  exact ⟨h.multiple.good h.left.job,
    ⟨h.right.basic.valid m, h.right.zero, fun _ hr =>
      (agrees_eval e (eqOn_refl ..) hr).symm.trans (h.left.cal.rows _ hr)⟩,
    h.right.rep⟩

end

section
variable [TransferAPI]
    (hc : r.Coherent j) (hs : r.Spinning j g) (hc' : r'.Coherent (stretch j P)) (hs' : r'.Spinning (stretch j P) g)
include hc hs hc' hs'

lemma spin (hx : x ∈ j.c.sockets) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      ∀ y ∈ j.c.sockets, y.bridge j.c = x.bridge j.c → y.side = x.side →
        r'.screen j' g y = Spin.rot (r.screen j g y) u := by
  have hn := h.left.node hx
  obtain ⟨d,t⟩ := h.transfer hn
  obtain ⟨u,hu,hr⟩ := t.spin (hs _ hn) (hs' _ hn) x.side (r.address x).i (r'.address x).i
    (-(j.P * z (.offset (x.bridge j.c) x.side)))
  refine ⟨u,hu,fun y hy en es => ?_⟩
  have ei := hc _ hy _ hx en es
  have ei' := hc' _ hy _ hx en es
  rw [← en, ← es] at hr
  exact hr _ _ ei ei' (h.pair hy) (h.left.label hy)

variable [CellAPI] [Frame.ReadingAPI] [FramesAPI]

lemma separated (hsep : SpinsSeparated j.c (r.linkSpin j g z)) :
    SpinsSeparated j.c (r'.linkSpin j' g z') := by
  intro e he f hf hne hsrc hdst heq
  obtain ⟨u,hu,hu'⟩ := h.spin hc hs hc' hs' (link_socket he .stable)
  obtain ⟨v,hv,hv'⟩ := h.spin hc hs hc' hs' (link_socket he .unstable)
  have fac i (hi : i ∈ j.c.links) (hs : i.src = e.src) (hd : i.dst = e.dst) :
      u * r'.linkSpin j' g z' i = r.linkSpin j g z i * v := by
    have hp b : Spin.Pos (g (linkEvent z i)) (p.ray (.link i)).2 (r.screen j g (.link i b)) := by
      have pos := h.left.checked.geometry.screen_pos _ (link_socket hi b)
      rw [h.left.rep.ray _ (link_socket hi b)] at pos
      exact pos
    rw [Readout.linkSpin, Readout.linkSpin,
      hu' _ (link_socket hi .stable) hd rfl, hv' _ (link_socket hi .unstable) hs rfl,
      ← h.knob.link hi]
    have e₁ := hp .stable
    have e₂ := hp .unstable
    nth_rw 1 [← e₁.ratio_rot u]
    rw [e₁.ratio_trans (e₁.rotate hu), ← e₁.ratio_trans e₂, e₂.ratio_rot]
  apply hsep e he f hf hne hsrc hdst
  have hv0 : v ≠ 0 := by rw [← norm_ne_zero_iff, hv]; exact one_ne_zero
  apply mul_right_cancel₀ (pow_ne_zero 4 hv0)
  rw [← mul_pow, ← mul_pow, ← fac e he rfl rfl, ← fac f hf hsrc.symm hdst.symm,
    mul_pow, mul_pow, heq]

end
end Overprint

lemma Twins.of_cert [Frame.ReadingAPI] (h : Cert r j g z p) :
    Twins j j g g p.source p.source :=
  .refl h.red

section
variable [CellAPI] [Frame.ReadingAPI] [TransferAPI]

section
variable [BridgeAPI]

lemma intrinsic {j : Job} {r r' : Readout} {g z z' p}
    (hj : j.Good)
    (hc : r.Calibrated j g z) (hp : r.Represents j g z p)
    (hc' : r'.Calibrated j g z') (hp' : r'.Represents j g z' p) :
    (r.sample j g z).Agrees (r'.sample j g z') j :=
  let c : Cert r j g z p := ⟨hj,hc,hp⟩
  let c' : Cert r' j g z' p := ⟨hj,hc',hp'⟩
  Overprint.agrees ⟨multiple_self j,c,c'.toPrint⟩ (.of_cert c)
end

variable [FramesAPI]

lemma spin_iff {j : Job} {r : Readout} {g z p} (hj : j.Good)
    (hc : r.Calibrated j g z) (hp : r.Represents j g z p)
    (hk : r.Coherent j) (hs : r.Spinning j g) :
    SpinOK j g p ↔ SpinsSeparated j.c (r.linkSpin j g z) := by
  refine ⟨?_, fun h => ⟨_,_,hc,hp,hk,hs,h⟩⟩
  rintro ⟨z',r',hc',hp',hk',hs',he⟩
  exact Overprint.separated
    ⟨multiple_self j,⟨hj,hc',hp'⟩,(Cert.mk hj hc hp).toPrint⟩ hk' hs' hk hs he

lemma spin_mount (hw : k.Works j m) (hm : k.Mounted j U g z p) :
    SpinOK j g p ↔ SpinsSeparated j.c (k.linkSpin j g z 0) :=
  spin_iff hw.job hm.calibrated hm.represents (hw.coherent _ _ _) (hm.accepts.spinning hw)

variable [TailAPI]

lemma tail {ι : Type} {j : Job} {k : MarkKit} {m U} {l : Filter ι}
    {g : ι → Met} {g₀ z z₀ p p₀}
    (hw : k.Works j m) (hm : k.Mounted j U g₀ z₀ p₀)
    (hg : TendsMetric j j.loss (interior U) l g g₀)
    (hz : TendsKnobs j l z z₀)
    (hi : ∀ᶠ i in l, k.Mounted j U (g i) (z i) (p i)) :
    ProgramBundle j l g p p₀ ∧
      (SpinOK j g₀ p₀ → ∀ᶠ i in l, SpinOK j (g i) (p i)) := by
  have HD : Drift k j U l g g₀ z z₀ p₀ := ⟨hw.of_le (Nat.zero_le _),hm,hg,hz⟩
  exact ⟨HD.bundle hi, fun hs =>
    (hi.and (HD.separated ((spin_mount hw hm).mp hs))).mono fun _ h =>
      (spin_mount hw h.1).mpr h.2⟩

end

/-! ### Loading a kit

Put offsets at their required values: for one socket per used side,
the corresponding optical phase vanishes at its program event.

Then mounting is reduced to aiming: the correct rays are read off by
the kit's procedures. We also need fixed conditions on the bridges
and footprint guards.
-/

open Classical in
/-- Overwrite one offset for each used bridge side. -/
def trim (c : Circuit) (z : Knob → ℝ) (f : Socket → ℝ) : Knob → ℝ
  | .offset n s => if h : Socked c n s then f h.one else z (.offset n s)
  | a => z a

lemma trim_offset {c} (h : Socked c n s) (z f) : trim c z f (.offset n s) = f h.one := by
  rw [trim, dite_eq_left h]

/-- Case split: each key is either a trimmed socket or unchanged. -/
lemma trim_cases (c : Circuit) (a : Knob) :
    (∃ n s, Socked c n s ∧ a = .offset n s) ∨
    (∀ z f, trim c z f a = z a) := by
  cases a with
  | offset n s =>
    by_cases h : Socked c n s
    · exact Or.inl ⟨_,_,h,rfl⟩
    · exact Or.inr fun z f => by rw [trim, dite_eq_right h]
  | _ => exact Or.inr fun _ _ => rfl

lemma trim_nonoffset (c z f) {a : Knob} (ha : ¬ a.isOffset) : trim c z f a = z a := by
  rcases trim_cases c a with ⟨_,_,_,rfl⟩|h
  · exact (ha trivial).elim
  · exact h z f

def plain (k : MarkKit) (j : Job) (g : Met) (x : Socket) : V 4 → ℝ :=
  (k.reader x).phase (k.socketCell j g x) j.P g x.side 0

lemma scan_raw (k : MarkKit) (j g z) :
    (k.scan j g z 0).raw = plain k j g := by
  simp only [scan, opening_zero, Pi.zero_apply]; rfl

def load (k : MarkKit) (j : Job) (g : Met) (z : Knob → ℝ) (p : Program) : Knob → ℝ :=
  trim j.c z fun x => -plain k j g x (p.event x.cord) / j.P

lemma load_count (hw : k.Works j m) (hm : k.Mounted j U g z p)
    (hs : Socked j.c n s) :
    -plain k j g hs.one (p.event hs.one.cord) / j.P = z (.offset n s) := by
  have h := (cert hw hm).centered hs.spec.mem
  rw [Centered, scan_raw, hs.spec.node, hs.spec.side] at h
  exact (div_eq_iff hw.job.1.ne').mpr (by linear_combination -h)

lemma range_zero {w : Window} (hw : 0 < w.bound) : InRange z 0 n w := by
  simp [InRange, opening_zero, hw]

def pickDir (k : MarkKit) (j : Job) (g : Met) (x : Socket) (y : V 4) : Bichar.Phase :=
  (k.pick j g x y).direction (k.socketCell j g x) j.P g x.side

structure Aim (k : MarkKit) (j : Job) (U : Set (V 4)) (g : Met) (p : Program) : Prop where
  works : k.Works j 0
  bridges : k.Bridges j U g
  safe : Frame.Safe j.P g k.seed (k.source j g) (interior U)
  within : ∀ x ∈ j.c.sockets,
    (k.reader x).within (k.socketCell j g x) j.P g x.side (interior U)
  zero : ∀ n ∈ j.c.nodes, k.detune j g n = 0
  source : k.source j g = p.source
  bridge : ∀ n ∈ j.c.nodes, ((k.setting n).cell g).dir 0 = p.bridge n
  pass : ∀ x ∈ j.c.sockets, KitPass k j g x (p.event x.cord)
  ray : ∀ x ∈ j.c.sockets, pickDir k j g x (p.event x.cord) = p.ray x.cord

lemma Aim.load [CellAPI] [BridgeAPI] [TransferAPI] [Frame.ReadingAPI]
    (h : Aim k (stretch j P) U g p) (hP : Multiple j P)
    (hm : IsMarked j g p) (ht : Twins j (stretch j P) g g p.source p.source)
    (hz : KnobEq j z p.knob) :
    k.Mounted (stretch j P) U g (Mark.load k (stretch j P) g z p) p := by
  obtain ⟨z₀,r,c⟩ := exists_cert hm
  let z' := Mark.load k (stretch j P) g z p
  have hcomp : KnobEq j z' p.knob :=
    fun _ ha hn => (trim_nonoffset _ _ _ hn).trans (hz _ ha hn)
  have ho : Overlay j (stretch j P) g g r.source (k.source (stretch j P) g) z₀ z' := by
    rw [c.rep.source, h.source]
    exact ⟨ht, c.knob.trans hcomp.symm, fun _ _ => .rfl⟩
  have he {w} (hw : w ∈ j.c.cords) :
      center k (stretch j P) g z' w = p.event w := by
    rw [← c.event hw, sample_event]
    exact (ho.event hw).symm
  have hprep : Prep k (stretch j P) U g z' 0 := {
    works := h.works
    bridges := h.bridges
    safe := h.safe
    red := ho.present'
    frames := let f := ho.ok c.basic.frames; ⟨f.seed,f.logic,f.write⟩
    speed _ hn := (c.basic.speed _ hn).trans_eq (ho.knob.speed hn)
    range _ hn := range_zero (valid_cell h.works h.bridges hn).chart.bound
    reader _ hx := he (cord hx) ▸ h.pass _ hx
    within := h.within }
  have pnt : Print (k.scan (stretch j P) g z' 0) (stretch j P) g z' p := {
    basic := hprep.basic
    rep := ⟨hcomp,h.source,h.bridge,fun x hx => by
      change pickDir _ _ _ _ (center _ _ _ _ _) = _
      rw [he (cord hx)]
      exact h.ray x hx⟩
    zero := h.zero
    anchor hh := by
      rw [Centered, scan_raw, hh.spec.node, hh.spec.side]
      unfold z' Mark.load
      rw [trim_offset hh, mul_div_cancel₀ _ h.works.job.1.ne', add_neg_cancel] }
  have c' := Overprint.cert ⟨hP,c,pnt⟩ ht
  exact ⟨hprep.accepts c'.cal.margins,c'.cal,c'.rep⟩

/-! ## Recovery under convergence

The program rays in a converging family must be taken up by the
kit's procedures (using the uniform tail condition to capture the
wing). Then just readjust the slot offsets for loading.
-/

lemma center_mem_eq (hm : k.Mounted j U g z p) {w} (hw : w ∈ j.c.cords) :
    center k j g z w = p.event w :=
  (event_center k j g z 0 w).symm.trans (event hm.accepts.valid.basic hm.represents hw)

lemma seam_trip (hm : k.Mounted j U g z p) (hx : x ∈ j.c.sockets) :
    Through g (interior U) (p.time x.cord) (p.ray x.cord) ((k.reader x).i * j.P) := by
  rw [← hm.represents.ray _ hx,
    ← address_time_eq hm.accepts.valid.basic hm.represents hx]
  exact Through.p_rev (reader_within (hm.accepts.reader x hx) (hm.accepts.within x hx))

section
open SmoothBranching.Extensions
variable [Frame.ReadingAPI] [CellAPI] [BridgeAPI] [TailAPI] [TransferAPI]
  [Frame.ZoomAPI] [FramesAPI]

lemma recover {ι : Type} {j : Job} {k : MarkKit} {m U} {l : Filter ι}
    {g : ι → Met} {g₀ z₀ p p₀}
    (hw : k.Works j m) (hm : k.Mounted j U g₀ z₀ p₀)
    (hg : TendsMetric j j.loss (interior U) l g g₀)
    (hp : Tendsto p l (𝓝 p₀))
    (hi : ∀ᶠ i in l, IsMarked j (g i) (p i)) (hb : ProgramBundle j l g p p₀) :
    ∃ z, TendsKnobs j l z z₀ ∧ ∀ᶠ i in l, k.Mounted j U (g i) (z i) (p i) := by
  classical
  have HD : Drift k j U l g g₀ (fun _ => z₀) z₀ p₀ :=
    ⟨hw.of_le (Nat.zero_le _), hm, hg, fun _ _ => tendsto_const_nhds⟩
  obtain ⟨tknob,tbridge,tray,tsource⟩ := Program.tendsto_iff.mp hp
  have ev x (hx : x ∈ j.c.sockets) :
      Tendsto (fun i => (p i).event x.cord) l (𝓝 (center k j g₀ z₀ x.cord)) := by
    rw [center_mem_eq hm (cord hx)]
    exact ((continuous_fst.tx continuous_snd).tendsto _).comp
      ((tendsto_time hp _).prodMk_nhds (tray _).fst_nhds)
  have hbri : ∀ᶠ i in l, ∀ n ∈ j.c.nodes,
      k.detune j (g i) n = 0 ∧ ((k.setting n).cell (g i)).dir 0 = (p i).bridge n := by
    rw [eventually_all_finset]
    intro n hn
    filter_upwards [hi, HD.pin hn (tbridge n)] with i h hpin
    obtain ⟨_,_,b⟩ := h.bridge n hn
    exact hpin b.unit b.fixed
  have hs : ∀ᶠ i in l, ∀ x ∈ j.c.sockets,
      KitPass k j (g i) x ((p i).event x.cord) ∧
      pickDir k j (g i) x ((p i).event x.cord) = (p i).ray x.cord := by
    rw [eventually_all_finset]
    intro x hx
    have hpass : ∀ᶠ i in l, KitPass k j (g i) x ((p i).event x.cord) :=
      (tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds (ev x hx))).eventually
        (HD.motion.reader hx).pass
    have he : center k j g₀ z₀ x.cord 0 = p₀.time x.cord := by
      rw [center_mem_eq hm (cord hx)]; rfl
    have hr : pickDir k j g₀ x (center k j g₀ z₀ x.cord) = p₀.ray x.cord :=
      hm.represents.ray x hx
    have tt := tendsto_time hp x.cord
    obtain ⟨tl,ty⟩ := segment_move (hg.of_le (by have := j.loss_bound; omega))
      (seam_trip hm hx) tt (tray _)
    have hn := HD.cert.node hx
    rw [← he, ← hr] at ty
    rw [← he] at tt
    refine hpass.and (reader_captures (HD.cert.pinned hx) (hm.accepts.reader x hx) (HD.cell hn)
      (HD.cert.bridge hx ▸ hb x hx) tt tl ty ?_)
    filter_upwards [HD.valid hn, hbri, hpass, hi] with i hv hz hpass h
    exact ⟨⟨hv,(hz _ hn).1,h.periodic⟩, hpass,(paths h).ray _ (cord hx),rfl⟩
  let z (i : ι) (a : Knob) := if a.isOffset then z₀ a else (p i).knob a
  refine ⟨fun i => load k j (g i) (z i) (p i), ?_, ?_⟩
  · intro a ha
    unfold load
    rcases trim_cases j.c a with ⟨_,_,h,rfl⟩|h
    · simp only [trim_offset h]
      rw [← load_count hw hm h]
      apply Tendsto.div_const
      apply Tendsto.neg
      have hx := h.spec.mem
      rw [← center_mem_eq hm (cord hx)]
      simpa only [scan_raw] using
        (HD.motion.raw hx).tendsto_apply (tendsto_const_nhds.prodMk_nhds (ev _ hx))
    · simp only [h, z]
      split
      · exact tendsto_const_nhds
      · next hn => rw [hm.represents.compatible a ha hn]; exact tknob a
  · filter_upwards [HD.accepts, hi, hbri, HD.capture_source tsource, hs] with i ha h hb hc hs
    have ht := red_of_mark h
    have aim : Aim k j U (g i) (p i) :=
      ⟨HD.works, ha.bridges, ha.safe, ha.within, fun n hn => (hb n hn).1, hc ht.fixed,
        fun n hn => (hb n hn).2, fun x hx => (hs x hx).1, fun x hx => (hs x hx).2⟩
    exact Aim.load aim (multiple_self j) h (.refl ht) (fun _ _ hn => ite_eq_right hn)

end

/-! ## Building

Possibly going to a positive multiple of the period, fit bridge
settings and readers, using the late reading property. We can keep
everything close to the protected rays.
-/

lemma tests_open (j : Job) (n) : IsOpen (j.tests n) := by
  by_cases h : j.tier = .top
  · simpa [Job.tests,h] using Pinched.isOpen (j.d.rate n) j.d.gap j.P
  · simp [Job.tests,h]

section
variable [BridgeAPI]

lemma Multiple.bridge (h : Multiple j P) (hm : IsMarked j g p) (hn : n ∈ j.c.nodes) :
    ∃ b ∈ (stretch j P).tests n, AtBridge P g (p.bridge n) b := by
  obtain ⟨k,hk,rfl⟩ := h
  obtain ⟨b,hb,he⟩ := hm.bridge n hn
  exact ⟨_,fun ht => (hb ht).pow k hk, he.multiple hm.periodic hk⟩

end

def seamIndex (d : ℕ) : End → ℤ
  | .stable => d
  | .unstable => - (d : ℤ)

lemma seam_lim (s : End) : Tendsto (seamIndex · s) atTop s.towards := by
  cases s
  · exact tendsto_natCast_atTop_atTop
  · exact tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop

lemma seam_eq (k : MarkKit) (s) : k.seam s = seamIndex k.depth s := by cases s <;> rfl

/-! ### Choosing bridge settings -/

structure Fitted [Skill] (j : Job) (g : Met) (p : Program)
    (m : ℕ) (a : Aperture) (n : Node) (b : Setting) : Prop where
  works : b.Works (m + j.depth + 40) j.P
  spun : b.Spun j.P
  ready : Skill.ready b j.P
  tests : b.win.tests = j.tests n
  keep : b.keep ⊆ interior a.U ∩ a.keep n
  dirs : ∀ g', b.pass g' → ∀ u, ‖u‖ ≤ b.win.outer → (b.cell g').dir u ∈ a.dirs n
  pass : b.pass g
  dir : (b.cell g).dir 0 = p.bridge n
  zero : (b.cell g).chart.d = 0

variable {a : Aperture}

lemma fitting [Skill] [SkillAPI] (hr : MarkReg j.loss j.c g p) (ha : a.Open j g p)
    (hb : ∀ n ∈ j.c.nodes, ∃ b ∈ j.tests n, AtBridge j.P g (p.bridge n) b)
    (m : ℕ) :
    ∃ B : Node → Setting, ∀ n ∈ j.c.nodes, Fitted j g p m a n (B n) := by
  have h n (hn : n ∈ j.c.nodes) : ∃ b, Fitted j g p m a n b := by
    obtain ⟨b,hb,e⟩ := hb n hn
    have ht : Through g {z | ContDiffAt ℝ 60 g z} 0 (p.bridge n) j.P :=
      ⟨e.lives, fun t _ => show ContDiffAt ℝ 60 g (p.bridgePoint g n t) from
         (hr _ (bridge_mem _ _ hn _)).of_le (by
          exact_mod_cast ((by omega : 60 ≤ j.depth + 150).trans j.loss_bound))⟩
    have hs : Through g (interior (interior a.U ∩ a.keep n)) 0 (p.bridge n) j.P := by
      rw [interior_inter, interior_interior]
      exact ⟨e.lives,fun _ h =>
        ⟨ha.rays (bridge_mem _ _ hn _), ha.keep _ hn _ (uIcc_of_le e.pos.le ▸ h)⟩⟩
    obtain ⟨s,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := SkillAPI.build (m+j.depth+40) e
      ((tests_open _ _).interior_eq ▸ hb) ht hs (ha.dirs n hn)
    exact ⟨s,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  choose! B hB using h
  exact ⟨B,hB⟩

/-! ### Choosing readers -/

structure FittedReader (c : Cell) (P : ℝ) (g : Met) (p : Program)
    (a : Aperture) (d : ℕ) (x : Socket) (b : Reader) : Prop where
  seam : b.i = seamIndex d x.side
  pass : b.Pass c P g x.side (p.event x.cord)
  within : b.within c P g x.side (interior a.U)
  guard : b.within c P g x.side (interior (a.guard x))
  ray : (b.address c P g x.side (p.event x.cord)).direction c P g x.side = p.ray x.cord
  wing : ‖(b.address c P g x.side (p.event x.cord)).x.2‖ < a.maxWing

section

variable [CellAPI] [TailAPI] [TransferAPI]

lemma fitting_reader (h : Multiple j P) (hm : IsMarked j g p) (ha : a.Open (stretch j P) g p)
    (hx : x ∈ j.c.sockets) {c : Cell} (hc : c.Pinned P g) (he : c.dir 0 = p.bridge (x.bridge j.c)) :
    ∀ᶠ d in atTop, ∃ b, FittedReader c P g p a d x b := by
  obtain ⟨z,r,hr⟩ := exists_cert hm
  obtain ⟨n,-,hp⟩ := h
  obtain ⟨_,t⟩ := (hr.pinned hx).transfer hc ((hr.bridge hx).trans he.symm) n hp
  obtain ⟨_,hy⟩ := t.left (hr.visible hx).valid
  have hs : Half g p x (interior a.U ∩ interior (a.guard x)) :=
    half_of hm hx (fun _ ht => ⟨ha.rays (socket_mem _ _ hx ht), ha.guard _ hx _ ht⟩)
  filter_upwards [(seam_lim x.side).eventually (late_reader hc
    ((t.agreement hy).visible.mp (hr.visible hx))
    (hy.event.symm.trans (hr.at_event hx))
    (hy.direction.symm.trans (hr.ray hx))
    (isOpen_interior.inter isOpen_interior) hs ha.pos)] with d hd
  obtain ⟨b,h1,h2,hu,h4,h5⟩ := hd
  exact ⟨b,h1,h2,reader_mono hu inter_subset_left,reader_mono hu inter_subset_right,h4,h5⟩

/-! ### Assembling -/

variable [BridgeAPI] [Frame.ReadingAPI] [Skill] [SkillAPI]

lemma make (h : Multiple j P) (hm : IsMarked j g p)
    (ht : Twins j (stretch j P) g g p.source p.source)
    (hr : MarkReg j.loss j.c g p)
    (ha : a.Open (stretch j P) g p) (m : ℕ) :
    ∃ k z, Built k (stretch j P) m a g z p ∧ k.Ready (stretch j P) := by
  obtain ⟨B,hB⟩ := fitting (j := stretch j P) hr ha (fun _ hn => h.bridge hm hn) m
  have late : ∀ᶠ d in atTop, ∀ x ∈ j.c.sockets,
      ∃ b, FittedReader ((B (x.bridge j.c)).cell g) P g p a d x b := by
    rw [eventually_all_finset]
    intro x hx
    have hf := hB _ (hm.job.valid.socket_bridge hx)
    exact fitting_reader h hm ha hx
      ⟨hf.works.valid hf.pass,hf.zero,ht.present'.periodic⟩ hf.dir
  obtain ⟨d,hR,h2,hmin⟩ :=
    (late.and ((eventually_ge_atTop 2).and (eventually_ge_atTop a.minDepth))).exists
  choose! R hR using hR
  let k : MarkKit := ⟨B,p.source,R,d⟩
  have hw : k.Works (stretch j P) m :=
    ⟨h.good hm.job, fun n hn => (hB n hn).works, fun n hn => (hB n hn).tests,
      fun n hn => (hB n hn).spun, h2, fun x hx => (hR x hx).seam.trans (seam_eq k _).symm⟩
  have he : k.source (stretch j P) g = p.source := ht.present'.toFixed.locate_self
  have hs : Aim k (stretch j P) a.U g p := {
    works := hw.of_le (Nat.zero_le _)
    bridges := ⟨fun n hn => (hB n hn).pass, fun n hn => (hB n hn).keep.trans inter_subset_left⟩
    safe := by
      rw [he]
      intro f hf
      have eq : f = p.source :=
        dist_le_zero.mp (hf.trans (dist_self p.source).le)
      rw [eq]
      exact ⟨⟨ht.present'.lives,fun _ _ => ha.rays (source_mem ..)⟩, fun _ => rfl⟩
    within x hx := (hR x hx).within
    zero n hn := (hB n hn).zero
    source := he
    bridge n hn := (hB n hn).dir
    pass x hx := (hR x hx).pass
    ray x hx := (hR x hx).ray }
  have mount := hs.load (z := p.knob) h hm ht (fun _ _ _ => rfl)
  refine ⟨k, _, ⟨hw,mount,rfl,fun n hn => (hB n hn).keep.trans inter_subset_right,
    fun n hn => (hB n hn).dirs, fun x hx => (hR x hx).guard, hmin, ?_⟩,
    fun n hn => (hB n hn).ready⟩
  intro x hx
  change ‖((R x).address _ _ _ _ (center _ _ _ _ _)).x.2‖ < _
  rw [center_mem_eq mount (cord hx)]
  exact (hR x hx).wing

theorem buildProvider : BuildMarkAPI where
  build hm hr ha m :=
    make (multiple_self _) hm (.refl (red_of_mark hm)) hr ha m

lemma build {j : Job} {g p a} (hm : IsMarked j g p)
    (hr : MarkReg j.loss j.c g p) (ha : Aperture.Open a j g p) (m : ℕ) :
    ∃ k z, Built k j m a g z p := by
  let : BuildMarkAPI := buildProvider
  obtain ⟨_,_,h,-⟩ := BuildMarkAPI.build hm hr ha m
  exact ⟨_,_,h⟩

lemma fit_mount (hm : IsMarked j g p) (hr : MarkReg j.loss j.c g p)
    (hu : protectedRays j.c g p ⊆ interior U) (m : ℕ) :
    ∃ k : MarkKit, ∃ z, k.Works j m ∧ k.Mounted j U g z p := by
  obtain ⟨_,_,b⟩ := build hm hr (Aperture.open_simple hu) m
  exact ⟨_,_,b.works,b.mounted⟩

end

/-! ## Intrinsic consequences -/

lemma red_regular (hr : MarkReg j.loss j.c g p) :
    Frame.RayReg j.P g p.source j.loss :=
  fun _ _ => hr _ (source_mem ..)

section

variable [CellAPI] [TailAPI] [Frame.ReadingAPI]

lemma protected_eq (hm : IsMarked j g p) (hg : ∀ y ∈ protectedRays j.c g p, g =ᶠ[𝓝 y] g') :
    protectedRays j.c g' p = protectedRays j.c g p := by
  have e {s b t} (h : Through g (protectedRays j.c g p) s b t) :
      tx t (ray g' s b t).1 = tx t (ray g s b t).1 :=
    congrArg (fun x => tx t x.1) (h.congr (fun _ hy => (hg _ hy).symm)).2
  have hp := paths hm
  have es : Frame.point g' p.source = Frame.point g p.source :=
    funext fun t => e ⟨hp.sourceLives t, fun _ _ => source_mem ..⟩
  have eb n (hn : n ∈ j.c.nodes) : p.bridgePoint g' n = p.bridgePoint g n :=
    funext fun t => e ⟨hp.bridgeLives n hn t, fun _ _ => bridge_mem _ _ hn _⟩
  unfold protectedRays
  rw [es, iUnion₂_congr (fun n hn => congrArg Set.range (eb n hn))]
  congr 1
  exact iUnion₂_congr (fun x hx => image_congr (fun t ht =>
    e (half_of hm hx (fun _ => socket_mem _ _ hx) t ht)))

variable [BridgeAPI] [TransferAPI] [Skill] [SkillAPI] [FramesAPI]

lemma repeatP {j : Job} {g p} (hm : IsMarked j g p)
    (hr : MarkReg j.loss j.c g p) {n : ℕ} (hn : 0 < n) :
    IsMarked (j.repeatP n) g p ∧ (SpinOK j g p → SpinOK (j.repeatP n) g p) := by
  have ht := Twins.repeatP hn (red_of_mark hm) (fun _ => red_regular hr)
  have hmulty : Multiple j (n * j.P) := ⟨n,hn,rfl⟩
  obtain ⟨k,z,b,-⟩ := make hmulty hm ht hr
    (Aperture.open_simple (U := univ) (by simp)) 0
  refine ⟨mounted b.works b.mounted, ?_⟩
  rintro ⟨z₀,r,hc,hp,co,sp,sep⟩
  exact (spin_mount b.works b.mounted).mpr (Overprint.separated (j := j)
    ⟨hmulty,⟨hm.job,hc,hp⟩,(cert b.works b.mounted).toPrint⟩ co sp
    (b.works.coherent _ _ _) (b.mounted.accepts.spinning b.works) sep)

section
variable [Frame.IntrinsicAPI]

lemma congr {j : Job} {g g' p} (hm : IsMarked j g p)
    (hr : MarkReg j.loss j.c g p) (hp : Function.Periodic g' (tx j.P 0))
    (hg : ∀ y ∈ protectedRays j.c g p, g =ᶠ[𝓝 y] g') :
    IsMarked j g' p ∧ (SpinOK j g p → SpinOK j g' p) ∧
      protectedRays j.c g' p = protectedRays j.c g p := by
  have hu : protectedRays j.c g p ⊆ interior {y | g y = g' y} :=
    fun _ hy => mem_interior_iff_mem_nhds.mpr (hg _ hy)
  obtain ⟨k,z,hw,h⟩ := fit_mount hm hr hu 0
  have hs : k.source j g = p.source := h.represents.source
  obtain ⟨ha,e⟩ := localized hw h.accepts (by rw [hs]; exact fun _ => red_regular hr)
    hp (fun _ hy => (have hmem := interior_subset hy; hmem))
  have h' := mount_congr hw h ha e
  refine ⟨mounted hw h', fun hspin => (spin_mount hw h').mpr ?_, protected_eq hm hg⟩
  intro i hi l hl
  rw [← e.linkSpin i hi, ← e.linkSpin l hl]
  exact (spin_mount hw h).mp hspin i hi l hl

end

variable [Frame.ZoomAPI]

lemma intrinsic_regular {j : Job} {r : Readout} {g z p} (hm : IsMarked j g p)
    (hr : MarkReg j.loss j.c g p)
    (hc : r.Calibrated j g z) (hp : r.Represents j g z p) :
    (r.sample j g z).Regular j := by
  have hu : protectedRays j.c g p ⊆ interior {y | Regular g y ∧ ContDiffAt ℝ j.loss g y} :=
    fun _ hy => mem_interior_iff_mem_nhds.mpr
      (((paths hm).protectedReg _ hy).eventually.and ((hr _ hy).eventually (by simp)))
  obtain ⟨_,_,hw,h⟩ := fit_mount hm hr hu 0
  exact agrees_regular (intrinsic hm.job h.calibrated h.represents hc hp)
    (regular_kit hw h.accepts (fun _ hy => (have hmem := interior_subset hy; hmem)))

lemma spin_open {ι : Type} {j : Job} {U} {l : Filter ι} {g : ι → Met} {g₀ p p₀}
    (hm : IsMarked j g₀ p₀) (hs : SpinOK j g₀ p₀)
    (hU : protectedRays j.c g₀ p₀ ⊆ interior U)
    (hg : TendsMetric j j.loss U l g g₀)
    (hp : Tendsto p l (𝓝 p₀))
    (hi : ∀ᶠ i in l, IsMarked j (g i) (p i)) (hb : ProgramBundle j l g p p₀) :
    ∀ᶠ i in l, SpinOK j (g i) (p i) := by
  have hr : MarkReg j.loss j.c g₀ p₀ :=
    fun _ hy => (hg.tends _ (interior_subset (hU hy))).contDiffAt
  obtain ⟨_,_,hw,h⟩ := fit_mount hm hr hU 0
  obtain ⟨_,hz,hq⟩ := recover hw h (hg.mono interior_subset) hp hi hb
  exact (tail hw h (hg.mono interior_subset) hz hq).2 hs

variable [Frame.IntrinsicAPI]

theorem provider : MarkAPI where
  geometry := geometry
  regular := regular
  represents := represents
  event := event
  update := update
  linkSpin_unit := linkSpin_unit
  write_local := write_local
  paths := paths
  intrinsic := intrinsic
  spin_iff := spin_iff
  base := base
  mounted := mounted
  solve := solve
  regular_kit := regular_kit
  event_in := event_in
  protected_in := protected_in
  inactive := inactive
  aux := aux
  fit := fit
  localized := localized
  mount_congr := mount_congr
  detune_plot := detune_plot
  execute := execute
  build := build
  intrinsic_regular := intrinsic_regular
  repeatP := repeatP
  congr := congr
  tendsto_update := tendsto_update
  eventually_accepts := eventually_accepts
  tail := tail
  recover := recover
  upper := upper
  spin_open := spin_open
  privacy := privacy

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.Mark.provider
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.Mark.buildProvider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark
