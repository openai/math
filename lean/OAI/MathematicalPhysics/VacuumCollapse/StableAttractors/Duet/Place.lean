module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPBHDuetMusic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Probe.SecondConicProbe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusBoothSweep
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Probe.SecondConicAim
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsRepeat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Away
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LabUniv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Charts.LabCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.SecondTailStrip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeCKExt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Punct

/-!
# A mixed wave for paired probes

[V] J2. Obtain the singles from K. Use the paired beam geometry of
`Beat.Setup` to localize each single to a relatively closed tube set, modulo
negligible errors. The relevant overlap of the two beams within
a central slab is compact (off the singular axis), clear of either
vertex set, and the two-phase interaction there has nonzero
wave symbol. This makes
it possible to solve the mixed equation on the overlap with `resolve`
and localize the resulting field (`perform`).

Here the field equation uses frozen settings; the feedback terms
will be accounted for later. We provide `modes` on the feedback
patch for that purpose.

Conventions: geometry (`x`) in aligned coordinates; elliptic solve
(`y`) in lab coordinates. We sometimes test estimates just in one
slab, exploiting periodicity.

Read from the target field `Album` and `publish`: periodic, global
bounds at carrier cost; elliptic properties in `Seat`, tested on the
interior of the lab wedge (`Room`). `Seat.low_noise` (mixed frozen
error estimate), `Album.scored` (bound for the mixed two-jet) and
`Album.modes` (wave description on the patch) drive the estimates
in Mixdown.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duet

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance Price

open scoped Accelerate FastAdditive

open Beat Tail Aug

open ER Veil
open Source (Config)

open Set Filter Topology

variable {c : Config}

open Focus (Job Probe)
open Focus.Booth (Base Sweep)

/-- All data after choosing single probes. -/
structure Show (c : Config) where
  s : Station c
  R : ℝ
  mode : Mode
  trip : Trip
  d : Setup s
  a : Bool → Target
  ε : ℝ
  K : Scale
  setup : d.Good R mode trip
  aims : trip.Aims s a
  b : ℝ
  focused : d.Focused mode trip ε b
  voice : ℋ (Bool → Bool → Probe)
  good (i l : Bool) : Probe.Good (d.job i) K b (voice i l)
  tone : Bool → Tone
  leading (i : Bool) : Probe.Leading (d.job i) K (a i).wave (d.index i)
    (voice i false) (voice i true) (tone i)
  melody (i : Bool) : COn ⊤ (tone i) (d.arena ∩ d.punct i d.w)
  hit (i : Bool) : (a i).Match (grad4 (d.phase i) trip.event) (tone i trip.event)

namespace Show

/-- Work in an arbitrary show (allows packing all choices together). -/
theorem create [c.Ready] (goal : (s : Station c) → Mode → Trip → Setup s →
    (Bool → Target) → ℝ → Scale → Prop)
    (all : ∀ p : Show c, goal p.s p.mode p.trip p.d p.a p.ε p.K)
    {s : Station c} {R : ℝ} {m : Mode} {r : Trip}
    {d : Setup s} {a : Bool → Target} {ε : ℝ}
    (hd : d.Good R m r) (ha : r.Aims s a) (he : 0 < ε) (K : Scale) :
    goal s m r d a ε K := by
  obtain ⟨b, hb⟩ := hd.focus ε he
  have ac (i) : Raw.symC (invTen (s.orbit.pull r.event)) (grad4 (d.phase i) r.event)
      (a i).amplitude = 0 := hd.grad i ▸ (ha i).2
  choose u v A hu hv luv mA hit using fun i =>
    Probe.aim (hd.testable i) (d.index i) r.event
      ⟨interior_subset hd.event.mem, hd.event_punct i⟩ _ (ac i)
      K _ (ha i).1 b ⟨hb.pos, hb.small.le⟩
  let h : ℋ (Bool → Bool → Probe) := fun i => pair (u i) (v i)
  have good (i l) : Probe.Good (d.job i) K b (h i l) := by
    cases l
    · exact hu i
    · exact hv i
  exact all ⟨s, R, m, r, d, a, ε, K, hd, ha, b, hb, h, good, A, luv, mA, hit⟩

variable (p : Show c)

abbrev D := p.d.D
abbrev j := p.d.job false
abbrev base := p.j.base
abbrev φ := p.base.phi
abbrev ψ := p.base.psi
abbrev L := p.s.L
abbrev arena := p.d.arena

lemma deck : p.s.Deck p.D := p.setup.deck

lemma ground (i) : Base (p.d.job i) :=
  ⟨p.deck, (p.setup.testable i).scene, (p.setup.testable i).cover⟩

lemma root : Base p.j := p.ground false

def site (i) : (p.d.job i).Venue := (p.ground i).scene.choose

lemma sound (i) : (p.site i).Sound := (p.ground i).scene.choose_spec

lemma charts [c.Ready] : p.base.Charts ⊤ := p.root.charts

/-! ## The closed overlap -/

abbrev w := p.d.w
abbrev aperture := 2*p.b

lemma b_ap : p.b < p.aperture := by
  unfold aperture
  price only [p.focused.pos]

lemma ap_half : p.aperture < p.w / 2 := by
  unfold aperture w
  price only [p.focused.pos, p.focused.small]

lemma half_lt : p.w / 2 < p.w := half_lt_self p.setup.wpos

lemma ap_lt : p.aperture < p.w := p.ap_half.trans p.half_lt

lemma wide : p.w ≤ 32*p.w := by
  unfold w
  price only [p.setup.wpos]

variable {i : Bool} {r : ℝ} {x : Pt}

lemma beam (i) : (p.d.beam i).Good p.s.glass p.arena p.w :=
  (p.sound i).beam_of p.wide (p.d.index i)

abbrev tube (i) := (p.d.beam i).tube p.s.glass

lemma tube_sub (i r) : p.tube i r ⊆ p.d.tubes i r :=
  Job.tube_tubes (j := p.d.job i) (i := p.d.index i)

lemma tubes_mono (i) {r r'} (h : r ≤ r') :
    p.d.tubes i r ⊆ p.d.tubes i r' := Job.tubes_mono h

lemma no_shift (h : x ∈ p.tube i p.w) {n} (g : p.j.echo n x ∈ p.tube i p.w) : n = 0 :=
  ((p.sound i).isolated (p.d.index i) (p.d.index i) n x
    (.inl (Beam.tube_mono p.wide h)) (.inl (Beam.tube_mono p.wide g))).2

lemma avoid_vertex (h : x ∈ p.d.punct i p.w) : x ∉ (p.d.job i).vertices p.w := by
  rintro ⟨_, n, t, eq, ht⟩
  change p.j.echo (-n) x = (p.d.beam i).a.pos t at eq
  have e := p.no_shift (Beam.punct_tube h) (eq.symm ▸ (p.beam i).pos_mem ht)
  rw [e, Job.echo_zero] at eq
  exact (p.beam i).noVertex t ht (eq ▸ h)

lemma narrow (h : x ∈ p.d.punct i p.w) (hr : r ≤ p.w)
    (g : x ∈ p.d.tubes i r) : x ∈ p.d.punct i r := by
  obtain ⟨_, n, hn⟩ := g
  change p.j.echo (-n) x ∈ p.tube i r at hn
  have e := p.no_shift (Beam.punct_tube h) (Beam.tube_mono hr hn)
  rw [e, Job.echo_zero] at hn
  exact ((p.beam i).punct_iff h hr).mpr (((p.beam i).tube_iff h hr).mp hn)

lemma open_wider {t} (h : x ∈ p.arena) (ht : x ∈ p.d.punct i r)
    (hr : r < t) (hw : t ≤ p.w) :
    p.d.punct i t ∈ 𝓝 x := by
  have G := (p.beam i).mono hw
  exact mem_interior_iff_mem_nhds.mp (G.punct_interior hr ht
    (G.time_lt (Beam.tube_mono hr.le (Beam.punct_tube ht)) (subset_closure h)))

def slab := {x : Pt | |x 0| ≤ p.L / 2}

lemma punct_of (hr : r ≤ p.w) (h : x ∈ p.d.tubes i r) : x ∈ p.D.punct :=
  (p.sound i).tubes_avoid (p.tubes_mono i (hr.trans p.wide) h)

/-- The overlap in one slab. -/
def gate (r : ℝ) :=
  (p.D.wedge ∩ p.slab) ∩ {x | ∀ i, x ∈ p.d.tubes i r}

lemma gate_spec (hr : r ≤ p.w) (h : x ∈ p.gate r) :
    x ∈ p.arena ∧ |x 0| < p.L/3 ∧ ∀ i, x ∈ p.d.punct i r := by
  obtain ⟨ht, hp, -⟩ := p.setup.overlap x h.1.2
    (fun i => p.tubes_mono i hr (h.2 i))
  exact ⟨⟨h.1.1, p.punct_of hr (h.2 true)⟩, ht,
    fun i => p.narrow (hp i) hr (h.2 i)⟩

variable [c.Ready]

lemma pos : 0 < p.L := p.root.valid.pos

lemma compact_slab : IsCompact (p.D.wedge ∩ p.slab) :=
  p.root.valid.compact_slab (I := {t : ℝ | |t| ≤ p.L/2}) (by
    simpa only [Metric.closedBall, dist_zero_right, Real.norm_eq_abs] using
      isCompact_closedBall (0 : ℝ) (p.L/2))

lemma compact_gate (hr : r ≤ p.w) : IsCompact (p.gate r) := by
  have : p.gate r = (p.D.wedge ∩ p.slab) ∩ ⋂ i, p.tube i r := Set.ext fun x =>
    ⟨fun h => ⟨h.1, mem_iInter.mpr fun i => Beam.punct_tube ((p.gate_spec hr h).2.2 i)⟩,
      fun h => ⟨h.1, fun i => p.tube_sub i r (mem_iInter.mp h.2 i)⟩⟩
  rw [this]
  exact p.compact_slab.inter_right (isClosed_iInter fun i => ((p.beam i).mono hr).tube_closed)

/-- Margin to cut off. -/
def margin := {x : Pt | |x 0| < p.L/3} ∩ ⋂ i, p.d.punct i (p.w/2)

omit [c.Ready] in
lemma margin_basis : p.gate p.aperture ⊆ interior p.margin := by
  intro x h
  obtain ⟨ha, ht, hp⟩ := p.gate_spec p.ap_lt.le h
  refine mem_interior_iff_mem_nhds.mpr (inter_mem ?_ (iInter_mem.mpr fun i =>
    p.open_wider ha (hp i) p.ap_half p.half_lt.le))
  exact (isOpen_lt (continuous_apply 0).abs continuous_const).mem_nhds ht

lemma margin_gate (h : x ∈ p.margin) (hx : x ∈ p.D.wedge) : x ∈ p.gate (p.w/2) :=
  ⟨⟨hx, h.1.le.trans (show p.L/3 ≤ p.L/2 by price only [p.pos])⟩,
    fun i => p.tube_sub i _ (Beam.punct_tube (mem_iInter.mp h.2 i))⟩

/-! ## The periodic active set -/

abbrev echo := p.j.echo

omit [c.Ready] in
lemma window : -(p.L/2)+p.L = p.L/2 := by ring

lemma exists_echo (x) : ∃ n, p.echo n x ∈ p.slab := by
  obtain ⟨n, y, hy, e⟩ := ER.exists_base (-(p.L/2)) p.pos x
  rw [p.window] at hy
  refine ⟨-n, ?_⟩
  change x = p.j.echo n y at e
  unfold echo
  rw [e, Job.echo_neg_echo]
  exact abs_le.mpr ⟨hy.1, hy.2.le⟩

omit [c.Ready] in
lemma echo_wedge (n) : p.echo n x ∈ p.D.wedge ↔ x ∈ p.D.wedge :=
  p.D.wedge_echo x (p.deck.nest.echo.int_mul n)

/-- Potential double wavefront. -/
def active := {x ∈ p.D.wedge | ∀ i, x ∈ p.d.tubes i p.aperture}

omit [c.Ready] in
lemma echo_active (n) : p.echo n x ∈ p.active ↔ x ∈ p.active :=
  and_congr (p.echo_wedge n) (forall_congr' fun i => (p.d.job i).echo_tubes n)

omit [c.Ready] in
lemma gate_active : x ∈ p.gate p.aperture ↔ x ∈ p.active ∧ x ∈ p.slab :=
  ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

lemma closed_active : IsClosed p.active := by
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x h => ?_)
  apply (Job.Venue.Sound.echo_local (j := p.j) p.deck (p := x)
    (fun _ => (p.compact_gate p.ap_lt.le).isClosed)
    (fun _ => ⟨_, _, Eventually.of_forall fun _ _ g => abs_le.mp g.1.2⟩)).mono
  intro y hy g
  obtain ⟨n, hn⟩ := p.exists_echo y
  have := hy (p.d.index false) n (p.gate_active.mpr ⟨(p.echo_active n).mpr g, hn⟩)
  exact h ((p.echo_active n).mp (p.gate_active.mp this).1)

/-! ## Nearstandard points -/

/-- Near an aligned point `x`. `y` is lab. We already work on punct
for testing high derivatives. The limit `x` may be on the source. -/
structure Near (x : Pt) (y : ℋ Pt) : Prop where
  cv : Cv y (p.φ x)
  mem : Ev (p.ψ y ∈ p.arena)

variable {y : ℋ Pt} {p}

namespace Near

variable (h : p.Near x y)
include h

lemma aligned : Cv (p.ψ y) x :=
  p.charts.psi_phi x ▸ (show Cv (p.ψ y) (p.ψ (p.φ x)) from
    h.cv.post (p.charts.psi_reg _).continuousAt)

lemma wedge : x ∈ p.D.wedge :=
  h.aligned.mem_closed p.root.valid.closed (h.mem.mono fun g => g.1)

lemma echo (n) : p.Near (p.echo n x) (p.echo n y) := by
  constructor
  · have e : p.φ (p.echo n x) = p.echo n (p.φ x) := p.charts.phi_shift n x
    rw [e]
    exact h.cv.post (p.j.echo_reg n _).continuousAt
  · refine h.mem.mono fun hy => ?_
    rw [show p.ψ (p.echo n y) = p.echo n (p.ψ y) from p.charts.psi_shift n y]
    exact (p.j.echo_arena p.deck n).mpr hy

lemma away (hr : r ≤ p.w) (hv : x ∉ (p.d.job i).vertices r) :
    Job.Away ((p.d.job i).vertices r) (p.ψ y) :=
  Job.Away.cv ((p.sound i).vertices_closed p.deck (hr.trans p.wide)) h.aligned hv

lemma optic (ht : x ∈ p.d.punct i (p.w/2)) :
    (p.d.job i).Optic (p.ψ y) ∧ Ev (p.ψ y ∈ p.tube i p.w) := by
  have hw := p.half_lt
  have hv := p.avoid_vertex (Beam.punct_mono hw.le ht)
  have ha : x ∈ p.arena :=
    ⟨h.wedge, p.punct_of hw.le (p.tube_sub i _ (Beam.punct_tube ht))⟩
  have g := (h.aligned.ev (p.open_wider ha ht hw le_rfl)).mono fun hh => Beam.punct_tube hh
  have wz : 0 ≤ p.w := p.setup.wpos.le
  exact ⟨⟨⟨h.mem, h.away wz fun v => hv (Job.vertices_mono wz v)⟩,
    h.away le_rfl hv, g.mono fun q => p.tube_sub i _ q⟩, g⟩

end Near

/-- Suitable for invoking the small estimate on a single. -/
def Dim (p : Show c) (i : Bool) (z : ℋ Pt) :=
  Ev (z ∈ p.arena ∧ z ∉ p.d.tubes i p.aperture) ∧ Job.Away ((p.d.job i).vertices p.b) z

namespace Near

variable (h : p.Near x y)
include h

lemma dim (hp : x ∈ p.D.punct) (hx : x ∉ p.d.tubes i p.aperture) :
    p.Dim i (p.ψ y) := by
  have lo := p.b_ap.le
  have hi := p.ap_lt.le.trans p.wide
  have hv : x ∉ (p.d.job i).vertices p.b := fun hg =>
    hx ((p.sound i).vertices_tubes hi (Job.vertices_mono lo hg))
  have hn : x ∉ closure (p.d.tubes i p.aperture) :=
    fun hx' => hx ((p.sound i).tubes_closed p.deck hi ⟨hx', hp⟩)
  have ho := h.aligned.ev (isClosed_closure.isOpen_compl.mem_nhds hn)
  exact ⟨(h.mem.and ho).mono fun ⟨a, b⟩ => ⟨a, fun g => b (subset_closure g)⟩,
    h.away (lo.trans p.ap_lt.le) hv⟩

lemma outside (hx : x ∉ p.active) : ∃ i, p.Dim i (p.ψ y) := by
  by_cases hp : x ∈ p.D.punct
  · have : ¬ ∀ i, x ∈ p.d.tubes i p.aperture := fun g => hx ⟨h.wedge, g⟩
    obtain ⟨i, hi⟩ := not_forall.mp this
    exact ⟨i, h.dim hp hi⟩
  have : ∃ i, Ev (p.ψ y ∉ p.d.tubes i p.aperture) := by
    rw [Bool.exists_bool, ← Ev.or_iff]
    evt [h.mem, h.aligned.ev (p.closed_active.isOpen_compl.mem_nhds hx)] with hm hn
    by_contra! e
    exact hn ⟨hm.1, Bool.forall_bool.mpr e⟩
  obtain ⟨i, hi⟩ := this
  have hb := p.b_ap.le.trans p.ap_lt.le
  exact ⟨i, h.mem.and hi, h.away hb fun v =>
    hp (p.punct_of hb ((p.sound i).vertices_tubes (hb.trans p.wide) v))⟩

end Near

end Show

/-! ## Pullback estimates -/

open Focus.Booth (carryTensor carryTensor_cat carryTensor_eq)

section
variable {K : Scale} {x : Pt} {y : ℋ Pt} {s t : ℋ ℝ} {χ : VecF}

lemma fixed_slow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Pt → E} (cv : Cv y x) (hf : CAt ⊤ f x) : Slow K y 1 f :=
  (CvJet.fixed hf cv).sym.of_ordinary

lemma fixed_fits (cv : Cv y x) (hχ : CAt ⊤ χ x) (ht : K.g.Dom (1 : ℋ ℝ) t) :
    K.g.Fits ⊤ χ y (fun _ => t) (fun _ => t) :=
  ((fixed_slow cv hχ).drift.raise_unit ht).fits
    (fun _ => by dominance)

def strap (χ : VecF) (x : Pt) : T →L[ℝ] T := carryTensor (jac χ x)

lemma strap_reg (hχ : CAt ⊤ χ x) : CAt ⊤ (strap χ) x :=
  (carryTensor_cat _).comp _ (jac_reg (by rw [top_add]; exact hχ))

lemma pullsym (cv : Cv y x) (hχ : CAt ⊤ χ x) (ht : K.g.Dom (1 : ℋ ℝ) t)
    {u : ℋ TenF} (hu : K.g.Sym ⊤ u (χ y) (fun _ => t) s) :
    K.g.Sym ⊤ (pullTen χ u) y (fun _ => t) s :=
  (((fixed_slow cv (strap_reg hχ)).cost fun _ => ht).eval_unit
    (hu.comp (fixed_fits cv hχ ht))).congr
      (Ev.all (Eventually.of_forall fun _ => carryTensor_eq ..))

end

/-! ## Single-probe estimates -/

structure Moving (x : Pt) (f : ScalF) : Prop where
  reg : CAt ⊤ f x
  grad : grad4 f x ≠ 0

lemma Moving.scale {x : Pt} {f : ScalF} (h : Moving x f) (a : ℝ) (ha : a ≠ 0) :
    Moving x (a • f) :=
  ⟨h.reg.const_smul a, by rw [grad4_smul, Pi.smul_apply]; exact smul_ne_zero ha h.grad⟩

namespace Show
open scoped Source.Config
variable (p : Show c)

/-- Singles in lab coordinates. Second Boolean (output) index
selects real/imaginary piece. -/
def line (i : Bool) : ℋ Two := fun z a => (p.voice i a).g z

/-- Pulls in aligned coordinates. -/
def chord (i : Bool) : ℋ Two := fun z a => (p.voice i a).h p.j z

lemma line_per (i) : Ev (Cyl.Periodic (p.line i) p.L) :=
  (eventually_all.mpr fun a => (p.good i a).periodic).mono fun _ h z =>
    funext fun a => (h a).1 z

variable [c.Ready]

lemma pull_cancel (u : TenF) : pullTen p.ψ (pullTen p.φ u) = u :=
  funext fun _ => Focus.Booth.pull_cancel false ((p.root.slots _ trivial).lower le_top)
    (p.charts.pose_valid _) _

lemma line_pull [Cur] (i a) : pullTen p.ψ (fun z => p.chord i z a) = fun y => p.line i y a :=
  p.pull_cancel _

abbrev ρ (y : Pt) := p.j.ρ (p.ψ y)

abbrev cap (y : ℋ Pt) : ℋ ℝ := p.K.val / p.ρ y

abbrev st (y : ℋ Pt) : ℋ ℝ := p.K.val^5 * p.ρ y ^ p.j.m

/-- Symbol of specified size at the lab cost: carrier frequency
times inverse tail scale. Subpower losses allowed. -/
abbrev Bound (y : ℋ Pt) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℋ ℝ) (u : ℋ (Pt → E)) := p.K.g.Sym ⊤ u y (fun _ => p.cap y) s

/-- Gains any number of powers of inverse carrier frequency. -/
abbrev Low (y : ℋ Pt) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℋ ℝ) (u : ℋ (Pt → E)) := Muffled p.K y (p.cap y) s u

omit [c.Ready] in
lemma r_one (y : ℋ Pt) : p.K.g.Dom (p.ρ y) 1 := p.root.rho_unit _

variable {p} {x : Pt} {y : ℋ Pt} {i : Bool}

namespace Near
variable (h : p.Near x y)
include h

omit [c.Ready] in section

lemma rp : Ev (0 < p.ρ y) := h.mem.mono fun g => p.root.rho_pos g.2

lemma cost (a) : p.K.g.Dom (p.j.cost (p.ψ y) a) (p.ρ y)⁻¹ :=
  p.root.cost_cap (h.mem.mono fun g => g.2) a

lemma ck : p.K.g.Dom p.K.val (p.cap y) := by
  unfold cap
  dominance only [p.r_one y, h.rp]

lemma co : p.K.g.Dom (1 : ℋ ℝ) (p.cap y) := by dominance only [h.ck]

end

private lemma via_chord {s : ℋ ℝ}
    (hs : ∀ a, p.K.g.Sym ⊤ (fun z => p.chord i z a) (p.ψ y)
      (fun _ => p.cap y) s) : p.Bound y s (p.line i) :=
  Gauge.Sym.pi fun a =>
    (pullsym h.cv (p.charts.psi_reg _) h.co (hs a)).congr
      (Ev.all (EventuallyEq.of_eq (p.line_pull i a).symm))

lemma line (i) : p.Bound y (p.st y) (p.line i) :=
  h.via_chord fun a => ((p.good i a).cost _ h.mem).cost fun l =>
    show p.K.g.Dom (p.K.val * p.j.cost (p.ψ y) l) (p.K.val / p.ρ y) by
      dominance only [h.cost l]

lemma low_line (g : p.Dim i (p.ψ y)) : p.Low y (p.st y) (p.line i) := by
  intro q
  refine h.via_chord fun a => ?_
  refine (((p.good i a).dark _ p.b_ap _ g.1 g.2 q).mono ?_).cost fun l => ?_
  · change p.K.g.Dom (p.K.val^q * p.ρ y ^ p.j.m) (p.K.val^q * p.st y)
    unfold st
    dominance
  · change p.K.g.Dom (p.j.cost (p.ψ y) l) (p.K.val / p.ρ y)
    dominance only [h.cost l]

variable (hx : x ∈ p.D.punct)
include hx

omit hx in
lemma sweep : Sweep p.j 0 (p.ψ y) x :=
  h.aligned.congr_ev (Ev.all (p.j.echo_zero _).symm)

lemma rf (t : ℝ) : p.K.g.Dom (p.ρ y ^ t) 1 :=
  p.root.rho_finite h.sweep hx t

lemma ru : p.K.g.Dom (1 : ℋ ℝ) (p.ρ y) := by
  dominance only [h.rf hx (-1), h.rp]

lemma cf : p.K.g.Dom (p.cap y) p.K.val := by
  unfold cap
  dominance only [h.ru hx]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {u : ℋ (Pt → E)} {s : ℋ ℝ}

lemma fast (hu : p.Bound y s u) : Fast p.K y s u :=
  hu.cost fun _ => h.cf hx

lemma silent (hu : p.Low y s u) (q : ℝ) (hp : p.K.g.Dom s (p.K.val^q)) :
    Silent p.K y u :=
  (hu.pay q (by dominance only [hp])).shift 1 (by dominance only [h.cf hx])

lemma line_fast (i) : Fast p.K y (p.K.val^5) (p.line i) :=
  (h.fast hx (h.line i)).mono (by unfold st; dominance only [h.rf hx p.j.m])

lemma line_silent (g : x ∉ p.d.tubes i p.aperture) : Silent p.K y (p.line i) :=
  h.silent hx (h.low_line (h.dim hx g)) 5 (by unfold st; dominance only [h.rf hx p.j.m])

end Near

variable (p)

/-! ## Phase descriptions -/

-- Phases in aligned and lab coordinates respectively.

abbrev note := tunes p.a p.d.phase
abbrev score (i) := p.note i ∘ p.ψ

/-- The compact-aperture regular beam in its reference echo. -/
abbrev half (i) := p.d.punct i (p.w/2)

omit [c.Ready] in section

lemma half_sub : p.half i ⊆ p.d.punct i p.w :=
  Beam.punct_mono p.half_lt.le

lemma half_punct : p.half i ⊆ p.D.punct :=
  fun _ g => p.punct_of le_rfl (p.tube_sub i _ (Beam.punct_tube (p.half_sub g)))

lemma tone_reg (hx : x ∈ p.D.wedge) (ht : x ∈ p.half i) :
    CAt ⊤ (p.tone i) x :=
  p.melody i x ⟨⟨hx, p.half_punct ht⟩, p.half_sub ht⟩

lemma eikonal (hx : x ∈ p.d.punct i p.w) :
    let v := grad4 (p.d.phase i) x
    (p.s.glass x).inv.bil v v = 0 ∧ (p.s.glass x).inv.mv v 0 < 0 :=
  ((p.beam i).eikonal hx).self_of_nhds.2

lemma note_moves (hx : x ∈ p.d.punct i p.w) : Moving x (p.note i) := by
  have hg : grad4 (p.d.phase i) x ≠ 0 := by
    intro e
    have h := (p.eikonal hx).2
    rw [e, Mat.mv_zero] at h
    exact lt_irrefl (0 : ℝ) h
  exact Moving.scale ⟨(p.beam i).phase_reg hx, hg⟩ _ (p.aims i).1

end

lemma score_moves (hx : x ∈ p.half i) : Moving (p.φ x) (p.score i) :=
  let m : Moving (p.j.base.psi (p.φ x)) (p.note i) := by
    rw [show p.j.base.psi (p.φ x) = x from p.charts.psi_phi x]
    exact p.note_moves (p.half_sub hx)
  ⟨m.reg.comp _ (p.charts.psi_reg _), p.root.psi_grad _ m.reg m.grad⟩

variable {p}

namespace Near
variable (h : p.Near x y) (ht : x ∈ p.half i)
include h ht

lemma leading :
    Slow p.K (p.ψ y) (Focus.a p.K.val)
      ((fun z => osc p.K.val (p.note i z) • combine (p.chord i z)) - p.tone i) := by
  have hs := p.leading i _ (h.optic ht).1 (h.optic ht).2
  have hx := p.half_punct ht
  refine ((hs.cost (p.root.cost_finite h.sweep hx)).mono ?_).congr ?_
  · change p.K.g.Dom (Focus.a p.K.val * p.ρ y ^ p.j.m) _
    dominance only [h.rf hx p.j.m]
  · have e (a b t : ℝ) : osc a (b*t) = osc (a*b) t := by
      simp only [osc, Complex.ofReal_mul, mul_assoc]
    evt []
    refine Eventually.of_forall fun z => congrArg (· - p.tone i z) ?_
    exact congrArg (· • combine (p.chord i z)) (e _ (p.a i).wave (p.d.phase i z))

lemma chord_wave : Solo p.K (p.ψ y) 1 (p.note i) (p.chord i) := by
  refine solo_iff.mpr ?_
  refine (((h.leading ht).mono ?_).add
    (fixed_slow h.aligned (p.tone_reg h.wedge ht))).congr ?_
  · unfold Focus.a
    dominance
  · evt []
    exact Eventually.of_forall fun _ => (sub_add_cancel _ _).symm

lemma wave : Solo p.K y 1 (p.score i) (p.line i) := by
  refine ((((h.chord_wave ht).comp
    (fixed_fits (t := 1) h.cv (p.charts.psi_reg _) .refl)).map
      (fixed_slow h.cv (strap_reg (p.charts.psi_reg _)))).mono (by dominance)).congr ?_
  evt []
  exact Eventually.of_forall fun z => funext fun a =>
    (congrFun (p.line_pull i a) z).symm.trans (carryTensor_eq ..)

end Near

lemma Near.score_echo (h : p.Near x y) (n) (ht : p.echo n x ∈ p.half i) :
    Solo p.K y 1 (p.score i ∘ p.echo n) (p.line i) := by
  refine (((h.echo n).wave ht).comp
    (fixed_fits (t := 1) h.cv (p.j.echo_reg n _) (by dominance))).congr ?_
  evt [p.line_per i] with hp
  exact Eventually.of_forall fun z => (hp.int_mul n z).symm

variable (p)

abbrev patch := Focus.Booth.patch p.j

lemma patch_half (hx : p.φ x ∈ p.patch) (ht : x ∈ p.d.tubes i p.aperture) :
    ∃ n, p.echo n x ∈ p.half i := by
  have h := interior_subset ((p.ground i).psi_exterior (p.sound i) hx)
  rw [show (p.d.job i).base.psi (p.φ x) = x from p.charts.psi_phi x] at h
  obtain ⟨j, n, hn⟩ := ht
  have a := (p.sound i).exterior_punct (p.ap_lt.le.trans p.wide) hn
    (((p.site i).echo_exterior p.deck _).mpr h)
  exact ⟨-n, Beam.punct_mono p.ap_half.le a⟩

/-! ## Base input -/

abbrev g := p.base.g
abbrev law := p.base.law
abbrev input (u : TenF) := (p.law.freeze u).input u
abbrev bed := p.input p.g

lemma m_lower : (forceReg c : ℝ) + 1 ≤ 2 * (p.j.m - 2) := by
  have hs := p.deck.host.feed
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.rates.m_bounds.1 2) zero_le_two)
  budget c [(abs_lt.mp hs.near).1]

lemma m_large : 4 ≤ p.j.m := by budget c [p.m_lower]

lemma g_per : Cyl.Periodic p.g p.L := p.root.solves.periodic.g

private lemma link : LawLink univ p.L p.law p.law := by
  have h := p.root.settings.periodic.move 0 p.pos 1
  rw [Int.cast_one, one_mul] at h
  exact h

lemma input_per {u} (h : Cyl.Periodic u p.L) : Cyl.Periodic (p.input u) p.L :=
  congrFun (((p.link.freeze fun _ _ => Eventually.of_forall h).input
    (fun _ _ => Eventually.of_forall h)).shift_eq)

lemma force_per {u} (h : Cyl.Periodic u p.L) : Cyl.Periodic (p.law.F u) p.L :=
  congrFun ((p.link.F fun _ _ => Eventually.of_forall h).shift_eq)

lemma fixed_reg (hx : x ∈ p.D.wedge) :
    CAt ⊤ (Focus.Booth.fixed p.j) (p.φ x) :=
  p.root.fixed_smooth (p.φ x)
    ((p.charts.phi_tube (by norm_num)).mpr (p.root.valid.small hx))

lemma data_reg (u) (hx : x ∈ p.D.wedge) :
    CAt ⊤ (p.law.freeze u).data (p.φ x) := by
  have h := p.fixed_reg hx
  have g : CAt ⊤ (Focus.Booth.lab (p.law.freeze u)) (p.φ x) := by
    change CAt ⊤ (Focus.Booth.lab (p.j.base.law.freeze u)) _
    rw [Focus.Booth.lab_freeze]
    exact (h.fst.add (p.root.ia.cd u).contDiffAt).prodMk
      (h.snd.fst.prodMk ((h.snd.snd.add (p.root.cap.cd u).contDiffAt).sub
        (p.root.ic.cd _).contDiffAt))
  exact Frozen.data_cAt (by rw [top_add]; exact g.fst) g.snd.fst g.snd.snd

abbrev domain := p.base.domain

lemma g_reg : COn (mid c) p.g p.domain := p.root.solves.reg.g_domain

lemma g_two (hx : x ∈ p.D.wedge) : CAt 2 p.g (p.φ x) :=
  (p.g_reg _ ⟨x, hx, rfl⟩).lower (by budget c [])

lemma temporal (hx : x ∈ p.D.wedge) : Temporal (tensor p.g (p.φ x)) :=
  p.root.lab_temporal ⟨x, hx, rfl⟩

lemma good_input (hx : x ∈ p.D.wedge) : (p.bed (p.φ x)).Good :=
  Inp.good_of_temporal (p.temporal hx)

lemma bed_cont (hx : x ∈ p.D.wedge) : ContinuousAt p.bed (p.φ x) :=
  (Frozen.input_cAt (k := 0) (by simpa using p.g_two hx)
    ((p.data_reg p.g hx).lower le_top)).continuousAt

lemma bed_reg (hx : x ∈ p.arena) : CAt ⊤ p.bed (p.φ x) :=
  Frozen.input_cAt (by rw [top_add]; exact p.root.lab _ ⟨x, hx, rfl⟩) (p.data_reg p.g hx.1)

end Show

variable {K : Scale} {y : ℋ Pt} {s d : ℋ ℝ}

lemma variations_congr {x} {u v : TenF} (h : u =ᶠ[𝓝 x] v) :
    variations u x = variations v x :=
  Frozen.input_congr_at h rfl

lemma variations_bound (hd : K.g.Dom (1 : ℋ ℝ) d)
    {v : ℋ TenF} (hv : K.g.Sym ⊤ v y (fun _ => d) s) :
    K.g.Sym ⊤ (variations v) y (fun _ => d) (s * d^2) := by
  apply Gauge.Sym.pi
  intro i
  cases i with
  | g i => exact (hv.apply i).mono (by dominance)
  | p j i => exact ((hv.pd j le_top).apply i).mono (by dominance)
  | q j k i => exact (((hv.pd k le_top).pd j le_top).apply i).mono (by dominance)
  | data i => simp only [variations_data]; exact Gauge.Sym.zero

lemma Muffled.variations (hd : K.g.Dom (1 : ℋ ℝ) d) {v : ℋ TenF} (hv : Muffled K y d s v) :
    Muffled K y d (s * d^2) (variations v) :=
  fun q => (variations_bound hd (hv q)).mono (by dominance)

namespace Show
variable {p : Show c} [c.Ready] {x : Pt}

namespace Near
variable (h : p.Near x y)
include h

lemma bed_cv : Cv (p.bed y) (p.bed (p.φ x)) := h.cv.post (p.bed_cont h.wedge)

lemma calm (hx : x ∈ p.arena) : Calm p.K y p.bed :=
  ⟨fixed_slow h.cv (p.bed_reg hx), _, h.bed_cv, p.good_input hx.1⟩

omit [c.Ready] in
private lemma one_inv : p.K.g.Dom (1 : ℋ ℝ) (p.ρ y)⁻¹ := by
  dominance only [h.rp, p.r_one y]

-- Pull back the regular + tail description at a point in the strip;
-- outside the strip there is no tail. Used in `bed` to cover data even
-- near the wedge source where no all-orders smoothness is available.

private lemma g_split :
    ∃ u : ℋ TenF, Slow p.K y 1 u ∧
      p.K.g.Sym ⊤ (p.g - u) y (fun _ => (p.ρ y)⁻¹) ((p.ρ y)^p.j.m) := by
  let z : ℋ Pt := p.ψ y
  have he : p.g = p.base.G ∘ p.ψ := funext fun z => congrArg p.g (p.charts.phi_psi z).symm
  rw [he]
  have fit := fixed_fits (K := p.K) h.cv (p.charts.psi_reg _) .refl
  have ws := p.deck.smooth.smooth
  by_cases hs : Ev (z ∈ p.D.strip)
  · obtain ⟨a, ha⟩ := ws.split
    have hr := ha.regular z (hs.mono fun g => ⟨trivial, p.root.sound.strip_subset_cove g⟩)
    have ht := ha.pure.band z ((hs.and h.mem).mono fun g => ⟨trivial, g.1, g.2.2⟩)
    refine ⟨a ∘ p.ψ, fit.postSym hr.of_ordinary, ?_⟩
    refine (fixed_fits h.cv (p.charts.psi_reg _) h.one_inv).postSym
      (v := p.base.G - a) ((ht.of_ordinary.mono ?_).cost ?_)
    · refine Gauge.Dom.congr_right .refl (hs.mono fun hy => ?_)
      change 1 * p.j.D.ρ z ^ p.j.m = p.j.ρ z ^ p.j.m
      rw [one_mul, Job.ρ, ite_eq_left (show z ∈ p.j.D.strip from hy)]
    · intro i
      refine (h.cost i).congr ?_
      exact hs.mono fun hy => congrFun (ite_eq_left hy) i
  · have ho := ws.outside z (((Ev.not_iff.mpr hs).and h.mem).mono fun g =>
      ⟨trivial, g.2.1, g.1⟩)
    refine ⟨_, fit.postSym ho.of_ordinary,
      Gauge.Sym.zero.congr (Ev.all (EventuallyEq.of_eq (sub_self _)))⟩

lemma bed : p.Bound y 1 p.bed := by
  have hg : p.Bound y 1 (variations p.g) := by
    obtain ⟨u, hu, hv⟩ := h.g_split
    have hv' : p.Bound y 1 (variations (p.g-u)) :=
      ((variations_bound h.one_inv hv).cost (fun _ => show p.K.g.Dom
        (p.ρ y)⁻¹ (p.cap y) by unfold cap; dominance)).mono
          (by dominance only [h.rp, p.r_one y, p.m_large])
    refine (hv'.add (((variations_bound (d := 1) .refl hu).cost
      (fun _ => h.co)).mono (by dominance))).congr ?_
    evt [hv.uc.near_top 2, hu.uc.near_top 2] with gv gu
    filter_upwards [gv, gu] with z vz uz
    unfold variations
    rw [← Frozen.input_add 0 vz uz, sub_add_cancel]
  apply Gauge.Sym.pi
  intro i
  cases i with
  | g i => exact hg.apply (.g i)
  | p j i => exact hg.apply (.p j i)
  | q j l i => exact hg.apply (.q j l i)
  | data i =>
    exact ((fixed_slow h.cv (p.data_reg p.g h.wedge)).cost fun _ => h.co).apply i

end Near

/-! ## Two-jet costs for singles -/

abbrev loud (p : Show c) : ℋ ℝ := p.K.val ^ 8

/-- Size of each single after spending two derivatives. This will
serve as the fee per parameter derivative: in particular the mixed
error will have twice the tail decay. -/
abbrev vol (p : Show c) (y : ℋ Pt) : ℋ ℝ := p.loud * p.ρ y ^ (p.j.m - 2)

def source (p : Show c) : ℋ FourVoices :=
  crossF p.bed (p.line false) (p.line true)

namespace Near
variable (h : p.Near x y)
include h

lemma vu : p.K.g.Dom (p.vol y) p.loud := by
  unfold vol
  dominance only [h.rp, p.r_one y, p.m_large]

lemma vl (hx : x ∈ p.D.punct) : p.K.g.Dom p.loud (p.vol y) := by
  unfold vol
  dominance only [h.rp, p.r_one y, h.ru hx]

omit [c.Ready] in
lemma budget : p.K.g.Dom (p.st y * p.cap y ^ 2) (p.vol y) := by
  unfold vol loud st cap
  dominance only [h.rp]

lemma cast_line (i) : p.Bound y (p.vol y) (castOne (p.line i)) :=
  Gauge.Sym.pi fun a =>
    (variations_bound h.co ((h.line i).apply a)).mono h.budget

lemma cast_dim {i} (g : p.Dim i (p.ψ y)) :
    p.Low y (p.vol y) (castOne (p.line i)) :=
  Muffled.pi fun a => (((h.low_line g).proj a).variations h.co).mono h.budget

lemma low_source (hx : x ∉ p.active) :
    p.Low y (p.vol y ^ 2) p.source := by
  obtain ⟨i, g⟩ := h.outside hx
  intro q
  refine Gauge.Sym.pi fun a => Gauge.Sym.pi fun b => ?_
  have d := h.bed.drift.post_smooth_cv h.bed_cv (d₂F_reg (p.good_input h.wedge))
  cases i
  · exact ((d.eval_unit ((h.cast_dim g q).apply a)).eval
      ((h.cast_line true).apply b)).mono (by dominance)
  · exact ((d.eval_unit ((h.cast_line false).apply a)).eval
      ((h.cast_dim g q).apply b)).mono (by dominance)

lemma source_silent (hm : x ∈ p.arena) (hx : x ∉ p.active) : Silent p.K y p.source :=
  h.silent hm.2 (h.low_source hx) 16 (by
    have := h.vu
    unfold loud at this
    dominance only [this])

end Near

/-! ## Non-characteristic interaction -/

variable (p)

/-- Slightly larger overlap on which the interaction is elliptic. -/
abbrev hall := p.gate (p.w/2)

omit [c.Ready] in
lemma hall_spec (hx : x ∈ p.hall) : x ∈ p.arena ∧ ∀ i, x ∈ p.half i :=
  let h := p.gate_spec p.half_lt.le hx
  ⟨h.1, h.2.2⟩

omit [c.Ready] in
lemma hall_cross (hx : x ∈ p.hall) :
    (p.s.glass x).inv.bil (grad4 (p.d.phase false) x) (grad4 (p.d.phase true) x) ≠ 0 :=
  (p.setup.overlap x hx.1.2 (fun i =>
    p.tubes_mono i p.half_lt.le (hx.2 i))).2.2

private lemma bil_score (hx : x ∈ p.hall) (i l) :
    Mat.bil (unpack (invTen (p.g (p.φ x))))
      (grad4 (p.score i) (p.φ x)) (grad4 (p.score l) (p.φ x)) =
      (p.a i).wave * ((p.a l).wave * (p.s.glass x).inv.bil
        (grad4 (p.d.phase i) x) (grad4 (p.d.phase l) x)) := by
  let m := jac p.φ x
  have hp : p.base.pull x = pullSym m (p.g (p.φ x)) := pullTen_eq ..
  have grad (t) : m.tp.mv (grad4 (p.score t) (p.φ x)) = grad4 (p.note t) x := by
    have e : p.note t = p.score t ∘ p.φ :=
      funext fun u => congrArg (p.note t) (p.charts.psi_phi u).symm
    rw [e]
    exact (pull_cov_grad ((p.charts.phi_reg _).diff le_top)
      ((p.score_moves ((p.hall_spec hx).2 t)).reg.diff le_top)).symm
  have hm : m.det ≠ 0 := (p.charts.phi_det le_top x).ne'
  rw [← inv_bil_pull hm, ← hp, grad, grad, invTen_unpack]
  unfold note tunes
  rw [grad4_smul, grad4_smul, Pi.smul_apply, Pi.smul_apply,
    Mat.bil_smul_left, Mat.bil_smul_right]
  rfl

abbrev interval (b) := mix b (p.score false) (p.score true)

lemma beat_reg (hx : x ∈ p.hall) (b) : CAt ⊤ (p.interval b) (p.φ x) :=
  let hs i := (p.score_moves ((p.hall_spec hx).2 i)).reg
  (hs _).add (contDiffAt_const.smul (hs _))

lemma beat_nonnull (hx : x ∈ p.hall) (b) :
    let v := grad4 (p.interval b) (p.φ x)
    Raw.bil (invTen (p.g (p.φ x))) v v ≠ 0 := by
  let M : Mat 4 := unpack (invTen (p.g (p.φ x)))
  let v i := grad4 (p.score i) (p.φ x)
  have bs : M.bil (v true) (v false) = M.bil (v false) (v true) := Raw.bil_comm _ _ _
  have hg := (p.hall_spec hx).2
  have bh (i) : M.bil (v i) (v i) = 0 := by
    unfold M v
    rw [p.bil_score hx, (p.eikonal (p.half_sub (hg i))).1, mul_zero, mul_zero]
  have hs i : CAt 1 (p.score i) (p.φ x) := (p.score_moves (hg i)).reg.lower le_top
  dsimp only [interval, mix]
  have ht : CAt 1 (sign b • p.score true) _ := (hs true).const_smul (sign b)
  rw [grad4_add (hs _) ht, grad4_smul, Pi.smul_apply]
  change M.bil (v false + sign b • v true) (v false + sign b • v true) ≠ 0
  simp only [Mat.bil_add_left, Mat.bil_smul_left, Mat.bil_add_right, Mat.bil_smul_right,
    bh, bs, smul_eq_mul, mul_zero, zero_add, add_zero, ← two_mul]
  have nz : sign b ≠ 0 := by cases b <;> simp [sign, pair]
  refine mul_ne_zero two_ne_zero (mul_ne_zero nz ?_)
  unfold M v
  rw [p.bil_score hx]
  exact mul_ne_zero (p.aims _).1 (mul_ne_zero (p.aims _).1 (p.hall_cross hx))

lemma beat_grad (hx : x ∈ p.hall) (b) :
    grad4 (p.interval b) (p.φ x) ≠ 0 := by
  intro e
  apply p.beat_nonnull hx b
  simp [e, Raw.bil]

variable {p}

lemma Near.regular (h : p.Near x y) (hx : x ∈ p.hall) :
    Duet.Regular p.K y p.bed (p.score false) (p.score true) := by
  obtain ⟨hm, hg⟩ := p.hall_spec hx
  have hs (i) : Slow p.K y 1 (p.score i) :=
    fixed_slow h.cv (p.score_moves (hg i)).reg
  refine ⟨h.calm hm, hs _, hs _, fun b => ?_⟩
  have good := p.good_input hm.1
  have hp : price p.bed (p.interval b) (p.φ x) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero good.2) (p.beat_nonnull hx b))
  have hr : CAt ⊤ (price p.bed (p.interval b)) (p.φ x) :=
    (symbol_reg good _).comp (f := fun z => (p.bed z, grad4 (p.interval b) z)) _
      ((p.bed_reg hm).prodMk (grad4_cAt (by rw [top_add]; exact p.beat_reg hx b)))
  exact ⟨h.cv.ev (hr.continuousAt.eventually_ne hp).eventually_nhds,
    fixed_slow h.cv (hr.inv hp)⟩

lemma Near.duo_source (h : p.Near x y) (hx : x ∈ p.hall) :
    Duo p.K y (p.K.val^2) (p.score false) (p.score true) p.source :=
  let a := p.hall_spec hx
  let g := h.regular hx
  cross_bound g.calm g.left g.right (h.wave (a.2 _)) (h.wave (a.2 _))

/-! ## The mixed correction -/

variable {u v : ℋ FourVoices}

/-- Residual mixed wave error, with frozen data. -/
def noise (p : Show c) (u : ℋ FourVoices) : ℋ FourVoices :=
  p.source + linear p.bed u

/-- Same as silent, but paying a weight at points extremely close to the axis. -/
abbrev Faint (p : Show c) (y : ℋ Pt) (u : ℋ FourVoices) :=
  Muffled p.K y 1 (p.vol y ^ 2) u

lemma Near.to_silent (h : p.Near x y) (g : p.Faint y u) : Silent p.K y u := by
  have hv := h.vu
  unfold loud at hv
  exact g.pay 16 (by dominance only [hv])

lemma Near.to_faint (h : p.Near x y) (hx : x ∈ p.D.punct)
    (g : Silent p.K y u) : p.Faint y u := by
  have hv := h.vl hx
  unfold loud at hv
  exact g.mono (by dominance only [hv])

/-- Local criterion (in the central slab), also used on the way to
constructing the final mixed wave. On the suspected overlap, solve
elliptically with a wave of the right phase and size; off it, be
negligible. The criterion is tested at nearstandard points. -/
structure Seat (p : Show c) (x : Pt) (y : ℋ Pt) (u : ℋ FourVoices) : Prop where
  mix : x ∈ p.active → Duo p.K y 1 (p.score false) (p.score true) u
  cancel : x ∈ p.active → p.Faint y (p.noise u)
  off : x ∉ p.active → p.Faint y u

omit [c.Ready] in
lemma noise_germ (he : Ev (u =ᶠ[𝓝 y] v)) :
    Ev (p.noise u =ᶠ[𝓝 y] p.noise v) := by
  evt [he]
  filter_upwards [he.eventuallyEq_nhds] with z hz
  funext i l
  exact congrArg (fun r => p.source z i l + diffF (p.bed z) r)
    (variations_congr (u := fun z => u z i l) (v := fun z => v z i l)
      (hz.mono fun _ h => congrArg (fun f => f i l) h))

omit [c.Ready] in
lemma Seat.congr (g : p.Seat x y u) (he : Ev (v =ᶠ[𝓝 y] u)) : p.Seat x y v where
  mix a := (g.mix a).congr he
  cancel a := (g.cancel a).congr (noise_germ he)
  off a := (g.off a).congr he

private lemma on_hall (hy : Ev (p.ψ y ∈ p.hall)) :
    ∃ x ∈ p.hall, p.Near x y := by
  obtain ⟨x, hx, cv⟩ := exists_cv_mem (p.compact_gate p.half_lt.le) hy
  exact ⟨x, hx, (cv.post (p.charts.phi_reg x).continuousAt).congr_ev
      (Ev.all (p.charts.phi_psi y)),
    hy.mono fun h => (p.hall_spec h).1⟩

/-- Local solution in an open margin of the aperture overlap. Off that
overlap it's silent: the linear wave operator applied to it is silent
and we are in the elliptic region. -/
private lemma start (p : Show c) :
    ∃ u, ∀ (x : Pt) (y : ℋ Pt) (_ : p.Near x y)
      (_ : x ∈ interior p.margin), p.Seat x y u := by
  obtain ⟨u, hu⟩ := resolve (S := p.ψ ⁻¹' p.hall) p.source
    (fun _ hy => by obtain ⟨_, hx, h⟩ := on_hall hy; exact h.regular hx)
    (fun _ hy => by obtain ⟨_, hx, h⟩ := on_hall hy; exact h.duo_source hx)
  refine ⟨u, fun x y h hx => ?_⟩
  have hm := p.margin_gate (interior_subset hx) h.wedge
  have ha := (p.hall_spec hm).1
  obtain ⟨duo, sm⟩ := hu y (((h.aligned.ev (mem_interior_iff_mem_nhds.mp hx)).and h.mem).mono
    fun g => p.margin_gate g.1 g.2.1)
  refine ⟨fun _ => duo, fun _ => h.to_faint ha.2 sm, fun hn =>
    h.to_faint ha.2 ((h.regular hm).negligible duo ?_)⟩
  exact (sm.sub (h.source_silent ha hn)).congr
    (Ev.all (Eventually.of_forall fun _ => (add_sub_cancel_left _ _).symm))

/-- Germ support in the echo tube intersection. -/
def audibleSet (p : Show c) := {x | ∀ i, x ∈ p.d.tubes i p.w}

omit [c.Ready] in
lemma audible_punct (hm : x ∈ p.audibleSet) : x ∈ p.D.punct :=
  p.punct_of le_rfl (hm true)

variable (p)

private lemma loop {E : Type} [Zero E] (f : Pt → E)
    (hf : tsupport f ⊆ {x | |x 0| < p.L/3}) :
    ∃ g, Cyl.Periodic g p.L ∧ ∀ x ∈ p.slab, g =ᶠ[𝓝 x] f := by
  let w := shiftBlock (-(p.L/2)) p.L
  refine ⟨fun y => f (y - X.cons (w y) 0), fun z => ?_, fun x hx => ?_⟩
  · have h : w (z + X.cons p.L 0) = w z + p.L := by
      simpa only [Int.cast_one, one_mul] using shiftBlock_shift (-(p.L/2)) z p.pos 1
    dsimp only
    rw [h, tick_add, add_sub_add_right_eq_sub]
  · apply repeat_uniform (t := -(p.L/2)) (tw := fun _ => id)
      _ (fun _ => rfl) (fun _ => rfl) p.pos
    · rw [p.window]; exact abs_le.mp hx
    · rw [p.window]
      intro z hz
      exact notMem_tsupport_iff_eventuallyEq.mp fun hm =>
        hz (abs_lt.mp (lt_trans (hf hm) (by price only [p.pos])))

/-- Periodize any operator supported in the margin, retaining its
germ identity as operator on the slab. -/
private lemma roll {E : Type} [Zero E] (f : Pt → E)
    (hf : tsupport f ⊆ p.ψ ⁻¹' interior p.margin) :
    ∃ g, Cyl.Periodic g p.L ∧
      (∀ z, p.ψ z ∉ p.audibleSet → g =ᶠ[𝓝 z] 0) ∧
      ∀ z ∈ p.slab, g =ᶠ[𝓝 z] f := by
  have time : tsupport f ⊆ {x | |x 0| < p.L/3} := by
    intro z hz
    change |z 0| < _
    rw [← p.base.psi_time z]
    exact (interior_subset (show p.ψ z ∈ interior p.margin from hf hz)).1
  obtain ⟨g, hp, eq⟩ := p.loop f time
  refine ⟨g, hp, fun z hz => ?_, eq⟩
  obtain ⟨n, hn⟩ := p.exists_echo z
  have miss : p.echo n z ∉ tsupport f := by
    intro hm
    have hr : p.ψ (p.echo n z) ∈ p.margin := interior_subset (hf hm)
    rw [show p.ψ (p.echo n z) = p.echo n (p.ψ z) from p.charts.psi_shift n z] at hr
    exact hz fun i => ((p.d.job i).echo_tubes n).mp
      (p.tube_sub i _ (Beam.punct_tube (p.half_sub (mem_iInter.mp hr.2 i))))
  have e := (eq _ hn).trans (notMem_tsupport_iff_eventuallyEq.mp miss)
  exact ((p.j.echo_reg n z).continuousAt.eventually e).mono fun y hy =>
    (hp.int_mul n y).symm.trans hy

private lemma mask (χ : Pt → ℝ)
    (hc : Weak.Test (p.ψ ⁻¹' interior p.margin) χ)
    (eq : ∀ x ∈ p.gate p.aperture, ∀ᶠ z in 𝓝 (p.φ x), χ z = 1)
    (hs : x ∈ p.slab) (h : p.Near x y)
    (hv : x ∈ interior p.margin → p.Seat x y v) :
    p.Seat x y (fun z => χ z • v z) := by
  by_cases ha : x ∈ p.active
  · have g := p.gate_active.mpr ⟨ha, hs⟩
    refine (hv (p.margin_basis g)).congr ((h.cv.ev (eq x g).eventually_nhds).mono fun e => ?_)
    exact e.mono fun z hz => by simp [hz]
  refine ⟨fun hy => (ha hy).elim, fun hy => (ha hy).elim, fun _ => ?_⟩
  by_cases hm : p.φ x ∈ tsupport χ
  · have hr : p.ψ (p.φ x) ∈ interior p.margin := hc.supp hm
    rw [show p.ψ (p.φ x) = x from p.charts.psi_phi x] at hr
    exact fun q => ((fixed_slow h.cv hc.smooth.contDiffAt).smul
      ((hv hr).off ha q)).mono (by dominance)
  refine Muffled.zero.congr ?_
  have e := h.cv.ev (notMem_tsupport_iff_eventuallyEq.mp hm).eventually_nhds
  exact e.mono fun he => he.mono fun z hz => by simp [hz]

/-- Raw periodic solution. The estimates hold through the wedge boundary;
the solution will be re-extended. -/
theorem perform :
    ∃ u : ℋ FourVoices,
      Ev (Cyl.Periodic u p.L) ∧
      Ev (∀ y, p.ψ y ∉ p.audibleSet → u =ᶠ[𝓝 y] 0) ∧
      ∀ (x : Pt) (y : ℋ Pt) (_ : x ∈ p.slab) (_ : p.Near x y), p.Seat x y u := by
  have co := (p.compact_gate p.ap_lt.le).image p.charts.homeo.continuous
  obtain ⟨χ, hc, eq⟩ := Weak.exists_test_one
    (D := p.charts.homeo.symm ⁻¹' interior p.margin) co (by
      rw [← Homeomorph.image_eq_preimage_symm, ← Homeomorph.image_interior, interior_interior]
      exact image_mono p.margin_basis)
  obtain ⟨g, hp, off, hg⟩ := p.roll (fun z => χ z • (fun v : FourVoices => v z))
    ((tsupport_smul_subset_left ..).trans hc.supp)
  obtain ⟨v, hv⟩ := p.start
  refine ⟨fun z => g z v, Ev.all (fun z => congrFun (hp z) v), Ev.all (fun z hz =>
    (off z hz).mono fun _ h => congrFun h v), fun x y hs h => ?_⟩
  refine (p.mask χ hc (fun x hx => eq _ ⟨x, hx, rfl⟩) hs h (hv x y h)).congr ?_
  have hs' : p.φ x ∈ p.slab := by
    change |p.base.phi x 0| ≤ _
    rwa [p.base.phi_time]
  exact (h.cv.ev (hg _ hs').eventually_nhds).mono fun e =>
    e.mono fun _ a => congrFun a v

variable {p}

lemma in_hall (p : Show c) (ha : x ∈ p.active) (hx : x ∈ p.slab) :
    x ∈ p.hall :=
  p.margin_gate (interior_subset (p.margin_basis (p.gate_active.mpr ⟨ha, hx⟩))) ha.1

omit [c.Ready] in
lemma active_punct (ha : x ∈ p.active) : x ∈ p.D.punct :=
  p.punct_of p.ap_lt.le (ha.2 true)

lemma Seat.fast (s : p.Seat x y u) (h : p.Near x y) (hs : x ∈ p.slab) :
    Fast p.K y 1 u := by
  by_cases ha : x ∈ p.active
  · have g := h.regular (p.in_hall ha hs)
    exact (s.mix ha).fast g.left g.right
  exact ((h.to_silent (s.off ha)).fast 0).mono (by dominance)

omit [c.Ready] in
lemma Near.cast_low (h : p.Near x y) (g : p.Faint y u) :
    p.Low y (p.vol y ^ 2) (castTwo u) :=
  Muffled.pi fun i => Muffled.pi fun j =>
    ((((g.proj i).proj j).variations .refl).cost h.co).mono (by dominance)

lemma Seat.low_noise (s : p.Seat x y u) (h : p.Near x y) :
    p.Low y (p.vol y ^ 2) (p.noise u) := by
  by_cases ha : x ∈ p.active
  · exact (s.cancel ha).cost h.co
  have d := h.bed.drift.post_smooth_cv h.bed_cv (dF_reg (p.good_input h.wedge))
  have g := h.cast_low (s.off ha)
  refine (h.low_source ha).add ?_
  exact Muffled.pi fun i => Muffled.pi fun j q => d.eval_unit (((g q).apply i).apply j)

/-! ## Interior estimates, extension and periodicity -/

variable (p)

omit [c.Ready] in
lemma lab_slab : p.base.lab univ = p.domain := p.base.lab_univ

lemma mem_domain : x ∈ p.domain ↔ p.ψ x ∈ p.D.wedge :=
  p.charts.mem_domain

lemma echo_domain (n) : p.echo n x ∈ p.domain ↔ x ∈ p.domain :=
  p.charts.domain_shift p.root.valid n

lemma echo_interior (n) (hx : x ∈ interior p.domain) :
    p.echo n x ∈ interior p.domain := by
  refine Job.Venue.Sound.echo_pull_interior (j := p.j) (n := -n) (s := p.domain)
    (fun _ h => (p.echo_domain (-n)).mp h) ?_
  rwa [show p.j.echo (-n) (p.echo n x) = x from p.j.echo_neg_echo n x]

omit [c.Ready] in
lemma interior_arena : interior p.arena = interior p.D.wedge :=
  subset_antisymm (interior_mono inter_subset_left)
    (interior_maximal (subset_inter interior_subset p.root.sound.interior_punct_wedge)
      isOpen_interior)

lemma interior_domain : x ∈ interior p.domain ↔ p.ψ x ∈ interior p.arena := by
  rw [p.interior_arena]
  change x ∈ interior (p.charts.homeo '' p.D.wedge) ↔ _
  rw [← p.charts.homeo.image_interior, p.charts.homeo.image_eq_preimage_symm]
  rfl

/-- A Near test at an interior hyperpoint; the standard part needn't be interior. -/
structure Room (x : Pt) (y : ℋ Pt) : Prop extends p.Near x y where
  inside : Ev (y ∈ interior p.domain)

lemma room_of (cv : Cv y (p.φ x)) (hi : Ev (y ∈ interior p.domain)) :
    p.Room x y :=
  ⟨⟨cv, hi.mono fun h => interior_subset (p.interior_domain.mp h)⟩, hi⟩

lemma Room.echo {p : Show c} (h : p.Room x y) (n) :
    p.Room (p.echo n x) (p.echo n y) :=
  ⟨h.toNear.echo n, h.inside.mono fun hx => p.echo_interior _ hx⟩

lemma in_room {z} (hz : z ∈ p.patch) (cv : Cv y z) : p.Room (p.ψ z) y := by
  have hv := p.interior_domain.mpr (p.root.psi_arena hz)
  apply p.room_of _ (cv.ev (isOpen_interior.mem_nhds hv))
  rwa [show p.φ (p.ψ z) = z from p.charts.phi_psi z]

lemma through (hy : Ev (y ∈ p.domain)) :
    ∃ (n : ℋ ℤ) (x : Pt), x ∈ p.D.wedge ∧ x ∈ p.slab ∧ Cv (p.echo n y) (p.φ x) := by
  let n : ℋ ℤ := (p.exists_echo y).choose
  have hm : Ev (p.echo n y ∈ p.φ '' (p.D.wedge ∩ p.slab)) := by
    evt [hy]
    obtain ⟨x, hx, e⟩ := (p.echo_domain n).mpr hy
    have hs : p.base.phi x ∈ p.slab := e.symm ▸ (p.exists_echo _).choose_spec
    exact ⟨x, ⟨hx, show |x 0| ≤ _ from p.base.phi_time x ▸ hs⟩, e⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, cv⟩ := exists_cv_mem (p.compact_slab.image p.charts.homeo.continuous) hm
  exact ⟨n, x, hx.1, hx.2, cv⟩

lemma through_inside (hy : Ev (y ∈ interior p.domain)) :
    ∃ (n : ℋ ℤ) (x : Pt), x ∈ p.slab ∧ p.Room x (p.echo n y) := by
  obtain ⟨n, x, -, hs, cv⟩ := p.through (hy.mono fun g => interior_subset g)
  exact ⟨n, x, hs, p.room_of cv (hy.mono fun h => p.echo_interior _ h)⟩

private lemma cones : ∃ r, CKCones p.domain univ r r := by
  obtain ⟨r, hr, h⟩ := p.charts.domain_cones le_top p.root.valid
  exact ⟨_, (h.mono (min_le_left ..)).ckCones (lt_min hr zero_lt_one) (min_le_right ..)⟩

lemma domain_dense : p.domain ⊆ closure (interior p.domain) := by
  rw [p.cones.choose_spec.lipDomain.closure_interior]
  exact subset_closure

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℋ (Pt → E)} {b cost : ℋ ℝ} {m : ℕ∞}

omit [c.Ready] in
lemma periodic_sym (per : Ev (Cyl.Periodic f p.L)) (n : ℋ ℤ)
    (h : p.K.g.Sym m f (p.echo n y) (fun _ => cost) b) :
    p.K.g.Sym m f y (fun _ => cost) b := by
  unfold echo Job.echo at h
  exact h.translate.congr (per.mono fun g => Eventually.of_forall fun z => (g.int_mul n z).symm)

/-- Put the field on the whole lab cylinder; lose one derivative (only
continuous needed through the boundary). -/
theorem record [CompleteSpace E]
    (per : Ev (Cyl.Periodic f p.L)) (cont : Ev (ContinuousOn f p.domain))
    (hc : p.K.g.Dom (1 : ℋ ℝ) cost)
    (h : ∀ x ∈ p.slab, ∀ y : ℋ Pt, p.Room x y →
      p.K.g.Sym (m+1) f y (fun _ => cost) b) :
    ∃ g : ℋ (Pt → E), Ev (Cyl.Periodic g p.L ∧ EqOn g f p.domain) ∧
      ∀ y : ℋ Pt, p.K.g.Sym m g y (fun _ => cost) b := by
  have inside (y : ℋ Pt) (hy : Ev (y ∈ interior p.domain)) :
      p.K.g.Sym (m+1) f y (fun _ => cost) b := by
    obtain ⟨n, x, hx, r⟩ := p.through_inside hy
    exact p.periodic_sym per n (h x hx _ r)
  have closed : IsClosed p.domain := p.charts.domain_closed p.root.valid
  obtain ⟨r, hr⟩ := p.cones
  refine ⟨ckExtend p.domain univ r r f, ?_, fun y => ?_⟩
  · evt [per]
    refine ⟨fun y => ?_, (hr.ckExtend_eqOn f).mono subset_closure⟩
    have e (z) : z + X.cons p.L 0 ∈ p.domain ↔ z ∈ p.domain := by
      simpa only [echo, Job.echo, Int.cast_one, one_mul] using! (p.echo_domain (x := z) 1)
    rw [hr.ckExtend_period e, funext per]
  · refine Gauge.sym_ckExtend (Ev.all hr) ((Gauge.Dom.const _).trans hc) (.const _)
      (fun _ => ?_) (fun z hz => (inside z (hz.mono fun h' => h'.1)).lower (by simp))
    exact Gauge.uckAt_of_sym (Ev.all hr.lipDomain) (Ev.all isOpen_univ)
      (Ev.all (mem_univ _)) (by simpa [closed.closure_eq] using cont)
      (fun z hz => inside z (hz.mono fun g => g.1))

end

/-! ## Final mixed field -/

/-- Our periodic mixed field after extension from the lab wedge.
Local properties are now asserted only on the interior. -/
structure Album (u : ℋ FourVoices) : Prop where
  per : Ev (Cyl.Periodic u p.L)
  seat {x : Pt} {y : ℋ Pt} : p.Room x y → x ∈ p.slab → p.Seat x y u
  speed (y : ℋ Pt) : Fast p.K y 1 u
  sleeps : Ev (∀ y, p.ψ y ∉ p.audibleSet → ∀ᶠ z in 𝓝 y, z ∈ p.domain → u z = 0)

theorem publish : ∃ u, p.Album u := by
  obtain ⟨v, per, sleep, seat⟩ := p.perform
  have column (x y) (hs : x ∈ p.slab) (h : p.Near x y) : Fast p.K y 1 v :=
    (seat x y hs h).fast h hs
  have dom (y : ℋ Pt) (hy : Ev (y ∈ p.domain)) : Fast p.K y 1 v := by
    obtain ⟨n, x, -, hs, cv⟩ := p.through hy
    refine p.periodic_sym per n ?_
    by_cases hz : Ev (p.ψ (p.echo n y) ∈ p.audibleSet)
    · refine column _ _ hs ⟨cv, ?_⟩
      evt [hy, hz]
      exact ⟨p.mem_domain.mp ((p.echo_domain _).mpr hy), audible_punct hz⟩
    · exact Gauge.Sym.zero.congr
        ((sleep.and (Ev.not_iff.mpr hz)).mono fun g => g.1 _ g.2)
  have cont : Ev (ContinuousOn v p.domain) :=
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy =>
      (dom y hy).uc.continuous.mono fun g => g.continuousWithinAt
  obtain ⟨u, hu, fast⟩ := p.record (m := ⊤) (cost := p.K.val) (b := 1) per cont (by dominance)
    (fun x hs y h => by rw [top_add]; exact column x y hs h.1)
  refine ⟨u, hu.mono (fun g => g.1), fun h hs => (seat _ _ hs h.1).congr ?_, fast, ?_⟩
  · evt [h.inside, hu] with hy g
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with z hz
    exact g.2 hz
  · evt [sleep, hu]
    exact fun y hy => (sleep y hy).mono fun _ hz hm => (hu.2 hm).trans hz

namespace Album
variable {p} (l : p.Album u)
include l

lemma faint (h : p.Room x y) (ha : x ∉ p.active) : p.Faint y u := by
  obtain ⟨n, hn⟩ := p.exists_echo x
  have s := (l.seat (h.echo n) hn).off (mt (p.echo_active n).mp ha)
  have w [Cur] : p.vol (p.echo n y) = p.vol y := by
    have e : p.ρ (p.echo n y) = p.ρ y := by
      unfold ρ
      rw [show p.ψ (p.echo n y) = p.echo n (p.ψ y) from p.charts.psi_shift n y]
      exact p.j.echo_ρ ..
    unfold vol
    rw [e]
  intro q
  exact p.periodic_sym l.per n ((s q).mono
    (Gauge.Dom.congr_right .refl (Ev.all (congrArg (fun a => p.K.val ^ q * a ^ 2) w))))

lemma off (h : p.Room x y) (ha : x ∉ p.active) : Silent p.K y u :=
  h.to_silent (l.faint h ha)

lemma mix_echo (h : p.Room x y) (ha : x ∈ p.active) (n) (hn : p.echo n x ∈ p.slab) :
    Duo p.K y 1 (p.score false ∘ p.echo n) (p.score true ∘ p.echo n) u :=
  (((l.seat (h.echo n) hn).mix ((p.echo_active n).mpr ha)).comp
    (fixed_fits (t := 1) h.cv (p.j.echo_reg n _) .refl)).congr
      (l.per.mono fun hp => Eventually.of_forall fun z => (hp.int_mul n z).symm)

lemma scored (h : p.Room x y) : p.Bound y (p.vol y ^ 2) (castTwo u) := by
  by_cases ha : x ∈ p.active
  · have hv := h.vl (active_punct ha)
    unfold loud at hv
    refine Gauge.Sym.pi fun i => Gauge.Sym.pi fun j => ?_
    exact ((variations_bound (d := p.K.val) (by dominance)
      (((l.speed y).apply i).apply j)).cost (fun _ => h.ck)).mono
        (by dominance only [hv])
  · exact ((h.cast_low (l.faint h ha)) 0).mono (by dominance)

end Album
end Show

/-! ## Description on the feedback patch

Both singles and the mixed field here can be described in common
non-stationary phases. Zero waveforms can of course be given convenient
phases.
-/

structure Modes (x : Pt) (f : Bool → ScalF) : Prop where
  single (i) : Moving x (f i)
  both (b) : Moving x (mix b (f false) (f true))

variable {x : Pt} {f : ScalF}

lemma Moving.time (x) : Moving x (fun z => z 0) := by
  constructor
  · exact (ContinuousLinearMap.proj 0 : Pt →L[ℝ] ℝ).contDiff.contDiffAt
  · intro e
    have : pd 0 (fun z : Pt => z 0) x = 0 := congrFun e 0
    rw [pd_apply (f := fun y => y) _ differentiableAt_id, pd_id, axis_apply] at this
    simp at this

lemma Moving.complete (h : Moving x f) (i : Bool) : ∃ g, Modes x g ∧ g i = f := by
  let c (j : Bool) : ℝ := if j = i then 1 else 2
  refine ⟨fun j => c j • f, ⟨fun j => h.scale _ (by unfold c; split <;> norm_num), ?_⟩, by simp [c]⟩
  intro b
  rw [mix, smul_smul, ← add_smul]
  apply h.scale
  cases b <;> cases i <;> norm_num [c, sign, pair]

namespace Show
variable [c.Ready] (p : Show c)

private lemma move_echo (n) (h : Moving (p.φ (p.echo n x)) f) :
    Moving (p.φ x) (f ∘ p.echo n) := by
  rw [show p.φ (p.echo n x) = p.echo n (p.φ x) from p.charts.phi_shift n x] at h
  exact ⟨h.reg.comp _ (p.j.echo_reg n _), by rw [Job.grad4_echo]; exact h.grad⟩

variable {p} {u : ℋ FourVoices}

theorem Album.modes (l : p.Album u) (hx : p.φ x ∈ p.patch) :
    ∃ f, Modes (p.φ x) f ∧ ∀ y : ℋ Pt, p.Room x y →
      (∀ i, Solo p.K y 1 (f i) (p.line i)) ∧ Duo p.K y 1 (f false) (f true) u := by
  by_cases ha : x ∈ p.active
  · obtain ⟨n, hn⟩ := p.exists_echo x
    have hh := p.in_hall ((p.echo_active n).mpr ha) hn
    have hg := (p.hall_spec hh).2
    exact ⟨fun i => p.score i ∘ p.echo n,
      ⟨fun i => p.move_echo n (p.score_moves (hg i)),
        fun b => p.move_echo (f := p.interval b) n ⟨p.beat_reg hh b, p.beat_grad hh b⟩⟩,
      fun _ h => ⟨fun i => h.score_echo n (hg i), l.mix_echo h ha n hn⟩⟩
  have hg := interior_subset (p.root.psi_arena hx)
  rw [show p.j.base.psi (p.φ x) = x from p.charts.psi_phi x] at hg
  let hits (i) := x ∈ p.d.tubes i p.aperture
  obtain ⟨j, hj⟩ := not_forall.mp (show ¬ ∀ i, hits i from fun g => ha ⟨hg.1, g⟩)
  let i := !j
  have solo : ∃ f, Moving (p.φ x) f ∧
      ∀ y : ℋ Pt, p.Near x y → hits i → Solo p.K y 1 f (p.line i) := by
    by_cases hi : hits i
    · obtain ⟨n, hn⟩ := p.patch_half hx hi
      exact ⟨_, p.move_echo n (p.score_moves hn), fun _ h _ => h.score_echo n hn⟩
    exact ⟨_, Moving.time _, fun _ _ hi' => (hi hi').elim⟩
  obtain ⟨g, mv, hv⟩ := solo
  obtain ⟨f, hf, rfl⟩ := mv.complete i
  refine ⟨f, hf, fun y h => ⟨fun t => ?_, ?_⟩⟩
  · by_cases ht : hits t
    · obtain rfl : t = i := Bool.eq_not_of_ne (fun e => hj (e ▸ ht))
      exact hv y h.1 ht
    exact ((h.line_silent hg.2 ht).solo (fixed_slow h.cv (hf.single _).reg) 0).mono
      (by dominance)
  · exact ((l.off h ha).duo (fixed_slow h.cv (hf.single _).reg)
      (fixed_slow h.cv (hf.single _).reg) 0).mono (by dominance)

end Show

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duet
