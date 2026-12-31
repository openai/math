module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Pilot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight.PathGout

/-!
# Short-link kernel theorem

Here we handle the last two configurations (self and sibling) by
actually zooming the experiment in falling scales. We then conclude the
proof of the kernel theorem.

* `Lab`: deterministic zoom setup (`T` is the terminal time in zoom units,
  with the reader window beginning after `-T`).
* `Zoom`: high families of these setups. We arrange a sweep in the flat
  limiting geometry. Use the same kernel estimates as in the separated
  case; now we only need the clean kernel conclusion (`heard`).
* Return to the physical windows. Provides `Signal.API` at the end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Bichar EAlg Stab.Port Ultra Filter Set MeasureTheory
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Stab.Port.Control (Desk)
open Flight StationPair

/-! ## A zoom window -/

/-- Params: (reader frame, sender proper time). -/
abbrev Knob := Enlarge.Frame × ℝ

/-- Signed zoom experiment with controlled parameters. We only need its
physical interpretation at positive scales. For instance, we can run the
local waves in zoom coordinates, with source always starting at the new
origin time and reader fan continued to all small parameters using the
`Enlarge` secants. When we need the physical interpretation, `Targets`
selects a pair of labels and checks that the scale is positive. `Usable`
helps justify matching back by `Volley`'s zoom covariance (short window). -/
structure Lab where
  s : StationPair
  T : ℝ
  knob : Dial → Knob

namespace Lab

def seed (δ : V 4) : Knob := (Enlarge.frozen δ, 0)

variable (x : Lab) (θ : Dial)

def rx := (x.knob θ).1
def r := (x.knob θ).2
def σ := (x.rx θ).1

def emitter : Enlarge.Frame := (x.σ θ, x.r θ, 0)
def label (θ : Dial) : V 3 := tx 0 (sp θ.1)

/-- Physical emission event. -/
def center := x.s.a.center x.s.g (x.r θ)

def clock (t : ℝ) := x.center θ 0 + x.σ θ * t

def input (y : V 4) : V 4 := tx (x.clock θ (y 0)) (Enlarge.label (x.rx θ) (sp y))

def packet : Desk := (x.r θ, sp θ.1)

def send (t : ℝ) : V 4 := tx (x.clock θ t) (desk.symm (x.packet θ))

def path (t : ℝ) := Enlarge.map x.s.g x.s.a (x.emitter θ) (tx t (label θ))

def slab : Slab where
  Q θ := Volley.zoom x.s.Q (x.center θ) (x.σ θ)
  s θ := ⟨0, x.path θ, fun t ↦ charge x.s.g x.s.a (x.send θ t)⟩
  T := x.T
  cut := -x.T
  c := 1
  L := 2*x.T
  price := 1

def fan : Fan where
  lo := -x.T/3
  hi := -x.T/4
  stop := Enlarge.stop x.s.g x.s.b (x.rx θ)
  x := Enlarge.map x.s.g x.s.b (x.rx θ)
  time_x _ := rfl
  amp y := x.s.F.amp (x.input θ y)

def Fits := Enlarge.Fits x.s.g x.s.b (x.center θ) (x.rx θ)

lemma fits_a : Enlarge.Fits x.s.g x.s.a (x.center θ) (x.emitter θ) :=
  (show x.center θ = x.center θ + x.σ θ • (0 : V 4) by rw [smul_zero, add_zero])

lemma start : (x.s.S (x.packet θ)).start = x.center θ 0 := rfl

lemma view : Volley.View (x.s.S (x.packet θ)) (x.center θ) (x.σ θ) x.T (x.slab.s θ) := by
  refine ⟨?_, fun t _ ↦ ?_, fun _ _ ↦ beam_amt ..⟩
  · rw [start]; exact (by change _ = _ + _ * 0; rw [mul_zero, add_zero])
  · have h := (x.fits_a θ).map_eq (tx t (label θ))
    refine (beam_path ..).trans ?_
    simp only [tx_zero, sp_tx, label, Enlarge.label, Fan.relabel, mul_zero, add_zero] at h
    exact h

structure Targets (z : Leads) (l : V 3) : Prop where
  positive : 0 < x.σ θ
  packet : z.2 = x.packet θ
  receiver : Enlarge.label (x.rx θ) l = desk.symm z.1

structure Usable : Prop where
  pos : 0 < x.T
  fits : x.Fits θ
  small : x.σ θ ≤ 0.1
  rad : rad (sp (x.center θ)) ≤ 0.16
  time : x.clock θ x.T ≤ x.s.T
  later : x.s.F.hi ≤ x.clock θ (-x.T/3)
  inside : Volley.Inside x.T (x.slab.s θ) 0.02
  runs : Volley.Runs x.T (x.slab.s θ)

variable {x θ} {z : Leads} {l : V 3}

lemma film (h : x.Targets θ z l) (hu : x.Usable θ) :
    x.s.Film z (x.fan θ) (x.center θ) (x.σ θ) (x.rx θ).2.1 l := by
  have hf := show Enlarge.Fits .. from hu.fits
  refine ⟨h.positive, h.receiver, hf.stop_eq, fun y ↦ ⟨hf.map_eq y, rfl⟩,
    .inr ⟨hu.later, ?_⟩⟩
  rw [h.packet, start]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos h.positive.le
    (show -x.T/4 ≤ 0 by linarith only [hu.pos]))

variable [Volley.API]

def height (M : ℝ) := (Volley.ok.covaries_zoom M).choose

lemma height_pos (M) : 0 < height M := (Volley.ok.covaries_zoom M).choose_spec.1

lemma bridge [Fan.API] {M} (h : x.Targets θ z l)
    (hu : x.Usable θ)
    (hz : x.s.Ready z)
    (hm : ∀ᶠ v in 𝓝 l, Enters (x.fan θ) x.T v)
    (hs : Sharp 0 M x.s.Q)
    (ht : x.T ≤ height M) :
    x.s.radio.Bridge z 1 (x.fan θ) (x.slab.w θ) l := by
  refine hz.bridge (b := x.slab) (film h hu) zero_lt_one hm
    ((Volley.ok.covaries_zoom M).choose_spec.2
      (Volley.ok.adj_windy hz.windy) hs hz.runs hu.runs ?_ h.positive hu.small
      hu.rad hu.time ((sub_zero _).trans_le ht) hu.inside)
  rw [h.packet]; exact x.view θ

end Lab

lemma sharp_less {m n : ℕ} (hm : m ≤ n) {M P} (h : Sharp n M P) :
    Sharp m M P := ⟨h.one_le, fun _ ↦ (jnorm_mono hm).trans (h.jets _), h.det⟩

lemma flat_window [Volley.API] [LensAPI] {G : Mat 4 4} (hg : Sliced G) (M : ℝ)
    {v : V 4} (hv : TimeLike G v) :
    ∃ T, Flat.Tiny G 0.01 T ∧ T ≤ Lab.height M ∧
      ∃ d : ℝ, 0 < d ∧ Flat.Fits G 0.01 T (d • v) := by
  obtain ⟨T, hT, _, hh⟩ := ((Flat.tiny hg (show (0 : ℝ) < 0.01 by norm_num)).and
    (Ioo_mem_nhdsGT (Lab.height_pos M))).exists
  refine ⟨T, hT, hh.le, ?_⟩
  exact ((hT.fits hg hv).and self_mem_nhdsWithin).exists.imp (fun _ hx ↦ hx.symm)

/-- In families. The stations themselves are close to the same node, and
at zero dial the reader frame limits to one with prescribed displacement
`δ`, future timelike. `T` is small, `δ` is smaller. -/
structure Zoom where
  c : Cabin
  a : Node
  a' : Hy Node
  b' : Hy Node
  T : ℝ
  δ : V 4
  K : Hy (Dial → Knob)
  K₀ : Dial → Knob
  left : c.D.Site a a'
  right : c.D.Site a b'
  height [Volley.API] : T ≤ Lab.height c.M
  tiny : Flat.Tiny (c.D.old a.event) 0.01 T
  fit : Flat.Fits (c.D.old a.event) 0.01 T δ
  seed : K₀ 0 = Lab.seed δ
  knob : Strong c.r K K₀ 0
  exact_fit : Cloud 0 (fun θ ↦
    Enlarge.Fits c.D.now b' (a'.center c.D.now (K θ).2) (K θ).1)

namespace Zoom

variable (x : Zoom)

def pair : Hy StationPair := x.c.pair x.a' x.b'

def lab : Hy Lab := ⟨x.pair, x.T, x.K⟩
def ref : Lab := ⟨⟨x.c.D.old, 0, x.a, x.a, 0⟩, x.T, x.K₀⟩

def G := x.c.D.old x.a.event
def q := momentum x.c.D.old x.a
def receiver := Flat.move x.a x.δ
def trace := Flat.trace x.G x.T x.q

def b : Hy Slab := x.lab.slab
def Ω := cylinder 0.01 (-x.T) x.T
def stage :=
  Slab.stage x.b x.Ω Flat.terminal (flat x.G) x.lab.fan x.ref.fan (-x.T/2) x.q

lemma pos : 0 < x.T := x.tiny.1
lemma ne : x.q ≠ 0 := x.left.base.ne

lemma rx : x.ref.rx 0 = Enlarge.frozen x.δ := congrArg Prod.fst x.seed
lemma r : x.ref.r 0 = 0 := congrArg Prod.snd x.seed
lemma σ : x.ref.σ 0 = 0 := congrArg Prod.fst x.rx

lemma emitter : x.ref.emitter 0 = Enlarge.frozen 0 := Prod.ext x.σ (Prod.ext x.r rfl)

lemma packet : x.ref.packet 0 = 0 := Prod.ext x.r rfl

lemma center : x.ref.center 0 = x.a.event := by
  rw [Lab.center, x.r, Node.center_zero]; rfl

lemma clock (t) : x.ref.clock 0 t = x.a.time := by
  rw [Lab.clock, x.center, x.σ, zero_mul, add_zero]; rfl

lemma stop : x.stage.stop = x.δ 0 := by
  change Enlarge.stop _ _ (x.ref.rx 0) 0 = _
  rw [x.rx, Enlarge.stop_frozen]

lemma input (t) : x.ref.input 0 (axis t) = axis x.a.time := by
  simp [Lab.input, x.clock, x.rx, axis, Enlarge.label, Fan.relabel, Enlarge.frozen]

lemma send (t) : x.ref.send 0 t = axis x.a.time := by
  rw [Lab.send, x.clock, x.packet, map_zero]; rfl

lemma momentum : Signal.momentum (flat x.G) x.receiver = x.q :=
  Flat.momentum_move ..

lemma lo (θ : Hy Dial) : Ev (x.b.lo θ = 0) :=
  .of_forall fun [_] ↦ max_eq_left (neg_nonpos.mpr x.pos.le)

lemma lt_lo : x.stage.e < (x.ref.fan 0).lo := by
  change -x.T/2 < -x.T/3
  linarith [x.pos]

lemma lt_hi : (x.ref.fan 0).lo < (x.ref.fan 0).hi := by
  change -x.T/3 < -x.T/4
  linarith [x.pos]

lemma lt_stop : (x.ref.fan 0).hi < x.stage.stop := by
  rw [x.stop]; change -x.T/4 < _; linarith [x.pos, x.fit.time.1]

lemma strong_center : Strong x.c.r x.lab.center x.ref.center 0 :=
  x.knob.snd.to ((x.left.strong_center x.c.smooth).of_le x.c.safe) x.r

lemma strong_σ : Strong x.c.r x.lab.σ x.ref.σ 0 := x.knob.fst.fst

lemma strong_clock (t) :
    Strong x.c.r (fun z ↦ x.lab.clock z.1 z.2) (fun z ↦ x.ref.clock z.1 z.2) (0, t) :=
  have hi := Strong.id (k := x.c.r) (x := ((0 : Dial), t))
  (hi.fst.post x.strong_center).time.add ((hi.fst.post x.strong_σ).smul hi.snd)

lemma strong_send (t) :
    Strong x.c.r (fun z ↦ x.lab.send z.1 z.2) (fun z ↦ x.ref.send z.1 z.2) (0, t) :=
  have hi := Strong.id (k := x.c.r) (x := ((0 : Dial), t))
  (x.strong_clock t).tx ((hi.fst.post x.knob).snd.tx hi.fst.fst.sp)

lemma strong_input (t) :
    Strong x.c.r (fun z ↦ x.lab.input z.1 z.2) (fun z ↦ x.ref.input z.1 z.2) (0, axis t) :=
  have hi := Strong.id (k := x.c.r) (x := ((0 : Dial), axis t))
  have k := (hi.fst.post x.knob).fst
  ((hi.fst.pair hi.snd.time).post (x.strong_clock t)).tx
    ((k.snd.fst.add (k.fst.smul hi.snd.sp.time)).tx hi.snd.sp.sp)

lemma amp (t) :
    Rich x.c.r (fun z ↦ (x.lab.fan z.1).amp z.2) (0, axis t) :=
  have h := x.strong_input t
  (h.time.pull (x.c.rich _)).smul
    (h.to ((x.right.strong_amp x.c.smooth x.right.base.lt.le).of_le x.c.safe) (x.input t)).rich

lemma amts (t) : Rich x.c.r x.b.amts (0, t) :=
  ((x.strong_send t).to
    ((x.left.strong_charge x.c.smooth x.left.base.lt.le).of_le x.c.safe) (x.send t)).rich

lemma safe : x.c.r+1 ≤ x.c.D.k :=
  (Nat.add_le_add_left (show 1 ≤ 4 by decide) _).trans x.c.head

lemma stops :
    Strong x.c.r (fun z ↦ (x.lab.fan z.1).stop z.2)
      (fun z ↦ (x.ref.fan z.1).stop z.2) (0, 0) :=
  have hi := Strong.id (k := x.c.r) (x := ((0 : Dial), (0 : V 3)))
  ((hi.fst.post x.knob).fst.pair hi.snd).to
    ((x.right.seed x.c.smooth).stop_strong x.safe x.δ) (Prod.ext x.rx rfl)

section
variable [Shooting.API]

lemma fan (t) :
    Strong x.c.r (fun z ↦ (x.lab.fan z.1).x z.2)
      (fun z ↦ (x.ref.fan z.1).x z.2) (0, axis t) :=
  have hi := Strong.id (k := x.c.r) (x := ((0 : Dial), axis t))
  ((hi.fst.post x.knob).fst.pair hi.snd).to
    ((x.right.seed x.c.smooth).map_strong x.safe x.δ t) (Prod.ext x.rx rfl)

lemma paths (t) : Strong x.c.r x.b.paths x.ref.slab.paths (0, t) := by
  have hi := Strong.id (k := x.c.r) (x := ((0 : Dial), t))
  have hk := hi.fst.post x.knob
  exact ((hk.fst.fst.pair (hk.snd.pair (.const (.const (0 : V 4))))).pair
      (hi.snd.tx ((Strong.const (.const 0)).tx hi.fst.fst.sp))).to
    ((x.left.seed x.c.smooth).map_strong x.safe 0 t)
      (Prod.ext x.emitter (by simp [axis]))

lemma path {θ : Hy Dial} (hθ : Near (𝓝 0) θ) (t) :
    Strong x.c.r (x.b.path θ) (x.ref.path 0) t :=
  ((Strong.const hθ).pair Strong.id).post (x.paths t)

variable [Node.Theory]

lemma frozen (z) :
    Enlarge.map x.c.D.old x.a (Enlarge.frozen z) =
      Shooting.map (flat x.G) (Flat.move x.a z) :=
  Enlarge.map_frozen x.left.base.regular x.left.base.safe.valid z

lemma map : (x.ref.fan 0).x = Shooting.map (flat x.G) x.receiver := by
  change Enlarge.map x.c.D.old x.a (x.ref.rx 0) = _
  rw [x.rx, x.frozen]; rfl

lemma place (t) : (x.ref.fan 0).x (axis t) = (go (flat x.G) x.δ x.q t).1 := by
  rw [x.map, ← sweep_fst, sweep_go, x.momentum]; rfl

lemma line : x.ref.path 0 = fun t ↦ t • tang x.G x.q := by
  funext t
  have e : Signal.momentum (flat x.G) (Flat.move x.a 0) = x.q := Flat.momentum_move ..
  change Enlarge.map x.c.D.old x.a (x.ref.emitter 0) (tx t (Lab.label 0)) = _
  rw [x.emitter, x.frozen, show tx t (Lab.label 0) = axis t by simp [Lab.label, axis],
    ← sweep_fst, sweep_go, e]
  change (go (flat x.G) 0 x.q t).1 = _
  rw [Flat.line (G := x.G) x.fit.sliced _ x.ne]; simp

lemma follows : x.stage.Follows x.trace := by
  refine ⟨fun θ _ ↦ (Near.const 0).congr ((x.lo θ).mono fun hi ↦ hi.symm),
    fun _ _ ↦ .const _, fun _ _ ↦ .of_forall fun [_] _ _ ↦ rfl, ?_⟩
  intro θ hθ t _ r hr
  have h := x.path hθ t
  rw [x.line] at h
  refine h.near_path (le_trans (by decide) x.c.top) hr ?_
  simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (tang x.G x.q)).deriv

lemma see [Shooting.LongAPI] : x.stage.See x.receiver (Flat.exit x.T) x.trace :=
  ⟨x.map, x.stop, x.momentum.symm, rfl, x.follows,
    Flat.Fits.sweep (b := x.receiver) x.fit
      (Shooting.LongAPI.live_near (Flat.regular x.fit.sliced _)
        (Flat.valid x.left.base.safe.valid _)) x.ne⟩

lemma clean [Shooting.LongAPI] : x.stage.Clean := by
  intro t _
  apply x.see.miss
  intro _
  have hq : Signal.momentum (flat x.G) x.receiver ≠ 0 := x.momentum.symm ▸ x.ne
  have he := Flat.Fits.miss x.fit hq t
  rw [x.momentum] at he
  exact he

end

lemma center_near {θ : Hy Dial} (hθ : Near (𝓝 0) θ) :
    Near (𝓝 x.a.event) (x.lab.center θ) := x.strong_center.nears hθ x.center

lemma σ_near {θ : Hy Dial} (hθ : Near (𝓝 0) θ) :
    Near (𝓝 0) (x.lab.σ θ) := x.strong_σ.nears hθ x.σ

lemma window : Ev (x.b.Window x.Ω) := by
  have hp := x.pos
  have hc : -x.T ≤ x.T := by linarith
  filter_upwards with _
  refine ⟨le_rfl, one_pos, mul_nonneg (by norm_num) hp.le, hc, fun y hy ↦
    ⟨⟨hy.2.2, hy.1.trans (by norm_num)⟩, hy.2.1, ?_⟩⟩
  change x.T - 2*x.T - 1 ≤ y 0
  linarith only [hy.2.1]

lemma principal [Volley.API] (y) (hy : y ∈ x.Ω) :
    Near (𝓝 (symbol x.G)) (x.b.Q 0 y).a := by
  have hn := (x.center_near (.const _)).add ((x.σ_near (.const _)).smul (.const y))
  rw [zero_smul, add_zero] at hn
  refine ((x.c.strong_Q (x.left.base.small.trans (by norm_num))).near hn).congr ?_
  exact .of_forall fun [_] ↦
    (Volley.ok.zoom.symbol _ _ _ _ (hy.1.le.trans (by norm_num))).symm

lemma coef [Volley.API] : ∃ M : ℝ, ∃ U ∈ 𝓝 (0 : Dial), ∀ A, closure A ⊆ U →
    Ev (Volley.CoeffFamily A x.b.Q ∧ Volley.CoeffBounds x.c.r M A x.b.box x.b.Q) := by
  obtain ⟨R, hR⟩ := exists_gt (max (x.T+1)
    (max (jnorm x.c.r x.ref.center 0) (jnorm x.c.r x.ref.σ 0)))
  simp only [max_lt_iff] at hR
  have hc : Cloud 0 (fun θ ↦
      (ContDiffAt ℝ ∞ x.lab.center θ ∧ jnorm x.c.r x.lab.center θ ≤ R) ∧
      (ContDiffAt ℝ ∞ x.lab.σ θ ∧ jnorm x.c.r x.lab.σ θ ≤ R)) :=
    fun _ hθ ↦
      ((x.strong_center.cd hθ).and
        ((x.strong_center.tc.nearJet hθ).jnorm.mem (ge_mem_nhds hR.2.1))).and
      ((x.strong_σ.cd hθ).and
        ((x.strong_σ.tc.nearJet hθ).jnorm.mem (ge_mem_nhds hR.2.2)))
  obtain ⟨U, hU, he⟩ := hc.patch
  obtain ⟨M, hm⟩ := Volley.ok.zoom.bounds x.c.r x.c.M R
  refine ⟨M, U, hU, fun A ha ↦ ?_⟩
  filter_upwards [he, x.c.adj, x.c.sharp] with i hi hw hs
  refine ⟨Volley.ok.zoom.family hw (fun _ hθ ↦ (hi _ (ha hθ)).1.1)
    (fun _ hθ ↦ (hi _ (ha hθ)).2.1), ?_⟩
  have hb := hm hw hs (A := A) (fun _ hθ ↦ (hi _ (ha (subset_closure hθ))).1)
    (fun _ hθ ↦ (hi _ (ha (subset_closure hθ))).2)
  have ht : x.b.box ⊆ Icc (-R) R :=
    Icc_subset_Icc (by change -R ≤ x.T - 2*x.T - 1; linarith only [hR.1]) hR.1.le
  exact ⟨hb.one_le, fun _ hθ _ hy ↦ hb.jets _ hθ _ (ht hy),
    fun _ hθ _ hy ↦ hb.det _ hθ _ (ht hy)⟩

lemma compact (θ : Hy Dial) {t : Hy ℝ} (ht : Ev (t ∈ x.b.full θ)) :
    ∃ u ∈ Icc (-x.T) x.T, Near (𝓝 u) t :=
  near_of_isCompact isCompact_Icc
    (ht.mono fun hi ↦ ⟨(neg_nonpos.mpr x.pos.le).trans hi.1, hi.2⟩)

variable [Shooting.API] [Node.Theory]

lemma inside : Cloud 0 (fun θ ↦ Volley.Inside x.T (x.b.s θ) 0.02) := by
  intro θ hθ
  refine ev_forall.mpr fun t ↦ ev_imp.mpr fun ht ↦ ?_
  obtain ⟨u, hu, hn⟩ := x.compact θ ht
  have h := (x.path hθ u).near hn
  rw [x.line] at h
  exact ((near_sp h).map continuous_rad.continuousAt).mem
    (ge_mem_nhds ((x.tiny.source x.fit.sliced x.ne u hu).trans (by norm_num)))

lemma slot : Cloud 0 (x.b.Slot Flat.terminal) := by
  intro θ hθ
  have hd : Ev (∀ t ∈ x.b.full θ, ContDiffAt ℝ ∞ x.b.paths (θ, t) ∧
      ContDiffAt ℝ ∞ x.b.amts (θ, t)) := by
    refine ev_forall.mpr fun t ↦ ev_imp.mpr fun ht ↦ ?_
    obtain ⟨u, _, hn⟩ := x.compact θ ht
    exact ((x.paths u).cd (hθ.prodMk hn)).and (x.amts u (hθ.prodMk hn)).cd
  have hl : x.T - 2*x.T ≤ 0 := by linarith [x.pos]
  filter_upwards [hd, x.inside hθ] with i hi hr
  exact ⟨⟨hl, x.pos.le⟩, contDiffAt_const, fun _ _ ↦ rfl, fun _ ht ↦ (hr _ ht).trans (by norm_num),
    fun _ ht ↦ (hi _ ht).1, fun _ ht ↦ (hi _ ht).2, .inl (fun _ hy ↦ le_of_lt hy)⟩

lemma board [Volley.API] :
    ∃ M, Slab.Board x.b x.c.k x.Ω Flat.terminal (flat x.G) M := by
  obtain ⟨M, h⟩ := x.coef
  refine ⟨M, cylinder_open .., isOpen_lt (continuous_apply _) continuous_const,
    fun _ _ ↦ Flat.regular x.fit.sliced _, x.window, Bound.const (-x.T), Bound.const _,
    h, x.principal, x.slot, ?_, ?_, ?_,
    Bound.const (1⁻¹ * (Real.exp (bill x.c.k M * (1+2*x.T)) * 1^power x.c.k)),
    Bound.const (1⁻¹ * 1)⟩
  · intro θ _
    change jnorm x.c.r (0 : Dial → ℝ) θ ≲ 1
    simp only [jnorm_zero_fun]
    exact Bound.const _
  · intro θ hθ t ht
    obtain ⟨u, _, hn⟩ := x.compact θ ht
    exact ⟨((x.paths u).rich (hθ.prodMk hn)).bound, (x.amts u (hθ.prodMk hn)).bound⟩
  · intro θ hθ t ht
    obtain ⟨u, _, hn⟩ := x.compact θ (ht.mono fun hi ↦ Slab.arc_subset hi)
    exact ((x.path hθ u).rich hn).bound

lemma heard [Volley.API] [LensAPI] [Shooting.LongAPI] [Fan.API] [Shard.API] :
    x.stage.Heard x.c.k := by
  obtain ⟨_, hb⟩ := x.board
  apply Stage.Sound.heard (d := testOrder x.c.k) _ x.clean
  exact ⟨x.c.five, hb.good, Slab.linear _, x.see.vertex, x.see.rear, x.lt_lo, x.lt_hi, x.lt_stop,
    Strong.const (.const (-x.T/3)), Strong.const (.const (-x.T/4)), x.stops.of_le x.c.hr,
    fun t _ ↦ (x.fan t).of_le x.c.hr, fun t _ ↦ (x.amp t).of_le x.c.hr⟩

lemma enters : Cloud (0, 0) (fun z ↦ Enters (x.lab.fan z.1) x.T z.2) := by
  rintro z hz
  have hs := x.stops.nears hz x.stop
  refine (ev_const.mpr x.lt_hi).and (((Near.const _).ev_lt hs
    (x.lt_stop.trans_eq x.stop)).and (ev_forall.mpr fun t ↦ ev_imp.mpr fun ht ↦ ?_))
  obtain ⟨u, hu, hn⟩ := compact_segment (Near.const (-x.T/3)) hs ht
  have h := (x.fan u).nears (hz.fst.prodMk (near_tx hn hz.snd)) (x.place u)
  have hl := hu.2.trans_lt x.fit.short
  have hr := x.fit.ray u ⟨le_trans (by linarith only [x.pos]) hu.1, hl.le⟩ x.q x.ne
  exact (hn.ev_lt (.const _) hl).and (((near_sp h).map continuous_rad.continuousAt).ev_lt
    (.const 0.2) (hr.2.1.trans (by norm_num)))

lemma usable : Cloud 0 x.lab.Usable := by
  intro θ hθ
  have hs := (x.σ_near hθ).ev_lt (.const 0.1) (by norm_num)
  have hr := ((near_sp (x.center_near hθ)).map continuous_rad.continuousAt).ev_lt
    (.const 0.16) (x.left.base.small.trans (by norm_num))
  have hc (t : ℝ) := (x.strong_clock t).nears (hθ.prodMk (.const t)) (x.clock t)
  have ht := (hc x.T).ev_lt (x.left.time.add (.const 1)) (lt_add_one _)
  have hl := x.right.high_near.ev_lt (hc (-x.T/3)) x.right.base.lt_stop
  filter_upwards [hs, hr, ht, hl, x.exact_fit hθ, x.inside hθ, x.slot hθ]
    with i hs hr ht hl hf hi hw
  exact ⟨x.pos, hf, hs.le, hr.le, ht.le.trans (add_le_add_left (le_max_left ..) _),
    hl.le, hi, hw.runs⟩

variable [Volley.API]

omit [Node.Theory] in
lemma online : Online x.pair := x.c.online x.left x.right

variable [Fan.API]

lemma bridge {z : Hy Leads} {u : Hy (Dial × V 3)} (hz : Near (𝓝 0) z) (hu : Near (𝓝 0) u)
    (ht : Ev (x.lab.Targets u.1 z u.2)) : Radio.bridges x.pair.radio x.stage 1 z u := by
  unfold Radio.bridges
  filter_upwards [ht, x.usable hu.fst, x.online.2 hz, x.enters.germ hu, x.c.sharp]
    with i ht hu hz he hs
  exact Lab.bridge ht hu hz ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he)
    (sharp_less (Nat.zero_le _) hs) x.height

end Zoom

section
variable [Volley.API] [LensAPI] [Shooting.API] [Shooting.LongAPI] [Node.Theory]
  [Fan.API] [Shard.API]

/-- Sibling tap uses only angle variation; prescribe a vertical zoom
displacement in the limit. -/
lemma Cabin.sibling (c : Cabin) {a : Node} {a' b' : Hy Node}
    (ha : c.D.Site a a') (hb : c.D.Site a b')
    (hlt : Ev (a'.time < b'.time))
    (hn : Near (𝓝 (axis 1)) ((b'.time-a'.time)⁻¹ • (b'.event-a'.event))) :
    (c.radio a' b').tap ≲ 1 := by
  obtain ⟨T, ht, hh, d, hd, hf⟩ := flat_window ha.base.regular.sliced c.M ha.base.vertical
  let gap : Hy ℝ := b'.time-a'.time
  let σ : Hy ℝ := gap/d
  let δ : Hy (V 4) := d • gap⁻¹ • (b'.event-a'.event)
  have hp : Ev (0 < gap) := hlt.mono fun hi ↦ sub_pos.mpr hi
  have he : Ev (b'.event = a'.event + σ • δ) := by
    filter_upwards [hp] with i hi
    unfold σ δ
    rw [smul_smul, div_mul_cancel₀ _ hd.ne', smul_inv_smul₀ hi.ne']
    abel
  have hs : Near (𝓝 0) σ := by simpa using (hb.time.sub ha.time).div (.const d) hd.ne'
  let x : Zoom :=
    ⟨c, a, a', b', T, d • axis 1,
     fun _ ↦ ((σ, 0, δ), 0), fun _ ↦ Lab.seed (d • axis 1),
     ha, hb, hh, ht, hf, rfl,
     Strong.const ((hs.prodMk ((Near.const 0).prodMk ((Near.const d).smul hn))).prodMk (.const 0)),
     by
      intro θ _
      filter_upwards [he] with i hi
      change b'.center _ 0 = a'.center _ 0 + _
      rw [Node.center_zero, Node.center_zero]; exact hi⟩
  refine x.online.1.sibling hlt x.c.four x.heard fun p hn ↦
    x.bridge (hn.map Radio.SetUp.angle) ?_ ?_
  · simpa using hn.map Stage.pure.continuous.continuousAt
  · filter_upwards [hp] with i hi
    rw [Stage.pure_apply]
    refine ⟨div_pos hi hd, rfl, ?_⟩
    change Fan.relabel σ 0 _ = tx 0 p.1
    simp [Fan.relabel]

/-- For self-reading: dial the source label and scale `σ`; read at proper
time increment `σ*d`. -/
def control (g : Met) (a : Node) (d : ℝ) (θ : Dial) : Knob :=
  let r := θ.1 0
  let σ := θ.2
  ((σ, r+σ*d, slope (a.center g) r d σ), r)

/-- Run the self case. `cut` inserts the dial settings and fan label;
on the inactive side there is no need to zoom back (silence). -/
lemma Cabin.same (c : Cabin) {a : Node} {a' : Hy Node}
    (ha : c.D.Site a a') : Radio.Receipt (c.radio a' a') c.j true 1 := by
  obtain ⟨T, ht, hh, d, hd, hf⟩ := flat_window ha.base.regular.sliced c.M ha.base.normal
  have hi := Strong.id (x := (0 : Dial)) (k := c.r)
  have hr := hi.fst.time
  have hd' : Strong c.r (fun _ ↦ d) (fun _ ↦ d) (0 : Dial) := Strong.const (.const d)
  have hk : c.r+1 ≤ c.D.k := (Nat.add_le_add_left (show 1 ≤ 4 by decide) _).trans c.head
  let x : Zoom :=
    ⟨c, a, a', a', T, _, control c.D.now a' d, control c.D.old a d,
      ha, ha, hh, ht, hf,
      by simp [control, ha.center_slope, Lab.seed, Enlarge.frozen],
      (hi.snd.pair ((hr.add (hi.snd.smul hd')).pair
        ((hr.pair (hd'.pair hi.snd)).post ((ha.strong_center c.smooth).secant hk)))).pair hr,
      fun _ _ ↦ .of_forall fun [_] ↦ Enlarge.smul_slope ..⟩
  let cut (z : Leads) : Dial × V 3 :=
    ((desk.symm z.2, (z.1.1-z.2.1)/d), desk.symm (0, z.1.2))
  have hc : ContDiff ℝ ∞ cut := by unfold cut; fun_prop
  have hz : cut 0 = 0 := by simp [cut]
  refine x.online.1.heard x.c.jk x.c.four (.of_forall fun [_] ↦ rfl)
    (ev_const.mpr zero_le_one) x.heard cut hc hz ?_ (c.off ha)
  intro z hn he
  refine x.bridge hn (by simpa only [hz] using hn.map hc.continuous.continuousAt) ?_
  filter_upwards [he] with i hi
  refine ⟨div_pos (sub_pos.mpr (hi rfl)) hd, rfl, ?_⟩
  let σ := (z.1.1-z.2.1)/d
  change tx (z.2.1+σ*d + σ * 0) z.1.2 = tx z.1.1 z.1.2
  rw [mul_zero, add_zero]
  unfold σ
  rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel]

end

/-! ## Choosing rates -/

namespace Budgeting

def order (j : ℕ) := max j 5
def need (j : ℕ) := max (reserve (order j) + 5) (j+60000)

variable [Volley.API] [Shooting.LongAPI]

def coeff (j : ℕ) (M : ℝ) :=
  (Volley.ok.adj_sharp (reserve (order j)) M).choose
def raise (j : ℕ) :=
  (Shooting.LongAPI.high (reserve (order j))).choose
def fee (j : ℕ) (M : ℝ) :=
  bill (order j) (coeff j M) + power (order j) * raise j

def kit : Kit where
  loss := need
  rate j M := max (max (fee j M) (raise j)) (Volley.ok.volley j M).choose
  spark g a b t := (stat g a b t).spark
  screen g a b t := (stat g a b t).screen
  aim g a b t := (stat g a b t).aim
  tap g P a b χ := (StationPair.radio ⟨g, P, a, b, χ⟩).tap

lemma receipt_one (c : Cabin) {a b : Hy Node} {reflex}
    (h : Radio.Receipt (c.radio a b) c.j reflex 1) :
    kit.tap c.D.now c.P a b c.χ ≲ 1 ∧
      ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
        Ev (kit.Offer c.j c.D.now c.P a b reflex c.χ r C) := by
  obtain ⟨hb, r, C, hr, hC, h⟩ := h
  refine ⟨hb, r, C, hr, hC, h.mono fun hi ↦ ?_⟩
  rw [one_mul] at hi; exact hi

variable [Shooting.API] [Node.Theory]

lemma hearing [LensAPI] [Fan.API] [Shard.API] (c : Cabin) :
    Hearing kit c.j c.D.p c.speed c.D.d c.D.g c.D.g' c.P c.χ := by
  constructor
  · intro a b a' b' ha hb hn hm ho
    have l := c.D.site ha hn
    have r := c.D.site hb hm
    apply receipt_one
    rcases ho with ⟨he, hv⟩ | h
    · exact Trial.clean ⟨c, a, b, a', b', l, r⟩ he hv
    · exact c.late l r h
  · exact fun ha hb hn hm τ hp ht ↦
      Trial.long ⟨c, _, _, _, _, c.D.site ha hn, c.D.site hb hm⟩ τ hp ht
  · exact fun ha hn ↦ receipt_one c (c.same (c.D.site ha hn))
  · exact fun ha hn hm ↦ c.sibling (c.D.site ha hn) (c.D.site ha hm)
  · intro a b a' b' ha hb hn hm he t hv q hq t' ε ht hp hχ hd
    let x : Trial := ⟨c, a, b, a', b', c.D.site ha hn, c.D.site hb hm⟩
    exact x.hit ⟨x.left.base, x.right.base, he, hv⟩ (q := q) hq ht hp hχ hd

lemma good [LensAPI] [Fan.API] [Shard.API] [Flight.API] [ReverseAPI] :
    KitOK kit := by
  constructor
  · exact fun j ↦ (Nat.le_add_right _ _).trans (le_max_right ..)
  · intro j M speed g P hw hs hr he
    exact ⟨hw, hs, hr, (Volley.ok.volley j M).choose_spec ((le_max_right ..).trans he) hw
      (sharp_less (le_max_right ..) hs) hr⟩
  · intro a b g P χ he
    change (StationPair.radio _).tap = _
    rw [Radio.tap, ite_eq_left]
    exact he
  · intro n p d g a b t hc ha hb he hv
    have h : Strike p d g a b t :=
      ⟨station hc.laws ha, station hc.laws hb, he, hv⟩
    refine ⟨h.good.spark_pos, h.good.aim_ne, h.frame, ?_, ?_⟩
    · intro g' a' b' t' hf hn hm ht
      let D := Deck.build d le_rfl hc (by simpa using hc.cd) hf
      exact (D.site ha hn).impact_near (D.site hb hm) h ht
    · intro n
      have eq := Period.stat_shift (gout_period hc.echo d n) a b t
      exact ⟨congrArg Stats.spark eq, congrArg Stats.screen eq, congrArg Stats.aim eq⟩
  · intro j n p M speed d g g' P χ hc hd hf hs hr ha hz hj
    have hm : reserve (order j) + 5 ≤ kit.loss j := le_max_left ..
    have hl : reserve (order j) ≤ kit.loss j := (Nat.le_add_right ..).trans hm
    obtain ⟨_, hd⟩ := hd
    let D := Deck.build d ((Nat.le_add_left ..).trans hm) hc hd.1 hf
    have hh : max (fee j M) (raise j) ≤ speed := (le_max_left ..).trans hr
    refine hearing ⟨D, P, χ, j, order j, coeff j M, raise j, speed, le_max_left .., le_max_right ..,
      hm, hs, ha.mono (fun hi ↦ hi.toWindy), ha.mono (fun hi ↦ hi.toReads), ?_,
      (Shooting.LongAPI.high _).choose_spec, hz, ?_, (le_max_right ..).trans hh,
      (le_max_left ..).trans hh⟩
    · exact ha.mono fun hi ↦
        (Volley.ok.adj_sharp _ M).choose_spec hi.toWindy (sharp_less
          ((Nat.add_le_add_left (show 2 ≤ 5 by decide) _).trans hm) hi.toSharp)
    · exact fun t ↦ (Bound.of_le (.of_forall fun [_] ↦ jnorm_nonneg ..)
        (.of_forall fun [_] ↦ jnorm_mono hl)).trans (hj t)

end Budgeting

theorem makeSignal [Shard.API] [Flight.API] [Shooting.API] [Volley.API]
    [Fan.API] [LensAPI] [Shooting.LongAPI] [ReverseAPI] [Node.Theory] : API :=
  API.of_kit Budgeting.good

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Signal.makeSignal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal
