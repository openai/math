module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Rates
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CH.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Plug.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Three.GaugeBasic

noncomputable section
@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Plug
open Filter
open scoped FastCore

variable {D : Dim} (S : Setup D) (k : Knobs)

/-- Components in a fixed installation. -/
structure Kit where
  j : ℝ
  pos : 0 < j
  c : Ctl D
  good : Good S k c
  d : D.Dock
  M : Model S k
  b : Bottom S k c
  socket : Socket S k j c d M b
  R : Row D → Mask.Recurrent (Cmd D.d)
  sim : CG.Simulation D (ctx S k).l
  valid : sim.Good (ctx S k) k M R c b
  F : CH.Compiler D.d
  easy : F.Easy k
  r : CH.Runtime D k (ctx S k) M
  ok : r.OK F (sim.letters.map M (k.eta ∘ Prod.fst))
  pred : r.Pred

namespace Kit
variable {S k} (K : Kit S k)

/-- Common scale for normalized coordinates. -/
abbrev nb := K.M.nb

/-- Enter/leave frame change from the masked simulation
(CG): from letter to bottom coordinates. -/
def frame (side : Side) : (LGEnd (ctx S k).l D.phaseDom)ˣ :=
  bif side then K.sim.leave else K.sim.enter

/-- How to get a checkpoint: where in the bottom machine,
with which CG frame change, at which pulse. -/
structure Origin (D : Dim) where
  arrived : Bool
  word : Mask.State
  bend : D.NPhase → D.NPhase
  pulse : ℕ

def clamp (k : Knobs) (n x : ℕ) :=
  if x.size ≤ ⌈k.mem * n⌉₊ then x else 0

def origin (i : Row D) : Checkpoint → Origin D
  | .hatch side =>
    ⟨side, hatch K.c side i, (K.frame side).val.rep i, bif side then k.pulses i.1 else 0⟩
  | .station p w =>
    let x := clamp k i.1 w
    ⟨true, K.sim.word i x, K.sim.bend i x, min p (k.pulses i.1)⟩

def bottom (i : Row D) (c : Checkpoint) :=
  spot K.b (K.origin i c).arrived i (K.origin i c).word

/-- Gauge change from the processor to bottom packet coordinates,
after the scaling of units. -/
def gauge (i : Row D) (c : Checkpoint) :=
  (K.origin i c).bend ∘ K.r.gauge i (K.origin i c).pulse

def resize (i : Row D) (x : D.NPhase) : D.NPhase :=
  (x.1, K.r.ratio i x.1 • x.2)

/-- Change ordinary base coordinates to normalized ones.
Used with virtual offsets (not standard). -/
def pack (i : Row D) (w : D.Weights) (e : ℝ) : D.Base → D.NB :=
  (K.nb i).pack (k.qPhys i.1, w, e)

/-- Full change to the bottom frame. -/
def toBottom (i : Row D) (c : Checkpoint) (x : D.WArgs) :=
  K.gauge i c (K.resize i (K.pack i x.1.1 x.1.2 x.2.1, x.2.2))

/-- Processor charts as a reparametrization of bottom ports.
In particular, passages for traversing hatch parts of the journal
are assigned to digital execution (absorbed into the first
and last letter steps), not to the terminals. -/
def ch (n : ℕ) (s : Setting D) : D.Charts where
  S w e := K.r.S (n, s) ∘ K.pack (n, s) w e
  stop c w e x := K.bottom (n, s) c (K.toBottom (n, s) c ((w, e), x))

def innerAt (i : Row D) (c : Checkpoint) (x : D.WArgs) : D.Box :=
  let y := K.toBottom i c x
  ((K.nb i).base y.1, (k.rv i.1)⁻¹ • y.2)

/-- The inner map of §CK.2, including the change back to
ordinary base coordinates. Bottom packet coordinates use unit
`k.h`, but at this interface we measure offsets in units of
`k.chi = k.h * k.rv`. -/
def inner : Inner D :=
  fun n s side => K.innerAt (n, s) (.hatch side)

/-- Execution of a dispatched pulse plan. We restrict to a filter
of settings, e.g., to specialize microcode. -/
def Executes : Prop :=
  ∀ (l : Filter (Row D)), l ≤ (ctx S k).l →
  ∀ w : Row D → List (VGate D.d),
    (∀ᶠ i in l, CL.Dispatched k i.1 K.F (K.R i) (w i)) →
    ND.Ride l k Prod.fst K.nb K.r.S K.r.model
      (fun i => K.ch i.1 i.2) w

end Kit

end OAI.MathematicalPhysics.NewtonianGravity.Three.Plug

end

/-!
## Running the processor

A dispatched word of pulses has a `Ride`: each pulse is executed
with high precision and has the actual physical traversal
certificate. We work at normalized coordinates right through.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Plug.Kit
open Filter Mech
open scoped FastCore Topology

variable {D : Dim} {S : Setup D} {k : Knobs} (K : Kit S k)
  {ι : Type} {l : Filter ι} {ρ : ι → Row D}

/-! ### Units -/

public theorem mult_limit :
    Tendsto (fun z => K.r.mult.rep z.1 z.2)
      (ADom.local (ctx S k).l D.nbDom).filter (𝓝 1) := by
  refine tendsto_iSup.mpr fun x => tendsto_iSup.mpr fun hx => ?_
  apply tendsto_sub_nhds_zero_iff.mp
  have h := (K.ok.close.gest.loc (K.r.mult.rep_ok.sub AGerm.one_rep)).move
    tendsto_fst (.of_tendsto tendsto_snd hx)
  exact h.isBigO.trans_tendsto
    ((K.M.scale.tendsto_w_neg (by norm_num)).comp tendsto_fst)

public theorem ratio_pos : ∀ᶠ z in (ADom.local (ctx S k).l D.nbDom).filter,
    0 < K.r.ratio z.1 z.2 :=
  (K.mult_limit.eventually (lt_mem_nhds zero_lt_one)).mono fun _ => mul_pos (grain_pos ..)

public theorem ratio_invariant :
    ∀ᶠ z in (ADom.local (ctx S k).l (D.nbDom ×ˢ D.nbDom)).filter,
      ∀ g : D.Symmetry, g.Diag → z.2.2 = g.nb z.2.1 →
        K.r.ratio z.1 z.2.2 = K.r.ratio z.1 z.2.1 := by
  filter_upwards [K.ok.invariant] with z h g hg he
  unfold CH.Runtime.ratio
  rw [h g hg he, zpow_zero, one_smul]

/-! ### Transport across pulse boundaries -/

private abbrev bench (i : Row D) := (K.nb i).bench (k.qPhys i.1)

/-- Correspondence at twins keeps bench data in both directions. -/
private def Faithful (i : Row D) (x y : D.NPhase × D.NPhase) : Prop :=
  Keeps (K.bench i) x y ∧ Keeps (K.bench i) y x

/- Through a change of coordinates we can transport
journeys (with changed ports) even though `Trip` talks also
about parameters and data at terminals. -/
private theorem sandwich {i a c} {src tgt : D.NPhase → D.State}
    {f g : D.NPhase → D.NPhase} {x y}
    (h : Trip (K.bench i) a c src tgt (f x.1, f x.2) (g y.1, g y.2))
    (hx : K.Faithful i x (f x.1, f x.2)) (hy : K.Faithful i y (g y.1, g y.2)) :
    Trip (K.bench i) a c (src ∘ f) (tgt ∘ g) x y := by
  simpa using ((hx.1.idle (p := src ∘ f) rfl).trans h).trans
    (hy.2.idle (q := tgt ∘ g) rfl)

private theorem resize_faithful :
    ∀ᶠ z in (ADom.local (ctx S k).l (D.nbDom ×ˢ D.nbDom)).filter,
      ∀ x y : D.Z, K.Faithful z.1 ((z.2.1, x), (z.2.2, y))
        (K.resize z.1 (z.2.1, x), K.resize z.1 (z.2.2, y)) := by
  filter_upwards [K.ratio_invariant, ADom.tendsto_left.eventually K.ratio_pos]
    with z hinv hpos x y
  have sym (g : D.Symmetry) (hg : g.Diag) :
      K.resize z.1 (z.2.2, y) = g.nPhase (K.resize z.1 (z.2.1, x)) ↔
        (z.2.2, y) = g.nPhase (z.2.1, x) := by
    simp only [resize, Dim.Symmetry.nPhase_apply, Prod.mk.injEq]
    refine and_congr_right fun hb => ?_
    rw [hinv g hg hb]
    exact (smul_right_injective _ hpos.ne').eq_iff
  exact ⟨fun a b => ⟨a, b, rfl, rfl, fun g hg => (sym g hg).mpr⟩,
    fun a b => ⟨a, b, rfl, rfl, fun g hg => (sym g hg).mp⟩⟩

private abbrev twins (D : Dim) (l : Filter ι) :=
  (ADom.local l (D.phaseDom ×ˢ D.phaseDom)).filter

private theorem gauge_faithful (h : Tendsto ρ l (ctx S k).l) (j : ι → ℕ)
    (hj : ∀ᶠ i in l, j i ≤ k.pulses (ρ i).1) :
    ∀ᶠ z in twins D l, K.Faithful (ρ z.1) z.2
      (K.r.gauge (ρ z.1) (j z.1) z.2.1, K.r.gauge (ρ z.1) (j z.1) z.2.2) := by
  obtain ⟨g, hg, hr⟩ := K.ok.gauge h j hj
  let q := k.qPhys ∘ Prod.fst ∘ ρ
  have inv := g⁻¹.val.rep_ok.mul hr
  rw [Units.inv_mul] at inv
  have id := inv.eventually LMap.one_rep
  filter_upwards [(Natural.rep_iff hr).mp (hg.natural q),
    hr.tendsto_pair.eventually (hg.inv.natural q),
    ADom.tendsto_left.eventually id, ADom.tendsto_right.eventually id]
    with z h1 h2 e1 e2
  simp only [Function.comp_apply] at e1 e2
  rw [e1, e2] at h2
  exact ⟨h1, h2⟩

/-- Even for input on a growing offset scale, we land with
offset tending to zero after resizing in packet coordinates. -/
public theorem resize_tendsto (h : Tendsto ρ l (ctx S k).l) {p}
    (hp : p ∈ D.phaseDom) {x} (hx : Tendsto x l (𝓝 p)) {t : ι → ℝ}
    (ht : Tendsto (fun i => k.rv (ρ i).1 * t i) l (𝓝 0)) :
    Tendsto (fun i => K.resize (ρ i) (CH.rescale (t i) (x i))) l (𝓝 (p.1, 0)) := by
  have mult := K.mult_limit.comp
    ((h.prodMk hx.fst_nhds).mono_right (ADom.prod_le_local hp.1))
  have off := (ht.mul mult).smul hx.snd_nhds
  rw [zero_mul, zero_smul] at off
  refine (hx.fst_nhds.prodMk_nhds off).congr ?_
  intro i
  refine Prod.ext rfl ?_
  change (_ * t i * _) • _ = (_ * _) • (t i • _)
  rw [mul_right_comm, mul_smul]
  rfl

/- `K.r.frame` — the CH frame, as opposed to CG enter/leave
— includes the rescaling by the ratio. Starting with inputs
at a growing scale, we may leave bounded sets even for a single
gate. We have faithfulness there too. -/
private theorem frame_faithful (h : Tendsto ρ l (ctx S k).l) (j : ι → ℕ)
    (hj : ∀ᶠ i in l, j i ≤ k.pulses (ρ i).1) {t : ι → ℝ}
    (ht : Tendsto (fun i => k.rv (ρ i).1 * t i) l (𝓝 0)) :
    ∀ᶠ z in twins D l,
      let f := K.r.frame (ρ z.1) (j z.1)
      let x := CH.rescale (t z.1) z.2.1
      let y := CH.rescale (t z.1) z.2.2
      K.Faithful (ρ z.1) (x, y) (f x, f y) := by
  let r i := K.resize (ρ i) ∘ CH.rescale (t i)
  have tend : Tendsto (fun z => (z.1, r z.1 z.2.1, r z.1 z.2.2)) (twins D l) (twins D l) := by
    refine tendsto_iSup.mpr fun x => tendsto_iSup.mpr fun hx => ?_
    have scale : Tendsto (fun z => k.rv (ρ z.1).1 * t z.1) (l ×ˢ 𝓝 x) (𝓝 0) :=
      ht.comp tendsto_fst
    have y : Tendsto Prod.snd (l ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
    have x1 := K.resize_tendsto (h.comp tendsto_fst) (t := t ∘ Prod.fst) hx.1 y.fst_nhds scale
    have x2 := K.resize_tendsto (h.comp tendsto_fst) (t := t ∘ Prod.fst) hx.2 y.snd_nhds scale
    exact (tendsto_fst.prodMk (x1.prodMk_nhds x2)).mono_right
      (ADom.prod_le_local ⟨⟨hx.1.1, trivial⟩, ⟨hx.2.1, trivial⟩⟩)
  filter_upwards [((ADom.tendsto_local_reindex h).comp tendsto_phase_pair).eventually
      K.resize_faithful, tend.eventually (K.gauge_faithful h j hj)]
    with z hr hg
  intro f x y
  exact ⟨(hr x.2 y.2).1.trans hg.1, hg.2.trans (hr x.2 y.2).2⟩

/-! ### Budget -/

public theorem grows (S : Setup D) (k : Knobs) :
    Tendsto (fun i => scaleL i.1) (ctx S k).l atTop :=
  scaleL.tendsto.comp (Setting.tendsto_ctx S k)

public theorem weights (p : ℝ) :
    K.M.w p = fun i => scaleL i.1 ^ (k.A * p) := by
  funext i
  rw [Cal.Scale.w, K.socket.model.X, Real.rpow_mul (scaleL.pos _).le]
  rfl

/-- Cost per letter, before adding the possible ingress and egress charges. -/
private def price (k : Knobs) (i : Row D) := scaleL i.1 ^ (60 * k.A)

private def triple (k : Knobs) (i : Row D) := price k i + price k i + price k i

private def bill (k : Knobs) (i : Row D) := k.letters i.1 * triple k i

private theorem price_ge (i : Row D) : 0 ≤ price k i :=
  Real.rpow_nonneg (scaleL.pos _).le _

private theorem triple_ge (i : Row D) : 0 ≤ triple k i :=
  add_nonneg (add_nonneg (price_ge _) (price_ge _)) (price_ge _)

private theorem affordable [k.Strong] :
    ∀ᶠ i in (ctx S k).l, K.sim.letters.m i * K.b.cost i ≤ price k i := by
  have h : (fun i => K.sim.letters.m i * scaleL i.1 ^ (50 * k.A)) =o[(ctx S k).l] price k :=
    (K.valid.letters.size.mul (Asymptotics.isBigO_refl _ _)).trans_isLittleO (by
      rw [K.weights]
      rates (grows S k))
  filter_upwards [K.socket.cost, h.eventuallyLE] with i h le
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
  rw [Real.norm_of_nonneg (price_ge _)] at le
  exact (Real.le_norm_self _).trans le

private theorem budget [k.Strong] :
    ∀ᶠ i in (ctx S k).l,
      k.pulses i.1 * bill k i ≤ scaleL i.1 ^ (1000 * k.A) := by
  have h : ∀ᶠ i in (ctx S k).l, k.X i.1 * triple k i ≤ scaleL i.1 ^ (1000 * k.A) := by
    rates (grows S k)
  have slots := k.rate_slots.eventually_lt_exp (Setting.tendsto_ctx S k) (s := k.A) (by cost)
  filter_upwards [h, slots] with i h h'
  rw [bill, ← mul_assoc, ← Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right h'.le (triple_ge _)).trans h

/-! ### Bracketing the letter execution by hatch passages -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : Set E} {B : ι → Bench D E} {p q : ι → E → D.State} {a : ι → Bool} {c ε : ι → ℝ}

private theorem glue_shadows (f : LGEnd l T) (s : ι → Bool)
    (h : ∀ b, Shadows B a c p q ε (f.reidx (tendsto_part s b))) :
    Shadows B a c p q ε f := by
  choose g hn ht using h
  obtain ⟨x, hx⟩ := LMap.glue_parts s g
  refine ⟨x, .of_parts s (fun b => by rw [hx]; exact hn b), local_of_parts s fun b => ?_⟩
  exact (Tracks.rep_iff (x.rep_ok.reidx (tendsto_part s b))).mp (by rw [hx]; exact ht b)

private theorem one_reidx {κ : Type} {u : Filter κ} {π : κ → ι} (h : Tendsto π u l) :
    (1 : LGEnd l T).reidx h = 1 :=
  map_one (LMap.reidxHom h)

/-- Charge for a passage that can be present or absent. -/
private theorem optional {p' q'} (h : Shadows B (fun _ => false) c p q ε (1 : LGEnd l T))
    (hc : ∀ i, 0 ≤ c i)
    (pick : ∀ᶠ i in l, p' i = q' i ∨ p' i = p i ∧ q' i = q i) :
    Shadows B (fun _ => false) c p' q' ε (1 : LGEnd l T) := by
  classical
  apply glue_shadows 1 (fun i => decide (p' i = q' i))
  rintro (_ | _)
  · have ht := tendsto_part (l := l) (fun i => decide (p' i = q' i)) false
    have hf := ADom.tendsto_local_fst (S := T)
      |>.eventually ((ht.eventually pick |>.and part_eq).mono
        fun _ hi => hi.1.resolve_left (of_decide_eq_false hi.2))
    exact (h.reidx ht).ports
      (hf.mono fun _ hz => congrFun hz.1.symm _) (hf.mono fun _ hz => congrFun hz.2.symm _)
  · rw [one_reidx]
    apply Tracks.shadows
    exact ((Tracks.one B p').relax (EventuallyLE.refl _ _) (.of_forall hc)).ports
      (.of_forall fun _ => rfl)
      ((ADom.tendsto_local_fst.eventually part_eq).mono fun _ e =>
        congrFun (of_decide_eq_true e) _)
end

private abbrev Port (D : Dim) := D.NPhase → D.State

/-- Checkpoint port in letter coordinates. -/
private def endpoint (i : Row D) (c : Checkpoint) : Port D :=
  K.bottom i c ∘ (K.origin i c).bend

private abbrev station := K.sim.port K.b.arrived

private theorem at_station {i : Row D} {p w : ℕ}
    (h : w.size ≤ ⌈k.mem * i.1⌉₊) :
    K.endpoint i (.station p w) = K.station i w := by
  change K.station i (clamp k i.1 w) = _
  rw [clamp, ite_eq_left h]

/-- A letter step, optionally including the ingress or egress (or both). -/
private def Edge (i : Row D) (p q : Port D) (a : Letter D.d) : Prop :=
  ∃ x y : ℕ,
    (p = K.station i x ∨ p = K.endpoint i (.hatch false) ∧ x = (K.R i).fwd 0) ∧
    (q = K.station i y ∨ q = K.endpoint i (.hatch true) ∧ y = 0) ∧
    x.size ≤ ⌈k.mem * i.1⌉₊ ∧
    (K.R i).Trace x (k.frame i.1 Cmd.blank (.letter a)) y

private abbrev accuracy (k : Knobs) (i : Row D) := scaleL i.1 ^ (-k.letter)

private abbrev model := K.sim.letters.map K.M (k.eta ∘ Prod.fst)

private theorem edge_shadows [k.Strong] (h : Tendsto ρ l (ctx S k).l)
    (a : Letter D.d) {p q : ι → Port D}
    (edge : ∀ᶠ i in l, K.Edge (ρ i) (p i) (q i) a) :
    Shadows (K.bench ∘ ρ) (fun _ => true) (triple k ∘ ρ) p q
      (accuracy k ∘ ρ) ((K.model a).reidx h) := by
  obtain ⟨x, hx⟩ := skolem.mp edge
  obtain ⟨y, hy⟩ := skolem.mp hx

  have left : Shadows (K.bench ∘ ρ) (fun _ => false) (price k ∘ ρ)
      p (fun i => K.station (ρ i) (x i)) (accuracy k ∘ ρ)
      (1 : LGEnd l D.phaseDom) := by
    have ing := (K.valid.ingress.relax (b := fun _ => false)
      (.of_forall fun _ => Bool.false_le _) K.affordable).reidx h
    rw [one_reidx] at ing
    exact optional ing (fun _ => price_ge _) <| hy.mono fun _ e =>
      e.1.imp_right fun r => ⟨r.1, congrArg _ r.2⟩

  have core := (K.valid.shadows h a x y (hy.mono fun _ e => e.2.2)).relax
    (EventuallyLE.refl _ _) (d := price k ∘ ρ) (h.eventually K.affordable)

  have right : Shadows (K.bench ∘ ρ) (fun _ => false) (price k ∘ ρ)
      (fun i => K.station (ρ i) (y i)) q (accuracy k ∘ ρ)
      (1 : LGEnd l D.phaseDom) := by
    have out := (K.valid.egress.relax (EventuallyLE.refl _ _) K.affordable).reidx h
    rw [one_reidx] at out
    exact optional out (fun _ => price_ge _) <| hy.mono fun _ e =>
      e.2.1.imp Eq.symm fun r => ⟨congrArg _ r.2, r.1⟩

  have all := (left.trans core).trans right
  rw [mul_one, one_mul] at all
  exact all

/-! ### Port itineraries from dispatched scripts -/

/-- One compiled pulse: a path of letter steps. -/
private structure Path (i : Row D) (p q : Port D) (w : List (Letter D.d))
    (r : ℕ → Port D) : Prop where
  length : w.length = k.letters i.1
  start : r 0 = p
  stop : r w.length = q
  edge (j) (hj : j < w.length) : K.Edge i (r j) (r (j + 1)) w[j]

private structure Itinerary (i : Row D) (w : List (VGate D.d)) (m : ℕ → Checkpoint) : Prop where
  length : w.length = k.pulses i.1
  start : m 0 = .hatch false
  stop : m w.length = .hatch true
  mark (j) (hj : j ≤ w.length) : (K.origin i (m j)).pulse = j
  pulse (j) (hj : j < w.length) :
    w[j].Small ∧ ∃ r, K.Path i (K.endpoint i (m j)) (K.endpoint i (m (j + 1))) (K.F i.1 j w[j]) r

private theorem has_itinerary :
    ∀ᶠ i in (ctx S k).l, ∀ w, CL.Dispatched k i.1 K.F (K.R i) w →
      ∃ m, K.Itinerary i w m := by
  filter_upwards [(Setting.tendsto_ctx S k).eventually K.easy.length] with i length w hw
  obtain ⟨s⟩ := hw.script
  have pos : 0 < w.length := hw.length.symm ▸ k.pulses_pos _
  let m j : Checkpoint := if j = 0 then .hatch false else
    if j = w.length then .hatch true else .station j (s.state j)
  refine ⟨m, hw.length, rfl, by simp [m, pos.ne'], ?_, ?_⟩
  · intro j hj
    unfold m
    split
    · subst j; rfl
    split
    · subst j; exact hw.length.symm
    · exact min_eq_left (hj.trans_eq hw.length)
  let p j := K.endpoint i (m j)
  intro j hj
  have small := hw.small _ (List.getElem_mem hj)
  let n := (K.F i.1 j w[j]).length
  have len : n = k.letters i.1 := length _ _ (hj.trans_eq hw.length) small
  have len_pos := len.symm ▸ k.letters_pos i.1
  let t := s.spell j hj
  let r a := if a = 0 then p j else
    if a = n then p (j + 1) else K.station i (t.state a)
  have stop : r n = p (j + 1) := by simp [r, len_pos.ne']
  refine ⟨small, r, len, rfl, stop, ?_⟩
  intro a ha
  change a < n at ha
  refine ⟨_, _, ?_, ?_, t.size a, t.letter a ha⟩
  · by_cases e : a = 0
    · rw [e, s.left j hj, show r 0 = p j from rfl]
      dsimp only [p, m]
      rw [ite_eq_right hj.ne]
      split
      · rename_i e
        exact .inr ⟨rfl, e.symm ▸ s.start⟩
      · exact .inl (K.at_station (s.size _))
    · exact .inl (by simp [r, e, ha.ne])
  · by_cases e : a + 1 = n
    · rw [e, s.right j hj, stop]
      dsimp only [p, m]
      rw [ite_eq_right (Nat.succ_ne_zero _)]
      split
      · rename_i e
        exact .inr ⟨rfl, e.symm ▸ s.stop⟩
      · exact .inl (K.at_station (s.size _))
    · exact .inl (by simp [r, e])

/-! ### Realizing a pulse -/

/- A concrete trace relation for CH: a journey in the actual
mechanics (and data-preservation properties for pairs). Abstract
indices s and t are letter boundaries; in use, these increase.
Charge per letter covers both optional traversals (`triple`). -/
private def trace (i : Row D) (r : ℕ → Port D) : CH.Trace D.NPhase where
  rel s t := Trip (K.bench i) (decide (s < t)) (((t : ℝ) - s) * triple k i) (r s) (r t)
  refl s x := by
    rw [decide_eq_false (lt_irrefl _), sub_self, zero_mul]
    exact Trip.refl ..
  trans {s t u _ _ _} h₁ h₂ := (h₁.trans h₂).mono
    (by simp [Bool.le_iff_imp]; omega)
    (by rw [← add_mul, add_comm, sub_add_sub_cancel])

private theorem steps [k.Strong] (h : Tendsto ρ l (ctx S k).l)
    {p q : ι → Port D} {w} {r : ι → ℕ → Port D}
    (path : ∀ᶠ i in l, K.Path (ρ i) (p i) (q i) (w i) (r i)) :
    CH.steps (fun a => (K.model a).reidx h) (accuracy k ∘ ρ)
      (fun i => K.trace (ρ i) (r i)) w := by
  intro κ u σ t j a get
  have edge : ∀ᶠ i in u, K.Edge (ρ (σ i)) (r (σ i) (j i)) (r (σ i) (j i + 1)) a := by
    filter_upwards [t.eventually path, get] with i hi hg
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp hg
    exact eq ▸ hi.edge _ lt
  obtain ⟨g, near, tracks⟩ := K.edge_shadows (h.comp t) a edge
  refine ⟨g, ?_, ?_⟩
  · have ok := (K.model a).rep_ok
    rw [((ok.reidx h).reidx t).eq' (ok.reidx (h.comp t))]
    exact near
  · filter_upwards [tracks] with z hz
    dsimp only [Function.comp_apply, trace]
    rw [decide_eq_true (Nat.lt_succ_self _), Nat.cast_add, Nat.cast_one,
      add_sub_cancel_left, one_mul]
    exact hz

/- Work along any reindexing of our filter on which we have
a pulse with a path through all its letters. CH runtime soundness
gives an act in virtual coordinates, with estimates. For `Ride`,
we need also the actual-journey certificate there.
-/
private theorem realize [k.Strong] (h : Tendsto ρ l (ctx S k).l)
    (j : ι → ℕ) (g : ι → VGate D.d) (p q : ι → Port D)
    (ready : ∀ᶠ i in l, j i < k.pulses (ρ i).1 ∧ (g i).Small ∧
      ∃ r, K.Path (ρ i) (p i) (q i) (K.F (ρ i).1 (j i) (g i)) r) :
    ∃ act : ι → D.NPhase → D.NPhase,
      (∀ x ∈ D.phaseDom, AEst l (fun _ => x) 1
        (fun i => (act i - (K.r.model (ρ i)).eval (g i)) ∘ ND.scaled k (ρ i).1)
        (fun i => scaleL (ρ i).1 ^ (-k.gate - 1))) ∧
      ∀ᶠ z in twins D l,
        let i := z.1
        let x := ND.scaled k (ρ i).1 z.2.1
        let y := ND.scaled k (ρ i).1 z.2.2
        Trip (K.bench (ρ i)) true (bill k (ρ i))
          (p i ∘ K.r.frame (ρ i) (j i)) (q i ∘ K.r.frame (ρ i) (j i + 1))
          (x, y) (act i x, act i y) := by
  obtain ⟨r, path⟩ := skolem.mp (ready.mono fun _ hi => hi.2.2)
  obtain ⟨act, ⟨f, rep⟩, accurate, twin⟩ :=
    K.ok.sound h j g _ (ready.mono fun _ hi => ⟨hi.1, hi.2.1⟩) (K.steps h path)
  refine ⟨act, accurate, ?_⟩

  -- Transfer the twin certificate to the virtual coordinates.
  let H i := scaleL (ρ i).1 ^ k.sch
  have large := (grows S k).comp h
  have src := K.frame_faithful h j (ready.mono fun _ hi => hi.1.le) (t := H) (by rates large)
  have tgt := K.frame_faithful h (fun i => j i + 1) (ready.mono fun _ hi => hi.1)
    (t := fun i => H i ^ 2) (by rates large)
  have cancel (i) (x : D.NPhase) :
      CH.rescale (H i ^ 2) (CH.rescale (H i ^ 2)⁻¹ x) = x := by
    have pos : 0 < H i := Real.rpow_pos_of_pos (scaleL.pos _) _
    rw [CH.rescale, CH.rescale, smul_inv_smul₀ (pow_ne_zero _ pos.ne')]
  change f.Rep (fun i => CH.rescale (H i ^ 2)⁻¹ ∘ act i ∘ ND.scaled k (ρ i).1) at rep
  filter_upwards [twin, src, rep.tendsto_pair.eventually tgt,
    ADom.tendsto_local_fst.eventually path] with z ht h1 h2 hz
  simp only [Function.comp_apply, cancel] at h2
  apply K.sandwich _ h1 h2

  dsimp only [trace, Pi.zero_apply, Function.comp_apply] at ht
  rw [show (ctx S k).n = Prod.fst from rfl, hz.start, hz.stop, hz.length,
    decide_eq_true (k.letters_pos _), Nat.cast_zero, sub_zero] at ht
  exact ht

/-! ### Connecting the schedule -/

/-- Physical realization of a dispatched gate sequence.
We produce one `Train` from entrance to exit. In particular,
estimates hold uniformly over pulse indices. -/
public theorem executes [k.Strong] : K.Executes := by
  intro u hu w hw
  have h := tendsto_id'.mpr hu
  have : Nonempty Checkpoint := ⟨.hatch false⟩
  obtain ⟨m, hm⟩ := skolem.mp
    ((hw.and (h.eventually K.has_itinerary)).mono fun _ hi => hi.2 _ hi.1)
  dsimp only [id] at hm
  let p i j := K.endpoint i (m i j)
  have step : Tendsto Sigma.fst (ND.stages u w) u := tendsto_widen_fst
  obtain ⟨act, accurate, trip⟩ := K.realize (step.mono_right hu)
    (fun z => z.2.val) (fun z => (w z.1).get z.2)
    (fun z => p z.1 z.2) (fun z => p z.1 (z.2.val + 1)) (by
      filter_upwards [step.eventually hm] with z hz
      exact ⟨z.2.isLt.trans_eq hz.length, hz.pulse _ z.2.isLt⟩)

  let t (i) : ND.Train D := {
    port j := p i j ∘ K.r.frame i j
    act j := if hj : j < (w i).length then act ⟨i, j, hj⟩ else id
    cost := bill k i
    mark := m i
  }
  have at_stage (i) (j : Fin (w i).length) : (t i).act j = act ⟨i, j⟩ := dite_eq_left j.isLt
  refine ⟨t, ?_, ?_, ?_⟩
  · filter_upwards [hm, h.eventually budget] with i hi hb
    refine ⟨fun _ _ => rfl, ?_, ?_, ?_, hi.start, hi.stop⟩
    · intro j hj
      dsimp only [t, ch, toBottom, gauge]
      rw [hi.mark j hj]
      exact fun _ _ _ => rfl
    · rw [hi.length]
      exact hb
    · exact mul_nonneg (Nat.cast_nonneg _) (triple_ge _)
  · simp_rw [at_stage]
    exact accurate
  · filter_upwards [trip] with z hz
    dsimp only
    rw [at_stage]
    exact hz

end OAI.MathematicalPhysics.NewtonianGravity.Three.Plug.Kit
