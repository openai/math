module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMAActor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.LongTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage.Valid

/-!
# Marked waves in hard bands

The singleton columns use both Schur inversion and (fast
case) inversion with no slot. We realize them precisely and
set up a perturbation result to match two such calculations even
when the frequencies change. It suffices to check input
precisions and estimate residuals on a box ("shop"), relatively
small in Y, x and the circuit variable.

We then finish the relay (Site and gauge covariance).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option backward.split false

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Actor
open ZoomCalc

variable [Zoom]

/-- Data to compute a single marked wave. The soft field is
`H` at label `l`, with `k=0` indicating the stationary case. -/
structure Line where
  t : Keyboard
  n : Note
  k : K
  l : Label
  H : MF

namespace Line
variable (m : Line)

abbrev reed := m.t.reed m.n
abbrev note := m.n.lab
abbrev out := m.l + m.note

abbrev X := m.t.X m.n
abbrev Y := waveVar m.t m.k m.H m.n

def slot := if m.k = 0 then m.t.pin m.n else (0 : MF)
def target := if m.k = 0 then m.t.a m.H m.reed else 0
abbrev source := m.t.G.D2 m.H m.X

def count := (m.t.G.answer m.slot m.source m.target).2

theorem answer : m.t.G.answer m.slot m.source m.target = (m.Y, m.count) := by
  refine Prod.ext ?_ rfl
  unfold slot target Y waveVar
  split <;> rfl

end Line

variable [Request] [Design] [Forecast] {s : Stage}

structure Intent (s : Stage) (y : K) (m : Line) : Prop where
  dye : Dyer s y m.t
  tuned : s.Tuned m.n
  near : Price 0 (m.n.pitch-y)
  soft : Dyed s y m.l m.H
  dc : m.k = 0 → m.l = 0
  ok : OkTag s m.k
  shift : Frequency.Shift s m.k m.l
  fast : Frequency.Fast s

variable {y : K} {m : Line}

namespace Intent
variable (i : Intent s y m)
include i

theorem valid : m.t.G.Valid := i.dye.valid

theorem stage : s.Valid := i.dye.stage

theorem playing : Mode.Playing s m.t m.n := i.dye.playing i.tuned

theorem ticket : Ticket s y m.note := ⟨i.tuned.audible, i.near⟩

theorem out : Ticket s y m.out := i.shift.add i.ticket

theorem dyed_X : Dyed s y m.note m.X := i.dye.dyed_X i.tuned i.near

theorem hard_X : s.hard m.note m.X := i.dye.read i.ticket i.dyed_X

theorem noSlot : m.slot = 0 ↔ m.k ≠ 0 := by
  by_cases e : m.k = 0 <;> simp [e, Line.slot, i.playing.pin_ne]

theorem target (h : m.slot = 0) : m.target = 0 := ite_eq_right (i.noSlot.mp h)

theorem stationary (e : m.k = 0) : Still m.H :=
  Flo.still (by rw [← i.dc e]; exact i.soft.flo)

theorem source : Dyed s y m.out m.source := i.dye.D2 i.soft i.dyed_X

theorem hard_source : s.hard m.out m.source := i.dye.read i.out i.source

theorem pass :
    m.t.G.Pass m.out m.slot (s.hard m.out) s.pinLoss := by
  by_cases e : m.k = 0
  · rw [Line.out, i.dc e, zero_add, Line.slot, ite_eq_left e]
    exact i.dye.pinned i.tuned
  · rw [i.noSlot.mpr e]
    have gap : s.Gap m.out (s.fy (4*s.ν)) := by
      rw [Line.out, add_comm]
      exact i.fast i.tuned i.ok e i.shift
    have p := i.dye.hard.vacant i.out.toAudible
      (by eprice [s.weight_pos]) (by eprice [s.weight_pos]) gap
    have v : s.fy (4*s.ν) ≤ s.overhead := by eprice [s.weight_pos]
    have c : 2*s.overhead ≤ s.pinLoss := by eprice [s.weight_pos]
    exact { p with
      price := fun _ _ _ hf sf ha pf pa =>
        (p.price hf sf ha pf pa).mono
          (sub_le_sub_left (by linarith only [v, c]) _) }

theorem solution : m.t.G.Solution m.out m.slot m.source m.target m.Y m.count := by
  have c := i.pass.solves i.hard_source i.source.sym i.target
  rw [m.answer] at c
  exact c.toSolution

theorem slot : Dyed s y m.out m.slot := i.dye.dip i.out i.pass.slot i.pass.slot_light.sym

theorem hard_Y : s.hard m.out m.Y := by
  have := i.pass.maps i.hard_source i.source.sym i.target
  rw [m.answer] at this
  exact this

theorem dyed_Y : Dyed s y m.out m.Y := i.dye.dip i.out i.hard_Y i.solution.light.sym

theorem unique [ProfileTheory] {v d}
    (sln : m.t.G.Solution m.out m.slot m.source m.target v d)
    (hard : s.hard m.out v) : m.Y = v := by
  have := i.valid.field.answer_solution i.pass sln hard i.hard_source.toProfile
  rw [m.answer, Prod.mk.injEq] at this
  exact this.1

end Intent

/-! ## Local to global -/

namespace Shop

variable {p : ℝ} {l : Label}

def Bounded (s : Stage) {E : Type} [Zero E] (u : K4 → E) : Prop :=
  ∀ X, u X ≠ 0 → X 2 ∈ rink s

theorem price {E : Type} [Prices E] [SMul KC E] [PriceSMul KC E]
    [AddCommGroup E] [PriceGroup E]
    {u : K4 → E} (f : Flo l u) (k : Bounded s u)
    (h : ∀ X, Shop s X → Price p (u X)) : Price p u := by
  intro X
  by_cases e : u X = 0
  · rw [e]; exact .zero
  apply f.price_of_section
  intro t ht
  have tau : Price 0 (2*K.pi) := by
    simpa using (Price.ofNat 2).mul Price.pi_const
  exact h _ ⟨k X e, rink_of_price (show Price 0 (0:K) from .zero), tau.of_le ht.1 ht.2⟩

variable [ProfileTheory]

theorem bounded (hs : s.Valid) (hl : s.Audible l) {u : MF}
    (hu : s.hard l u) : Bounded s u :=
  fun X e => (hs.fieldStage.support hl hu X e).mono (neg_le_neg (pitch s))

theorem hard_price (hs : s.Valid) (hl : s.Audible l) {u : MF} (hu : s.hard l u)
    (h : ∀ X, Shop s X → Price p (u X)) : Price p u :=
  price hu.flo (bounded hs hl hu) h

omit [ProfileTheory] in
theorem price_pave [IntegrationTheory] [GenericTheory] {u : K4 → KC}
    (f : Profile l u) (k : Bounded s u) (h : ∀ X, Shop s X → Price p (u X)) :
    Price (p-s.bandR) (pave u) := by
  rw [sub_eq_add_neg]
  exact J.price_pave f.reg.lifts (price f.flo k h) k

theorem hard_width (hs : s.Valid) (hl : s.Audible l) {u : MF} (hu : s.hard l u) (X) :
    Hol u (disc s.bandR X) :=
  ((hs.fieldStage.uniform hl hu).hol X).mono (disc_anti (by eprice [s.weight_pos]))

end Shop

open Shop

/-! ## Correcting a candidate -/

def error (m : Line) (v : MF) (d : KC) :=
  keepOff 1 (m.t.G.L v + m.source) - d • m.slot

theorem dyed_keep {l u} (h : Dyed s y l u) : Dyed s y l (keepOff 1 u) :=
  .of_braid (h.braid.keepOff 1) (h.sym.keepOff 1).sym

namespace Intent

variable (i : Intent s y m) {v : MF} {d : KC}
include i

theorem dyed_error (h : Dyed s y m.out v) : Dyed s y m.out (error m v d) :=
  (dyed_keep ((i.dye.L h).add i.source)).sub (i.slot.smul d)

variable [ProfileTheory]

theorem correct (h : Dyed s y m.out v) (light : Light v)
    (hd : m.slot = 0 → d = 0) {p}
    (e : ∀ X, Shop s X → Price p (error m v d X))
    (obs : Price p (m.target-listen m.slot v)) :
    Price (p-s.pinLoss) (m.Y-v) := by
  have k := i.dye.read i.out (i.dyed_Y.sub h)
  have sl := i.solution
  have sol : m.t.G.Solution m.out m.slot (error m v d) (m.target-listen m.slot v)
      (m.Y-v) (m.count-d) := {
    profile := k.toProfile
    light := sl.light.sub light
    obs := by rw [listen_sub_right, sl.obs]
    noSlot e := by rw [sl.noSlot e, hd e, sub_zero]
    eqn := by
      rw [i.valid.fieldLive.L_sub i.dyed_Y.reg h.reg, keepOff_add, keepOff_sub, error, keepOff_sub,
        keepOff_idem, keepOff_smul, i.pass.slot_light.keepOff, keepOff_add,
        sub_smul, ← sl.eqn, keepOff_add]
      abel
  }
  have dy := i.dyed_error (d := d) h
  have he := i.dye.read i.out dy
  exact (i.valid.field.price_solution i.pass sol k he dy.sym
    (hard_price i.stage i.out.toAudible he e) obs).1

end Intent

/-! ## Matching ingredients -/

theorem stock_small (s : Stage) : 4096*s.bandR ≤ pigment s :=
  by eprice [s.weight_pos]

theorem stock_large (s : Stage) : 4096*pigment s ≤ s.pinLoss :=
  by eprice [s.weight_pos]

theorem stock (s : Stage) :
    0 ≤ s.bandR ∧ 4096*s.bandR ≤ pigment s ∧ 4096*pigment s ≤ s.pinLoss :=
  ⟨broad_nonneg _, stock_small _, stock_large _⟩

def Screen (s : Stage) (p c : ℝ) (u v : MF) : Prop :=
  ∀ X, Shop s X → Silk p c (u X) (v X)

namespace Screen

variable [ProfileTheory] {l k : Label} {p c : ℝ} {u v : MF}

theorem web (h : Screen s p c u v) (hs : s.Valid)
    (au : s.Audible l) (av : s.Audible k)
    (hu : s.hard l u) (hv : s.hard k v)
    {X} (x : Shop s X) :
    Web p c s.bandR X u v :=
  ⟨hard_width hs au hu _, hard_width hs av hv _, fun _ hz => h _ (x.disc_closed (leaf s) hz)⟩

theorem jet [ArcTheory] (h : Screen s p c u v) (hs : s.Valid)
    (au : s.Audible l) (av : s.Audible k)
    (hu : s.hard l u) (hv : s.hard k v)
    {X} (x : Shop s X) :
    Silk p (c+2*s.bandR) (jet4 u X) (jet4 v X) :=
  (h.web hs au av hu hv x).jet (broad_nonneg _)

theorem listen_diff [IntegrationTheory] [GenericTheory] (h : Screen s p c u v)
    {a b : MF} {d} (i : Screen s p d a b)
    (hs : s.Valid) (au : s.Audible l) (av : s.Audible k)
    (hu : s.hard l u) (hv : s.hard k v)
    (ha : Profile l a) (hb : Profile k b) :
    Price (p-(c+d)-s.bandR) (listen u a - listen v b) := by
  have f := hu.toProfile.bar.eePair ha
  have g := hv.toProfile.bar.eePair hb
  rw [neg_add_cancel] at f g
  rw [listen, listen, couple, couple, ← pave_sub]
  apply Shop.price_pave (f.sub g)
  · intro X e
    by_contra x
    have u0 : u X = 0 := by_contra fun hn => x (bounded hs au hu X hn)
    have v0 : v X = 0 := by_contra fun hn => x (bounded hs av hv X hn)
    exact e (by simp [EE.pair, bar_apply, u0, v0])
  · intro X x
    have e : Silk p c (bar u X) (bar v X) :=
      .matrix fun _ _ => ((h X x).entry ..).conjKC
    exact (e.pair (i X x)).diff

end Screen

/-- Two intents, with input fields and backgrounds matching. -/
structure Parallel (s : Stage) (y : K) (m n : Line) (p : ℝ) : Prop where
  left : Intent s y m
  right : Intent s y n
  nonneg : 0 ≤ p
  vacant : m.k ≠ 0 → n.k ≠ 0
  shift : Smudge s p (m.out-n.out)
  base (X) : Shop s X → Silk p (6*s.bandR) (m.t.G.base X) (n.t.G.base X)
  web (X) : Shop s X → Web p (pigment s) s.bandR X m.H n.H
  wave : Screen s p (2*s.pinLoss) m.X n.X
  slot : Screen s p (2*s.pinLoss) m.slot n.slot
  target : Silk p (2*s.pinLoss) m.target n.target

namespace Parallel

variable [ProfileTheory] [ArcTheory] {n : Line} {p : ℝ}
    (h : Parallel s y m n p)
include h

theorem source : Screen s p (4*s.pinLoss) m.source n.source := by
  intro X x
  have i := h.left
  have j := h.right
  have w := h.wave.jet i.stage i.ticket.toAudible j.ticket.toAudible i.hard_X j.hard_X x
  exact ((h.base X x).D2 (by linarith only [stock s]) ((h.web X x).jet (broad_nonneg _)) w).mono
    (by linarith only [stock s])

theorem prediction : Price (-(5*s.pinLoss)) (n.Y, n.count) := by
  have j := h.right
  have f := hard_price j.stage j.out.toAudible j.hard_source fun X x => (h.source X x).right
  rw [← n.answer]
  exact (j.pass.price j.hard_source j.source.sym j.target f
    (h.target.right.mono (by linarith only [stock s]))).mono (by linarith only)

def candidate (m n : Line) : MF := fun X => (m.out-n.out).carrier X • n.Y X

theorem candidate_cost : Screen s p (6*s.pinLoss) (candidate m n) n.Y := by
  intro X x
  have w := h.prediction.1
  have := (h.shift.silk x).smul (Silk.same (w.apply X))
  rw [one_smul] at this
  exact this.mono (by linarith only [stock s])

variable [PlaneTheory] [ElemTheory]

omit [ProfileTheory] [ArcTheory] [PlaneTheory] [ElemTheory] in
theorem candidate_light : Light (candidate m n) :=
  h.right.solution.light.smul _

omit [ProfileTheory] [ArcTheory] in
theorem candidate_dyed : Dyed s y m.out (candidate m n) := by
  have := (h.shift.art.braid h.left.stage h.left.ticket.place).smul h.right.dyed_Y.braid
  rw [sub_add_cancel] at this
  exact .of_braid this h.candidate_light.sym

omit [ProfileTheory] [ArcTheory] in
theorem candidate_hard : s.hard m.out (candidate m n) :=
  h.left.dye.read h.left.out h.candidate_dyed

theorem residual (X) (x : Shop s X) :
    Price (p-8*s.pinLoss) (error m (candidate m n) n.count X) := by
  have i := h.left
  have j := h.right
  let u := candidate m n
  have w := h.candidate_cost.jet i.stage i.out.toAudible j.out.toAudible
    h.candidate_hard j.hard_Y x
  have a := (h.base X x).L (by linarith only [stock s]) i.valid j.valid w
  have e : Silk p (8*s.pinLoss) (error m u n.count X) (error n n.Y n.count X) :=
    Silk.sub
      (Silk.keep (u := m.t.G.L u + m.source) (v := n.t.G.L n.Y + n.source)
        ((a.mono (by linarith only [stock s])).add
          ((h.source X x).mono (by linarith only [stock s]))) 1)
      (((Silk.same h.prediction.2).smul (h.slot X x)).mono (by linarith only [stock s]))
  have z : error n n.Y n.count = 0 := sub_eq_zero.mpr j.solution.eqn
  rw [z, Pi.zero_apply] at e
  simpa only [sub_zero] using e.diff

variable [IntegrationTheory] [GenericTheory]

theorem correction :
    Price (p-10*s.pinLoss) (m.Y - candidate m n) := by
  have i := h.left
  have j := h.right
  refine (i.correct (p := p-9*s.pinLoss) h.candidate_dyed h.candidate_light
    (fun e => j.solution.noSlot (j.noSlot.mpr (h.vacant (i.noSlot.mp e))))
    (fun X x => (h.residual X x).mono (by linarith only [stock s])) ?_).mono
    (by linarith only)
  have a := h.slot.listen_diff h.candidate_cost i.stage i.out.toAudible j.out.toAudible
    i.pass.slot j.pass.slot h.candidate_hard.toProfile j.hard_Y.toProfile
  rw [j.solution.obs] at a
  rw [← sub_sub_sub_cancel_right m.target _ n.target]
  exact (h.target.diff.mono (by linarith only [stock s])).sub
    (a.mono (by linarith only [stock s]))

theorem compare : Screen s p (10*s.pinLoss) m.Y n.Y := by
  intro X x
  have q := (h.candidate_cost X x).mono (d := 10*s.pinLoss) (by linarith only [stock s])
  exact (Silk.of_right h.nonneg q.left (h.correction.apply X)).trans q

end Parallel
end Actor
end

section
namespace Actor
open ZoomCalc

/-! ## Actual versus plane singleton -/

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {k y : K}

/-- The plane line at a reed. -/
def ideal (s : Stage) (k : K) (T : MF) (r : Reed) : Line :=
  ⟨s.ideal, s.baseNote r, k, mute (tag s k).ell, T⟩

/-- Actual line at a note. -/
def actual (s : Stage) (G : Rest) (k : K) (H : MF) (n : Note) : Line :=
  ⟨s.keys G, n, k, tag s k, H⟩

theorem ideal_reed (s : Stage) (r : Reed) : s.ideal.reed (s.baseNote r) = r := by
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  change r.B - 0*_/_*_ = r.B
  simp

theorem mute_dc (s : Stage) : mute (tag s 0).ell = 0 := by
  rw [tag_zero]; rfl

variable [PlaneTheory]

/-- Tools for both kinds of line. -/
structure Studio (s : Stage) : Prop where
  valid : s.Valid
  fast : Frequency.Fast s
  ensemble : Mode.Ensemble s
  keys {G : Rest} {y : K} : s.Timber G → Place s y → Dyer s y (s.keys G)
  chalk {y : K} : Place s y → Dyer s y s.ideal

namespace Studio
variable (st : Studio s)
include st

variable {r : Reed}

omit [PlaneTheory] in
theorem reed (hk : OkTag s k) (hr : s.TestReed r)
    (hp : Price 0 (r.B/r.q-y)) {T} (t : Dyed s y (mute (tag s k).ell) T) :
    Intent s y (ideal s k T r) :=
  ⟨st.chalk (Ticket.place ⟨hr.audible, hp⟩), hr, hp, t,
   by change k = 0 → _; rintro rfl; exact mute_dc _,
   hk, (Frequency.tag_shift st.valid hk).mute, st.fast⟩

theorem reed_twig [ElemTheory] (hk : OkTag s k) (hr : s.TestReed r)
    (hp : Price 0 (r.B/r.q-y)) {d T} (t : Twig s (tag s k).ell d T) (sym : SymF T) :
    Intent s y (ideal s k T r) :=
  st.reed hk hr hp (.of_braid ((art_metric t).braid st.valid (Ticket.place ⟨hr.audible, hp⟩)) sym)

theorem note [ElemTheory] {G : Rest} (hg : s.Timber G) (hk : OkTag s k) {H}
    (sc : Scion s k H) {n} (hn : s.Tuned n) :
    Intent s n.pitch (actual s G k H n) :=
  ⟨st.keys hg hn.audible.pitch, hn, show Price 0 (n.pitch-n.pitch) by simp,
   (tint st.valid hn.audible.pitch hk sc).dyed,
   by change k = 0 → _; rintro rfl; exact tag_zero _,
   hk, Frequency.tag_shift st.valid hk, st.fast⟩

variable {G : Rest} {H T : MF}

/-! ### Inputs to matching -/

omit [PlaneTheory] in
theorem stationary (hg : s.Timber G) (lawn : Lawn s 0 H T) (hr : s.TestReed r) :
    Price (s.fy 0.2) ((s.keys G).P H r - s.ideal.P T r) ∧
      Silk (s.fy 0.2) (2*s.pinLoss) ((s.keys G).a H r) (s.ideal.a T r) := by
  let u := st.ensemble.ideal.insertions
  have sh : Still H := Flo.still (by simpa only [tag_zero] using lawn.flo)
  have t : Still T := Flo.still (by rw [← mute_dc s]; exact lawn.twig.flo)
  have h : Mode.CorePrice s (-pigment s) H := fun X x =>
    ((medic lawn).price X (x.mono (neg_le_neg (pitch s)))).mono (by eprice [s.weight_pos])
  have y : Mode.CorePrice s (-pigment s) T := fun X x =>
    (price_T lawn (x.mono (neg_le_neg (pitch s)))).mono (by eprice [s.weight_pos])
  have diff : Mode.CorePrice s (s.fy 0.3) (H-T) := fun X x =>
    (sh.sub t).flo.price_of_section X fun _ _ =>
      lawn.match_on _ (x.mono (neg_le_neg (pitch s))) _
  have reg := lawn.reg.sub lawn.twig.reg
  have w := sh.sub t
  obtain ⟨p, a⟩ := (st.ensemble.comparison hg).reed hr lawn.reg sh h
  have q : s.fy 0.2 ≤ -pigment s + s.fy 0.45 := by eprice [s.weight_pos]
  constructor
  · rw [← sub_add_sub_cancel _ (s.ideal.P H r)]
    apply (p.mono q).add
    rw [show s.ideal.P H r - s.ideal.P T r = s.ideal.P (H-T) r from (couple_sub_left ..).symm]
    have cent := (st.ensemble.ideal.calibration hr).center
    exact ((u.note reg w cent).direct diff).mono (by eprice [s.weight_pos])
  · have k := u.reed lawn.twig.reg t hr
    refine .of_right (by eprice [s.weight_pos])
      ((k.price y).mono (by linarith only [stock s])) ?_
    rw [← sub_add_sub_cancel _ (s.ideal.a H r)]
    apply (a.mono (by linarith only [stock s, q])).add
    have b := u.reed reg w hr
    rw [(u.reed lawn.reg sh hr).via_counter, k.via_counter, ← couple_sub_left, ← b.via_counter]
    exact (b.price diff).mono (by eprice [s.weight_pos])

end Studio

/-- One input note of given precision. -/
structure Cue (s : Stage) (G : Rest) (n : Note) (p : ℝ) : Prop extends Studio s where
  timber : s.Timber G
  tuned : s.Tuned n
  nonneg : 0 ≤ p
  le : p ≤ s.fy 0.05
  gap : Price p (s.Λ n)

namespace Cue
open scoped DPrice

variable {G : Rest} {n : Note} {p : ℝ} (c : Cue s G n p) {H T : MF}

local notation "t" => s.keys G
local notation "r" => s.frame.reed n
local notation "j" => Frequency.model s n

include c

theorem reed : s.TestReed r := Frequency.model_tuned c.valid c.tuned

theorem near : Price 0 ((r).B/(r).q-n.pitch) := by
  rw [← neg_sub]
  exact ((c.tuned.pitch_reed c.valid).mono (by eprice [s.weight_pos])).neg

omit [PlaneTheory] in
theorem play : Mode.Playing s t n := (c.ensemble.keys c.timber).playing c.tuned

theorem play₀ : Mode.Playing s s.ideal j := c.ensemble.ideal.playing c.reed

theorem shift : Smudge s p (n.lab-(j).lab) := by
  have b := Frequency.b_error c.valid c.tuned
  have k := ((Frequency.resonance_error c.valid c.tuned).mono
    (c.le.trans (by eprice [s.weight_pos]))).add c.gap
  rw [sub_add_cancel] at k
  refine ⟨⟨⟨b.mono (c.le.trans (by eprice [s.weight_pos])), ?_⟩, k⟩, sub_self _, ?_, k.mono c.nonneg⟩
  · change Price p (n.q-n.q); simp
  · exact b.mono (by eprice [s.weight_pos])

omit c [PlaneTheory] in
theorem chord (s : Stage) (n : Note) (X : K4) :
    let m := Frequency.model s n
    (n.lab-m.lab).carrier X = KC.phase ((n.b - m.b)*X 0+(n.key-m.key)*X 3) := by
  intro m
  rw [Label.carrier, show (n.lab-m.lab).q = 0 from sub_self _, zero_mul, add_zero]
  rfl

omit c [PlaneTheory] in
theorem overhead (s : Stage) : s.overhead ≤ pigment s :=
  by eprice [s.weight_pos]

theorem wave : Screen s p (2*s.pinLoss) ((t).X n) (s.ideal.X j) := by
  intro X x
  have u := (c.ensemble.X_base c.timber c.tuned c.gap
    (c.le.trans (by eprice [s.weight_pos]))).apply X
  have e := (c.shift.silk x).smul (Silk.same (c.play₀.X_price.apply X))
  rw [one_smul, chord] at e
  have f := e.mono (d := 2*s.pinLoss) (by linarith only [stock s, overhead s])
  exact (Silk.of_right c.nonneg f.left (u.mono (by linarith only [stock s]))).trans f

local notation "v" => s.ideal.r₀ r / Keyboard.r₀ t r

theorem factor : Silk p 0 v (1 : K) := by
  have a := (c.ensemble.keys c.timber).calibration c.reed
  have d : Price (-s.bandR) ((t).slope r) := by
    rw [← sub_add_cancel ((t).slope r) (2 * (r).q * s.τ)]
    have q : Price _ (r).q := c.reed.audible.top
    have τ : Price _ s.τ := c.valid.frame.drift.τ_price
    exact (a.slope.mono (by eprice [s.weight_pos])).add (by dprice s.weight_pos [q, τ])
  refine .of_right c.nonneg (by rw [neg_zero]; exact .one) ?_
  rw [sub_zero, div_sub_one a.pos.ne', ← neg_sub, div_eq_mul_inv]
  have diff := (c.ensemble.comparison c.timber).r₀ c.reed
  rw [show ((t).r₀ r)⁻¹ = _ from inv_inv _]
  exact (diff.neg.mul d.abs.sqrt).mono (by eprice [s.weight_pos, c.le])

theorem pin : Screen s p (2*s.pinLoss) ((t).pin n) (s.ideal.pin j) := by
  intro X x
  have h : (t).pin n X = (n.lab-(j).lab).carrier X • v • (s.ideal.pin j X) := by
    rw [(c.ensemble.ideal_law c.reed).pin, Pi.smul_apply, smul_smul]
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀
      (c.ensemble.ideal.calibration c.reed).pos.ne', one_mul, chord, smul_comm]
    rfl
  have := (c.shift.silk x).smul (c.factor.smul (Silk.same (c.play₀.pin_price.apply X)))
  rw [one_smul, one_smul, ← h] at this
  exact this.mono (by linarith only [stock s, overhead s])

end Cue

omit [PlaneTheory] in
theorem Smudge.add {p l m} (h : Smudge s p l) (g : Smudge s p m) : Smudge s p (l+m) :=
  ⟨h.price.add g.price, by change l.q+m.q=0; rw [h.q, g.q, add_zero],
   h.b.add g.b, h.ell.add g.ell⟩

variable {G : Rest} {n : Note} {p : ℝ} {H T : MF}

theorem Cue.shift_out (c : Cue s G n p) (hk : OkTag s k) :
    Smudge s p ((actual s G k H n).out - (ideal s k T (s.frame.reed n)).out) := by
  rw [Line.out, Line.out, add_sub_add_comm]
  have b := blot_cost c.valid (y := 0) .zero hk
  rw [blot, Plane.retune_zero] at b
  exact Smudge.add ⟨b.price.mono (c.le.trans (by eprice [s.weight_pos])), b.q, b.b, b.ell⟩ c.shift

omit [Request] [Design] [Forecast] [PlaneTheory] in
theorem Web.lower {p c w q X} {E : Type} [Prices E] [AddCommGroup E] [Arcs E] {u v : K4 → E}
    (h : Web p c w X u v) (e : q ≤ p) :
    Web q c w X u v :=
  ⟨h.left, h.right, fun Z hz => (h.silk Z hz).lower e⟩

theorem Cue.parallel [ProfileTheory] [ElemTheory] (c : Cue s G n p)
    (hk : OkTag s k) (lawn : Lawn s k H T) :
    Parallel s n.pitch (actual s G k H n) (ideal s k T (s.frame.reed n)) p where
  left := c.note c.timber hk lawn.toScion c.tuned
  right := c.reed_twig hk c.reed c.near lawn.twig lawn.gaussian.sym
  nonneg := c.nonneg
  vacant := id
  shift := c.shift_out hk
  base X x := ((Backdrop.keys c.valid c.timber).base X x.x).lower
    (c.le.trans (by eprice [s.weight_pos]))
  web _ x := (test_width c.valid hk lawn x (Shop.leaf s)).lower
    (c.le.trans (by eprice [s.weight_pos]))
  wave := c.wave
  slot := by
    simp only [actual, ideal, Line.slot]
    split
    · exact c.pin
    · exact fun X _ => Silk.zero
  target := by
    simp only [actual, ideal, Line.target, Line.reed, ideal_reed]
    split
    · subst k
      exact (c.stationary c.timber lawn c.reed).2.lower
        (c.le.trans (by eprice [s.weight_pos]))
    · exact .zero

end Actor
end

section
namespace Actor
open ZoomCalc Shop

/-! ## At the site -/

variable [Zoom] [Request] [Design] [Forecast] {s : Stage}

/-- Comparison with support. -/
structure Echo (s : Stage) (p c : ℝ) (u v : MF) : Prop where
  screen : Screen s p c u v
  left : Bounded s u
  right : Bounded s v

variable {p c : ℝ} {l k : Label} {u v : MF}

theorem Shop.Bounded.zero (h : Bounded s u) {X : K4} (hx : X 2 ∉ rink s) :
    u X = 0 := by_contra fun e => hx (h X e)

theorem Shop.Bounded.sub (h : Bounded s u) (g : Bounded s v) : Bounded s (u-v) :=
  fun X e => by_contra fun hx => e (by simp [h.zero hx, g.zero hx])

theorem Echo.close (h : Echo s p c u v) {a} (le : a ≤ p-c) : Close a (u-v) := by
  intro X x _ t
  by_cases hx : X 2 ∈ rink s
  · exact (h.screen X ⟨hx, rink_of_price x, t⟩).diff.mono le
  · rw [(h.left.sub h.right).zero hx]
    exact .zero

theorem Echo.sub {d e : ℝ} {x y} (h : Echo s p c u v) (g : Echo s p d x y)
    (i : c ≤ e) (j : d ≤ e) : Echo s p e (u-x) (v-y) :=
  ⟨fun X hx => ((h.screen X hx).mono i).sub ((g.screen X hx).mono j),
   h.left.sub g.left, h.right.sub g.right⟩

variable [ProfileTheory] {y : K}

theorem hard_site (hs : s.Valid) (hl : s.Audible l) (hu : s.hard l u) (y) :
    s.hard (s.retune y l) (s.siteF y u) :=
  hs.fieldHard.siteF hu hl.top hl.low y

theorem site_bounded (hs : s.Valid) (hl : s.Audible l) (hu : s.hard l u)
    (hy : Place s y) : Bounded s (s.siteF y u) :=
  bounded hs (Frequency.audible_retune hy hl) (hard_site hs hl hu _)

theorem lie_bounded (hs : s.Valid) (hl : s.Audible l) (hu : s.hard l u)
    (Z : Wind) (χ : KC) : Bounded s (Lie Z χ u) := by
  intro X h
  by_contra x
  have d (i j a) : Cal.D a (fun Y => u Y i j) X = 0 := by
    have hard := hs.fieldStage.D hl (hu.entry i j) a
    exact by_contra fun e => x
      ((hs.fieldStage.support hl hard X e).mono (neg_le_neg (pitch s)))
  have z := (bounded hs hl hu).zero x
  apply h
  rw [Lie, Pi.add_apply, Pi.smul_apply, z, smul_zero, add_zero]
  apply Matrix.ext
  intro i j
  rw [congrFun (lieCov_entry Z u i j) X]
  simp [Finset.sum_apply, d, z]

theorem Screen.site [PlaneTheory] (h : Screen s p c u v)
    (hs : s.Valid) (hy : Place s y) :
    Screen s p (c+4*s.bandR) (s.siteF y u) (s.siteF y v) :=
  fun _ x => (h _ (x.site hs hy)).site hs hy x

theorem Screen.lie [ArcTheory] (h : Screen s p c u v) (hs : s.Valid)
    (hl : s.Audible l) (hk : s.Audible k) (hu : s.hard l u) (hv : s.hard k v)
    {Z Y : Wind} (w : ∀ X, Shop s X → Web p (s.bandR + pigment s) s.bandR X Z Y)
    {χ : KC} (hc : Price (-s.pinLoss) χ) :
    Echo s p (s.pinLoss+c) (Lie Z χ u) (Lie Y χ v) where
  left := lie_bounded hs hl hu _ _
  right := lie_bounded hs hk hv _ _
  screen X x :=
    let b := h.web hs hl hk hu hv x
    (((w X x).lie b).mono (by linarith only [stock s])).add
      ((Silk.same hc).smul b.center)

omit [ProfileTheory] in
theorem Studio.cue (st : Studio s) {G : Rest} (hg : s.Timber G) {n : Note} (hn : s.Tuned n)
    (hp : p ≤ s.fy 0.05) (gap : Price p (s.Λ n)) :
    Cue s G n (max p 0) where
  toStudio := st
  timber := hg
  tuned := hn
  nonneg := le_max_right ..
  le := max_le hp (by eprice [s.weight_pos])
  gap := by rcases max_choice p 0 with h|h
            · rwa [h]
            · rw [h]; exact hn.near.mono (by eprice [s.weight_pos])

omit [ProfileTheory] in
theorem to_fare (s : Stage) : 16*s.pinLoss ≤ fare s :=
  by eprice [s.weight_pos]

namespace Studio

variable [PlaneTheory] (st : Studio s) {G : Rest} (hg : s.Timber G) (hy : Place s y)
    {n : Note} (hn : s.Tuned n)
    (hp : p ≤ s.fy 0.05) (gap : Price p (s.Λ n))
include st hg hy hn hp gap

theorem first :
    Close (p-fare s) (s.siteF y ((s.keys G).X n) -
      s.siteF y (wave0 s ((s.keys G).reed n))) := by
  have q := st.cue hg hn hp gap
  have a := st.keys hg hn.audible.pitch
  have ta : Ticket s n.pitch n.lab := ⟨hn.audible, show Price 0 (n.pitch-n.pitch) by simp⟩
  have b := st.chalk hn.audible.pitch
  have tb : Ticket s n.pitch (Frequency.model s n).lab := ⟨q.reed.audible, q.near⟩
  refine Echo.close
    ⟨q.wave.site st.valid hy,
     site_bounded st.valid hn.audible (a.read ta (a.dyed_X hn ta.near)) hy,
     site_bounded st.valid tb.toAudible (b.read tb (b.dyed_X q.reed tb.near)) hy⟩ ?_
  exact sub_le_sub (le_max_left ..) (by linarith only [to_fare s, stock s])

theorem second [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
    {k : K} (hk : OkTag s k) {H T} (lawn : Lawn s k H T) {F Z χ A L}
    (pose : Pose s (tag s k).ell F Z χ A L)
    (cost : Price (-s.pinLoss) (χ/2 + φ s k y Z (s.frame.reed n))) :
    let r := (s.keys G).reed n
    Close (p-fare s) (gaugedVar s (s.keys G) k y H Z χ n -
      (s.siteF y (var0 s k T r) - Lie Z (χ/2 + φ s k y Z r) (s.siteF y (wave0 s r)))) := by
  have q := st.cue hg hn hp gap
  have par := q.parallel hk lawn
  have a := par.left
  have b := par.right
  have w := (par.wave.site st.valid hy).lie st.valid
    (Frequency.audible_retune hy a.ticket.toAudible)
    (Frequency.audible_retune hy b.ticket.toAudible)
    (hard_site st.valid a.ticket.toAudible a.hard_X y)
    (hard_site st.valid b.ticket.toAudible b.hard_X y)
    (fun _ x => (web_wind st.valid hy hk pose x (leaf s)).lower
      (q.le.trans (by eprice [s.weight_pos]))) cost
  refine Echo.close (Echo.sub (e := fare s)
    ⟨par.compare.site st.valid hy,
      site_bounded st.valid a.out.toAudible a.hard_Y hy,
      site_bounded st.valid b.out.toAudible b.hard_Y hy⟩ w ?_ ?_)
    (sub_le_sub (le_max_left ..) le_rfl)
  all_goals linarith only [to_fare s, stock s]

end Studio

variable [ElemTheory]

/-- Even the smaller-charge waves have width on full discs
in a nearby site frame. -/
theorem nearby (hs : s.Valid) (t : Ticket s 0 l) (hu : s.hard l u) :
    Nearby s u := by
  have a := (t.iff_braid hs).mp hu
  have x := a.within
  have r := a.ratio.hol_full hs.fieldHard.nonneg t.top t.low x
  rw [s.centered_zero] at x r
  have b := t.near.mul t.top
  rw [zero_add, sub_zero, Label.pitch, div_mul_cancel₀ _ t.low.ne_zero] at b
  constructor
  · intro X e
    rw [one_mul]
    exact Roc.work_of_zone t.low (x X e)
  · intro X
    exact a.flo.hol_disc ((r _ _).mono fun _ h => ⟨Roc.disc_in_ratioDisc h.1, h.2⟩) b t.top

theorem Studio.near [PlaneTheory] (st : Studio s) {r : Reed}
    (hr : s.TestReed r) (hp : Price 0 (r.B / r.q)) :
    Nearby s (wave0 s r) ∧
      ∀ {k L}, OkTag s k → Bud s (tag s k).ell L → Nearby s (var0 s k L r) := by
  have near : Price 0 (r.B/r.q-0) := by simpa
  have t : Ticket s 0 (s.baseNote r).lab := ⟨hr.audible, near⟩
  constructor
  · let d := st.chalk t.place
    exact nearby st.valid t (d.read t (d.dyed_X hr t.near))
  · intro k L hk h
    have i := st.reed_twig hk hr near h.twig h.gaussian.sym
    exact nearby st.valid i.out i.hard_Y

end Actor
end

/-!
# Site and gauge covariance of ideal marked waves

Use exact laws on the plane to compensate the local change of
gauge in the marked wave. This is where the odd unary adjustment
appears. The calculation uses our Ward identities to get the exact
counterterm for a motion in gauge.

In particular we work in a pose at an **arbitrary** allowed site.
Both unmarked and marked singletons, after adjustment, are well
approximated by the model's on-shell fields at the local reed,
even when the original waves are not near that site. The argument
is:

* compare with ideal waves globally (in original chart);
* pull estimate to the site (`Studio.first`, `Studio.second`);
* use site and gauge covariance on the ideal side.
-/

section
namespace Actor
open ZoomCalc

variable [Zoom] [Request] [Design] [Forecast]
    {s : Stage} {y : K} {r : Reed}

/-- A site move on the plane (keeping tools available). -/
structure Shift (s : Stage) (y : K) (r : Reed) : Prop extends Studio s where
  place : Place s y
  test : s.TestReed r

namespace Shift
variable (h : Shift s y r)
local notation "t" => s.ideal
local notation "p" => s.toPlane
local notation "w" => localReed y r
include h

theorem there : s.TestReed w := Frequency.test_shift h.place h.test

theorem charge : r.q ≠ 0 := h.test.audible.low.ne_zero

theorem note : WF.retuneNote p y (s.baseNote r) = s.baseNote w := by
  rw [WF.retuneNote, Frequency.local_retune _ h.charge]
  rfl

theorem start : Mode.IdealLaw s r := h.ensemble.ideal_law h.test

theorem stop : Mode.IdealLaw s w := h.ensemble.ideal_law h.there

theorem scale : (t).r₀ r = (t).r₀ w := by
  rw [Keyboard.r₀, Keyboard.r₀, h.start.slope, h.stop.slope]
  rfl

theorem geo : (p).Valid (s.fy s.geom) := geometry h.valid

section
omit h [Request] [Design] [Forecast]

theorem add_D (q : Plane) (b) (u v : MF) :
    q.siteDen b (u+v) = q.siteDen b u + q.siteDen b v := by
  funext; simp [Plane.siteDen, mul_add, add_mul]

theorem smul_D (q : Plane) (b) (c : KC) (u : MF) :
    q.siteDen b (c • u) = c • q.siteDen b u := by
  funext; simp [Plane.siteDen]

theorem k_smul (c : K) (u : MF) : c • u = (c : KC) • u :=
  (algebraMap_smul KC c u).symm

end

theorem wave [WF.LongTheory] :
    s.siteF y ((t).X (s.baseNote r)) = (t).X (s.baseNote w) := by
  rw [h.start.X, k_smul, smul_F, WF.LongTheory.wave_site h.geo
      (show (s.baseNote r).q ≠ 0 from h.charge) h.test.valid, h.note, h.scale, h.stop.X, k_smul]

theorem pin [WF.LongTheory] :
    keepOff 1 (s.siteDen y ((t).pin (s.baseNote r))) = (t).pin (s.baseNote w) := by
  rw [h.start.pin, k_smul, smul_D, keepOff_smul, WF.LongTheory.dual_site h.geo
      (show (s.baseNote r).q ≠ 0 from h.charge) h.test.valid, h.note, h.scale, h.stop.pin, k_smul]

theorem rest : s.rest.Valid := (h.chalk h.place).valid

variable [ProfileTheory]

theorem field : s.rest.FieldLaws := h.rest.field

theorem site : SiteLaw p := h.geo.fieldSite

theorem L {u : MF} (a : Reg u) (b : SymF u) :
    s.rest.L (s.siteF y u) = s.siteDen y (s.rest.L u) := by
  simpa only [h.geo.fieldTape.site] using h.field.L_site h.geo y a b

theorem D2 {u v : MF} (a : Reg u) (b : SymF u) (c : Reg v) (d : SymF v) :
    s.rest.D2 (s.siteF y u) (s.siteF y v) = s.siteDen y (s.rest.D2 u v) := by
  simpa only [h.geo.fieldTape.site] using h.field.D2_site h.geo y a c b d

variable [WF.LongTheory]

theorem counter [PlaneTheory] :
    s.siteDen y ((t).counter r) = (t).counter w := by
  let u := (t).X (s.baseNote r)
  let α (X : K4) := (s.τ * s.θ (X 3)) • KC.I
  let v (X : K4) := α X • u X
  have a := (h.ensemble.ideal.playing h.test).clean
  have θ : Reg (fun X : K4 => s.θ (X 3)) :=
    ⟨s.fy s.geom, h.geo.calculus.θ_uniform.comp (.apply .id _)
      (fun X Y hy => (show High _ (Y-X) from hy).apply 3)⟩
  have b : Reg v := (((Reg.const _).mul θ).smul (.const _)).smul a.profile.reg
  have c : SymF v := a.light.sym.smul _
  have e : s.siteF y v = fun X => α X • (t).X (s.baseNote w) X := by
    rw [← h.wave]
    funext X
    have τ : α (s.site y X) = α X := rfl
    simp [Plane.siteF, v, τ, u]
  rw [h.start.counter, h.stop.counter]
  rw [k_smul, smul_D, add_D, ← h.D2 b c a.profile.reg.bar a.light.sym.bar,
    ← h.D2 a.profile.reg a.light.sym b.bar c.bar, ← h.site.bar_siteF,
    ← h.site.bar_siteF, e, h.wave, ← k_smul]
  rfl

theorem density :
    s.siteDen y ((t).directDensity (s.baseNote r)) = (t).directDensity (s.baseNote w) := by
  have a := (h.ensemble.ideal.playing h.test).clean
  change s.siteDen y (s.rest.D2 _ _) = _
  rw [← h.D2 a.profile.reg a.light.sym a.profile.reg.bar a.light.sym.bar,
      ← h.site.bar_siteF, h.wave]
  rfl

omit [WF.LongTheory] in
theorem profile : Profile 0 ((t).directDensity (s.baseNote r)) := by
  have a := (h.ensemble.ideal.playing h.test).clean.profile
  have b := a.bar
  have c := h.field.flo_D2 a.reg b.reg a.flo b.flo
  rw [add_neg_cancel] at c
  exact { flo := c, short := h.field.short_D2 a.reg a.short _, reg := h.field.reg_D2 a.reg b.reg }

omit [WF.LongTheory] in
theorem stationary {u v : MF} (a : Reg u) (b : Still u) (c : Profile 0 v) :
    couple u v = couple (s.siteF y u) (s.siteDen y v) := by
  have e : Profile 0 (fun X => EE.pair (u X) (v X)) :=
    { reg := a.eePair c.reg
      short := c.short.eePair_right _
      flo := Still.flo (by
        intro X Y z k hk
        dsimp only
        rw [b _ _ _ _ hk, c.flo.still _ _ _ _ hk]) }
  rw [couple, ← h.site.pave_centered e y]
  exact congrArg pave (funext fun X => (h.site.pair_site u v y X).symm)

theorem P {u} (a : Reg u) (b : Still u) :
    (t).P u r = (t).P (s.siteF y u) w := by
  rw [Keyboard.P, h.start.center, Keyboard.P, h.stop.center]
  exact (h.stationary a b h.profile).trans (by rw [h.density]; rfl)

variable {k b c : K} {T : MF}

omit h [ProfileTheory] [WF.LongTheory] in
theorem target_eq (s : Stage) (k : K) (T : MF) (r : Reed) :
    (ideal s k T r).target = if k = 0 then s.ideal.a T r else 0 := by
  simp [Line.target, Line.reed, ideal, ideal_reed]

local notation "m" => ideal s k T r
local notation "j" => ideal s k (s.siteF y T) w
variable (i : Intent s b (ideal s k T r)) (e : Intent s c (ideal s k (s.siteF y T) (localReed y r)))

omit [ProfileTheory] [WF.LongTheory] in
theorem out : s.retune y ((m).out) = (j).out := by
  let l := mute (tag s k).ell
  have : s.retune y l = l := by simp [l, mute, Plane.retune, Label.q, Label.b, Label.ell]
  change s.retune y (l+(s.baseNote r).lab) = _
  rw [s.retune_add, this, Frequency.local_retune _ h.charge]
  rfl

omit [ProfileTheory] in
theorem slot : keepOff 1 (s.siteDen y ((m).slot)) = (j).slot := by
  simp only [Line.slot, ideal]
  split
  · exact h.pin
  · rw [zero_D, keepOff_zero]

include i e
variable [PlaneTheory]

theorem target : (m).target = (j).target := by
  rw [target_eq, target_eq]
  split
  case isTrue dc =>
    have a := h.ensemble.ideal.insertions
    have x : Reg T := i.soft.reg
    have z : Still T := i.stationary dc
    rw [(a.reed x z h.test).via_counter,
        (a.reed (show Reg (s.siteF y T) from e.soft.reg) (e.stationary dc) h.there).via_counter,
        h.stationary x z (a.counter h.test).profile, h.counter]
  rfl

theorem marked : s.siteF y ((m).Y) = (j).Y := by
  have a := i.solution
  have hard := h.out (k := k) (T := T) ▸ hard_site h.valid i.out.toAudible i.hard_Y y
  have li := h.site.light_siteF a.light y
  refine (e.unique (d := (m).count) ⟨hard.toProfile, li, ?_, ?_, ?_⟩ hard).symm
  · have e₂ : (j).source = s.siteDen y (m).source := by
      have u := i.playing.clean
      change s.rest.D2 (s.siteF y T) ((t).X (s.baseNote w)) = _
      rw [← h.wave]
      exact h.D2 i.soft.reg i.soft.sym u.profile.reg u.light.sym
    change keepOff _ (s.rest.L _ + _) = _
    rw [h.L a.profile.reg a.light.sym, e₂, ← add_D, ← h.site.keepOff_siteDen]
    have eq : keepOff 1 (s.rest.L (m).Y + _) = _ := a.eqn
    rw [eq, smul_D, keepOff_smul, h.slot]
  · rw [← h.target i e, ← a.obs, ← h.slot, li.listen_keepOff_left,
        ← conj_listen, h.site.listen_site a.profile i.pass.slot.toProfile, conj_listen]
  · exact fun g => a.noSlot (i.noSlot.mpr (e.noSlot.mp g))

end Shift

variable {k : K}

omit [Request] [Design] [Forecast] in
theorem solution [ProfileTheory] {G : Rest} (v : G.Valid) {l Y f g a b u w c d}
    (h : G.Solution l Y f a u c) (i : G.Solution l Y g b w d) (A : KC) :
    G.Solution l Y (f + A • g) (a+A*b) (u+A • w) (c+A*d) where
  profile := h.profile.add (i.profile.const_smul _)
  light := h.light.add (i.light.const_smul _)
  eqn := by
    rw [v.field.L_add h.profile.reg (i.profile.const_smul A).reg,
        v.field.L_smul i.profile.reg, add_add_add_comm, ← smul_add, keepOff_add,
        keepOff_smul, h.eqn, i.eqn, add_smul, mul_smul]
  obs := by rw [listen_add_right, listen_smul_right, h.obs, i.obs]
  noSlot hy := by rw [h.noSlot hy, i.noSlot hy, mul_zero, zero_add]

theorem mix [ProfileTheory] (st : Studio s) {u v : MF} (h : Intent s y (ideal s k u r))
    (i : Intent s y (ideal s k v r)) (A : KC) (j : Intent s y (ideal s k (u + A • v) r)) :
    var0 s k (u+A • v) r = var0 s k u r + A • var0 s k v r := by
  have d := h.dyed_Y.add (i.dyed_Y.smul A)
  refine j.unique (d := (ideal s k u r).count + A * (ideal s k v r).count) ?_
    (h.dye.read h.out d)
  have g : s.rest.Valid := h.valid
  have rv : Reg v := i.soft.reg
  have ru : Reg u := h.soft.reg
  have src : (ideal s k (u+A • v) r).source =
      (ideal s k u r).source + A • (ideal s k v r).source := by
    change s.rest.D2 (u+A • v) _ = _
    rw [g.field.D2_add ru (rv.const_smul A), g.field.D2_smul rv]
    rfl
  have obs : (ideal s k (u+A • v) r).target =
      (ideal s k u r).target + A * (ideal s k v r).target := by
    have hr : s.TestReed r := h.tuned
    rw [Shift.target_eq, Shift.target_eq, Shift.target_eq]
    split
    next dc =>
      have e := st.ensemble.ideal.insertions
      rw [(e.reed ru (h.stationary dc) hr).via_counter,
          (e.reed rv (i.stationary dc) hr).via_counter,
          (e.reed (ru.add (rv.const_smul A)) (j.stationary dc) hr).via_counter,
          couple_add_left, couple_smul_left]
    simp
  rw [src, obs]
  exact solution h.valid h.solution i.solution A

/-! ## A site computation in a pose -/

structure Shot (s : Stage) (k y : K) (H T : MF) (Z : Wind) (χ : KC)
    (A : K) (L : MF) (r : Reed) : Prop extends Shift s y r where
  tag : OkTag s k
  lawn : Lawn s k H T
  pose : Pose s (Det.tag s k).ell (s.siteF y T) Z χ A L

namespace Shot

variable {H T : MF} {Z : Wind} {χ : KC} {A : K} {L : MF}
variable (h : Shot s k y H T Z χ A L r)
local notation "w" => localReed y r
local notation "b" => (Reed.B w / Reed.q w)
local notation "Q" => outline s Z χ
local notation "o" => mute (Label.ell (Det.tag s k))

include h

theorem pitch : Place s b := h.there.audible.pitch

theorem wind : Flo o Z := h.pose.twig.flo

theorem horizontal [ElemTheory] : Horizontal Z := Actor.horizontal h.wind rfl

variable [PlaneTheory] [ElemTheory]

theorem base : Intent s (r.B/r.q) (ideal s k T r) :=
  h.reed_twig h.tag h.test (by simp) h.lawn.twig h.lawn.gaussian.sym

theorem residual : Intent s b (ideal s k L w) :=
  h.reed_twig h.tag h.there (by simp) h.pose.bud.twig h.pose.bud.gaussian.sym

omit [PlaneTheory] [ElemTheory] in
theorem null (hk : k ≠ 0) : χ = 0 := h.pose.fast ((Frequency.tag_shift h.valid h.tag).ne h.valid hk)

variable [ProfileTheory] [GaugeTheory]

theorem dyed {l u} (d : Dyed s b l u) {c : KC} (fast : k ≠ 0 → c = 0) :
    Dyed s b (o+l) (Lie Z c u) := by
  have z := (art_wind h.pose.twig).braid h.valid h.pitch
  have a := (GaugeTheory.lie h.pose.twig.reg).wear h.wind d.toWear
  apply (Dyed.of_braid (braid_lie h.valid z d.braid) a.sym).add
  by_cases hk : k = 0
  · subst k; rw [mute_dc, zero_add]; exact d.smul c
  rw [fast hk, zero_smul]; exact .zero

theorem outline_line : Intent s b (ideal s k Q w) := by
  refine h.reed h.tag h.there (by simp) ?_
  have a := h.dyed (h.chalk h.pitch).head h.null
  rw [add_zero] at a; exact a

omit [PlaneTheory] [ElemTheory] [ProfileTheory] [GaugeTheory] in
theorem patch : s.siteF y T = Q + (A : KC) • L := by
  rw [h.pose.eqn, Shift.k_smul A]

theorem moved : Intent s b (ideal s k (s.siteF y T) w) := by
  rw [h.patch]
  exact h.reed h.tag h.there (by simp) (h.outline_line.soft.add (h.residual.soft.smul _))

local notation "t" => s.ideal
local notation "n" => Plane.baseNote s.toPlane w
local notation "j" => ideal s k Q w
local notation "α" => (χ / 2 + φ s k y Z r)

section
omit [PlaneTheory] [GaugeTheory]

theorem input (dc : k = 0) : Pitch.Input s t Z χ where
  board := h.ensemble.ideal
  valid := h.rest
  laws := h.field
  scale := by change χ * (↑(0 : K) : KC) = 0; simp
  reg := h.pose.twig.reg
  flo := by subst k; simpa only [mute_dc] using h.wind
  horizontal := h.horizontal
  speed := by
    have := (h.ensemble.ideal.calibration h.there).slope_ne
    rw [h.stop.slope] at this
    exact right_ne_zero_of_mul this

omit [ProfileTheory] [ElemTheory] in
theorem center : (t).d n = 0 := by
  rw [← h.stop.center]
  exact (h.ensemble.ideal.calibration h.there).d

end

theorem xdyed :
    Dyed s b ((j).out) (Lie Z α (j).X) :=
  h.dyed h.outline_line.dyed_X (by intro hk; simp [φ, hk, h.null hk])

/-- The motion equation on shell. -/
theorem motion :
    keepOff 1 (s.rest.L (Lie Z α (j).X) + (j).source) = 0 := by
  have i := h.outline_line
  have x := i.playing.clean
  have lx : keepOff 1 (s.rest.L (j).X) = 0 := by
    have a := x.eqn
    rw [add_zero, show (j).t.d (j).n = 0 from h.center, KC.ofK_zero, zero_smul] at a
    exact a
  have g : s.rest.L (Lie Z χ (j).X) + (j).source =
      EE.Spot.lieDen Z (s.rest.L (j).X) :=
    (GaugeTheory.gauge h.rest h.pose.twig.reg).first χ
      (by change χ * (↑(0 : K) : KC) = 0; simp) x.profile.reg x.light.sym
  have a := h.dyed i.dyed_X h.null
  have u : Reg (j).X := x.profile.reg
  have split : Lie Z α (j).X = Lie Z χ (j).X + (α-χ) • (j).X := by
    rw [Lie, Lie, add_assoc, ← add_smul, add_sub_cancel]
  rw [split, h.field.L_add a.reg (u.const_smul _), add_right_comm, g, h.field.L_smul u,
    keepOff_add, keepOff_smul, lx, smul_zero, add_zero]
  exact (GaugeTheory.lie h.pose.twig.reg).null h.horizontal (h.field.reg_L u) lx

variable [CombatTheory] [IntegrationTheory] [GenericTheory]

theorem silent [WF.LongTheory] (dc : k = 0) :
    (t).P T r = A * (t).P L w := by
  have a : Reg T := h.base.soft.reg
  have ward : (t).P Q w = 0 := by
    change (t).P (Lie Z χ (t).G.gc) w = 0
    rw [Keyboard.P, h.stop.center, (h.input dc).direct h.there, h.center]; simp
  rw [h.P a (h.base.stationary dc), h.patch,
    show (t).P (Q+_ • L) w = (t).P Q w + _ from
      (couple_add_left ..).trans (congrArg (_ + ·) (couple_smul_left ..)),
    ward, zero_add]
  rfl

variable [ArcTheory] [Cal.ZoomTheory] [TransferTheory] [FilterTheory]

/-- Normalization on the observation slot. -/
theorem read :
    listen (j).slot (Lie Z α (j).X) = (j).target := by
  rw [Shift.target_eq]
  split
  case isFalse hk => rw [h.outline_line.noSlot.mpr hk, listen_zero_left]
  case isTrue dc =>
    rw [Line.slot, ite_eq_left (show (j).k = 0 from dc), Lie, listen_add_right,
      listen_smul_right]
    have obs : listen ((j).t.pin (j).n) (j).X = 1 := h.outline_line.playing.clean.obs
    rw [obs, mul_one, φ, ite_eq_left dc, Frequency.local_opp]
    change overtone s Z w + _ = (t).a (Lie Z χ (t).G.gc) w
    rw [(h.input dc).unary h.there, h.stop.center, ← Plane.baseNote_opp]
    change _ = (χ + overtone s Z w + overtone s Z (w).opp) / 2
    ring

theorem gauge :
    var0 s k Q w = Lie Z α (wave0 s w) := by
  have i := h.outline_line
  have x := i.playing.clean
  have hard := i.dye.read i.out h.xdyed
  refine i.unique (d := 0)
    ⟨hard.toProfile, ?_, h.motion.trans (zero_smul _ _).symm, h.read, fun _ => rfl⟩ hard
  exact ((GaugeTheory.lie h.pose.twig.reg).light h.horizontal x.profile.reg x.light).add
      (x.light.const_smul _)

theorem exactness [WF.LongTheory] :
    s.siteF y (var0 s k T r) - Lie Z α (s.siteF y (wave0 s r)) = A • var0 s k L w := by
  have a := h.moved
  have e : s.siteF y (var0 s k T r) = var0 s k (s.siteF y T) w := h.marked h.base a
  rw [h.patch] at a e
  have x : s.siteF y (wave0 s r) = wave0 s w := h.wave
  rw [x, e, mix h.toStudio h.outline_line h.residual _ a, h.gauge, add_sub_cancel_left,
      Shift.k_smul A]

end Shot
end Actor
end

section
namespace Actor
open ZoomCalc

/-! ## Properties of the unary adjustment

The reversible part of a wind does not contribute; the adjustment
lifts on the frequency domain. Both refer to the **exact**
adjustment, as used on costly signals before approximating.
-/

variable [Zoom] {Z : Wind}

section
variable [ArcTheory]

theorem D_rev_has {f : K4 → KC} (h : Reg f) (i : Fin 4) (c : K) (X : K4) :
    HasDifZ (fun Y => c • f (rev Y)) X (Pi.single i 1)
      ((c*revWeight i) • Cal.D i f (rev X)) := by
  have a : HasDifZ rev X (Pi.single i 1) (rev (Pi.single i 1)) :=
    HasDifZ.id.linear revLin
  have q := a.comp (h.holAt _)
  have e : rev (Pi.single i 1) = revWeight i • Pi.single i 1 := by
    ext j; by_cases g : j = i <;> simp [g, rev_apply]
  rw [e, (h.holAt _).difZ_dir_smul] at q
  rw [mul_smul]
  exact q.const_smul c

theorem D_rev {f : K4 → KC} (h : Reg f) (i : Fin 4) (c : K) (X : K4) :
    Cal.D i (fun Y => c • f (rev Y)) X =
      (c*revWeight i) • Cal.D i f (rev X) :=
  (D_rev_has h i c X).difZ

theorem rev_lie (hz : Reg Z) {u} (hu : Reg u) :
    revF (EE.Spot.lieCov Z u) = EE.Spot.lieCov (windRev Z) (revF u) := by
  ext X i j : 2
  rw [revF_apply, congrFun (lieCov_entry ..), congrFun (lieCov_entry ..),
    Finset.sum_apply, Finset.sum_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro a _
  simp only [Pi.add_apply, Pi.mul_apply, windRev, revF_apply]
  rw [D_rev (hu.entry i j), D_rev (hz.apply a), D_rev (hz.apply a)]
  rw [smul_add, smul_add]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  all_goals
    congr 1
    linear_combination - revWeight i * revWeight j * (revWeight_self a)

theorem dark_lie (hz : Reg Z) (u : MF) (c : KC) :
    EE.Spot.lieCov (c • (Z - windRev Z)) u =
      c • (EE.Spot.lieCov Z u - EE.Spot.lieCov (windRev Z) u) := by
  ext X i j : 2
  have e (k a) :
      Cal.D k (fun Y => (c • (Z - windRev Z)) Y a) X =
      c * (Cal.D k (fun Y => Z Y a) X - Cal.D k (fun Y => windRev Z Y a) X) := by
    have t := D_rev_has (hz.apply a) k (revWeight a) X
    unfold windRev
    change _ = c * (_ - difZ _ _ _)
    rw [t.difZ]
    exact ((((hz.apply a).holAt X).hasDifZ (Pi.single k 1)).sub t |>.linear (LinearMap.mul K KC c)).difZ
  change _ = c * (EE.Spot.lieCov Z u X i j - EE.Spot.lieCov (windRev Z) u X i j)
  rw [congrFun (lieCov_entry ..), congrFun (lieCov_entry ..), congrFun (lieCov_entry ..)]
  simp only [Finset.sum_apply]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [e, e]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

end

section
variable {E B : Type} [Reps E B] {S : Set E}

theorem pave_lifts [IntegrationTheory] [GenericTheory]
    {g : E → K4 → KC} (h : LiftsOn (Function.uncurry g) {z | z.1 ∈ S})
    {p : ℝ} (b : ∀ i ∈ S, ∀ X, g i X ≠ 0 → Price p (X 2)) :
    LiftsOn (fun i => pave (g i)) S := by
  unfold pave
  refine LiftsOn.integralZ ?_ (.of_compact unitZ.compact_set ..)
  refine LiftsOn.integralZ (f := fun z : E × K => fun x => g z.1 (section4 x (2*K.pi*z.2))) ?_ ?_
  · exact h.comp (.pair (.fst (.fst .id))
      (liftsOn_section (.snd .id) (.mul (.const _) (.snd (.fst .id))))) (fun _ hz => hz.1.1)
  · obtain ⟨q, hq⟩ := exists_lt p
    refine ⟨_, (boxZ (-(mon q)) (mon q)).compact_set, Set.subset_univ _, fun z hz x _ e => ?_⟩
    rw [boxZ_set_k, Set.uIcc_of_le ((neg_nonpos.mpr (mon_pos _).le).trans (mon_pos _).le)]
    exact abs_le.mp (price_mon_all_iff.mp (b z.1 hz.1 _ e) q hq).le

theorem D_lifts [TransferTheory] [FilterTheory]
    {g : E → K4 → KC} (h : LiftsOn (Function.uncurry g) {z | z.1 ∈ S})
    {p} (r : ∀ i ∈ S, ∀ X, Hol (g i) (disc p X)) (a) :
    LiftsOn (fun z : E × K4 => Cal.D a (g z.1) z.2) {z | z.1 ∈ S} := by
  refine LiftsOn.difZ_family (r := p) (f := fun z : E × K4 => g z.1)
    ?_ (fun _ hz => r _ hz _) (.snd .id) (.const _)
  exact h.comp (.pair (.fst (.fst .id)) (.snd .id)) (fun _ hz => hz.1)

theorem lie_lifts [ArcTheory] [TransferTheory] [FilterTheory] (hz : Reg Z)
    {g : E → MF} (h : LiftsOn (Function.uncurry g) {z | z.1 ∈ S})
    {p} (r : ∀ i ∈ S, ∀ X, Hol (g i) (disc p X)) :
    LiftsOn (fun z : E × K4 => EE.Spot.lieCov Z (g z.1) z.2) {z | z.1 ∈ S} := by
  have s : LiftsOn (fun z : E × K4 => z.2) {z | z.1 ∈ S} := .snd .id
  apply LiftsOn.matrix
  intro i j
  have f : LiftsOn (Function.uncurry (fun a X => g a X i j)) {z | z.1 ∈ S} := h.entry ..
  exact LiftsOn.sum (s := Finset.univ) fun a _ =>
    (((s.post (hz.apply a).lifts).mul
      (D_lifts f (p := p) (fun _ v X => ((r _ v X).apply i).apply j) a)).add
      ((s.post ((hz.apply a).D i).lifts).mul (h.entry a j))).add
      ((s.post ((hz.apply a).D j).lifts).mul (h.entry i a))

end

variable [Request] [Design] [Forecast] {s : Stage} {r : Reed}

theorem lifts_base (s : Stage) : LiftsOn s.baseNote {r | s.TestReed r} := by
  have v : LiftsOn (fun r => r) {r | s.TestReed r} := .id
  have nz : ∀ r ∈ {r | s.TestReed r}, r.1.2 ≠ 0 :=
    fun _ hr => (show s.TestReed _ from hr).audible.low.ne_zero
  refine v.fst.pair (v.snd.fst.pair (v.snd.snd.pair ?_))
  have q := v.fst.snd
  exact ((((LiftsOn.const _).mul (v.fst.fst.pow 2) |>.div q nz).add
    (v.snd.fst.mul (.const _))).add
      (((q.abs.div q nz).mul (.const _)).mul (v.snd.snd.add (.const _)))).neg

namespace Studio
variable (h : Studio s)
include h

theorem opp (hr : s.TestReed r) : s.TestReed r.opp := by
  change s.Tuned (s.baseNote r.opp)
  rw [Plane.baseNote_opp]
  exact (h.ensemble.ideal.playing hr).opp

theorem hard (hr : s.TestReed r) :
    s.hard (s.baseNote r).lab (wave0 s r) := by
  let d := h.chalk hr.audible.pitch
  have t : Ticket s (s.baseNote r).lab.pitch (s.baseNote r).lab :=
    ⟨hr.audible, by simp⟩
  exact d.read t (d.dyed_X hr t.near)

variable [ProfileTheory] [ArcTheory] [TransferTheory] [FilterTheory]
         [IntegrationTheory] [GenericTheory]

theorem lifts_overtone (hz : Reg Z) :
    LiftsOn (overtone s Z) {r | s.TestReed r} := by
  have a : LiftsOn (fun z : Reed × K4 => (s.baseNote z.1, z.2)) {z | s.TestReed z.1} :=
    ((lifts_base s).comp (.fst .id) (fun _ g => g)).pair (.snd .id)
  have p := h.ensemble.ideal.liftable.pin.comp a fun _ g => g
  have bL := h.ensemble.ideal.liftable.X.comp a fun _ g => g
  have u := lie_lifts hz (S := {r | s.TestReed r}) (g := wave0 s)
    bL
    (fun _ g => Shop.hard_width h.valid (show s.TestReed _ from g).audible (h.hard g))
  unfold overtone listen couple
  apply pave_lifts (p := -s.pitchR)
  · exact .sum (s := Finset.univ) fun i _ => .sum (s := Finset.univ) fun j _ =>
      (p.entry i j).conj.mul (u.entry i j)
  · intro r g X non
    apply (h.ensemble.ideal.playing (show s.TestReed r from g)).supported
    left; intro e
    apply non
    change EE.pair (bar (s.ideal.pin (s.baseNote r)) X) _ = 0
    simp [EE.pair, bar_apply, e]

theorem lifts_phi (hz : Reg Z) {y} (hy : Place s y) (k) :
    LiftsOn (φ s k y Z) {r | s.TestReed r} := by
  have v : LiftsOn (fun r => r) {r | s.TestReed r} := .id
  have l : LiftsOn (localReed y) {r | s.TestReed r} :=
    ((v.fst.fst.sub ((LiftsOn.const _).mul v.fst.snd)).pair v.fst.snd).pair v.snd
  have o : LiftsOn Reed.opp {r | s.TestReed r} := v.fst.neg.pair (v.snd.fst.neg.pair v.snd.snd)
  have a := (h.lifts_overtone hz).comp l (fun _ => Frequency.test_shift hy)
  by_cases dc : k = 0
  · unfold φ; simp only [ite_eq_left dc]
    exact ((a.comp o (fun _ => h.opp)).sub a).div (.const _) (by intros; norm_num)
  · unfold φ; simp only [ite_eq_right dc]; exact .const _

end Studio

namespace Studio

variable [ProfileTheory] [PlaneTheory] [ElemTheory]
variable (h : Studio s) {F χ A L} (g : Pose s (Det.tag s 0).ell F Z χ A L)
include h g

local notation "u" => s.ideal.X (s.baseNote r)
local notation "v" => s.ideal.pin (s.baseNote r)

theorem lie_profile (hr : s.TestReed r) :
    Profile (s.baseNote r).lab (EE.Spot.lieCov Z u) := by
  have t : Ticket s (s.baseNote r).lab.pitch (s.baseNote r).lab :=
    ⟨hr.audible, by simp⟩
  have a := braid_lie h.valid ((art_wind g.twig).braid h.valid t.place)
    ((t.iff_braid h.valid).mp (h.hard hr))
  rw [mute_dc, zero_add] at a
  exact ((t.iff_braid h.valid).mpr a).toProfile

variable [ArcTheory] [IntegrationTheory] [GenericTheory]

theorem odd (hr : s.TestReed r) :
    overtone s (windRev Z) r.opp = overtone s Z r := by
  have c := h.ensemble.ideal.playing hr
  have x := listen_revF c.clean.slot (h.lie_profile g hr)
  rw [rev_lie g.twig.reg c.clean.profile.reg, c.rev_pin,
    c.rev_X (geometry h.valid).geometry.reversible,
    ← c.X_opp, ← c.pin_opp, ← Plane.baseNote_opp] at x
  exact x

theorem odd' (hr : s.TestReed r) :
    overtone s (windRev Z) r = overtone s Z r.opp := by
  have e : r.opp.opp = r := by simp [Reed.opp, Reed.spin, Reed.level]
  simpa only [e] using h.odd g (h.opp hr)

theorem price_overtone (hr : s.TestReed r) :
    Price (-s.ny (s.v 230.40)) (overtone s Z r) := by
  have c := h.ensemble.ideal.playing hr
  change Price _ (listen v (EE.Spot.lieCov Z u))
  unfold listen couple
  refine (Shop.price_pave (s := s) (p := -(s.overhead+(pigment s+s.bandR+s.overhead)))
    (c.clean.slot.bar.eePair (h.lie_profile g hr)) ?_ ?_).mono (by eprice [s.weight_pos])
  · intro X e
    apply (c.supported X (.inl ?_)).mono (neg_le_neg (pitch s))
    intro zero
    exact e (by simp [bar_apply, zero, EE.pair])
  · intro X x
    have hol := Shop.hard_width h.valid hr.audible (h.hard hr) X
    have wind := (g.twig.uniform.hol X).mono (disc_anti (Shop.leaf s))
    have wave : Web 0 s.overhead s.bandR X u u :=
      ⟨hol, hol, fun _ _ => .same (c.X_price.apply _)⟩
    have z : Web 0 (pigment s) s.bandR X Z Z :=
      ⟨wind, wind, fun _ e => .same (price_Z g (x.disc_closed (Shop.leaf s) e).x)⟩
    have pin : Silk 0 s.overhead (bar v X) (bar v X) :=
      .matrix fun i j => ((Silk.same (c.pin_price.apply X)).entry i j).conjKC
    exact (pin.pair (z.lie wave)).left

end Studio

structure Hue (s : Stage) (k y : K) (Z : Wind) (r : Reed) : Prop where
  price : Price (-s.ny (s.v 230.40)) (φ s k y Z r)
  zero : windRev Z = Z → φ s k y Z r = 0
  dark : φ s k y ((1/2 : KC) • (Z - windRev Z)) r = φ s k y Z r

variable [ProfileTheory] [PlaneTheory] [ElemTheory]
         [ArcTheory] [IntegrationTheory] [GenericTheory]

theorem Studio.hue (h : Studio s) {k y} (hy : Place s y) {F χ A L}
    (g : Pose s (tag s k).ell F Z χ A L) (hr : s.TestReed r) : Hue s k y Z r := by
  by_cases e : k = 0
  case neg => constructor <;> simp [φ, e]
  subst k
  have w := Frequency.test_shift hy hr
  have t := h.odd g w
  have t' := h.odd' g w
  constructor
  · rw [φ, ite_eq_left rfl, Frequency.local_opp]
    zprice [h.price_overtone g (h.opp w), h.price_overtone g w]
  · intro hz
    rw [hz] at t
    rw [φ, ite_eq_left rfl, Frequency.local_opp, t, sub_self, zero_div]
  · have d (a) :
        overtone s ((1/2 : KC) • (Z - windRev Z)) a =
          1/2 * (overtone s Z a - overtone s (windRev Z) a) := by
      rw [overtone, dark_lie g.twig.reg, listen_smul_right, listen_sub_right]
      rfl
    rw [φ, φ, ite_eq_left rfl, ite_eq_left rfl, Frequency.local_opp, d, d, t, t']
    ring

end Actor
end

section
namespace Actor
open ZoomCalc

/-! ## Assembling the relay -/

variable [Request] [Design] [Forecast] [Zoom]
variable [PlaneTheory] [WF.LongTheory] [ArcTheory] [TransferTheory] [FilterTheory]
  [Cal.ZoomTheory] [ProfileTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  [CombatTheory] [GaugeTheory]
variable {s : Stage} {G : Rest} {k y : K} {H T : MF} {Z : Wind} {χ : KC} {A : K} {L : MF}

omit [ArcTheory] [TransferTheory] [FilterTheory] [Cal.ZoomTheory] in
theorem Studio.silenced (h : Studio s) (hg : s.Timber G) (hy : Place s y) (hk : OkTag s 0)
    (lawn : Lawn s 0 H T) (pose : Pose s (tag s 0).ell (s.siteF y T) Z χ A L)
    (g : ∀ r, s.TestReed r → Price (s.fy 0.1) ((s.keys G).P H r))
    (r : Reed) (hr : s.TestReed r) :
    Price (s.fy 0.05) (s.ideal.P L r) := by
  have a := Frequency.test_shift (s := s) hy.neg hr
  have b := (h.stationary hg lawn a).1
  have u := Shot.silent ⟨⟨h, hy, a⟩, hk, lawn, pose⟩ rfl
  rw [← Frequency.local_add, neg_add_cancel, Frequency.local_zero] at u
  rw [u] at b
  have e : Price (s.fy 0.1) (A * s.ideal.P L r) := by
    have j := (g _ a).sub (b.mono (by eprice [s.weight_pos]))
    rwa [sub_sub_cancel] at j
  have q := pose.size.low
  have z := e.div q.ofK
  rw [mul_div_cancel_left₀ _ q.ofK.ne_zero] at z
  exact z.mono (by eprice [s.weight_pos])

variable [DyeTheory] [ModeTheory] [WF.HardTheory] [EE.Theory] [LedgerTheory] [MajorityTheory]

theorem Studio.posed (h : Studio s) (hg : s.Timber G) (hy : Place s y) (hk : OkTag s k)
    (lawn : Lawn s k H T) (pose : Pose s (tag s k).ell (s.siteF y T) Z χ A L) :
    Posed s (s.keys G) k y H Z χ A L where
  silenced g := by rintro rfl; exact h.silenced hg hy hk lawn pose (g rfl)
  φ_lifts := h.lifts_phi pose.twig.reg hy k
  φ_price hr := (h.hue hy pose hr).price
  φ_zero hr := (h.hue hy pose hr).zero
  φ_dark hr := (h.hue hy pose hr).dark
  wave hn hp gap := by
    have hr := ((h.ensemble.keys hg).playing hn).reed
    rw [← Shot.exactness ⟨⟨h, hy, hr⟩, hk, lawn, pose⟩]
    refine h.second hg hy hn hp gap hk lawn pose ?_
    have c := (h.hue hy pose hr).price
    have t : Price 0 (χ/2) := by zprice [pose.scale]
    exact (t.mono (by eprice [s.weight_pos])).add (c.mono (by eprice [s.weight_pos]))
  test X x a _ d := gauged_price h.valid hy hk hg lawn pose ⟨x, Shop.rink_of_price a, d⟩
  hol X := gauged_width h.valid hy hk hg lawn.toScion
    ((blot_cost h.valid hy hk).gauze_width pose.twig X)
  wind := (blot_cost h.valid hy hk).gauze_width pose.twig
  result _ := result h.valid hy hk lawn.toScion pose

theorem Studio.local_law (h : Studio s) (hg : s.Timber G) (hy : Place s y) :
    LocalLaw s (s.keys G) y where
  testReed := Frequency.test_shift hy
  near_reed := Frequency.near_reed h.valid
  wave {n} _ hn hp gap := by
    let r := (s.keys G).reed n
    have e : s.siteF y (wave0 s r) = wave0 s (localReed y r) :=
      Shift.wave ⟨h, hy, ((h.ensemble.keys hg).playing hn).reed⟩
    rw [← e]
    exact h.first hg hy hn hp gap
  tint hk := tint h.valid hy hk
  hol hk g _ := (art_scion h.valid hk g).disc_center h.valid hy
  medic := medic
  posed := h.posed hg hy

end Actor
end

section
open ZoomCalc

theorem actor [Request] [Design] [Forecast] [Zoom] [PlaneTheory] [ModeTheory] [DyeTheory]
    [WF.HardTheory] {s : Stage} (h : s.Valid) :
    Actor.Studio s where
  valid := h
  fast := Frequency.fast h fun a b j m pa pb pj nz => h.smallDivisor' a b j m pa pb pj (.inl nz)
  ensemble := ModeTheory.ensemble h
  keys := Dyer.keys h
  chalk := Dyer.ideal h

theorem assembledRelay [PlaneTheory] [WF.LongTheory] [ArcTheory] [TransferTheory] [FilterTheory]
    [Cal.ZoomTheory] [ProfileTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    [CombatTheory] [GaugeTheory] [DyeTheory] [ModeTheory] [WF.HardTheory] [EE.Theory]
    [LedgerTheory] [MajorityTheory] : RelayTheory where
  atSite h := (actor h).local_law
  nearby h := (actor h).near
  fast h n k nz :=
    let t := Frequency.tag_shift h k
    ⟨(actor h).fast n k nz t, (actor h).fast n k nz t.mute⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Det.assembledRelay

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
