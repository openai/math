module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Pitch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Furnace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Sound

/-!
# Tickets at a booth

This file formulates

* the seed stickers,
* playback of spectral modes on the cut,
* the freshness protocol for actual fuel updates,
* visible charges and Ward rotations, and
* assumptions on the surrounding booth.

## Boost-view seed stickers

Scalar on each input polarization; exact through a sleeve. At each launch
we shoot through an interval in the mask clock of one color while the
other clocks stay at zero. This file only handles the seed itself, not
the metric response. See ADS F.C12.

We will use a unit positive-leg experiment (and the conjugate for
the negative leg of a pair). There is just **one** occurrence of user
ink. Later this occurrence can be multiplied by an arbitrary complex
scalar in the transaction, with reality restored after homogeneity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc
open scoped Classical Matrix

variable [Request] [Design] [Forecast] {m : Menu}

open DSL Head Lyre Keyway.Tape D.Geo DSL.Geo

variable {n : ℕ}

namespace Ticket

def leaf (g : Ticket m n) (h : Hue m) (i : Fin n) : Leaf m :=
  ⟨h,g.pool,g.vert i⟩

theorem valid (g : Ticket m n) (h i) : (g.leaf h i).Valid :=
  g.vert_mem _

theorem pol (g : Ticket m n) (h i) : (g.leaf h i).pol = g.word i := by
  have id (x : Fin 2) : (if (x == 1) then 1 else 0) = x := by
    fin_cases x <;> rfl
  cases g with
  | pair => rfl
  | turn _ w | pole _ _ w => exact id (w i)

/-- Nonmarker unmarked leaves used in a ticket; exactly the positive
stock needed in the pool. -/
def neighbor (g : Ticket m n) (h : Hue m) (e : Leaf m) : Prop :=
  ∃ i, i ≠ g.mark ∧ e = g.leaf h i

theorem neighbor_iff (g : Ticket m n) (h : Hue m) (e : Leaf m) :
    g.neighbor h e ↔
      e.hue = h ∧ e.pool = g.pool ∧ e.Valid ∧ (solo e.pool ∨ e.gold = false) := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    refine ⟨rfl,rfl,g.valid h i, ?_⟩
    cases g
    · left; rfl
    all_goals
      right
      change (false || i == 23) = false
      change i ≠ 23 at hi
      simp [hi]
  · obtain ⟨h',p,v⟩ := e
    rintro ⟨e,f,w,d⟩
    change h' = h at e
    change p = g.pool at f
    subst h' p
    cases g
    · have : v = 0 := by
        simpa [Leaf.Valid,pool,vertexSet, solo] using w
      subst v
      exact ⟨1, by simp [mark],rfl⟩
    all_goals
      refine ⟨v,?_,rfl⟩
      change false = true ∨ (false || v == 23) = false at d
      simpa [mark] using d

theorem neighbor_inj (g : Ticket m n) (h : Hue m) :
    Set.InjOn (g.leaf h) {i | i ≠ g.mark} := by
  intro i hi j hj e
  cases g
  · change i ≠ 0 at hi
    change j ≠ 0 at hj
    omega
  all_goals exact congrArg Leaf.val e

theorem gold (g : Ticket m n) (h) : (g.leaf h g.mark).gold := by cases g <;> rfl

end Ticket

variable [Zoom] {ρ : Type}

namespace Ticket

variable (g : Ticket m n) (y : Yard m ρ) (P : Post m K) (h : Hue m) (J : Ink ρ)

def ink (i : Fin n) : Ink ρ :=
  if i = g.mark then J else 1

variable [E.Size]

def positive (i : Fin n) :=
  y.seed P (g.leaf h i) (g.ink J i)

def leg (i : Fin n) :=
  if g.sign i = 1 then g.positive y P h J i
  else star (g.positive y P h J i)

theorem leg_mark :
    g.leg y P h J g.mark = y.seed P (g.leaf h g.mark) J := by
  simp [leg,g.sign_mark,positive,ink]

theorem stock {i} (hi : i ≠ g.mark) :
    g.leg y P h J i + star (g.leg y P h J i) =
      y.seed P (g.leaf h i) 1 + star (y.seed P (g.leaf h i) 1) := by
  rw [leg, positive, ink, ite_eq_right hi]
  split
  · rfl
  · rw [star_star, add_comm]

/-- Facts through the patch provided by leaf planting. -/
structure Planted : Prop where
  symm (i x) : (g.positive y P h J i x).IsSymm
  contact (i θ σ a) : y.b.Lit h a →
    g.positive y P h J i (θ,σ,(y.b.chart h).pos a) =
    y.pixel P (g.leaf h i) (g.ink J i) θ σ a

end Ticket

/-- How the launch sits in spacetime. -/
structure Mount (y : Yard m ρ) (h : Hue m) where
  σ : ρ → K
  l : Launch K
  a : K4 → Coord K

namespace Mount

variable {y : Yard m ρ} {h : Hue m} (b : Mount y h)

def reel : Reel m where
  b := y.b
  h := h
  a := b.a
  center := (y.b.spindle h).center b.l
  wind := y.displacement h b.σ b.l

def drift (z : K4) : K :=
  y.psi h b.σ (b.a z).1 - y.psi h b.σ b.l

def hit (z : K4) : K4 := (y.b.chart h).pos (b.a z)

abbrev Here (z : K4) : Prop := b.reel.Here z

theorem packet {z : K4} (e : b.Here z) :
    y.packet h b.σ (b.a z) = b.reel.packet z := by
  change (y.b.spindle h).center (b.a z).1 = (y.b.spindle h).center b.l at e
  have : y.displacement h b.σ (b.a z).1 = y.displacement h b.σ b.l := by
    simp [Yard.displacement,e]
  unfold Yard.packet
  rw [this]
  rfl

variable (P : Post m K) (g : Ticket m n) (J : Ink ρ) (t : K)

def angle [E.Size] : Mode m K :=
  Pi.single (Yard.clock h .mask)
    (y.b.tau*t + (y.b.pool g.pool - y.psi h b.σ b.l))

def glow (z : K4) : K :=
  y.tint h (b.a z) * weight y.b h P t (b.drift z)

def color (i : Fin n) (z : K4) : KC :=
  (b.glow P t z : KC) * g.ink J i b.σ (b.a z).1 (v y.b h t)

def input (i : Fin n) (z : K4) : SW.Lane KC :=
  b.color P g J t i z • Pi.single (g.word i) 1

def plate (i : Fin n) (z : K4) : KM :=
  y.kit.badge h (y.b.vel g.pool (g.vert i)) (g.word i) (b.a z)

abbrev Track (n : ℕ) := Finset (Fin n) → MF

abbrev line (Y : Track n) :=
  b.reel.line g t (b.input P g J t) Y

def lane (Y : K → Track n) : Solo.Lane (Fin n) where
  rad := Tape.rad y.b
  line r := b.line P g J r (Y r)

/-- At a point of contact. -/
structure Frame (z : K4) : Prop where
  pin : Pin.Ready y.b y.skin.f P
  gap : y.skin.f * h.band.grid < y.skin.f * h.band.pulse
  here : b.Here z
  lit : y.b.Lit h (b.a z)
  drift : Price (y.skin.f * h.band.pulse) (b.drift z)

theorem mask [E.Size] (z) :
    b.angle g t (Yard.clock h .mask) + y.psi h b.σ (b.a z).1 =
      y.b.tau*t + y.b.pool g.pool + b.drift z := by
  rw [angle, Pi.single_eq_same, drift]
  abel

theorem dot [E.Size] (i x) :
    (g.leaf h i).tone x ⬝ᵥ b.angle g t = 0 := by
  rw [angle, dotProduct_single, Leaf.tone]
  change Yard.embed h _ (Yard.clock h _) * _ = _
  rw [Yard.embed_clock]
  exact zero_mul _

theorem emblem (i z) :
    y.emblem (g.leaf h i) (b.a z) = b.plate g i z := by
  rw [Yard.emblem, Ticket.pol]
  rfl

open scoped ComplexConjugate in
theorem real (i z a c) :
    conj (b.plate g i z a c) = b.plate g i z a c :=
  KC.conj_ofK _

namespace Frame
open scoped ZoomCalc.KGrow

variable {b P t} {z : K4} (e : b.Frame P z) (ht : t ∈ window y.b)
include e

theorem note (t i) :
    b.reel.note g t i z =
    g.sign i * y.gust (g.leaf h i) b.σ (b.a z) (slot y.b h t) := by
  rw [b.reel.note_pen g t i e.here, ← b.packet e.here]
  rfl

variable [E.Size]
include ht

theorem orbit {I d} (hs : Solo.Proper I)
    (o : y.b.Satellite (y.skin.f*h.band.pulse) h d
      (b.angle g t (Yard.clock h .mask) + y.psi h b.σ (b.a z).1))
    (knot : d.knot = (g.hard I 0).knot) :
    d = g.hard I (slot y.b h t) ∧ |t| < Tape.rad y.b := by
  rw [b.mask] at o
  exact satellite e.pin.reg g hs ht e.gap e.drift o knot

theorem pixel (i) :
    y.pixel P (g.leaf h i) (g.ink J i) (b.angle g t) b.σ (b.a z) =
    KC.phase (y.gust (g.leaf h i) b.σ (b.a z) (slot y.b h t)) •
      b.color P g J t i z • b.plate g i z := by
  have tiny : y.b.mesh h * b.drift z ≺ₖ 1 := by
    kgrow [e.pin.reg.mesh_price h, e.drift, e.gap]
  obtain ⟨badge,note⟩ := decoded e.pin (b.mask g t z) tiny ht
  rw [Yard.pixel, Yard.flag, Yard.brace, b.emblem]
  simp only [b.dot, KC.wave_zero, mul_one, color, glow, smul_smul]
  congr 1
  simp only [Ticket.leaf]
  rw [badge] at note ⊢
  by_cases w : weight y.b h P t (b.drift z) = 0
  · simp [w]
  · rw [note w, KC.ofK_mul, v]
    ac_rfl

variable {g J}

theorem contact (p : g.Planted y P h J) (i) :
    g.leg y P h J i (b.angle g t,b.σ,b.hit z) =
    b.reel.theta g t i z • b.color P g J t i z • b.plate g i z := by
  rw [Reel.theta, e.note g, Ticket.leg, hit]
  split
  next sg =>
    rw [p.contact _ _ _ _ e.lit,e.pixel g J ht,sg,one_mul]
  next sg =>
    rw [Pi.star_apply,(g.sign_cases i).resolve_left sg, neg_one_mul]
    have r : star (b.color P g J t i z) = b.color P g J t i z := by
      have ni : i ≠ g.mark := by rintro rfl; exact sg g.sign_mark
      simp [color,Ticket.ink,ni]
    rw [KC.star_def] at r
    ext a c : 1
    rw [Matrix.star_apply,(p.symm ..).apply, p.contact _ _ _ _ e.lit,
      e.pixel g J ht]
    simp only [Matrix.smul_apply, smul_eq_mul, KC.star_def, map_mul, KC.conj_phase,
      r,b.real]

end Frame

theorem input_apply (i z) :
    b.input P g J t i z (g.word i) = b.color P g J t i z := by
  simp [input]

theorem edge (r : y.b.Register y.skin.f) (ht : |t| = Tape.rad y.b) (i z) :
    b.input P g J t i z = 0 := by
  have w : weight y.b h P t (b.drift z) = 0 := by
    by_contra hn
    exact (weight_inside r hn).ne ht
  simp [input, color, glow, w]

variable [Pen.Press]

/-- Sleeve facts for all tickets (and before picking the ink). -/
structure SetUp (s : Solo.Scene) : Prop where
  frame {z} : z ∈ s.D → b.Frame P z
  reel : b.reel.Good y.skin.f s
  tint : LiftsOn (fun z => y.tint h (b.a z)) s.D
  tint_price {z} : z ∈ s.D → Price 0 (y.tint h (b.a z))
  drift : LiftsOn b.drift s.D

/-- Globally lifted for this sky; cheap at launches, on slot pitches. -/
structure Dab (s : Solo.Scene) : Prop where
  lifts : Lifts (fun x : Launch K × K => J b.σ x.1 x.2)
  price {z} : z ∈ s.D → ∀ w : K, |w| ≤ 2 → Price (-s.p) (J b.σ (b.a z).1 w)

namespace SetUp

variable {s : Solo.Scene} {b P J} (u : b.SetUp P s)
include u

theorem ready : Ticket.Ready y.b y.skin.f s := u.reel.ready

variable (d : b.Dab J s)
include d

theorem price (i) {z} (hz : z ∈ s.D) : Price (-s.p) (b.input P g J t i z) := by
  by_cases w : weight y.b h P t (b.drift z) = 0
  · simp [input,color,glow,w]
  have w' : |v y.b h t| < 2 := Post.paint_on (mul_ne_zero_iff.mp w).2
  have l : Price 0 (b.glow P t z) := by
    simpa only [glow,add_zero] using (u.tint_price hz).mul (weight_price y.b h P t (b.drift z))
  have k : Price (-s.p) (g.ink J i b.σ (b.a z).1 (v y.b h t)) := by
    rw [Ticket.ink]
    split
    · exact d.price hz _ w'.le
    · exact Price.one.mono (neg_nonpos.mpr u.ready.scene.tariff.p_pos.le)
  have e : Price 0 (Pi.single (g.word i) 1 : SW.Lane KC) := by
    intro j
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  simpa only [input,color,zero_add,add_zero] using (l.ofK.mul k).smul e

theorem lifts {X X' : Type} [Reps X X'] {S : Set X} {T : X → K} {Z : X → K4}
    (t : LiftsOn T S) (z : LiftsOn Z S) (m : Set.MapsTo Z S s.D) (i) :
    LiftsOn (fun x => b.input P g J (T x) i (Z x)) S := by
  have ink : Lifts (fun x : Launch K × K => g.ink J i b.σ x.1 x.2) := by
    rw [Ticket.ink]
    split
    · exact d.lifts
    · exact .const _
  exact (((u.tint.comp z m).mul
      (weight_lifts y.b h P t (u.drift.comp z m))).ofK.mul
    (((z.post u.reel.lifts).fst.pair (t.post (v_lifts y.b h))).post ink)).smul
      (.const _)

theorem lane {Y : K → Track n}
    (lines : ∀ t ∈ window y.b, (b.line P g J t (Y t)).Good s (g.band y.b s))
    (joint : ∀ I, LiftsOn (fun x => Y x.1 I x.2) (window y.b ×ˢ s.D)) :
    (b.lane P g J Y).Good s (g.band y.b s) where
  pos := rad_pos u.ready.reg
  rad := (rad_price u.ready.reg).price.mono
    (neg_nonpos.mpr u.ready.scene.tariff.g_pos.le)
  good := fun t ht => lines t ht
  hz := Reel.Good.liftsHz g LiftsOn.id.fst
  tune _ := .const _
  theta := u.reel.liftsTheta g LiftsOn.id.fst LiftsOn.id.snd
  k := u.reel.liftsK g LiftsOn.id.fst LiftsOn.id.snd (fun _ hx => hx.2)
  input := u.lifts g d LiftsOn.id.fst LiftsOn.id.snd (fun _ hx => hx.2)
  Y := joint

end SetUp

end Mount

end

/-!
## Wipe for arbitrary spectral modes on the cut

At a fixed cut time, the hard-slot satellite test can be applied at
through-clock angle. For chamber width estimates we will also consider
individual modes, with mask harmonic, *before* substituting the angle.
Strip these modes using breadth of a Lyre plan. Here is the relevant
identity for the oscillations.
-/

section

open ZoomCalc
open scoped Classical Matrix

variable [Request] [Design] [Forecast] {m : Menu}

open DSL D.Geo DSL.Geo Head Keyway.Tape Lyre

variable [Zoom] {n : ℕ}

namespace Reel

variable (r : Reel m) (g : Ticket m n) (t : K)

/-- Product of carrier phases. -/
def wave (I : Finset (Fin n)) (z : K4) : KC :=
  ∏ i ∈ I, r.theta g t i z

theorem wave_sum (I z) :
    r.wave g t I z = KC.phase (∑ i ∈ I, r.note g t i z) := by
  unfold wave theta
  induction I using Finset.induction_on with
  | empty => simp
  | @insert _ _ hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,KC.phase_add]

theorem wave_unit (I z) : star (r.wave g t I z) * r.wave g t I z = 1 := by
  rw [wave_sum, KC.star_def (KC.phase _), KC.conj_phase, ← KC.phase_add, neg_add_cancel, KC.phase_zero]

open Keyway.Ticket DSL.Ticket

theorem sum_song (p : Ticket m 24) (I) (bal : r.b.Balanced) :
    ∃ j : Fin 24, ∀ z,
    ∑ i ∈ I, r.note p t i z =
      r.b.song r.h (p.hard I (r.code t)) (r.a z) +
        (∑ i ∈ I, r.offset p t i) +
        if j ∈ I then r.chord p t z else 0 := by
  let k := p.knot I
  let j : Fin 24 := if ∀ i, k i = k 0 then 0 else 23
  have fill (i) : (p.knot I).fill (p.knot I) i = bit I i - bit I j := by
    rw [Label.fill,Label.atLast]
    unfold j k
    split <;> rw [knot_full,Label.full_ofCounts]
    · change bit I i - bit I 23 + -(bit I 0 - bit I 23) = _
      abel
    · rw [add_zero]
  refine ⟨j, fun z => ?_⟩
  rw [hard,Roll.song_strike,show vertexSet p.pool = Finset.univ by simp [vertexSet,p.full]]
  simp only [fill,sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Roll.vertex]
  rw [bal _ _ p.full]
  by_cases m : j ∈ I <;>
    simp [note,Roll.vertex,p.sign_full,p.vert_full,m,chord,p.full,Finset.sum_add_distrib,
      bit]
  abel

theorem rebase {I} (bal : r.b.Balanced) (p : Solo.Proper I) :
    ∃ (w : KC) (a : Bool), ∀ z,
      r.wave g t I z =
        KC.phase (r.b.song r.h (g.hard I (r.code t)) (r.a z)) * w *
        if a then KC.phase (r.chord g t z) else 1 := by
  have size : n = 2 ∨ n = 24 := by cases g <;> simp
  rcases size with rfl|rfl
  · obtain ⟨i,rfl⟩ : ∃ i, I = {i} := by
      obtain ⟨e,f⟩ := p
      rw [Fintype.card_fin] at f
      exact Finset.card_eq_one.mp (by omega)
    refine ⟨KC.phase (g.sign i*r.offset g t i), false,fun z => ?_⟩
    rw [ite_eq_right (by decide), mul_one, wave, Finset.prod_singleton]
    exact theta_song ..
  · obtain ⟨j,h⟩ := r.sum_song t g I bal
    refine ⟨KC.phase (∑ i ∈ I, r.offset g t i), decide (j ∈ I), fun z => ?_⟩
    rw [wave_sum,h z,KC.phase_add,KC.phase_add]
    by_cases e : j ∈ I <;> simp [e]

theorem rebase_arc {I} {x : K → K4} (bal : r.b.Balanced) (p : Solo.Proper I)
    (ch : Arc (fun s => KC.phase (r.chord g t (x s)))) :
    Arc (fun s => star (r.wave g t I (x s)) *
      KC.phase (r.b.song r.h (g.hard I (r.code t)) (r.a (x s)))) := by
  obtain ⟨w,a,h⟩ := r.rebase g t bal p
  have u : Arc (fun s => if a then KC.phase (r.chord g t (x s)) else 1) := by
    cases a
    · exact .const _
    · exact ch
  have v : Arc (fun s => star ((if a then KC.phase (r.chord g t (x s)) else 1) * w)) :=
  by
    simp only [KC.star_def, arc_kc_iff, KC.conj_re, KC.conj_im]
    exact ⟨(u.mul (.const w)).1,(u.mul (.const w)).2.neg⟩
  refine v.congr (fun s _ => ?_)
  dsimp only
  rw [h,star_mul,star_mul,star_mul, mul_assoc, mul_assoc, KC.star_def (KC.phase _), KC.conj_phase,
    ← KC.phase_add,neg_add_cancel, KC.phase_zero, mul_one, mul_comm]

end Reel

namespace Ticket

variable (g : Ticket m n) (h : Hue m) (I : Finset (Fin n)) (d j : K)

theorem played {c} (a : (g.score h I d j c).play) : c = h := by
  by_contra e
  rw [score, Pi.single_eq_of_ne e] at a
  rw [Row.play] at a
  have : (0 : Hard m K).play = false := by simp [Hard.play,Hard.knot]
  simp [Row.hard,Row.mask,this] at a

theorem active (red) {c} (a : c ∈ (g.score h I d j).active red) : c = h := by
  apply g.played h I d j
  simp only [Row.play,Bool.or_eq_true,decide_eq_true_eq]
  cases red
  · exact .inr (Score.mem_masks.mp a)
  · exact .inl (Score.mem_pegs.mp a)

theorem tone {b : Roll m K} {f} {a}
    (hi : Solo.Proper I) (v : b.Lit h a)
    (p : b.PlaysTone f (g.score h I d j) true) :
    b.tone (g.score h I d j) true ((b.chart h).pos a) =
    KC.phase (b.song h (g.hard I d) a) := by
  have k := g.plays (d := d) (a := j) (c := h) hi
  rw [Roll.tone,Score.active,ite_eq_left rfl,Score.single_iff.mp k.pattern,k.anchor,
    Finset.prod_singleton,p.voice _ _ v, Roll.sing, ite_eq_left rfl,k.hard]

end Ticket

namespace Mount

variable {ρ : Type} {y : Yard m ρ} {h : Hue m} (b : Mount y h)

abbrev wipeCost (y : Yard m ρ) : ℝ := y.skin.f * (db m * c 9)

/-- A chamber-width test. -/
structure Playback (x : K → K4) : Prop where
  watch {s} : s ∈ delta → b.hit (x s) ∈ y.patch h
  pad {s} : s ∈ delta → Stave.Bright ((y.b.chart h).pad (b.hit (x s)))
  lit {s} : s ∈ delta → y.b.Lit h (b.a (x s))
  arc : Arc (fun s => b.hit (x s))
  move : Set.MapsTo (fun s => b.hit (x s)) delta
    (disc (wipeCost y) (b.hit (x 0)))
  chord {n'} (g : Ticket m n') {t} : t ∈ window y.b →
    Arc (fun s => KC.phase (b.reel.chord g t (x s)))
  fee : y.skin.baseWidth ≤ wipeCost y
  bite : y.b.Bite y.skin.f
  balance : y.b.Balanced
  xi (z) : y.skin.xi 0 z = 1

namespace Playback

variable {b} {x} (q : b.Playback x)
include q

variable (g : Ticket m n) (I : Finset (Fin n)) (d j : K) {s : K}

theorem face (hs : s ∈ delta) :
    b.hit (x s) ∈ y.skin.face (g.score h I d j) 0 :=
  ⟨(q.watch hs).2.1,fun e => (e rfl).elim,
    fun _ a => (g.played h I d j a).symm ▸ (q.watch hs).2.2⟩

theorem live (red) (hs : s ∈ delta) :
    y.b.Live (g.score h I d j) red (b.hit (x s)) := by
  intro c r
  rw [g.active h I d j red r]
  exact q.pad hs

variable {g I j} {t : K} (p : Solo.Proper I) (ht : t ∈ window y.b)
include p ht

theorem wipe {f : K4 → KC}
    (l : y.b.Range y.skin.f (g.score h I (b.reel.code t) j))
    (girth : y.skin.breadth (g.score h I (b.reel.code t) j) 0 f) :
    Arc (fun s => star (b.reel.wave g t I (x s)) * f (b.hit (x s))) := by
  let r := g.score h I (b.reel.code t) j
  have peg : Arc (fun s =>
      star (b.reel.wave g t I (x s)) * y.b.tone r true (b.hit (x s))) := by
    refine (b.reel.rebase_arc g t q.balance p (q.chord g ht)).congr (fun s hs => ?_)
    exact congrArg _ (g.tone h I _ j p (q.lit hs) (q.bite.tone _ l true)).symm
  have mask := (q.bite.masquerade _ l _ (q.live _ _ _ _ _ zero_mem_delta)).arc q.arc q.move
  have w : y.skin.width r 0 = y.skin.baseWidth := by simp [Lyre.Skin.width]
  have body := girth _ (q.face _ _ _ _ zero_mem_delta)
  rw [w] at body
  refine ((peg.mul mask).mul (body.arc q.arc
    (fun _ hs => disc_anti q.fee (q.move hs)))).congr (fun s hs => ?_)
  have cancel (a b c d : KC) (b' : b*star b = 1) (c' : c*star c = 1) :
      a*b*c*(star (b*c)*d) = a*d := by
    rw [star_mul]
    calc
      _ = a * (b*star b) * (c*star c) * d := by ac_rfl
      _ = _ := by rw [b', c', mul_one,mul_one]
  have unit (red) := (q.bite.tone _ l red).live_unit _ (q.live _ _ _ _ _ hs)
  dsimp only
  rw [Skin.strip,q.xi,mul_one]
  exact cancel _ _ _ _ (unit true) (unit false)

theorem wipeMode [E.Size] {k : Mode m K} {f : Mode m K × K4 → KC}
    (ok : y.skin.Legal k) (ik : CartInt k)
    (sc : score k = g.score h I (b.reel.code t) j) (wh : whistle k = 0)
    (wide : y.skin.plan.extra f) :
    Arc (fun s => star (b.reel.wave g t I (x s)) * Clock.mode f k (b.hit (x s))) := by
  have w := wide _ ik ok
  rw [sc, wh] at w
  exact q.wipe p ht (sc ▸ ok.range) w

end Playback

end Mount

end

/-!
## Freshness account for a response

Amounts for the update are measured after paying for the unmarked waves.
The pure invoice for one positive-leg ticket consists of eff (effective
energy) and J (optical response). It must not only have a local chamber
description but also work, to the budgeted precision, for *actual*
changes of the fuel.

This file describes the payment protocol and the notion that an invoice
is honored. The estimates are relative to a price `q` which can in
particular be very high, not bounded in terms of oscillator choices.
-/

section

open ZoomCalc E.Engine
open scoped Classical

variable [Zoom] {ι : Type}

/-- Launch sky. -/
abbrev Sky := Air

/-- Air-dependent effective data. -/
abbrev Invoice := (Sky → MF) × (Sky → OH)

def plus {X : Type} [Add X] [Star X] (x : X) : X := x + star x

/-- Atmosphere of the sale. We will use full load for the actual
update. `B` is a fee allowance and `M` a (much larger) precision unit.
`L` is the price of an unmarked wave multiplier. -/
structure Shop (ι : Type) where
  stove : Furnace ι
  hearth : Hearth ι
  nominal : Sky → MF
  B : ℝ
  M : ℝ
  L : ℝ
  amp : KC

namespace Shop

variable (s : Shop ι)

abbrev oracle := s.stove.oracle

abbrev Ω := s.oracle.Ω

variable [Finite ι]

abbrev Paid (k) := s.hearth.Paid s.stove .full k

structure Open : Prop where
  lit (l) : s.hearth.Lit s.stove l
  fee : 10^20 * s.oracle.w ≤ s.B
  reserve : 10^6 * s.B ≤ s.M
  base : 10^6 * s.oracle.base ≤ s.M
  toll (l) : l ≠ .bare → 10^6 * s.M ≤ s.oracle.cost l
  cap : 24 ≤ s.stove.cap
  paid : s.Paid (s.nominal, 0)
  stock : 10^6 * s.M ≤ s.L
  amp : ExactPrice s.L s.amp
  real : star s.amp = s.amp

/-- A seed suitable for using either phase in a real experiment. -/
structure Usable (w : Sky → MP ι) : Prop where
  self : s.hearth.Wave w
  conj : s.hearth.Wave (star w)
  price : Price (-(s.B / 100000)) w

structure Cost (r : ℝ) (a : Invoice) : Prop where
  eff : Price r a.1
  ray (σ) : Raw.PriceOn s.Ω r (a.2 σ)

structure Real (a : Invoice) : Prop where
  eff : star a.1 = a.1
  ray (σ x) : x ∈ s.Ω → star (a.2 σ x) = a.2 σ x

def charge (k : Fuel ι) : Invoice :=
  ((s.stove.solve .full k).eff,(s.stove.solve .full k).J)

/-- Adding a complex multiple of fee price `q - B/2` on the bill
corresponds to adding a seed with all other legs divided out. -/
def edit (n : ℕ) (w : Sky → MP ι) (c : KC) : Fuel ι :=
  (0, plus ((c / s.amp^(n-1)) • w))

variable {n : ℕ} (w : Fin n → Sky → MP ι) (j : Fin n)

/-- The available Ward rotation. It changes the phase of the marker,
undoing it on one other wave. -/
def Ward (v : Sky → MP ι) : Prop :=
  ∀ i, i ≠ j → ∃ u : Clock ι,
    (∀ σ θ x, v σ (θ+u,x) = v σ (θ,x)) ∧
    (∀ σ θ x, w j σ (θ+u,x) = KC.I • w j σ (θ,x)) ∧
    (∀ σ θ x, w i σ (θ+u,x) = (-KC.I) • w i σ (θ,x)) ∧
    (∀ k, k ≠ i → k ≠ j → ∀ σ θ x, w k σ (θ+u,x) = w k σ (θ,x))

structure Buyer (k : Fuel ι) : Prop where
  paid : s.Paid k
  metric : Price (100000*s.M) (k.1 - s.nominal)
  seed : ∃ v, s.hearth.Wave v ∧ Price (100000*s.M) v ∧ Ward w j v ∧
    Price (100*s.L)
      (k.2 - (v + ∑ i ∈ Finset.univ.erase j, plus (s.amp • w i)))

/-- At purchase time we provide eligibility and reality through
the contemplated step, also the step with phase shifted by i. -/
def Sale (k : Fuel ι) : Prop :=
  s.Paid k ∧ s.Real (s.charge k)

def bareEff (c : Fin n → KC) : Sky → MF :=
  (s.stove.solve .bare (s.nominal,∑ i, c i • w i)).eff

structure Honors (p : Invoice) : Prop where
  /-- Persistence through the energy field class. -/
  met : s.hearth.Met p.1
  symm (σ x) : (p.1 σ x).IsSymm
  /-- Carry along linear symmetries of the energy. -/
  ties (σ x τ y) (f : KM →ₗ[KC] KM) (a : ℝ) :
    (∀ c, Price a c → s.bareEff w c σ x = f (s.bareEff w c τ y)) →
    p.1 σ x = f (p.1 τ y)
  cost : s.Cost (-(s.B/4)) p
  /-- Effect of an actual edit: high precision, even for tiny edit size. -/
  fresh (k c) (q : ℝ) : 1000*s.L ≤ q →
    Price (q-s.B/2) c → s.Buyer w j k →
    s.Sale k →
    s.Sale (k+s.edit n (w j) c) →
    s.Sale (k+s.edit n (w j) (KC.I*c)) →
    s.Cost (q + 1000*s.M)
      (s.charge (k+s.edit n (w j) c) - s.charge k - plus (c • p))

end Shop

variable [Request] [Design] [Forecast] {m : Menu} [E.Size]

abbrev SkyYard (m : Menu) := Yard m (Fin 3)
abbrev SkyInk := Ink (Fin 3)

namespace Ticket

variable {n : ℕ} (g : Ticket m n) (y : SkyYard m) (P : Post m K)
  (h : Hue m) (J : SkyInk)

def seed (i : Fin n) (σ : Sky) : MP (Fin (dim m)) :=
  fun z => g.leg y P h J i (z.1,σ,z.2)

end Ticket

end

/-!
## Visible charges and Ward rotations

Shifts in clocks on which each seed leg is monochromatic, despite
pulse smearing. If we assign a leg subset to a mode, its charge under
these shifts can be read off exactly from ticket knots.
-/

section

open ZoomCalc
open scoped Classical Matrix

variable [Request] [Design] [Forecast] {m : Menu}

open Lyre Head Yard

variable [E.Size]

/-- Visible clocks (away from the hue's mask and tick clocks). -/
inductive Knob (h : Hue m) where
  | knot (p : Pool m) (i : Fin 23)
  | away (h' : Hue m) (ne : h' ≠ h) (k : Pin m)
  | other (j : Option (Fin (E.Size.bits m)))

namespace Knob

variable {h : Hue m}

def idx : Knob h → Fin (dim m)
  | .knot p i => clock h (.knot p i)
  | .away h' _ k => clock h' k
  | .other j => dial m (.inr j)

theorem ne_mask (k : Knob h) : k.idx ≠ clock h .mask := by
  cases k
  · simp [idx,clock]
  · rename_i ne _
    simp [idx,clock,ne]
  · simp [idx,clock]

variable [Zoom]

def shift (k : Knob h) (t : K) : Mode m K := Pi.single k.idx t

def stamp (p : Pool m) (a : Label K) : Knob h → K
  | .knot q i => if q = p then a i else 0
  | _ => 0

theorem tone (e : Leaf m) (k : Knob e.hue) (n : K) :
    e.tone n k.idx = stamp e.pool (Label.single e.val 1) k := by
  cases k
  · rw [Leaf.tone,idx,embed_clock]
    simp only [Leaf.hard, Row.write, Row.hard, Hard.knot, Hard.strike, stamp]
    split <;> rfl
  · rename_i ne _
    simp [Leaf.tone,idx,stamp,clock,embed,ne]
  · simp [Leaf.tone,idx,stamp,embed]

variable {ρ : Type} (y : Yard m ρ) (P : Post m K) (J : Ink ρ)

theorem seed (e : Leaf m) (k : Knob e.hue) (t θ σ x) :
    y.seed P e J (θ+k.shift t,σ,x) =
    KC.wave (stamp e.pool (Label.single e.val 1) k * t) • y.seed P e J (θ,σ,x) := by
  let c := KC.wave (stamp e.pool (Label.single e.val 1) k * t)
  have ang : (θ+k.shift t) (clock e.hue .mask) = θ (clock e.hue .mask) := by
    simp [shift,Pi.single_eq_of_ne k.ne_mask.symm]
  have hf (a) : y.flag P e J (θ+k.shift t) σ a = y.flag P e J θ σ a * c := by
    simp only [flag, ang]
    rw [dotProduct_add,shift,dotProduct_single,tone,KC.wave_add,← mul_assoc]
  have hp (a) : y.pixel P e J (θ+k.shift t) σ a = c • y.pixel P e J θ σ a := by
    rw [pixel,pixel,hf,mul_comm,mul_smul]
  simp only [Yard.seed,hp]
  rw [smul_comm c, Finset.smul_sum (r:=c)]
  apply congrArg; exact Finset.sum_congr rfl fun _ _ => smul_comm _ c _

end Knob

variable [Zoom] {n : ℕ}

/-- Rotate a knot at a different hue or pool. -/
theorem remote_seed {ρ : Type} (y : Yard m ρ) (P : Post m K) (J : Ink ρ)
    {e : Leaf m} {h : Hue m} {p : Pool m} (ne : e.hue ≠ h ∨ e.pool ≠ p)
    (i t θ σ x) :
    y.seed P e J (θ+(Knob.knot (h:=h) p i).shift t,σ,x) = y.seed P e J (θ,σ,x) := by
  by_cases he : h = e.hue
  · subst h
    rw [Knob.seed]; simp [Knob.stamp,(ne.resolve_left (not_not.mpr rfl)).symm]
  · change y.seed P e J (θ+(Knob.away h he (.knot p i)).shift t,σ,x) = _
    rw [Knob.seed]; simp [Knob.stamp]

namespace Ticket

variable (g : Ticket m n) {h : Hue m}

def chord (I : Finset (Fin n)) : Knob h → K := Knob.stamp g.pool (g.knot I)

theorem chord_univ (k : Knob h) : g.chord Finset.univ k = 0 := by
  cases k <;> simp [chord,knot_univ,Knob.stamp]

theorem char_prod (I) (k : Knob h) (t) :
    ∏ i ∈ I, KC.wave (g.chord {i} k * t) = KC.wave (g.chord I k * t) := by
  have phase_sum (w : Fin n → K) (J : Finset (Fin n)) :
      ∏ i ∈ J, KC.wave (w i) = KC.wave (∑ i ∈ J, w i) := by
    induction J using Finset.induction_on with
    | empty => simp
    | insert _ _ ne ih => rw [Finset.prod_insert ne, Finset.sum_insert ne, ih, KC.wave_add]
  rw [phase_sum, ← Finset.sum_mul]
  have : ∑ i ∈ I, g.chord {i} k = g.chord I k := by
    cases k with
    | knot p j =>
      by_cases e : p = g.pool <;> simp [e,chord,Knob.stamp,knot,Finset.sum_apply]
    | away | other => simp [chord,Knob.stamp]
  rw [this]

theorem seed_shift (y : SkyYard m) (P : Post m K) (J : SkyInk)
    (i) (k : Knob h) (t σ θ x) :
    g.seed y P h J i σ (θ+k.shift t,x) =
      KC.wave (g.chord {i} k * t) • g.seed y P h J i σ (θ,x) := by
  let c := Knob.stamp g.pool (Label.single (g.vert i) 1) k
  have hp : g.positive y P h J i (θ+k.shift t,σ,x) =
      KC.wave (c*t) • g.positive y P h J i (θ,σ,x) :=
    Knob.seed y P (g.ink J i) (g.leaf h i) k ..
  simp only [seed,leg,chord,knot_single,key]
  rcases g.sign_cases i with e | e
  · rw [e, ite_eq_left rfl]; exact hp
  · rw [e,ite_eq_right (by norm_num)]
    simp only [Pi.star_apply]
    have : Knob.stamp g.pool (Label.single (g.vert i) (-1)) k = -c := by
      cases k <;> simp [c,Knob.stamp,Label.single_neg]
      split <;> simp
    rw [hp, star_smul, this, neg_mul, ← KC.conj_wave]; rfl

/-- Visible charge of a mode. -/
def Echoes (h : Hue m) (I : Finset (Fin n)) (k : Mode m K) : Prop :=
  ∀ j : Knob h, k j.idx = g.chord I j

/-- Also has tick charge at the slot. -/
structure Carries (h : Hue m) (I : Finset (Fin n)) (d : K)
    (k : Mode m K) : Prop where
  echoes : g.Echoes h I k
  hard : (Lyre.score k).hard h = g.hard I d

variable {g} {I : Finset (Fin n)} {k l : Mode m K} {d : K}

private theorem trim_eq {i} (e : trim h k = trim h l) (hi : i ≠ clock h .mask) :
    k i = l i := by
  simpa only [trim, Function.update_of_ne hi] using congrFun e i

theorem Echoes.congr (u : g.Echoes h I k) (e : trim h k = trim h l) :
    g.Echoes h I l :=
  fun j => (trim_eq e.symm j.ne_mask).trans (u j)

theorem Carries.congr (u : g.Carries h I d k) (e : trim h k = trim h l) :
    g.Carries h I d l := by
  refine ⟨u.echoes.congr e, ?_⟩
  rw [← u.hard]
  ext p i
  · exact trim_eq (i := clock h (.knot p i)) e.symm (by simp [clock])
  · exact trim_eq (i := clock h (.tick p i)) e.symm (by simp [clock])

namespace Echoes

variable (u : g.Echoes h I k)
include u

theorem extras (i) : k (dial m (.inr i)) = 0 := u (.other i)
theorem whistle : Lyre.whistle k = 0 := u (.other none)

theorem away {j} (ne : j ≠ h) : Lyre.score k j = 0 := by
  ext
  · exact u (.away j ne (.knot ..))
  · exact u (.away j ne (.tick ..))
  · exact u (.away j ne .mask)

theorem knot :
    ((Lyre.score k).hard h).knot = (g.hard I 0).knot := by
  ext p i
  exact (u (.knot p i)).trans (by
    simp only [chord, Knob.stamp, Ticket.hard, Hard.strike, Hard.knot]
    split <;> rfl)

theorem ne (hs : Solo.Proper I) : (Lyre.score k).hard h ≠ 0 := by
  intro e
  have z : (g.hard I 0).knot = 0 := by rw [← u.knot,e]; rfl
  simpa [Hard.play,z] using g.hard_play hs 0

theorem mode_ne (hs : Solo.Proper I) : k ≠ 0 := by
  rintro rfl
  exact u.ne hs rfl

end Echoes

namespace Carries

variable (u : g.Carries h I d k)
include u

theorem score : Lyre.score k = g.score h I d ((Lyre.score k).mask h) := by
  funext j
  rw [Ticket.score]
  by_cases ne : j = h
  · subst j
    rw [Pi.single_eq_same, ← u.hard]
  · rw [Pi.single_eq_of_ne ne]
    exact u.echoes.away ne

theorem plays (hs : Solo.Proper I) : g.Plays h (Lyre.score k) I d := by
  rw [u.score]
  exact g.plays hs

theorem unique (v : g.Carries h I d l) : trim h k = trim h l := by
  have e (j : Knob h) : k j.idx = l j.idx := (u.echoes j).trans (v.echoes j).symm
  funext i
  by_cases w : i = clock h .mask
  · simp [trim,w]
  rw [trim,trim,Function.update_of_ne w,Function.update_of_ne w]
  obtain ⟨⟨⟨j,f⟩⟩|⟨j⟩,rfl⟩ := (dial m).surjective i
  · by_cases hj : j = h
    · subst j
      cases f with
      | mask => exact (w rfl).elim
      | knot p i => exact e (.knot p i)
      | tick p i =>
        change ((Lyre.score k).hard h).tick p i = ((Lyre.score l).hard h).tick p i
        rw [u.hard,v.hard]
    · exact e (.away j hj f)
  · exact e (.other j)

end Carries

theorem chord_knot (i j) :
    g.chord {i} (Knob.knot (h:=h) g.pool j) = g.key i j := by
  simp [chord,Knob.stamp,knot_single]

omit [E.Size] in
private theorem quarter (g : Ticket m n) {i} (ne : i ≠ g.mark) :
    ∃ j t, g.key g.mark j * t = 1/4 ∧ g.key i j * t = -(1/4) ∧
      ∀ r, r ≠ i → r ≠ g.mark → g.key r j = 0 := by
  have full (g : Ticket m 24) (i : Fin 24) (ne : i ≠ g.mark) :
      ∃ j t, g.key g.mark j * t = 1/4 ∧ g.key i j * t = -(1/4) ∧
        ∀ r, r ≠ i → r ≠ g.mark → g.key r j = 0 := by
    have e : g.mark = 23 := by cases g <;> rfl
    rw [e] at ne ⊢
    obtain ⟨j,rfl⟩ : ∃ j : Fin 23, j.castSucc = i :=
      ⟨⟨i,by omega⟩,rfl⟩
    refine ⟨j,-(1/4),?_,?_,?_⟩
    · simp [key,vert_full,sign_full,Label.single_last]
    · simp [key,vert_full,sign_full,Label.single_castSucc]
    · intro r rj re
      simp [key,vert_full,Label.single,Label.ofCounts,rj,re]
  cases g with
  | turn | pole => exact full _ _ ne
  | pair =>
    change i ≠ 0 at ne
    obtain rfl : i = 1 := by omega
    refine ⟨0,1/4,?_,?_,?_⟩
    · change Label.single (Fin.castSucc 0) 1 _ * _ = _
      rw [Label.single_castSucc]; simp
    · change Label.single (Fin.castSucc 0) (-1) _ * _ = _
      rw [Label.single_castSucc]; simp
    · intro r r1 r0
      change r ≠ 0 at r0
      omega

/-- Assemble the Ward premise for buyers. -/
theorem ward (y : SkyYard m) (P : Post m K) (J : SkyInk)
    (v : Sky → MP (Fin (dim m)))
    (fixed : ∀ i t σ θ x, v σ (θ+(Knob.knot (h:=h) g.pool i).shift t,x) = v σ (θ,x)) :
    Shop.Ward (g.seed y P h J) g.mark v := by
  intro i hi
  obtain ⟨j,t,q,r,p⟩ := quarter g hi
  have w : KC.wave (1/4) = KC.I := by
    rw [KC.wave, ← KC.phase_pi_div_two]; congr 1; ring
  refine ⟨(Knob.knot (h:=h) g.pool j).shift t, fixed _ _, ?_, ?_, ?_⟩
  · intro σ θ x
    rw [seed_shift, chord_knot, q, w]
  · intro σ θ x
    rw [seed_shift, chord_knot, r, ← KC.conj_wave, w]
    simp
  · intro k h₁ h₂ σ θ x
    rw [seed_shift, chord_knot, p k h₁ h₂, zero_mul, KC.wave_zero, one_smul]

end Ticket

end

/-!
## Agency at a booth

Abstracts the conditions needed on the G booth for credit. Raw
inputs, including those used to test optics, will only be needed
through the G-only modes.
-/

section

open ZoomCalc
open scoped Classical Matrix

variable [Request] [Design] [Forecast] {m : Menu}

open E.Engine Head Lyre

variable [E.Size] [Zoom]

/-- Our response experiment takes place at a booth, i.e. the shop
plus a G geometry. -/
structure Booth (m : Menu) extends Shop (Fin (dim m)) where
  y : SkyYard m
  post : Post m K

/-- No extra clocks. -/
def Soloist (k : Mode m K) : Prop := ∀ j, k (dial m (.inr j)) = 0

namespace Booth

variable (b : Booth m)

abbrev skin := b.y.skin

/-- A mode for window extraction. -/
structure SoloMode (k : Mode m K) : Prop where
  int : CartInt k
  solo : Soloist k
  legal : b.skin.Legal k

/-- Facts on a primitive in the shop. The slice and breadth
conditions are complementary. The former restricts slots coherently
at an angle, while the latter applies even to full modes.
-/
structure Prim (σ : Sky) (f : Mode m K × K4 → KC) : Prop where
  periodic : Clock.Periodic f
  legal {k} : CartInt k → Soloist k → k ≠ 0 →
    Clock.mode f k ≠ 0 → b.skin.Legal k
  face {k} : b.SoloMode k →
    b.skin.plan.OnFace k (Clock.mode f k)
  breadth {k} : b.SoloMode k →
    b.skin.breadth (score k) (whistle k) (Clock.mode f k)
  sat (h) {k θ a} : CartInt k → Soloist k →
    let x := (b.y.b.chart h).pos a
    b.y.Witness h x a → x ∈ b.y.patch h →
    Yard.slice h f k (θ,x) ≠ 0 →
    b.y.b.Satellite (b.skin.f*h.band.pulse) h ((score k).hard h)
      (θ (Yard.clock h .mask) + b.y.psi h σ a.1)

/-- Invariance/covariance through a clock shift. -/
structure Revolves (u : Mode m K) (a a' : Output (Fin (dim m))) : Prop where
  y (σ θ x) : a.y σ (θ+u,x) = a'.y σ (θ,x)
  F (σ θ x) : a.F σ (θ+u,x) = a'.F σ (θ,x)
  H (σ θ x) : x ∈ b.Ω → a.H σ (θ+u,x) = a'.H σ (θ,x)
  through (n σ θ x) : x ∈ b.Ω → a.G n σ (θ+u,x) = a'.G n σ (θ,x)
  eff : a.eff = a'.eff
  J (σ x) : x ∈ b.Ω → a.J σ x = a'.J σ x

/-- Ask for G rules through the shop and room amplitudes. -/
structure Agency : Prop extends b.Open where
  issued : b.skin.Issued
  trace (σ) : (b.stove.dev σ).M = 0
  prim : ∀ {g}, b.hearth.space g →
    ∀ σ, b.Prim σ (fun z => g (σ,z))
  shift {l k k'} (u : Mode m K) : (l = Load.bare ∨ l = Load.full) →
    b.hearth.Paid b.stove l k →
    b.hearth.Paid b.stove l k' →
    k.1 = k'.1 →
    (∀ σ θ x, k.2 σ (θ+u,x) = k'.2 σ (θ,x)) →
    b.Revolves u (b.stove.solve l k) (b.stove.solve l k')
  sliced {y k} : b.hearth.Wave y → b.SoloMode k →
    ∀ σ, (b.skin.window k).Sliced (Clock.mode (y σ) k)
  answers {s y F k} : b.hearth.Feedback b.stove s y F → b.SoloMode k →
    ∀ σ, (b.skin.window k).Answers (Clock.mode (y σ) k)
      (Clock.mode (F σ) k) (Clock.mode (y σ) k - Clock.mode (s σ) k)

end Booth

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway
