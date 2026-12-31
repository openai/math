module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutRows
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider.Machine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderGlint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider.Book
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.GlidePocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc

/-!
# Gliding lanes

ADS demit, glider slots; F.F2. We construct the book and establish
its laws, at first modulo the check of its linear equation.

* `Address`: a pure glider sector eligible at a station ("desk")
  and at a certain budget. Glider-lane queries must be zero unless
  the label has an address.
* `binder`: the assembled book.
* `Mounted`: hypotheses (including oscillator apparatus) at the
  resulting stations. Consequences for addressable labels. Lifting.
  Extra results for columns, glints and readings.

Then check via time Fourier projections. They commute with the
through-station momentum operator. On each harmonic, dressing by the carrier gives precisely a
station song. Consequence: the equation required of the book.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped XPay

/-! ## Making the book -/

section
open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J

variable (f : Gateway)

local notation "k" => f.toKiosk
local notation "c" => f.c
local notation "r" => f.c.haloRate

open Classical in
/-- Station at which the glider word plays (arbitrary for an empty or
nonlocal word). -/
def desk (ℓ : f.register.Label) : f.Stop :=
  if h : ∃ i, LocalWord k i ℓ.G then h.choose else f.circuit.base

open Classical in
def pegged (ℓ : f.register.Label) : Bool := decide (OnePin k ℓ.G)

def motif (o : Folio k) (ℓ : f.register.Label) := ℓ.G.dot o.lab

structure Address (n : ℕ) (ℓ : f.register.Label) : Prop extends ℓ.Gliding where
  seated : ∃ i, LocalWord k i ℓ.G
  cost : ℓ.G.len ≤ n

lemma local_primary (j : f.Glider) (a) : LocalWord k j.1 (Finsupp.single j a) := by
  intro j' m
  by_cases e : j = j'
  · rw [← e]
  · exact (m (Finsupp.single_eq_of_ne (Ne.symm e))).elim

lemma pegged_neg (ℓ) : pegged f (-ℓ) = pegged f ℓ := by
  have imp {ℓ : f.register.Label} : OnePin k ℓ.G → OnePin k (-ℓ).G := by
    rintro ⟨j, w | w⟩
    · exact ⟨j, .inr (by simp [w])⟩
    · exact ⟨j, .inl (by simp [w])⟩
  have t := imp (ℓ := -ℓ)
  rw [neg_neg] at t
  unfold pegged
  exact decide_eq_decide.mpr (Iff.intro t imp)

lemma pegged_spec (ℓ) : pegged f ℓ = true ↔ OnePin k ℓ.G := by simp [pegged]

lemma pegged_primary (j) : pegged f (.primary j 1) = true :=
  (pegged_spec ..).mpr ⟨j, .inl rfl⟩

lemma motif_neg (o ℓ) : motif f o (-ℓ) = -motif f o ℓ := Word.neg_dot ..

lemma motif_primary (o j) : motif f o (.primary j 1) = o.lab j := by
  simp [motif]

lemma pure_fee {ℓ : f.register.Label} (h : ℓ.Gliding) : f.pay.cost ℓ = ℓ.G.len := by
  simp [Payee.cost_of_D _ h.noD, Register.Label.size, h.noD, h.noE]

variable {f} {ℓ : f.register.Label} {n : ℕ}

namespace Address

lemma needle (j : f.Glider) {a : ℤ} (z : a ≠ 0) (b : a.natAbs ≤ n) :
    Address f n (.primary j a) :=
  ⟨⟨rfl, rfl, by simpa⟩, ⟨_, local_primary f j a⟩, by simpa⟩

lemma primary (j : f.Glider) : Address f 1 (.primary j 1) := needle _ (by decide) le_rfl

lemma of_pin (p : ℓ.ForPin) (b : 0 < n) : Address f n ℓ := by
  obtain ⟨_, rfl | rfl⟩ := p <;> exact needle _ (by decide) b

variable (d : Address f n ℓ)
include d

lemma here : LocalWord k (desk f ℓ) ℓ.G := by
  rw [desk, dite_eq_left d.seated]
  exact d.seated.choose_spec

lemma letter : ∃ j, ℓ.G j ≠ 0 := by
  by_contra! h
  exact d.hasG (Finsupp.ext h)

lemma pos : 0 < n := by
  have w : ℓ.G.len ≠ 0 := by simpa using d.hasG
  exact (Nat.pos_of_ne_zero w).trans_le d.cost

lemma only {i} (g : LocalWord k i ℓ.G) : desk f ℓ = i := by
  obtain ⟨j, m⟩ := d.letter
  exact (d.here j m).symm.trans (g j m)

lemma here_neg : LocalWord k (desk f ℓ) (-ℓ).G :=
  fun j m => d.here j (by simpa using m)

lemma neg : Address f n (-ℓ) where
  noD := by simp [d.noD]
  noE := by simp [d.noE]
  hasG := by simpa using d.hasG
  seated := ⟨_, d.here_neg⟩
  cost := by simpa using d.cost

lemma desk_neg : desk f (-ℓ) = desk f ℓ := d.neg.only d.here_neg

lemma pegged_iff : pegged f ℓ = true ↔ ℓ.ForPin := by
  rw [pegged_spec]
  constructor
  · rintro ⟨j, m | m⟩
    · exact ⟨j, .inl (Register.Label.ext d.noD d.noE m)⟩
    · exact ⟨j, .inr (Register.Label.ext d.noD d.noE m)⟩
  · rintro ⟨j, rfl | rfl⟩
    · exact ⟨j, .inl rfl⟩
    · exact ⟨j, .inr rfl⟩

lemma coded : (f.pay.code ℓ).E = 0 := by rw [f.pay.code_of_D d.noD, d.noE]

lemma allowed : f.pay.Allowed n ℓ where
  clear := Register.Label.clear_of_D d.noD
  cost := by rw [pure_fee f d.toGliding]; exact d.cost
  unique m := (m (by rw [d.coded]; rfl)).elim

lemma live (t x y) : f.road.LiveAt n ℓ t x y ↔ f.c.Halo (f.xSlot (desk f ℓ)) x := by
  constructor
  · obtain ⟨j, m⟩ := d.letter
    rw [← d.here j m]
    exact fun l => l.halo m
  intro h
  exact
    { toAllowed := d.allowed
      inner m := (m (by erw [d.coded]; rfl)).elim
      outer m := (m (by erw [d.noE]; rfl)).elim
      tube m := (m (by erw [d.noD]; rfl)).elim
      coupon m := (m (by erw [d.noD]; rfl)).elim
      halo {j} m := by rw [← d.here j m] at h; exact h }

end Address

lemma desk_primary (j : f.Glider) : desk f (.primary j 1) = j.1 :=
  (Address.primary j).only (local_primary f j 1)

section Lift
open Set
variable (f)

lemma local_lift :
    Lifts (fun z : f.register.Label × f.Stop => LocalWord k z.2 z.1.G) := by
  refine LiftsOn.all_tab (P := fun z : (f.register.Label × f.Stop) × f.Glider => z.1.1.G z.2 ≠ 0 → z.2.1 = z.1.2) ?_
  exact (((LiftsOn.id.fst.fst.labelG.word_apply (.snd .id)).ne (.const 0)).imp
    (LiftsOn.id.snd.fst.eq (.snd (.fst .id))))

lemma pegged_lift :
    Lifts (fun ℓ : f.register.Label => pegged f ℓ = true) := by
  simp only [pegged_spec]
  exact LiftsOn.ex_tab <|
    (LiftsOn.id.fst.labelG.eq (LiftsOn.id.snd.word_single (.const _))).or
      (LiftsOn.id.fst.labelG.eq (LiftsOn.id.snd.word_single (.const _)))

lemma address_lift (n) : Lifts (Address f n) := by
  have seat : Lifts (fun ℓ : f.register.Label => ∃ i, LocalWord k i ℓ.G) :=
    ((local_lift f).mono (subset_univ _)).ex_tab
  have cost : Lifts (fun ℓ : f.register.Label => ℓ.G.len ≤ n) :=
    LiftsOn.id.labelG.word_len.standard (· ≤ n)
  exact (((LiftsOn.id.labelD.eq (.const 0)).and ((LiftsOn.id.labelE.eq (.const 0)).and
      (LiftsOn.id.labelG.ne (.const 0)))).and (seat.and cost)).congr
    (fun _ _ => propext ⟨fun ⟨⟨a, b, d⟩, g, h⟩ => ⟨⟨a, b, d⟩, g, h⟩,
      fun e => ⟨⟨e.noD, e.noE, e.hasG⟩, e.seated, e.cost⟩⟩)

lemma desk_lift (n) : LiftsOn (desk f) {ℓ | Address f n ℓ} := by
  have : Nonempty f.Stop := ⟨f.circuit.base⟩
  obtain ⟨g, l, t⟩ := ((local_lift f).mono (subset_univ ({ℓ | Address f n ℓ} ×ˢ univ))).skolem_tab
  exact l.congr (fun _ (m : Address f n _) => (m.only (t _ m m.seated)).symm)

lemma motif_lift {o : Folio k} (v : o.Vivid) : Lifts (motif f o) :=
  LiftsOn.id.labelG.word_dot (LiftsOn.id.snd.post v.lab)

end Lift

/-! ## Widths through halo -/

namespace Planted
open Set

section
variable {t : Kiosk} (h : Planted t)
include h

lemma room : t.c.Room := by
  constructor <;> xpay t.c.y.pos [h.fee_bounds]

lemma middle {i x} (m : t.c.Halo (t.xSlot i) x) : t.Middle x :=
  h.good.choose_spec.halo_middle h.room m

lemma nucleus {i x} : Price 0 (t.across i x) ↔ Price t.c.glowWidth (x - t.xSlot i) := by
  have d : ExactPrice t.c.glowWidth (t.c.b.a * t.c.penScale) :=
    by rw [Chance.glowWidth, add_comm, mul_comm 0.5]
       exact h.ann.mul (ExactPrice.mon _)
  constructor
  · intro m
    simpa only [Kiosk.across, div_mul_cancel₀ _ d.ne_zero, zero_add] using m.mul d.price
  · exact fun m => by simpa [Kiosk.across] using m.div d.low

lemma core_halo {i x} (m : Price 0 (t.across i x)) : t.c.Halo (t.xSlot i) x :=
  (h.halo_iff ..).mpr (m.mono (by xpay t.c.y.pos []))

end

omit [Request] [Design] [Forecast] [Zoom] in
abbrev extra (d : ℝ) : GaugeWidth → ℝ | .regular => d | .glow => 0

variable (h : Planted f.toKiosk)
include h

lemma halo_hood {i z} (m : f.c.Halo (f.xSlot i) z.2.1) (w) :
    f.road.hood w z =
      disc f.c.η z.1 ×ˢ (disc (f.c.glowWidth + extra r w) z.2.1 ×ˢ disc f.c.yCore z.2.2) := by
  unfold Road.hood Chance.normalWidth
  erw [ite_eq_left (h.middle m).transverse, (h.middle m).yWidth]
  cases w
  · rfl
  · simp only [extra, add_zero]

lemma hood_halo {z z' w} (m : z' ∈ f.road.hood w z) : f.c.Halo z.2.1 z'.2.1 :=
  Chance.Radial.halo h.room (a := f.center) (w := w) (mem_disc.mp m.2.1).price

section
variable {V : Type} [Zero V] [Arcs V] {g : Place → V} {w : GaugeWidth}

def square (c' : Chance) (w : GaugeWidth) (z : Place) :=
  disc c'.η z.1 ×ˢ (disc (c'.glowWidth + extra c'.haloRate w) z.2.1 ×ˢ disc c'.yCore z.2.2)

lemma square_iff {i} (core : ∀ z, g z ≠ 0 → f.c.Halo (f.xSlot i) z.2.1) :
    (∀ z, Hol g (square f.c w z)) ↔
      ∀ z : Place, f.c.Halo (f.xSlot i) z.2.1 → Hol g (f.road.hood w z) := by
  refine ⟨fun b z m => by rw [h.halo_hood m]; exact b z, fun b z => ?_⟩
  by_cases m : f.c.Halo (f.xSlot i) z.2.1
  · unfold square
    exact h.halo_hood m w ▸ b z m
  refine (Hol.const 0).congr (fun z' a => Eq.symm (by_contra fun no => m ?_))
  have q : f.c.Halo z.2.1 z'.2.1 := (mem_disc.mp a.2.1).price.mono (by
    cases w <;> simp only [extra] <;> xpay f.c.y.pos [h.fee_bounds])
  exact (core z' no).trans q.symm

lemma global_hood {i} (core : ∀ z, g z ≠ 0 → f.c.Halo (f.xSlot i) z.2.1)
    (b : ∀ z : Place, f.c.Halo (f.xSlot i) z.2.1 → Hol g (f.road.hood w z)) (z) :
    Hol g (f.road.hood w z) := by
  by_cases m : f.c.Halo (f.xSlot i) z.2.1
  · exact b z m
  exact (Hol.const 0).congr (fun z' a => Eq.symm (by_contra fun no =>
    m ((core z' no).trans (h.hood_halo a).symm)))

end

lemma address_of_live (t : ℓ.Gliding) {p x y} (l : f.road.LiveAt n ℓ p x y) :
    Address f n ℓ := by
  obtain ⟨j, m⟩ : ∃ j, ℓ.G j ≠ 0 := by
    by_contra! g
    exact t.hasG (Finsupp.ext g)
  exact ⟨t, ⟨j.1, fun j' m' => h.good.choose_spec.halo_unique h.room (l.halo m') (l.halo m)⟩,
    pure_fee f t ▸ l.cost⟩

lemma of_ask {b a} (t : Ask f n ℓ b a) (no : ¬ Address f n ℓ) : b = 0 ∧ a = 0 := by
  refine ⟨funext fun z => by_contra fun m => no ?_, ?_⟩
  · exact h.address_of_live t.gliding (t.demand.lane.live m)
  · by_contra z
    obtain ⟨p, f'⟩ := t.launch.pin z
    exact no (Address.of_pin f' p)

omit h in
lemma loop0 (c' : Chance) : c'.Loop 0 := by constructor <;> simp

omit h in
lemma deck0 (c' : Chance) : c'.DeckY 0 := ⟨0, turn_zero, (mul_zero _).symm⟩

variable (d : Address f n ℓ)
include d

lemma reel {b} (e : OnLane f n ℓ b) : Reel k (desk f ℓ) b := by
  have core z (m : b z ≠ 0) := (d.live ..).mp (e.lane.live m)
  have g := (h.square_iff (w := .regular) core).mpr
    (fun _ m => e.lane.hol (h.middle m).bed)
  refine ⟨e.lifts, fun p => ⟨(LiftsOn.pair (.const p) .id).post e.lifts,
    fun _ => e.symm _, fun m => (h.halo_iff ..).mp (core _ m), ?_, ?_⟩,
    fun z => ⟨⟨(LiftsOn.id.pair (.const z)).post e.lifts, ?_⟩, ?_⟩⟩
  · intro a t x y
    simpa [slice] using e.lane.period (loop0 _) t (p, x, y)
  · exact fun x y => (g (p, x, y)).comp ((Hol.const p).pair .id)
      (fun _ m => ⟨mem_disc.mpr (by simp), m⟩)
  · exact fun p => (g (p, z)).comp (Hol.id.pair (.const z))
      (fun _ m => ⟨m, mem_disc.mpr (by simp), mem_disc.mpr (by simp)⟩)
  · intro a t p
    rcases z with ⟨x, y⟩
    simpa [spun, slice] using e.lane.period t (deck0 _) (p, x, y)

lemma enter {b a} (v : OnLane f n ℓ b) (t : Ringing f n ℓ a) :
    Legal k (desk f ℓ) (pegged f ℓ) (b, a) :=
  ⟨h.reel d v, t.beats, fun z => by_contra fun m =>
    Bool.false_ne_true (z.symm.trans (d.pegged_iff.mpr (t.pin m).2))⟩

lemma exit [ArcTheory] {b} (g : Legal k (desk f ℓ) (pegged f ℓ) b) :
    OnLane f n ℓ b.1 ∧ Ringing f n ℓ b.2 := by
  have core z (m : b.1 z ≠ 0) := (h.halo_iff ..).mpr ((g.reel.sleeve z.1).core (z := z.2) m)
  refine ⟨⟨g.reel.lift, fun z => (g.reel.sleeve z.1).symm z.2,
    ⟨fun m => (h.middle (core _ m)).bed, fun m => (d.live ..).mpr (core _ m), ?_, ?_⟩⟩,
    ⟨g.beats, fun m => ⟨d.pos, d.pegged_iff.mp
      (Bool.eq_true_of_not_eq_false (mt g.muted m))⟩⟩⟩
  · intro z _
    exact h.global_hood core (fun z m => by
      rw [h.halo_hood m]
      exact hol_prod (fun p _ => (g.reel.sleeve p).hol ..)
        (fun y _ => (g.reel.clock y).hol ..)) z
  · rintro a v t w ⟨p, x, y⟩
    simp only [Prod.mk_add_mk, add_zero]
    exact ((g.reel.sleeve _).deck w x y).trans ((g.reel.clock (x, y)).deck t p)

omit d in
lemma lane_glow {j : f.Glider} {b} (e : Draped k j.1 0 b) :
    f.road.LaneAt 1 (.primary j 1) .glow (b ∘ Prod.snd) := by
  have core z (m : (b ∘ (Prod.snd : Place → _)) z ≠ 0) :
      f.c.Halo (f.xSlot j.1) z.2.1 :=
    h.core_halo (by simpa using e.core (z := z.2) m)
  refine ⟨fun m => (h.middle (core _ m)).bed,
    fun m => Road.live_primary _ _ le_rfl (core _ m), ?_, ?_⟩
  · exact fun {z} _ => h.global_hood core (fun _ m => by
      rw [h.halo_hood m]
      exact (e.hol _ _).comp Hol.id.snd (fun _ w => w.2)) z
  · rintro _ _ _ t ⟨_, x, y⟩
    simpa using e.deck t x y

end Planted

lemma lane_zero (f : Gateway) n ℓ : OnLane f n ℓ 0 :=
  ⟨.const 0, fun _ => Matrix.isSymm_zero,
    ⟨fun m => (m rfl).elim, fun m => (m rfl).elim, fun _ => .const 0, fun _ _ _ => rfl⟩⟩

lemma bell_zero (f : Gateway) n ℓ : Ringing f n ℓ 0 :=
  ⟨⟨⟨.const 0, fun _ => .const 0⟩, fun _ _ => rfl⟩, fun m => (m rfl).elim⟩

/-! ## Binding -/

section
variable (f) (Λ : K) (o : Folio f.toKiosk)

abbrev play (ℓ : f.register.Label) :=
  machine k Λ (desk f ℓ) (motif f o ℓ) (pegged f ℓ)

lemma play_primary (j) :
    play f Λ o (.primary j 1) = machine k Λ j.1 (o.lab j) true := by
  rw [play, desk_primary, motif_primary, pegged_primary]

def binder : Book f where
  get v ℓ := (LinearMap.fst ..).comp (play f Λ o ℓ v .solve)
  ring ℓ := (LinearMap.snd ..).comp (play f Λ o ℓ false .solve)
  mark v ℓ := (LinearMap.fst ..).comp ((play f Λ o ℓ v .send).comp (LinearMap.inr ..))
  wave j := f.leader j.1 Λ (o.lab j)
  pin j := f.mark j.1 Λ (o.lab j) true false
  impedance j := f.ohm j.1 Λ (o.lab j)
  mass j := f.mass j.1
  rate := f.rate
  pol j := f.pol j.1 (o.lab j)

structure Mounted : Prop extends Setup k Λ, Lit f o where
  paidΛ : f.Paid Λ

structure Checks (L : Operator f) : Prop where
  zero (ℓ : _) : L ℓ 0 = 0
  solves {n : _} {ℓ : _} : n ≤ f.c.wall → Address f n ℓ →
    ∀ b, Legal k (desk f ℓ) (pegged f ℓ) b →
      ∀ j z, let y := play f Λ o ℓ j .solve b
      lightTest (L ℓ y.1 z + b.1 z) = lightTest ((play f Λ o ℓ j .send y).1 z)

end

namespace Mounted
variable {Λ : K} {o : Folio f.toKiosk} (h : Mounted f Λ o)
include h

lemma address_pitch (w : n ≤ f.c.wall) (d : Address f n ℓ) :
    Ringable k (desk f ℓ) ℓ.G (motif f o ℓ) :=
  h.vivid.words d.here (d.cost.trans (w.trans
    (f.c.m.lt (by decide +kernel) (by decide +kernel) (by decide +kernel)).le)) d.hasG

lemma address_rows (w : n ≤ f.c.wall) (d : Address f n ℓ) :
    Rows k Λ (desk f ℓ) (motif f o ℓ) (pegged f ℓ) :=
  h.toPlanted.rows h.toArsenal (h.address_pitch w d) (pegged_spec ..)

omit h in
lemma one_wall (t : Chance) : 1 ≤ t.wall := (t.m.one_lt (by decide +kernel)).le

lemma primary_rows (j : f.Glider) : Rows k Λ j.1 (o.lab j) true := by
  have t := h.address_rows (one_wall _) (.primary j)
  rwa [desk_primary, motif_primary, pegged_primary] at t

lemma primary_steady (j : f.Glider) : Steady k j.1 (o.lab j) := by
  have t := h.address_pitch (one_wall _) (.primary j)
  rw [desk_primary, motif_primary] at t
  exact h.steady t ⟨j, .inl rfl⟩ (h.vivid.trial j).positive

variable [ArcTheory] [ElemTheory] [FourierTheory]

local notation "q" => binder f Λ o

lemma play_star (w : n ≤ f.c.wall) (d : Address f n ℓ)
    {b} (g : Legal k (desk f ℓ) (pegged f ℓ) b) (v t) :
    play f Λ o (-ℓ) v t (star b) = star (play f Λ o ℓ v t b) := by
  have u := h.address_rows w d.neg
  unfold play
  rw [d.desk_neg, pegged_neg, motif_neg] at u ⊢
  exact h.conjugation v t (h.address_rows w d) g u

lemma signal (v) {a} (e : Ringing f n ℓ a) : (q).Signal v n ℓ a := by
  by_cases z : a = 0
  · subst a
    exact
      { lane := by rw [map_zero]; exact lane_zero ..
        rescue := by simp
        mark_star := by simp
        price := by intros; rw [map_zero]; exact .zero }
  obtain ⟨m, p⟩ := e.pin z
  have d := Address.of_pin p m
  have d' := Address.of_pin p Nat.one_pos
  have u := h.address_rows (one_wall _) d'
  have g := h.enter d (lane_zero ..) e
  exact
    { lane := (h.exit d (h.legal v .send u g)).1
      rescue := by rintro rfl; exact h.rescue u g
      mark_star := by
        have w := congrArg Prod.fst (h.play_star (one_wall _) d' g v .send)
        rw [show star ((0 : GLine), a) = (0, star a) from Prod.ext (star_zero _) rfl] at w
        exact w
      price := fun t => (h.price v .send u g (Price.pair .zero t)).fst }

omit h [ArcTheory] [ElemTheory] [FourierTheory] in
lemma mark_play (v) (b) :
    (q).mark v ℓ b.2 = (play f Λ o ℓ v .send b).1 :=
  congrArg Prod.fst (machine_send _ _ _ _ _ _ b.1 b.2).symm

omit h [ArcTheory] [ElemTheory] [FourierTheory] in
lemma reply_zero {L} (w : Checks f Λ o L) (v) : (q).Reply L v n ℓ 0 0 where
  lane := by rw [Prod.mk_zero_zero, map_zero]; exact lane_zero ..
  light z := by rw [Prod.mk_zero_zero, map_zero]; exact ⟨Matrix.isSymm_zero, fun _ => rfl⟩
  bell := by rw [Prod.mk_zero_zero, map_zero]; exact bell_zero ..
  solves z := by rw [Prod.mk_zero_zero, map_zero, map_zero, map_zero, w.zero]; simp
  get_star := by rw [star_zero, star_zero, Prod.mk_zero_zero, map_zero, map_zero, star_zero]
  ring_star := by rw [star_zero, star_zero, Prod.mk_zero_zero, map_zero, map_zero, star_zero]
  price _ _ := by rw [Prod.mk_zero_zero, map_zero, map_zero]; exact ⟨.zero, .zero⟩

lemma reply_book {L} (w : Checks f Λ o L) (v) {b a}
    (e : Ask f n ℓ b a) : (q).Reply L v n ℓ b a := by
  by_cases no : ¬ Address f n ℓ
  · obtain ⟨rfl, rfl⟩ := h.of_ask e no
    exact reply_zero w v
  have d := not_not.mp no
  have u := h.address_rows e.size d
  have g := h.enter d e.demand e.launch
  exact
    { lane := (h.exit d (h.legal v .solve u g)).1
      light := h.light v u g
      bell := (h.exit d (h.legal false .solve u g)).2
      solves := fun z => by
        rw [show (q).ring ℓ (b, a) = (play f Λ o ℓ v .solve (b, a)).2 from (h.bill v u g).symm,
          mark_play]
        exact w.solves e.size d _ g v z
      get_star := congrArg Prod.fst (h.play_star e.size d g v .solve)
      ring_star := congrArg Prod.snd (h.play_star e.size d g false .solve)
      price := fun t t' => ⟨(h.price v .solve u g (t.pair t')).fst,
        (h.price false .solve u g (t.pair t')).snd⟩ }

lemma play_arc [IntegrationTheory] [GenericTheory] (v t) {u : K → Pairing}
    (e : ∀ x ∈ delta, Ask f n ℓ (u x).1 (u x).2) (a : Legal.Runs u) :
    Legal.Runs (fun x => play f Λ o ℓ v t (u x)) := by
  by_cases d : Address f n ℓ
  · exact h.run v t (h.address_rows (e _ zero_mem_delta).size d)
      (fun _ m => h.enter d (e _ m).demand (e _ m).launch) a
  · have w x (m : x ∈ delta) : u x = 0 := (h.of_ask (e _ m) d).elim Prod.ext
    exact ⟨fun _ => (Arc.const 0).congr (fun _ m => by dsimp only; rw [w _ m, map_zero]; rfl),
      fun _ => (Arc.const 0).congr (fun _ m => by dsimp only; rw [w _ m, map_zero]; rfl)⟩

section
open Set
variable {U V : Type} [Reps U V] {s : Set U}

omit h [Request] [Design] [Forecast] [ArcTheory] [ElemTheory] [FourierTheory] in
lemma weave_congr {g g' : U → Pairing} (w : Weave s g) (a : EqOn g g' s) :
    Weave s g' :=
  ⟨w.left.congr (fun _ m => by rw [← a m.1]), w.right.congr (fun _ m => by rw [← a m.1])⟩

omit h [Request] [Design] [Forecast] [ArcTheory] [ElemTheory] [FourierTheory] in
lemma weave_split {g : U → Pairing} {P : U → Prop} (p : LiftsOn P s)
    (l : Weave {x ∈ s | P x} g) (w : Weave {x ∈ s | ¬ P x} g) : Weave s g :=
  ⟨(p.comp (.fst .id) (fun _ m => m.1)).split
     (l.left.mono (fun _ m => ⟨⟨m.1.1, m.2⟩, m.1.2⟩))
     (w.left.mono (fun _ m => ⟨⟨m.1.1, m.2⟩, m.1.2⟩)),
   (p.comp (.fst .id) (fun _ m => m.1)).split
     (l.right.mono (fun _ m => ⟨⟨m.1.1, m.2⟩, m.1.2⟩))
     (w.right.mono (fun _ m => ⟨⟨m.1.1, m.2⟩, m.1.2⟩))⟩

lemma play_lift (v t) {α : U → f.register.Label} {b : U → Pairing}
    (e : ∀ x ∈ s, Ask f n (α x) (b x).1 (b x).2) (l : LiftsOn α s) (g : Weave s b) :
    Weave s (fun x => play f Λ o (α x) v t (b x)) := by
  let a := {x ∈ s | Address f n (α x)}
  have aux (w) (sub : w ⊆ a) (p : Bool) (z : ∀ x ∈ w, pegged f (α x) = p) :
      Weave w (fun x => play f Λ o (α x) v t (b x)) := by
    have m : w ⊆ s := fun _ y => (sub y).1
    refine weave_congr (h.weave (pin := p) v t ?_ ?_
      ((desk_lift f n).comp (l.mono m) (fun _ y => (sub y).2))
      ((l.mono m).post (motif_lift f h.vivid)) (g.comp .id (fun _ y => m y))) ?_
    · exact fun _ y => z _ y ▸ h.address_rows (e _ (m y)).size (sub y).2
    · exact fun _ y => z _ y ▸ h.enter (sub y).2 (e _ (m y)).demand (e _ (m y)).launch
    · intro x y
      simp only [play, z x y]
  refine weave_split (l.post (address_lift f n))
    (weave_split ((l.post (pegged_lift f)).mono (fun _ m => m.1))
      (aux _ (fun _ y => y.1) true (fun _ y => y.2))
      (aux _ (fun _ y => y.1) false (fun _ y => Bool.not_eq_true _ |>.mp y.2))) ?_
  refine weave_congr (g := 0) ⟨.const _, .const _⟩ ?_
  intro x y
  have z : b x = 0 := (h.of_ask (e x y.1) y.2).elim Prod.ext
  simp only [z, map_zero, Pi.zero_apply]

end

lemma act [IntegrationTheory] [GenericTheory] {L} (w : Checks f Λ o L) :
    (q).Act L where
  reply v := h.reply_book w v
  signal v := h.signal v
  arc v {_ ℓ b a} e u s := by
    have g j t := h.play_arc (u := fun x => (b x, a x)) j t e ⟨u, s⟩
    exact ⟨(g v .solve).1, (g false .solve).2, fun z =>
      ((g v .send).1 z).congr (fun x _ => congrFun (mark_play (ℓ := ℓ) v (b x, a x)).symm z)⟩
  lift v {_ _} _ {_ _ _ α b a} e _ l u s := by
    have g j t := h.play_lift (b := fun x => (b x, a x)) j t e l ⟨u, s⟩
    exact ⟨(g v .solve).left, (g false .solve).right,
      (g v .send).left.congr (fun z _ =>
        congrFun (mark_play (ℓ := α z.1) v (b z.1, a z.1)).symm z.2)⟩

/-! ## Piloting -/

section
variable (j : f.Glider)
local notation "p" => (Register.Label.primary («r» := f.register) j 1)
local notation "M" => machine k Λ (Prod.fst j) (o.lab j) true

section
omit h [ArcTheory] [ElemTheory] [FourierTheory]

lemma get_primary (v b) : (q).get v p b = (M v .solve b).1 := by rw [← play_primary]; rfl

lemma ring_primary (b) : (q).ring p b = (M false .solve b).2 := by rw [← play_primary]; rfl

lemma mark_primary (v a) : (q).mark v p a = (M v .send (0, a)).1 := by rw [← play_primary]; rfl

end

lemma slow_book {a s} (t : Beats f.c a) (u : Price s a) :
    (q).Slow j a s := by
  have w task := h.chasing (h.primary_rows j) task t (h.primary_steady j) u
  constructor
  · rw [get_primary]; exact (w .solve).fst
  · rw [ring_primary]
    intro x
    rw [Pi.sub_apply, Pi.smul_apply, KC.smul_def, mul_comm _ (a x)]
    exact (w .solve).snd x
  · rw [mark_primary]; exact (w .send).fst

omit [ArcTheory] [ElemTheory] [FourierTheory] in
lemma pin_legal {b a} (e : Ask f n p b a) :
    Legal k j.1 true (b, a) := by
  by_cases d : Address f n p
  · have v := h.enter d e.demand e.launch
    rwa [desk_primary, pegged_primary] at v
  · obtain ⟨rfl, rfl⟩ := h.of_ask e d
    exact Legal.zero

end

lemma audible [IntegrationTheory] [GenericTheory] : (q).Audible := by
  intro j n b e p u x
  rw [ring_primary]
  exact (h.hears (h.primary_rows j) (h.pin_legal j e) (h.primary_steady j) u x).mono
    (add_le_add le_rfl (by xpay f.c.y.pos []))

end Mounted

/-! ## Bare guard -/

namespace Arsenal
open Set
variable {s : Kiosk} {Λ : K} (h : Arsenal s Λ)
include h

lemma glow_lifts {U V : Type} [Reps U V] {t : Set U} {i : U → s.Stop} {l : U → Label}
    (e : ∀ u ∈ t, Trial s (i u) (l u)) (a : LiftsOn i t) (b : LiftsOn l t) :
    LiftsOn (fun u => s.ohm (i u) Λ (l u)) t ∧
    LiftsOn (fun z => s.leader (i z.1) Λ (l z.1) z.2) (t ×ˢ univ) ∧
    LiftsOn (fun z => s.mark (i z.1) Λ (l z.1) true false z.2) (t ×ˢ univ) := by
  have w u m := h.trial (e u m)
  obtain ⟨d, v, w'⟩ := h.lift w false (fun _ _ => .zero) (a := fun _ => 1) (by simp)
    a b (.const _) (.const _)
  exact ⟨v.re.congr (fun _ m => by dsimp only; rw [(h.held (w _ m)).scalar]; simp),
    d.congr (fun _ m => by rw [← (h.held (w _ m.1)).column]), w'⟩

lemma ohm_arc {i} {l : K → Label} (e : ∀ t ∈ delta, Trial s i (l t)) (a : Arc l) :
    Arc (fun t => s.ohm i Λ (l t)) :=
  (h.arc (a := fun _ => 1) e (fun _ _ => .zero) (fun _ _ => ⟨.zero, .one⟩)
    a (fun _ => .const _) (.const _)).2.1.re.congr
      (fun _ m => by dsimp only; rw [(h.held (h.trial (e _ m))).scalar]; simp)

lemma guard : Guard s (fun i => s.ohm i Λ) where
  lifts := (h.glow_lifts (fun _ m => m) (.fst .id) (.snd .id)).1
  arc := h.ohm_arc
  estimate e := ⟨(h.approximate e).1.mono (by xpay s.c.y.pos []),
    fun m => ((h.approximate e).2 m).mono (by xpay s.c.y.pos [])⟩

end Arsenal

/-! ## Book certification -/

def Tiny (t : Kiosk) (Λ : K) (o : Folio t) : Prop :=
  ∀ j, Price (t.c.f * t.c.m.v 220) (t.ohm j.1 Λ (o.lab j))

namespace Mounted
variable {Λ : K} {o : Folio f.toKiosk} (h : Mounted f Λ o) (tiny : Tiny f.toKiosk Λ o)
include h

variable [ArcTheory] [PlaneTheory] [ElemTheory] [ModeTheory] [Geo.MeridianTheory]
  [TransferTheory] [FilterTheory] [FourierTheory] [IntegrationTheory] [GenericTheory]

local notation "q" => binder f Λ o

include tiny in
lemma column (j) : (q).Column j := by
  have t := h.vivid.trial j
  have s := h.trial t
  have a : Draped k j.1 0 ((q).wave j) := h.lamp_drape s .solve
  have b : Draped k j.1 0 ((q).pin j) := h.lamp_drape s .send
  have w := h.first (h.primary_rows j)
  exact
    { wave := by
        rw [get_primary, w]
        exact funext fun _ => one_smul KC _
      pin := by
        rw [mark_primary, w]
        exact funext fun _ => one_smul KC _
      impedance := by
        rw [ring_primary, w]
        exact funext fun _ => one_mul _
      small := tiny j
      normalization := (h.mass_pos j.1).mono (by xpay f.c.y.pos [])
      yard := (h.held s).yard
      core := by
        rintro x y (m | m)
        · simpa using a.core m
        · simpa using b.core m
      glow := h.lane_glow a
      pin_glow := h.lane_glow b
      price := h.pol_price t
      wide := h.pol_uniform t
      deck := h.pol_deck t
      polar := h.polarized t
      approximation := by
        rintro ⟨x, y⟩
        rw [Pi.sub_apply, Book.glint, h.charge]
        exact h.glint h.paidΛ t (h.vivid.pitch j) x y }

include tiny

open Set

lemma pilot : (q).Pilot := by
  obtain ⟨a, b, d⟩ := h.glow_lifts (t := univ) (fun j _ => h.vivid.trial j) (.fst .id) h.vivid.lab
  have lf : Lifts (fun z : f.Glider × K => (z.1.1, o.lab z.1, z.2)) :=
    .pair (.fst (.fst .id)) (.pair (LiftsOn.id.fst.post h.vivid.lab) (.snd .id))
  have lf' := h.lift_pol.comp lf (fun z _ => (h.vivid.trial z.1).positive.ne')
  exact
    { column := h.column tiny
      prism := fun i => ⟨h.rate_limited i, h.rate_good i, h.rate_uniform i, h.rate_deck i⟩
      slow := fun j => h.slow_book j
      lift_wave := b.mono (fun _ _ => ⟨trivial, trivial⟩)
      lift_pin := d.mono (fun _ _ => ⟨trivial, trivial⟩)
      lift_impedance := a
      lift_mass := LiftsOn.id.fst.post h.lift_mass
      lift_rate := h.lift_rate
      lift_pol := lf' }

lemma certify {L} (e : Checks f Λ o L) : (q).OK L :=
  ⟨h.geometry, h.act e, h.pilot tiny⟩

end Mounted

end
/-! ## Check of the gliding equation -/

open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Harmonic projection through momentum -/

open Set Filter

namespace Time

variable (c : Chance) (n : Pair)
variable {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V] [Module KC V]

def rot (t : Pair) (p : Place) : Place := p + (wind c t, 0)

def orbit (f : Place → V) (p : Place) (t : Pair) := f (rot c t p)

/-- Harmonic projector on time. Defined also on nonperiodic data. -/
def sweep (f : Place → V) (p : Place) := fourierCoeffZ (orbit c f p) n

structure Tube {S : Type} [Reps V S] (A : Set Place) (f : Place → V) : Prop where
  lift : LiftsOn (Function.uncurry (orbit c f)) (A ×ˢ univ)
  hol (t) : Hol (fun q => f (rot c t q)) A

@[simp] lemma rot_snd (t p) : (rot c t p).2 = p.2 := by simp [rot]

@[simp] lemma rot_zero (p) : rot c 0 p = p := by simp [rot, wind]

lemma lift_rot : Lifts (Function.uncurry (rot c)) :=
  LiftsOn.id.snd.add ((LiftsOn.id.fst.post lift_wind).pair (.const _))

lemma sweep_add (f g : Place → V) (p) :
    sweep c n (fun x => f x + g x) p = sweep c n f p + sweep c n g p :=
  fourierCoeffZ_add ..

lemma sweep_zero (p) : sweep c n (fun _ => (0 : V)) p = 0 := fourierCoeffZ_zero _

lemma sweep_congr {f g : Place → V} {p} (e : ∀ t, f (rot c t p) = g (rot c t p)) :
    sweep c n f p = sweep c n g p := by
  rw [sweep, sweep, show orbit c f p = orbit c g p from funext e]

variable [IsScalarTower K KC V]

lemma sweep_smul (z : KC) (f : Place → V) (p) :
    sweep c n (fun x => z • f x) p = z • sweep c n f p :=
  fourierCoeffZ_smul ..

lemma sweep_linear {W : Type} [AddCommGroup W] [Module K W] [Prices W] [Arcs W] [Cart W] [Module KC W]
    [IsScalarTower K KC W] (L : V →ₗ[KC] W) (f : Place → V) (p) :
    sweep c n (fun x => L (f x)) p = L (sweep c n f p) :=
  (map_fourierCoeffZ ..).symm

variable {c} {A : Set Place} {f : Place → KM} {p : Place}

section
omit [AddCommGroup V] [Module K V] [Prices V] [Cart V] [Module KC V] [IsScalarTower K KC V]

lemma Tube.mono {S : Type} [Reps V S] {g : Place → V} (h : Tube c A g) {B} (i : B ⊆ A) :
    Tube c B g :=
  ⟨h.lift.mono (fun _ a => ⟨i a.1, trivial⟩), fun t => (h.hol t).mono i⟩

lemma Tube.cycle {S : Type} [Reps V S] {g : Place → V} (h : Tube c A g) (m : p ∈ A) :
    Lifts (orbit c g p) :=
  h.lift.comp ((LiftsOn.const p).pair .id) (fun _ _ => ⟨m, trivial⟩)
end

variable {P : Chance.Covector}

section
variable (h : Tube c A f)
include h

lemma Tube.integrand (m : p ∈ A) :
    LiftsOn (fun t => waveZ (-n) t • orbit c f p t) unitZ.set :=
  ((LiftsOn.const (-n)).pairZ .id).wave.smul ((h.cycle m).mono (subset_univ _))

variable [IntegrationTheory]

lemma Tube.hol_sweep : Hol (sweep c n f) A := by
  unfold sweep
  simp only [fourierCoeffZ_apply]
  exact hol_integralZ (fun t _ => (Hol.const _).smul' (h.hol t))
    (fun _ m => (h.integrand n m).integrableZ)

variable [ArcTheory]

lemma Tube.dp_sweep (m : NearZ p A) (i) : c.dp i (sweep c n f) p = sweep c n (c.dp i f) p := by
  rw [Chance.dp]
  unfold sweep orbit
  simp only [fourierCoeffZ_apply]
  rw [(hasDifZ_integralZ_finite_hol
    (fun t _ => (Hol.const (waveZ (-n) t)).smul' (h.hol t))
    (fun _ m => h.integrand n m) m _).difZ]
  congr 1
  funext t
  rw [(HolAt.const _).difZ_smul' ((h.hol t).atZ m)]
  simp [rot, c.dp_shift]
  rfl

lemma Tube.der_sweep (m : NearZ p A) (static : ∀ t, P (rot c t p) = P p) (i) :
    c.der P i (sweep c n f) p = sweep c n (c.der P i f) p := by
  rw [Chance.der, h.dp_sweep n m, ← sweep_smul, ← sweep_add]
  exact sweep_congr _ _ (fun t => by rw [Chance.der, static])

end

section
variable [TransferTheory] [FilterTheory] [ArcTheory]

lemma Tube.dp (h : Tube c A f) (w : WideZ A) (i) : Tube c A (c.dp i f) := by
  obtain ⟨r, v⟩ := w
  refine ⟨?_, fun t => ((h.hol t).hol_difZ_const ⟨r, v⟩ (c.velocity i)).congr
    (fun _ _ => (c.dp_shift ..).symm)⟩
  exact (LiftsOn.difZ_family (r := r) (U := A ×ˢ univ)
    (f := fun z : Place × Pair => fun q => f (rot c z.2 q)) (a := Prod.fst)
    (h.lift.comp (LiftsOn.id.snd.pair (LiftsOn.id.fst.snd))
      (fun _ hz => ⟨v _ hz.1.1 hz.2, trivial⟩))
    (fun _ m => (h.hol _).mono (v _ m.1))
    LiftsOn.id.fst (.const (c.velocity i))).congr (fun _ _ => (c.dp_shift ..).symm)

lemma Tube.der (h : Tube c A f) (g : Tube c A P) (w : WideZ A) (i) :
    Tube c A (c.der P i f) :=
  ⟨(h.dp w i).lift.add (((LiftsOn.const KC.I).mul (g.lift.apply i).ofK).smul h.lift),
    fun t => (c.hol_der (h.hol t) (g.hol t) w i).congr (fun _ _ => (c.der_shift ..).symm)⟩

lemma Tube.pack (h : Tube c A f) (g : Tube c A P) (w : WideZ A) :
    Tube c A (c.pack P f) :=
  ⟨h.lift.pair (.pair (.pi fun i => (h.der g w i).lift) (.pi fun i => .pi fun j =>
    ((h.der g w j).der g w i).lift)),
   fun t => (c.hol_pack (h.hol t) (g.hol t) w).congr (fun _ _ => (c.pack_shift ..).symm)⟩

variable [IntegrationTheory]

lemma Tube.pack_sweep (h : Tube c A f) (g : Tube c A P) (w : WideZ A)
    (static : ∀ q t, P (rot c t q) = P q) (m : p ∈ A) :
    c.pack P (sweep c n f) p = sweep c n (c.pack P f) p := by
  let val : Bare.Jet →ₗ[KC] KM := LinearMap.fst ..
  let fst := (LinearMap.fst KC _ _).comp (LinearMap.snd KC _ _) (M₁ := Bare.Jet)
  let snd := (LinearMap.snd KC _ _).comp (LinearMap.snd KC _ _) (M₁ := Bare.Jet)
  refine Prod.ext (sweep_linear _ _ val (c.pack P f) p) (Prod.ext
    (funext fun i => Eq.trans (h.der_sweep n (w.near m) (static p) i)
      (sweep_linear _ _ ((LinearMap.proj i).comp fst) (c.pack P f) p))
    (funext fun i => funext fun j => Eq.trans ?_
      (sweep_linear _ _ ((LinearMap.proj j).comp ((LinearMap.proj i).comp snd)) (c.pack P f) p)))
  exact Eq.trans (c.der_congr (Filter.mem_of_superset (w.near m) (fun q a =>
    h.der_sweep n (w.near a) (static q) j)) rfl i)
    ((h.der g w j).der_sweep n (w.near m) (static p) i)

end

section
variable (c) (Λ : KC)

def test : KM →ₗ[KC] KM where
  toFun := lightTest
  map_add' _ _ := by ext i j : 1; by_cases h : i = 1 ∨ j = 1 <;> simp [lightTest, h]
  map_smul' _ _ := by ext i j : 1; by_cases h : i = 1 ∨ j = 1 <;> simp [lightTest, h]

def bar (p : Place) : Bare.Jet →ₗ[KC] KM where
  toFun := Bare.linear Λ (c.volume p) (c.spot p)
  map_add' x y := (EE.linDensity_linear ..).add x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2
  map_smul' a x := (EE.linDensity_linear ..).smul a x.1 x.2.1 x.2.2

lemma rot_met (t p) : c.met (rot c t p) = c.met p := by
  simp [Chance.met, Chance.gp, mid]

lemma rot_spot (t p) : c.spot (rot c t p) = c.spot p := by
  rw [rot, Chance.spot, c.pack_shift, show (fun x => c.met (x + (wind c t, 0))) = c.met from
    funext (rot_met c t)]
  rfl

lemma rot_lin (t) :
    c.lin Λ P f (rot c t p) = bar c Λ p (c.pack P f (rot c t p)) := by
  rw [Chance.lin, rot_spot, show c.volume (rot c t p) = c.volume p by
    simp [Chance.volume, Chance.gp, mid]]
  rfl

lemma lin_zero (s : f =ᶠ[nhdsZ p] fun _ => 0) : c.lin Λ P f p = 0 :=
  show bar c Λ p (c.pack P f p) = 0 by rw [c.pack_congr s (EventuallyEq.refl ..),
    c.pack_zero, map_zero]

end

structure SpinAt (c : Chance) (f : Place → KM) (p : Place) : Prop where
  lifts : Lifts (orbit c f p)
  loop : PeriodicZ (orbit c f p)

namespace SpinAt

lemma add {g} (h : SpinAt c f p) (w : SpinAt c g p) : SpinAt c (fun q => f q + g q) p :=
  ⟨h.lifts.add w.lifts, fun x _ m => congrArg₂ (· + ·) (h.loop x _ m) (w.loop x _ m)⟩

lemma linear (h : SpinAt c f p) (L : KM →ₗ[KC] KM) : SpinAt c (fun q => L (f q)) p :=
  ⟨h.lifts.linear (L.restrictScalars K), fun x _ m => congrArg L (h.loop x _ m)⟩

lemma inj [FourierTheory] {g} (h : SpinAt c f p) (w : SpinAt c g p)
    (eq : ∀ k, CartInt k → sweep c k f p = sweep c k g p) :
    f p = g p := by
  simpa [orbit] using congrFun (fourierCoeffZ_inj h.lifts h.loop w.lifts w.loop eq) 0

end SpinAt

lemma rot_add (c : Chance) (x y p) : rot c (x + y) p = rot c y (rot c x p) := by
  simp [rot, wind_add, add_assoc]

def Looping (c : Chance) (f : Place → KM) : Prop :=
  ∀ p t, CartInt t → f (rot c t p) = f p

lemma spin (h : Lifts f) (l : Looping c f) : SpinAt c f p :=
  ⟨((LiftsOn.id.pair (.const p)).post (lift_rot c)).post h, fun x _ m => by
    rw [orbit, orbit, rot_add, l _ _ m]⟩

namespace Tube

variable (h : Tube c A f) (m : NearZ p A) (static : ∀ q t, P (rot c t q) = P q)
    (holP : HolAt P p)
include h m static holP

variable [ArcTheory]

lemma common : ∃ r : ℝ, Tube c (disc r p) f ∧ Tube c (disc r p) P := by
  obtain ⟨s, g⟩ := holP
  obtain ⟨r, i⟩ : NearZ p (A ∩ disc s p) :=
    Filter.inter_mem (f := nhdsZ p) m (show NearZ p _ from ⟨s, subset_rfl⟩)
  have v := g.mono (i.trans inter_subset_right)
  exact ⟨r, h.mono (i.trans inter_subset_left),
   ⟨(v.lifts_disc.comp LiftsOn.id.fst (fun _ a => a.1)).congr (fun _ _ => (static ..).symm),
    fun _ => v.congr (fun _ _ => (static ..).symm)⟩⟩

variable [TransferTheory] [FilterTheory]

lemma sweep_pack [IntegrationTheory] :
    sweep c n (c.pack P f) p = c.pack P (sweep c n f) p := by
  obtain ⟨_, v, u⟩ := h.common m static holP
  exact (v.pack_sweep _ u (.disc ..) static mem_disc_self).symm

lemma sweep_lin [IntegrationTheory] (Λ : KC) :
    sweep c n (c.lin Λ P f) p = c.lin Λ P (sweep c n f) p := by
  change _ = bar c Λ p (c.pack P _ p)
  rw [← h.sweep_pack _ m static holP, ← sweep_linear]
  exact sweep_congr _ _ (rot_lin c Λ)

lemma spin_lin (l : Looping c f) (Λ : KC) : SpinAt c (c.lin Λ P f) p := by
  obtain ⟨_, v, u⟩ := h.common m static holP
  refine ⟨(((v.pack u (.disc ..)).cycle mem_disc_self).linear
    ((bar c Λ p).restrictScalars K)).congr (fun _ _ => (rot_lin ..).symm), ?_⟩
  intro x t z
  rw [orbit, rot_add, rot_lin, show rot c t (rot c x p) = rot c x p + _ from rfl, c.pack_shift,
    show (fun x => f (x + (wind c t, 0))) = f from funext fun x => l x t z,
    show (fun x => P (x + (wind c t, 0))) = P from funext fun x => static x t]
  rfl

end Tube

/-! Projection of legal data. -/

variable {k : Kiosk} {i : k.Stop} {pin : Bool} {b : Pairing}
    (h : k.c.Valid) (e : Legal k i pin b)
include h e

lemma legal_loop : Looping k.c b.1 := by
  rintro ⟨p, z⟩ t a
  have d : k.c.Loop (wind k.c t) := (dial_loop _).mp (by rwa [dial_wind h])
  simpa [rot, spun, slice] using (e.reel.clock z).deck d p

lemma legal_spin : SpinAt k.c b.1 p := spin e.reel.lift (legal_loop h e)

variable [FourierTheory] {n} (a : CartInt n)
include a

lemma legal_sweep (p) :
    sweep k.c n b.1 p = waveZ n (dial k.c p.1) • (pieces k.c n b).1 p.2 := by
  have w := e.reel.clock p.2
  refine Eq.trans ?_ (fourierCoeffZ_translate w.spin (w.loop h) (dial k.c p.1) a)
  rw [sweep]
  congr 1
  funext t
  cases p
  simp [orbit, rot, spun, slice, wind_add, wind_dial h, add_comm]

lemma legal_sleep (no : ¬ Plays k.c n) :
    sweep k.c n b.1 = fun _ => 0 := by
  funext p
  have w := ((e.reel.clock p.2).sheet h)
  rw [legal_sweep h e a, show (pieces k.c n b).1 p.2 = 0 from
    by_contra (fun z => no (w.data a z)), smul_zero]

end Time

/-! ## Dressed harmonic -/

open Time J

variable {f : Gateway} {o : Folio f.toKiosk}

local notation "k" => f.toKiosk
local notation "c" => f.c
local notation "B" => f.c.y.pos
variable {n : ℕ} {ℓ : f.register.Label}
local notation "χ" => f.road.chirp ℓ
local notation "P" => f.road.momentum ℓ
local notation "i" => desk f ℓ
local notation "l" => motif f o ℓ

namespace Lit

variable (h : Lit f o) (d : Address f n ℓ)
include h d

lemma local_phase (u : K4) (m : Price f.c.dfee (u 2)) :
    (χ).phase c 0 u = f.song i l u := by
  let G : Label →+ K :=
    { toFun := fun t => f.song i t u
      map_zero' := by simp [Kiosk.song, toneOf, Label.b, Label.q, Label.ell]
      map_add' := by intros; simp [Kiosk.song, toneOf, Label.b, Label.q, Label.ell]; ring }
  rw [Road.chirp_phase, Road.phase, Score.read, d.noD, d.noE]
  simp only [Word.zero_dot, zero_add]
  change _ = G (ℓ.G.dot o.lab)
  rw [Word.map_dot]
  refine Word.dot_congr _ (fun j a => ?_)
  change (f.g j).phase _ _ _ = f.song _ _ _
  rw [h.phase j _ m, d.here j (Finsupp.mem_support_iff.mp a)]

lemma space [ArcTheory] {u : K4} (m : f.c.Halo (f.xSlot i) (u 2)) :
    HolAt (χ).space (u 2, u 3) := by
  refine ⟨0.02 * f.c.ω, f.road.hol_space ℓ ?_ ?_ ?_⟩
  · simp [d.noD]
  · simp [d.noE]
  · intro j _
    change Hol (f.g j).space _
    rw [h.lit]
    exact (h.nails h.vivid).hol _ _ _ (h.halo_near _ m)

variable (f ℓ) in
def rest (r : Pair) (a : KV 3) :=
  - ((χ).tone * a 0 + (χ).freq * a 1 + sideband c r * a 0 + r.2 * a 2)

variable {u : K4} (m : f.c.Halo (f.xSlot (desk f ℓ)) (u 2)) (a : KV 3)
include m

lemma harmony (r : Pair) :
    (χ).arg 1 (eval c (rest f ℓ r a) a u) +
        2 * K.pi * pairZ r (dial c (f.c.place a u).1) =
      f.song i (pitch i l r) u + -(sideband c r) * f.refrain i (u 2, u 3) := by
  have g := h.halo_near _ m
  have v : Price f.c.dfee (u 2) := g.mono (by xpay B [])
  rw [Chirp.arg_eval, dial_dual, mul_div_cancel₀ _ tau_price.ne_zero, pitch, pushTone,
    h.song_shift, ← h.local_phase d u v, h.normal_tz i u v]
  simp only [rest, Chirp.phase, T.Glide.slide, Chance.place, Pi.zero_apply, Pi.add_apply,
    Matrix.cons_val_zero, Kiosk.refrain]
  ring

lemma dress [FourierTheory] {b} {pin} (e : Legal k i pin b) {r} (g : CartInt r) :
    (χ).wave 1 (sweep c r b.1) (eval c (rest f ℓ r a) a u) = linSong k i l r b u := by
  rw [Chirp.wave]
  change _ • sweep c r b.1 (f.c.place a u) =
    KC.phase (f.song i (pitch i l r) u) • catchUp i (-(sideband c r)) (u 2, u 3) •
      (pieces c r b).1 _
  rw [legal_sweep h.toValid e g, waveZ, KC.wave, ← mul_smul, ← KC.phase_add, h.harmony d m,
    KC.phase_add, mul_smul]
  rfl

end Lit

/-! Conversion from cylindrical jet to pocket jet. -/

def fieldJet (g : MF) (u : K4) : Bare.Jet := (g u, EE.Spot.dm g u, EE.Spot.ddm g u)

variable [ArcTheory]

omit [Request] [Design] [Forecast] in
lemma field_dm {g : MF} {u} (h : HolAt g u) (j) :
    EE.Spot.dm g u j = difZ g u (Pi.single j 1) := by
  ext a b : 1
  have t : HolAt (fun v x y => g v x y) u := h
  exact (((t.hasDifZ _).apply a).apply b).difZ

lemma field_cyl (s : Chance) {u : K4} {θ : K} {a : KV 3} {g : MF} {w : Cyl → KM}
    (h : HolAt g u) (e : g =ᶠ[nhdsZ u] fun v => w (eval s θ a v)) :
    fieldJet g u = s.jet w (eval s θ a u) := by
  refine Prod.ext (mem_of_mem_nhdsZ (S := {v | g v = w (eval s θ a v)}) (x := u) e)
    (Prod.ext (funext fun j => ?_) (funext fun j => funext fun t => ?_))
  · change EE.Spot.dm g u j = dx _ j _ _
    rw [field_dm h, dx_eval, difZ_congr e]
  · change EE.Spot.dm (fun v => EE.Spot.dm g v t) u j = dx _ j (dx _ t w) _
    have r : (fun v => EE.Spot.dm g v t) =ᶠ[nhdsZ u] fun v => difZ g v (Pi.single t 1) :=
      h.eventually.mono (fun _ d => field_dm d t)
    rw [field_dm ((h.holAt_difZ_const _).congr r.symm), dx_eval, difZ_congr r]
    refine difZ_congr ?_ _
    filter_upwards [eventually_eventually_nhdsZ e] with v z
    rw [difZ_congr z, dx_eval]

omit [ArcTheory] in
lemma evalHol (s : Chance) (θ a) (u) : HolAt (eval s θ a) u := by
  unfold eval Chance.place Ann.pocket
  simp only [Plane.getFour]
  simp only [div_eq_mul_inv]
  exact .pair (.const _) (.pair ((((HolAt.id.apply 1).mul (.const _)).mul (.const _)).add
    (.const _)) (.pair (.pair ((((HolAt.id.apply 0).mul (.const _)).mul (.const _)).add
      (.const _)) (.const _)) (.pair (HolAt.id.apply 2) (HolAt.id.apply 3))))

variable {u : K4}

omit [ArcTheory] in
lemma persist {s : Chance} {x} (m : s.Halo x (u 2)) :
    ∀ᶠ v in nhdsZ u, s.Halo x (v 2) := by
  refine ⟨s.haloWidth, fun v z => m.trans ?_⟩
  exact (mem_disc.mp z).price.apply 2

variable [PocketTheory]

namespace Planted

variable {j : f.Stop} (h : Planted f.toKiosk)
include h

omit [ArcTheory] in
lemma cyl_gp (m : f.c.Halo (f.xSlot j) (u 2)) (a) : f.c.b.gPocket u = f.c.gp (f.c.place a u) := by
  have v : mid (f.c.place a u) = T.Glide.slide (-u 0) (-u 1) u := by
    funext t
    fin_cases t <;> simp [mid, Chance.place, T.Glide.slide]
  rw [Chance.gp, v, h.rg.pocket_slide (h.zone_band (h.near_zone (h.halo_near _ m)))]

lemma cyl_spot (m : f.c.Halo (f.xSlot j) (u 2)) (Λ a) :
    fieldJet (f.studio Λ).gc u = f.c.spot (f.c.place a u) := by
  have t : HolAt f.c.b.gPocket u :=
    ⟨_, h.rg.pocket_reg.hol _ (h.zone_band (h.near_zone (h.halo_near _ m)))⟩
  refine Eq.trans (field_cyl c (t.linear (Algebra.linearMap K KC).mapMatrix) ?_)
    (f.c.jet_place f.c.met (eval c 0 a u))
  exact (persist m).mono (fun _ z => congrArg (Algebra.linearMap K KC).mapMatrix (h.cyl_gp z a))

lemma cyl_lin (m : f.c.Halo (f.xSlot j) (u 2)) (Λ) {g : MF} {θ a} {w : Cyl → KM}
    (s : HolAt w (eval c θ a u)) (e : (fun v => w (eval c θ a v)) =ᶠ[nhdsZ u] g) :
    (f.studio Λ).L g u = bar c Λ (f.c.place a u) (f.c.jet w (eval c θ a u)) := by
  have vol : (f.studio Λ).mu u = f.c.volume (f.c.place a u) := by
    rw [Chance.volume, ← h.cyl_gp m]
    have bnd := h.zone_band (h.near_zone (h.halo_near _ m))
    have s : (f.c.b.gPocket u).det ≤ 0 := by
      rw [h.rg.pocket_pull bnd, Matrix.det_smul]
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      rw [T.Glide.pull, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        mul_right_comm, ← sq]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h.rg.cart_det (h.rg.toCharted.into bnd)).le
    change (K.sqrt |(f.c.b.gPocket u).det| : KC) = _
    rw [abs_of_nonpos s]
  change Bare.linear (Λ : KC) ((f.studio Λ).mu u) (fieldJet (f.studio Λ).gc u)
    (fieldJet g u) = _
  rw [vol, h.cyl_spot m Λ a, field_cyl c ((s.comp (evalHol ..)).congr e) e.symm]
  rfl

end Planted

/-! ## From station to winding -/

namespace Planted

omit [PocketTheory]

variable (h : Planted f.toKiosk) {j : f.Stop} {pin : Bool} {b : Pairing} (e : Legal f.toKiosk j pin b)
include h e

variable {p : Place}

omit [ArcTheory] in
lemma dark (m : ¬ f.c.Halo (f.xSlot j) p.2.1) :
    b.1 =ᶠ[nhdsZ p] fun _ => 0 := by
  refine ⟨f.c.haloWidth, fun q z => by_contra (fun a => m ?_)⟩
  exact ((h.halo_iff ..).mpr ((e.reel.sleeve q.1).core (z := q.2) a)).trans
    (Chance.Halo.symm (mem_disc.mp z).price.snd.fst)

omit h in
lemma lane_tube : Tube c (square c .regular p) b.1 := by
  have w q : Hol b.1 (square c .regular q) :=
    hol_prod (fun t _ => (e.reel.sleeve t).hol ..) (fun z _ => (e.reel.clock z).hol ..)
  refine ⟨((LiftsOn.id.snd.pair (.fst .id)).post (lift_rot c)).post e.reel.lift, ?_⟩
  intro t
  unfold rot
  refine (w (p + (wind c t, 0))).comp (Hol.id.add (.const _)) (fun q z => ?_)
  rcases z with ⟨t₀, z⟩
  exact ⟨mem_disc.mpr (by simpa using mem_disc.mp t₀), by simpa⟩

omit [ArcTheory] h e in
lemma near_sq (s : Chance) (w p) : NearZ p (square s w p) :=
  (WideZ.prod (.disc ..) (.prod (.disc ..) (.disc ..))).near
    ⟨mem_disc_self, mem_disc_self, mem_disc_self⟩

end Planted

namespace Lit
open Planted

variable [ElemTheory] [IntegrationTheory] [FourierTheory]
variable (h : Lit f o) (d : Address f n ℓ)
include h d

lemma dressed_lin (Λ : K) (m : f.c.Halo (f.xSlot i) (u 2)) {pin b}
    (e : Legal k i pin b) {r} (g : CartInt r) (a : KV 3) :
    (χ).wave 1 (f.c.lin Λ P (sweep c r b.1)) (eval c (rest f ℓ r a) a u) =
      (f.studio Λ).L (linSong k i l r b) u := by
  let z := eval c (rest f ℓ r a) a u
  have sp : HolAt (χ).space z.2.2.2 := h.space d m
  have sb : HolAt (sweep c r b.1) z.2.2 := ((lane_tube e).hol_sweep r).atZ (near_sq ..)
  rw [h.cyl_lin m Λ ((χ).holAt_wave 1 sp sb)
    ((persist m).mono (fun _ v => h.dress d v a e g)), (χ).jet_wave c 1 sp sb,
    Chirp.wave, Chirp.wave, map_smul]
  rfl

end Lit

namespace Mounted
open Planted

variable [ElemTheory] [IntegrationTheory] [FourierTheory]
variable {Λ : K} (h : Mounted f Λ o)
include h

section
variable (w : n ≤ f.c.wall) (d : Address f n ℓ)
  {b} (e : Legal f.toKiosk (desk f ℓ) (pegged f ℓ) b) (j : Bool)
include w d e

local notation "y" => play f Λ o ℓ j Task.solve b
local notation "v" => play f Λ o ℓ j Task.send y
local notation "L" => f.c.lin Λ P

lemma refrain (m : f.c.Halo (f.xSlot i) (u 2)) {r} (g : CartInt r) (a : KV 3) :
    test (L (sweep c r (y).1) (f.c.place a u) + sweep c r b.1 (f.c.place a u)) =
      test (sweep c r (v).1 (f.c.place a u)) := by
  have s := h.address_rows w d
  have ey := h.legal j .solve s e
  have ev := h.legal j .send s ey
  by_cases t : Plays c r
  · have z := h.equation j s e g t m
    dsimp only at z
    rw [← h.dressed_lin d Λ m ey g a, ← h.dress d m a e g, ← h.dress d m a ev g,
      Chirp.wave, Chirp.wave, Chirp.wave, ← smul_add] at z
    change test _ = test _ at z
    rw [map_smul, map_smul] at z
    exact smul_right_injective _ (KC.phase_ne_zero _) z
  · rw [legal_sleep h.toValid ey g t, legal_sleep h.toValid e g t,
      legal_sleep h.toValid ev g t, lin_zero _ _ (EventuallyEq.refl ..), zero_add]

lemma check [TransferTheory] [FilterTheory] (p) :
    test (L (y).1 p + b.1 p) = test ((v).1 p) := by
  have s := h.address_rows w d
  have ey := h.legal j .solve s e
  have ev := h.legal j .send s ey
  by_cases m : f.c.Halo (f.xSlot i) p.2.1
  · have m' : f.c.Halo (f.xSlot i) (mid p 2) := m
    have sec : f.c.place (sky (origin p)) (mid p) = p :=
      congrArg (fun z : Cyl => z.2.2) (eval_sky c (origin p))
    have static q t : P (rot c t q) = P q := by simp [Road.momentum, Chance.momentum]
    have holP : HolAt P p := (χ).holAt_momentum c (h.space d m')
    have spins := (lane_tube ey).spin_lin (near_sq ..) static holP (legal_loop h.toValid ey) Λ
    refine ((spins.add (legal_spin h.toValid e)).linear test).inj
      ((legal_spin h.toValid ev).linear test) ?_
    intro r g
    rw [sweep_linear, sweep_linear, sweep_add, (lane_tube ey).sweep_lin _ (near_sq ..) static holP,
      ← sec]
    exact h.refrain w d e j m' g _
  · rw [lin_zero _ _ (h.dark ey m), eq_of_eventuallyEq_nhdsZ (h.dark e m),
      eq_of_eventuallyEq_nhdsZ (h.dark ev m), zero_add]

end

lemma checks [TransferTheory] [FilterTheory] :
    Checks f Λ o (fun ℓ => f.c.lin Λ (f.road.momentum ℓ)) where
  zero _ := funext fun _ => lin_zero _ _ (EventuallyEq.refl ..)
  solves w d _ e j p := h.check w d e j p

end Mounted

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider
