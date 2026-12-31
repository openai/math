module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode.Harness

/-!
# The polar firebox

Packaging launch data in a local, renderable operation. Focus may
be provisionally understood as an explicit function of first jets; we
explain its effect later at the torque calculation. We also extend
the data from a neighborhood of the field to all launch labels:
we will want uniform widths, but the actual launch is designed
only for this particular slab.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Dime ZoomCalc.ZRead KArith
open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix
open DSL Geod Filter Set ZoomCalc.BigZ
set_option linter.unusedSectionVars false -- uniform contract hypotheses internally

/-! ## Focus; extending the charge -/

section
variable {T : Type} [Field T]

/-- Target kappa to set a desired rate of change in the leaf screen,
using as input the corresponding rate for the central screen. -/
@[dime_expand] def key (B : Bay T) (rate : T) := (rate - 1 / B.e) / 2

/-- The focus to set this kappa. -/
@[dime_expand] def keyFocus (B : Bay T) (k d : T) := B.s ^ 2 * k - B.s * d

/-- Derivative of a Gram diagonal entry, given derivative of metric
and derivative of vector. -/
@[dime_expand] def gramRate (g dg : Mat4 T) (x dx : V4 T) :=
  bil dg x x + 2 * bil g dx x

def clip (o : Tools T) (r x : T) :=
  (o.rise (100 * (r - x)) * o.rise (100 * (r + x))) * x

def clamp (o : Tools T) (l : Launch T) : Launch T :=
  ![l 0, clip o 0.99 (l 1), clip o 2.99 (l 2)]

def crop (B : Bay T) (o : Tools T) (l : Launch T) :=
  clamp o (B.normLabel l)

def chargeOf (B : Bay T) (o : Tools T) (data : Launch T → V4 T × T × T) : Charge T where
  lead l := (data (crop B o l)).1
  tilt l := (data (crop B o l)).2.1
  focus l := (data (crop B o l)).2.2

end

namespace Raw
variable (τ : ℝ) (B : Bay ℝ) (g : Background ℝ) (c : Conduit ℝ) (l : Launch ℝ)

def dnorm (v : Launch ℝ) : Launch ℝ :=
  ![v 0, v 1 / (B.s * B.h), v 2 / B.p]

def rate :=
  gramRate (g (B.start plain l))
    (Render.difZ τ g (B.start plain l) (bolt B plain g c l))
    (needle B plain g c l)
    (Render.difZ τ (bolt B plain g c) l (dnorm B (vane B plain g c l)))

def knob := key B (rate τ B g c l)

def focus :=
  keyFocus B (knob τ B g c l)
    (Render.difZ τ (tilt B plain g c) l (dnorm B (vane B plain g c l)))

def data :=
  (bolt B plain g c l, tilt B plain g c l, focus τ B g c l)

def charge := chargeOf B plain (data τ B g c)

end Raw

section
variable [Zoom] (B : Bay K) (g : Background K) (c : Conduit K) (l : Launch K)

@[dime_expand] def rate :=
  gramRate (g (B.start gloss l))
    (difZ g (B.start gloss l) (bolt B gloss g c l))
    (needle B gloss g c l)
    (difZ (bolt B gloss g c) l (B.dnorm (vane B gloss g c l)))

@[dime_expand] def knob := key B (rate B g c l)

@[dime_expand] def focus :=
  keyFocus B (knob B g c l)
    (difZ (tilt B gloss g c) l (B.dnorm (vane B gloss g c l)))

@[dime_expand] def data :=
  (bolt B gloss g c l, tilt B gloss g c l, focus B g c l)

def charge := chargeOf B gloss (data B g c)

def fan : Fan K := ⟨B, g, charge B g c⟩
end

def engine : Firebox where
  raw τ s := Raw.charge τ s.bay s.g s.wall
  zoom s := charge s.bay s.g s.wall

variable [Zoom] [GenericTheory] [ArcTheory] [ElemTheory] [KerrK.Theory]

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {l : Launch K}
  (h : Gate f B g c w) (hl : Wide l)
include h hl

lemma vane_cost : size (B.dnorm (vane B gloss g c l)) ≤ 1 / (B.s * B.p ^ 2) := by
  simp [Bay.dnorm, vane]
  pay h [h.launch hl]

lemma data_size : size (data B g c l) ≤ 1 / B.p ^ 8 := by
  rw [data, focus, keyFocus, sub_eq_add_neg]
  pay h [h.vane_cost hl, h.launch hl, h.cost_metric (h.band hl)]

lemma data_price : Price 0 (data B g c l) := by
  apply Cart.price_size.mp
  refine Price.of_le ?_ (Cart.size_nonneg _) (h.data_size hl)
  zprice [h.grain]

end Gate

/-! ## Clipping -/

section
variable {r x : K}

lemma clip_zero (h : r ≤ |x|) : clip gloss r x = 0 := by
  simp only [clip, gloss]
  rcases le_abs.mp h with e | e
  · rw [K.smoothTransition.zero_of_nonpos (by karith [e]), zero_mul, zero_mul]
  · have t : 100 * (r + x) ≤ 0 := by karith [e]
    rw [K.smoothTransition.zero_of_nonpos t, mul_zero, zero_mul]

lemma clip_eq (h : |x| ≤ r - 0.01) : clip gloss r x = x := by
  simp only [clip, gloss]
  rw [K.smoothTransition.one_of_one_le (by karith [(abs_le.mp h).2]),
    K.smoothTransition.one_of_one_le (by karith [(abs_le.mp h).1]), one_mul, one_mul]

lemma clip_bound (h : 0 ≤ r) : |clip gloss r x| ≤ r := by
  rcases le_total r |x| with e | e
  · rwa [clip_zero e, abs_zero]
  simp only [clip, gloss, abs_mul, abs_of_nonneg (K.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left
    (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _)).trans (K.smoothTransition.le_one _))).trans e

lemma clip_swirl {X : Type} [Arcs X] {S : Span X} {u : ℝ} {f : X → K}
    (h : Swirl S u f) (hu : 0 ≤ u) (hr : Price 0 r) :
    Swirl S u (fun x => clip gloss r (f x)) := by
  by_cases small : |f S.x| ≤ r + 1
  · have q := h.quiet hu (by zprice +sign [small, hr])
    have R := Quiet.const (S := S) hu hr
    have H := Quiet.const (S := S) hu (show Price 0 (100 : K) from .ofNat _)
    exact (((H.mul (R.sub q)).rise.mul (H.mul (R.add q)).rise).mul q).toSwirl
  push Not at small
  refine (Swirl.const 0).congr (clip_zero (by karith [small])).symm ?_
  intro x hx
  have t := (abs_abs_sub_abs_le_abs_sub ..).trans (faint ((h.moves hx).mono hu))
  exact (clip_zero (by karith [small, (abs_le.mp t).1])).symm

end

lemma clamp_room (l) : Room (clamp gloss l) :=
  ⟨clip_bound (by norm_num), clip_bound (by norm_num)⟩

lemma crop_room (B : Bay K) (l) : Room (crop B gloss l) := clamp_room _

lemma clamp_swirl {X : Type} [Arcs X] {S : Span X} {u : ℝ} {l : X → Launch K}
    (h : Swirl S u l) (hu : 0 ≤ u) :
    Swirl S u (fun x => clamp gloss (l x)) := by
  refine .array fun i => ?_
  fin_cases i
  · exact h.atIdx _
  · exact clip_swirl (h.atIdx 1) hu (by zprice [])
  · exact clip_swirl (h.atIdx 2) hu (by zprice [])

lemma clamp_eq {l x} (h : l ∈ field) (a : High 0 (x - l)) : clamp gloss x = x :=
  ext3 rfl
    (clip_eq (by karith [h.1, (abs_diff a 1).2]))
    (clip_eq (by karith [h.2, (abs_diff a 2).2]))

namespace Purse
variable {f : Fee} {B : Bay K} (p : Purse f B)
include p

lemma table (g : Background K) (c : Conduit K) (x : Launch K) :
    (fan B g c).table x = data B g c (clamp gloss x) := by
  change data B g c (crop B gloss (B.label x)) = _
  rw [crop, p.normLabel_label]

lemma norm_swirl {X : Type} [Arcs X] {S : Span X} {u : ℝ} {l : X → Launch K}
    (h : Swirl S (u + f.β) l) : Swirl S u (fun x => B.normLabel (l x)) :=
  ⟨h.thenHol (B.hol_normLabel _), fun a => p.normLabel (h.moves a)⟩

lemma crop_swirl {X : Type} [Arcs X] {S : Span X} {u : ℝ} {l : X → Launch K}
    (h : Swirl S (u + f.β) l) (hu : 0 ≤ u) :
    Swirl S u (fun x => crop B gloss (l x)) := clamp_swirl (p.norm_swirl h) hu

end Purse

/-! ## Width through launch -/

attribute [local instance low] Pouch.group Pouch.moduleK Pouch.price Pouch.arc Pouch.cart
section
variable {X : Type} [Arcs X] {S : Set X} {a b c d : X → K}

lemma holRoot (h : Hol a S) (p : ∀ x ∈ S, ExactPrice 0 (a x)) :
    Hol (fun x => K.sqrt (a x)) S := by
  intro v hv tv
  have k := h hv tv
  exact hol_sqrt (p _ (tv zero_mem_delta)).low k fun _ t =>
    k.high_sub (fun _ t => (p _ (tv t)).price) t zero_mem_delta

lemma holDiv (h : Hol a S) (k : K) : Hol (fun x => a x / k) S := by
  simp only [div_eq_mul_inv]
  exact h.mul (.const _)

lemma holSeat {z : X → V2 K} (B : Bay K)
    (ha : Hol a S) (hz : Hol z S) (hb : Hol b S) :
    Hol (fun x => seat B (a x) (z x) (b x)) S := by
  simp only [seat_eq]
  refine hol_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact (Hol.const _).mul ha
  · exact hz.apply 0
  · exact (Hol.const _).mul (hz.apply 1)
  · exact (Hol.const _).mul hb

lemma holPut {z : X → V2 K} (hz : Hol z S) :
    Hol (fun x => put 0 0 (z x)) S :=
  hol_pi_iff.mpr (by
    intro i; fin_cases i
    exact .const _
    exact .const _
    exact hz.apply 0
    exact hz.apply 1)

lemma holBil {g : X → Mat4 K} {x y}
    (hg : Hol g S) (hx : Hol x S) (hy : Hol y S) :
    Hol (fun t => bil (g t) (x t) (y t)) S :=
  hx.dotZ (hg.mulVecZ hy)

lemma holTriple (ha : Hol a S) (hb : Hol b S) (hc : Hol c S) :
    Hol (fun x => ![a x, b x, c x]) S :=
  hol_pi_iff.mpr (by intro i; fin_cases i; exact ha; exact hb; exact hc)

lemma holDnorm {f : X → Launch K} (h : Hol f S) (B : Bay K) :
    Hol (fun x => B.dnorm (f x)) S :=
  holTriple (h.apply 0) (holDiv (h.apply 1) _) (holDiv (h.apply 2) _)

lemma holPartial {A B : Type} [Pouch A] [Pouch B]
    {f : K × A → B} {u : ℝ} {z : K × A}
    {v : X → K × A} {d : X → A}
    (h : Hol f (disc u z))
    (hv : Hol v S) (hd : Hol d S) (tv : MapsTo v S (disc u z)) :
    Hol (fun x => difZ (fun y => f ((v x).1, y)) (v x).2 (d x)) S := by
  have k := (h.hol_difZ (.disc _ _)).comp (hv.pair ((Hol.const 0).pair hd))
    (fun _ t => ⟨tv t, mem_univ _⟩)
  refine k.congr fun x _ => ?_
  dsimp only
  rw [← difZ_line, ← difZ_line (f := fun y => f ((v x).1, y))]
  cases v x; simp

end

/-- A display on local budget for launch. -/
structure Booth (f : Fee) (D : Display) (w u : ℝ) (v : K) (l : Launch K) : Prop where
  gates (j) : Gate f D.bay (D.g j) (D.wall j) w
  room : Room l
  local_ok : Damp D v l u

lemma Wide.price {l} (h : Wide l) : Price 0 (l 1) ∧ Price 0 (l 2) := by
  constructor <;> zprice +sign [h.slab.le, h.transverse.le]

lemma quietMask {X : Type} [Arcs X] {S : Span X} {u : ℝ} {l : X → Launch K}
    (a : Quiet S u (fun x => l x 1)) (b : Quiet S u (fun x => l x 2)) (m : Bool) :
    Quiet S u (fun x => mask gloss m (l x)) := by
  have k {c : K} (h : Price 0 c) : Quiet S u (fun _ => c) := .const a.nonneg h
  have s : Price 0 (bitSign m : K) := by unfold bitSign; split <;> zprice []
  have h := k (show Price 0 (10000 : K) from .ofNat _)
  refine (((k (.ofNat _)).mul ((k ?_).sub ((k s).mul a))).rise.mul
    (h.mul (b.sq.sub (k ?_))).rise).mul (h.mul ((k ?_).sub b.sq)).rise
  all_goals zprice []

lemma Purse.price_denoms {f : Fee} {B : Bay K} {l} (p : Purse f B) (hl : Wide l) :
    ExactPrice 0 (B.r (l 1)) ∧ ExactPrice 0 (secant B gloss l) := by
  have r : |B.r (l 1)| ≤ 100 := by pay p [p.axes hl]
  have k : |secant B gloss l| ≤ 100 := by pay p [p.axes hl]
  constructor
  · zprice +sign [r, (p.axes hl).lo_radius]
  · zprice +sign [k, sec_ge B l]

namespace Booth
variable {f : Fee} {D : Display} {w u : ℝ} {v : K} {l : Launch K}
  (h : Booth f D w u v l)
include h

local notation "B" => D.bay
local notation "T" => around u (v, l)
local notation "S" => disc u (v, l)

lemma purse : Purse f B := (h.gates v).toPurse
lemma nn : 0 ≤ u := h.local_ok.nonneg
lemma swirl : Swirl T u Prod.snd := (Swirl.id ..).snd

lemma near {x} (a : x ∈ S) : High 0 (x.2 - l) := (h.swirl.moves a).mono h.nn
lemma wide {x} (a : x ∈ S) : Wide x.2 := h.room.near (h.near a)

lemma slab : Quiet T u (fun x => x.2 1) :=
  (h.swirl.atIdx 1).quiet h.nn h.room.wide.price.1

lemma transverse : Quiet T u (fun x => x.2 2) :=
  (h.swirl.atIdx 2).quiet h.nn h.room.wide.price.2

lemma footing : Held T u (fun x => foot gloss x.2) :=
  .foot h.swirl h.nn h.slab.price h.transverse.price

lemma base : Swirl T u (fun x => (x.1, D.bay.start gloss x.2)) :=
  (Swirl.id ..).fst.pair (h.footing.cart h.purse.toTemper).swirl

lemma metric : Hol (fun x => D.g x.1 (D.bay.start gloss x.2)) S :=
  h.base.thenHol h.local_ok.metric

/-- The only operation consulting wall inputs. Due at center
gives the local width; due at center also ensures we're far enough
out armed with an invertible radial coefficient throughout the disc. -/
lemma pinning : Hol (fun x => pin gloss (D.wall x.1) x.2) S := by
  suffices t : ∀ m, Hol (fun x => notch gloss (D.wall x.1) m x.2) S from
    (t false).add (t true)
  intro m
  by_cases d : l ∈ due m
  · have t := (Swirl.id ..).fst.pair h.footing.swirl
    have n : Hol (fun x => normal gloss (D.wall x.1) m x.2) S :=
      t.thenHol (g := D.normal m) (h.local_ok.wall d)
    exact ((quietMask h.slab h.transverse m).hol.div (n.apply 1) (fun x a =>
      (h.gates x.1).normal_price (h.wide a) (consult_near (h.wide a) d (h.near a)))).smul n
  · exact (Hol.const 0).congr fun _ a => (notch_zero _ d (h.near a)).symm

lemma frame :
    Hol (fun x => H₀ B gloss x.2) S ∧
    Hol (fun x => E₁ B gloss (D.wall x.1) x.2) S ∧
    Hol (fun x => A₁ B gloss (D.wall x.1) x.2) S ∧
    Hol (fun x => H₁ B gloss (D.wall x.1) x.2) S ∧
    Hol (fun x => row B gloss x.2) S := by
  have p : Quiet T u (fun x => impact B x.2) :=
    (Quiet.const h.nn h.purse.grain.price).mul h.transverse
  have k : Hol (fun x => secant B gloss x.2) S :=
    (((Quiet.const h.nn Price.one).add p.sq).sqrt
      (low_of_one (le_add_of_nonneg_right (sq_nonneg _)))).hol
  have ek := fun x a => (h.purse.price_denoms (h.wide (x := x) a)).2
  have u₁ := (Hol.const 1).div k ek
  have u₂ := p.hol.div k ek
  have o := h.slab.head
  have j := o.turn.hol
  have d : Hol (fun x => D₀ B gloss x.2) S := holSeat B (.const 0) (u₂.smul j) u₁
  have a : Hol (fun x => A₀ B gloss x.2) S := holSeat B (.const 0) o.hol (.const 0)
  have i : Hol (fun x => H₀ B gloss x.2) S := holSeat B (.const 0) (u₁.smul j) u₂.neg
  have r := (h.slab.r h.purse.toTemper).hol
  have g : Hol (fun x => gain B gloss x.2) S :=
    (Hol.const _).mul (holDiv (k.div r fun _ x => (h.purse.price_denoms (h.wide x)).1) _)
  have t := h.pinning
  refine ⟨i, (Hol.const (E₀ B)).add (((Hol.const _).mul (t.apply 0)).smul d),
    a.add ((g.mul (t.dotZ (holPut o.hol))).smul d),
    i.add (((g.mul k).mul (t.dotZ (holPut j))).smul d), ?_⟩
  simp only [row, curl, ← div_div _ _ (_ * _)]
  exact d.sub ((holDiv (((p.hol.mul (.const _)).mul r).div k ek) _).smul a)

lemma primary :
    Hol (fun x => bolt B gloss (D.g x.1) (D.wall x.1) x.2) S ∧
    Hol (fun x => tilt B gloss (D.g x.1) (D.wall x.1) x.2) S := by
  obtain ⟨i, e, a, n, r⟩ := h.frame
  have g := h.metric
  have prices (x) (hx : x ∈ S) := (h.gates x.1).clear (h.wide hx)
  have p : Hol (fun x => pivot B gloss (D.g x.1) (D.wall x.1) x.2) S := holBil g n i
  have nz := fun x hx => (prices x hx).pivot
  have t : Hol (fun x => E₂ B gloss (D.g x.1) (D.wall x.1) x.2) S :=
    e.add (((holBil g e i).neg.div p nz).smul n)
  have y : Hol (fun x => A₂ B gloss (D.g x.1) (D.wall x.1) x.2) S :=
    a.add (((holBil g a i).neg.div p nz).smul n)
  have mix : Hol (fun x => ea B gloss (D.g x.1) (D.wall x.1) x.2) S := holBil g t y
  have sq : Hol (fun x => aa B gloss (D.g x.1) (D.wall x.1) x.2) S := holBil g y y
  have d : Hol (fun x => discQ B gloss (D.g x.1) (D.wall x.1) x.2) S :=
    (mix.pow 2).sub ((holBil g t t).mul sq)
  have z : Hol (fun x => rootDisc B gloss (D.g x.1) (D.wall x.1) x.2) S :=
    holRoot d fun x hx => (prices x hx).disc
  have k : Hol (fun x => ratio B gloss (D.g x.1) (D.wall x.1) x.2) S :=
    (z.sub mix).div sq fun x hx => (prices x hx).aa
  have plank : Hol (fun x => plank B gloss (D.g x.1) (D.wall x.1) x.2) S :=
    t.add (k.smul y)
  have b : Hol (fun x => baseQ B gloss (D.g x.1) (D.wall x.1) x.2) S :=
    (holBil g plank (.const (E₀ B))).neg
  have ray : Hol (fun x => bolt B gloss (D.g x.1) (D.wall x.1) x.2) S :=
    (b.inv (fun x hx => (prices x hx).base)).smul plank
  exact ⟨ray, (Hol.const _).mul (holBil g ray r)⟩

lemma output : Hol (fun x => data B (D.g x.1) (D.wall x.1) x.2) S := by
  obtain ⟨a, t⟩ := h.primary
  have d := holDiv t D.bay.s
  have n : Hol (fun x => needle B gloss (D.g x.1) (D.wall x.1) x.2) S :=
    h.frame.2.2.2.2.sub (d.smul (.const _))
  have dir : Hol (fun x => vane B gloss (D.g x.1) (D.wall x.1) x.2) S :=
    holTriple d.neg (.const 1) (.const 0)
  have k := holDnorm dir B
  have dg := holPartial h.local_ok.metric h.base.hol a (fun _ hx => h.base.moves hx)
  have da := holPartial a .id k (fun _ hx => hx)
  have dt := holPartial t .id k (fun _ hx => hx)
  have r : Hol (fun x => rate B (D.g x.1) (D.wall x.1) x.2) S :=
    (holBil dg n n).add ((Hol.const 2).mul (holBil h.metric da n))
  have q : Hol (fun x => knob B (D.g x.1) (D.wall x.1) x.2) S := holDiv (r.sub (.const _)) 2
  have f : Hol (fun x => focus B (D.g x.1) (D.wall x.1) x.2) S :=
    ((Hol.const _).mul q).sub ((Hol.const _).mul dt)
  exact a.pair (t.pair f)

lemma table (hl : l ∈ field) : Hol (fun x => (fan B (D.g x.1) (D.wall x.1)).table x.2) S := by
  refine h.output.congr fun x hx => ?_
  dsimp only
  rw [h.purse.table, clamp_eq hl (h.near hx)]

end Booth

lemma strip_hol {X A : Type} [Pouch X] [Pouch A] {f : X → A} {w : ℝ} {x : X} :
    Hol (fun p : K × X => f p.2) (disc w (0, x)) ↔ Hol f (disc w x) := by
  constructor
  · intro h
    have a := (Swirl.const (0 : K)).pair (Swirl.id w x)
    exact a.thenHol (g := fun p : K × X => f p.2) h
  · intro h
    have a := (Swirl.id w ((0 : K), x)).snd
    exact a.thenHol (g := f) h

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {l : Launch K}
  (h : Gate f B g c w)
include h

lemma nonneg : 0 ≤ w := h.beta.trans h.base
lemma cost_bound : w + f.β ≤ cost w := by unfold cost; linarith only [h.base, h.nonneg]
lemma cost_ge : w ≤ cost w := (le_add_of_nonneg_right h.beta).trans (h.cost_bound)

lemma output (hl : Room l) : Hol (data B g c) (disc w l) := by
  let D : Display := ⟨B, fun _ => g, fun _ => c⟩
  have ok : Booth f D w w 0 l :=
    ⟨fun _ => h, hl, h.nonneg, strip_hol.mpr (h.metric.hol _),
      fun d => strip_hol.mpr (h.setup.wide (consult hl.wide d).trench_ok _)⟩
  exact strip_hol.mp ok.output

lemma bolt_hol (hl : Room l) : Hol (bolt B gloss g c) (disc w l) := (h.output hl).fst
lemma tilt_hol (hl : Room l) : Hol (tilt B gloss g c) (disc w l) := (h.output hl).snd.fst

lemma cropped (x : Launch K) :
    Hol (fun x => data B g c (crop B gloss x)) (disc (cost w) x) :=
  (h.crop_swirl ((Swirl.id _ x).mono h.cost_bound) h.nonneg).thenHol
    (h.output (crop_room ..))

end Gate

/-! ## Rendering -/

-- The renderers below separate the wall gate from all other
-- formulas: it is the one place that can query raw data on
-- uncontrolled inputs. There we prove an exact eventual zero.

attribute [local zread] read_sci read_dot model_put model_J model_omega

@[local zread] lemma model_bil :
    ZoomCalc.Models
      (fun z : Mat4 K × V4 K × V4 K => bil z.1 z.2.1 z.2.2)
      (fun z => bil z.1 z.2.1 z.2.2) := by
  unfold bil Matrix.mulVec
  zread

@[local zread] lemma reads_bit (m : Bool) : Reads (bitSign m : K) (bitSign m) := by
  cases m <;> simp only [bitSign, Bool.false_eq_true, ↓reduceIte] <;> zread

lemma model_clamp : ZoomCalc.Models (clamp gloss) (clamp plain) := by
  unfold clamp clip gloss plain
  zread

lemma model_mask (m) : ZoomCalc.Models (mask gloss m) (mask plain m) := by
  unfold mask gloss plain
  zread

lemma mask_off {l : Launch K} {x : Hy (Launch ℝ)} (rx : Reads l x)
    {m} (h : l ∉ due m) : Ev (mask plain m x = 0) := by
  simp only [mask, plain]
  rcases buffered h self_near with t | t | t
  · have n : Ev (100 * (-0.23 - bitSign m * x 1) < 0) := Reads.ev_lt (by zread [rx]) .zero t
    exact n.mono fun e => by rw [Real.smoothTransition.zero_of_nonpos e.le, zero_mul, zero_mul]
  · have n : Ev (10000 * (x 2 ^ 2 - 0.05) < 0) := Reads.ev_lt (by zread [rx]) .zero t
    exact n.mono fun e => by rw [Real.smoothTransition.zero_of_nonpos e.le, mul_zero, zero_mul]
  · have n : Ev (10000 * (0.08 - x 2 ^ 2) < 0) := Reads.ev_lt (by zread [rx]) .zero t
    exact n.mono fun e => by rw [Real.smoothTransition.zero_of_nonpos e.le, mul_zero]

/-- Minimal link for the actual inputs consulted (does not need
modeling wall depth itself). -/
structure Rendering (f : Fee) (B : Bay K) (g : Background K) (c : Conduit K)
    (w : ℝ) (r : Hy (Shell ℝ)) : Prop where
  gate : Gate f B g c w
  bay : B.Link r.bay
  g_model : ZoomCalc.Models g r.g
  F_model (i) : ModelsOn (c.F i) (r.wall.F i) trench

namespace Rendering
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {r : Hy (Shell ℝ)}
  (R : Rendering f B g c w r)
include R

lemma crop_model : ZoomCalc.Models (crop B gloss) (crop r.bay plain) := by
  unfold crop
  zread [R.bay.normLabel R.gate.toPositive, model_clamp]

lemma dnorm_model : ZoomCalc.Models (B.dnorm) (Raw.dnorm r.bay) := by
  unfold Bay.dnorm Raw.dnorm
  zread [R.bay.s, R.bay.h, R.bay.p]
  · exact R.gate.sh_pos.ne'
  · exact R.gate.p.ne'

section
variable {l : Launch K} {x : Hy (Launch ℝ)} (hl : Wide l) (rx : Reads l x)
include hl rx

lemma pin_reads : Reads (pin gloss c l) (pin plain r.wall x) := by
  suffices t : ∀ m, Reads (notch gloss c m l) (notch plain r.wall m x) from
    (t false).add (t true)
  intro m
  by_cases d : l ∈ due m
  · have k := consult hl d
    have n : Reads (normal gloss c m l) (normal plain r.wall m x) :=
      R.F_model m k.trench_ok (model_foot (mem_univ _) rx)
    unfold notch slot
    zread [rx, model_mask m, n]
    exact (R.gate.normal_price hl k).low.ne_zero
  rw [notch_zero c d self_near]
  exact Reads.zero.congr ((mask_off rx d).mono fun e => by simp [notch, slot, e])

lemma frame_reads :
    Reads (E₀ B) (E₀ r.bay) ∧
    Reads (H₀ B gloss l) (H₀ r.bay plain x) ∧
    Reads (row B gloss l) (row r.bay plain x) ∧
    Reads (E₁ B gloss c l) (E₁ r.bay plain r.wall x) ∧
    Reads (A₁ B gloss c l) (A₁ r.bay plain r.wall x) ∧
    Reads (H₁ B gloss c l) (H₁ r.bay plain r.wall x) := by
  have i : Reads (impact B l) (impact r.bay x) := R.bay.p.mul (rx.apply 2)
  have k : Reads (secant B gloss l) (secant r.bay plain x) := ((Reads.one.add (i.pow _)).sqrt)
  have e : Reads (E₀ B) (E₀ r.bay) := by
    unfold E₀ seat
    zread [R.bay.orient]
  have d : Reads (D₀ B gloss l) (D₀ r.bay plain x) := by
    unfold D₀ seat
    zread [R.bay.orient, rx, i, k]
    all_goals exact (sec_pos ..).ne'
  have a : Reads (A₀ B gloss l) (A₀ r.bay plain x) := by
    unfold A₀ seat
    zread [R.bay.orient, rx]
  have n : Reads (H₀ B gloss l) (H₀ r.bay plain x) := by
    unfold H₀ seat
    zread [R.bay.orient, rx, i, k]
    all_goals exact (sec_pos ..).ne'
  have t := R.pin_reads hl rx
  have q : Reads (gain B gloss l) (gain r.bay plain x) := by
    unfold gain
    zread [rx, k, R.bay.s, R.bay.h, R.bay.rad, R.bay.p]
    all_goals first | exact (R.gate.radius_pos hl).ne' | exact R.gate.p.ne'
  refine ⟨e, n, ?_, ?_, ?_, ?_⟩
  · unfold row curl wind
    zread [rx, i, k, d, a, R.bay.s, R.bay.h, R.bay.rad]
    exact (mul_pos (sec_pos ..) R.gate.sh_pos).ne'
  · unfold E₁ cE
    zread [e, d, t, R.bay.s, R.bay.h]
  · unfold A₁ cA aim
    zread [rx, a, d, t, q]
  · unfold H₁ cH across
    zread [rx, n, d, t, q, k]

lemma primary_reads :
    Reads (bolt B gloss g c l) (bolt r.bay plain r.g r.wall x) ∧
    Reads (tilt B gloss g c l) (tilt r.bay plain r.g r.wall x) ∧
    Reads (needle B gloss g c l) (needle r.bay plain r.g r.wall x) := by
  obtain ⟨e₀, i, d, e, a, n⟩ := R.frame_reads hl rx
  have m : Reads (g (B.start gloss l)) (r.g (r.bay.start plain x)) := by
    zread [rx, R.bay.start, R.g_model]
  have p : Reads (pivot B gloss g c l) (pivot r.bay plain r.g r.wall x) := by
    unfold pivot form; zread [n, i, m]
  have e' : Reads (E₂ B gloss g c l) (E₂ r.bay plain r.g r.wall x) := by
    unfold E₂ bendE form
    zread [p, e, n, m, i]
    exact (R.gate.pivot_pos hl).ne'
  have a' : Reads (A₂ B gloss g c l) (A₂ r.bay plain r.g r.wall x) := by
    unfold A₂ bendA form
    zread [p, a, n, m, i]
    exact (R.gate.pivot_pos hl).ne'
  have ea' : Reads (ea B gloss g c l) (ea r.bay plain r.g r.wall x) := by
    unfold ea form; zread [m, e', a']
  have aa' : Reads (aa B gloss g c l) (aa r.bay plain r.g r.wall x) := by unfold aa form; zread [m, a']
  have z : Reads (discQ B gloss g c l) (discQ r.bay plain r.g r.wall x) := by
    unfold discQ ee form
    zread [m, e', ea', aa']
  have y : Reads (rootDisc B gloss g c l) (rootDisc r.bay plain r.g r.wall x) := z.sqrt
  have q : Reads (plank B gloss g c l) (plank r.bay plain r.g r.wall x) := by
    unfold plank ratio
    zread [e', a', ea', aa', y]
    exact (R.gate.aa_pos hl).ne'
  have u : Reads (bolt B gloss g c l) (bolt r.bay plain r.g r.wall x) := by
    unfold bolt tE baseQ form
    zread [m, q, e₀]
    exact (R.gate.base_pos hl).ne'
  have j : Reads (tilt B gloss g c l) (tilt r.bay plain r.g r.wall x) := by
    unfold tilt form
    zread [R.bay.s, u, d, m]
  refine ⟨u, j, ?_⟩
  unfold needle
  zread [d, j, e₀, R.bay.s]
  exact R.gate.s.ne'

end

variable [TransferTheory] [FilterTheory] {τ : Hy ℝ} (ft : Fine w τ)
include ft

lemma data_reads {l} {x : Hy (Launch ℝ)} (hl : Room l) (rx : Reads l x) :
    Reads (data B g c l) (Raw.data τ r.bay r.g r.wall x) := by
  have bm : ModelsOn (bolt B gloss g c) (bolt r.bay plain r.g r.wall) (disc w l) :=
    fun _ a _ y => (R.primary_reads (hl.near (High.mono a R.gate.nonneg)) y).1
  have tm : ModelsOn (tilt B gloss g c) (tilt r.bay plain r.g r.wall) (disc w l) :=
    fun _ a _ y => (R.primary_reads (hl.near (High.mono a R.gate.nonneg)) y).2.1
  have gm : ModelsOn g r.g (disc w (B.start gloss l)) :=
    R.g_model.mono (subset_univ _)
  obtain ⟨a, t, n⟩ := R.primary_reads hl.wide rx
  obtain ⟨p, σ, hs, he, hp, hw⟩ := ft
  have v : Reads (B.dnorm (vane B gloss g c l)) (Raw.dnorm r.bay (vane r.bay plain r.g r.wall x)) := by
    unfold vane
    zread [t, R.dnorm_model, R.bay.s]
    exact R.gate.s.ne'
  have s := R.bay.start (mem_univ _) rx
  have db := bm.render_difZ (R.gate.bolt_hol hl) hs he hp hw rx v
  have dt := tm.render_difZ (R.gate.tilt_hol hl) hs he hp hw rx v
  have dg := gm.render_difZ (R.gate.metric.hol _) hs he hp hw s a
  unfold data Raw.data focus Raw.focus keyFocus knob Raw.knob key rate Raw.rate gramRate
  zread [a, t, n, s, dg, db, dt, R.g_model, R.bay.s, R.bay.e]
  exact R.gate.e.ne'
  norm_num

lemma link :
    (charge B g c).Link (Raw.charge τ r.bay r.g r.wall) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro l _ x rx
    have t := R.data_reads ft (crop_room ..) (R.crop_model (mem_univ _) rx)
  · exact t.fst
  · exact t.snd.fst
  · exact t.snd.snd

end Rendering

namespace Admit
variable {f : Fee} {p : K} (af : Admit f p)
include af

lemma link [TransferTheory] [FilterTheory] {s : Shell K} {w} {r : Hy (Shell ℝ)} {τ : Hy ℝ}
    (h : Ready s f.m f.E f.β w) (hp : s.bay.p = p) (k : s.Link r)
    (ft : Fine (cost w) τ) :
    (engine.zoom s).Link (engine.raw τ r) := by
  have z := af h hp
  have r' : Rendering f s.bay s.g s.wall w r := ⟨z, k.bay, k.g, k.wall.F⟩
  obtain ⟨b, σ, a, e, pos, hi⟩ := ft
  exact r'.link ⟨b, σ, a, e, pos, z.cost_ge.trans hi⟩

variable {D : Display} {w} (J : Joint D f.m f.E f.β w) (hp : D.bay.p = p)
include J hp

lemma gates (v) : Gate f D.bay (D.g v) (D.wall v) w := af (J.ready v) hp

lemma damp {l} (hl : l ∈ field) {v u} (h : Damp D v l u) :
    Hol (fun x : K × Launch K => (engine.fan (D.shell x.1)).table x.2) (disc u (v, l)) := by
  have t : Booth f D w u v l := ⟨af.gates J hp, Room.of_field hl, h⟩
  exact t.table hl

lemma booth (v) {l} (hl : Room l) : Booth f D w w v l :=
  ⟨af.gates J hp, hl, (af.gates J hp v).nonneg, J.metric.hol _,
    fun d => J.wide (consult hl.wide d).trench_ok _ _⟩

def report (D : Display) (x : K × Launch K) :=
  data D.bay (D.g x.1) (D.wall x.1) (crop D.bay gloss x.2)

lemma hol (x) : Hol (report D) (disc (cost w) x) := by
  have h := af.gates J hp x.1
  have t := Swirl.id (cost w) x
  have k := (t.fst.mono h.cost_ge).pair (h.crop_swirl (t.snd.mono h.cost_bound) h.nonneg)
  have z := k.thenHol (af.booth J hp x.1 (crop_room D.bay x.2)).output
  exact z

variable [TransferTheory] [FilterTheory]

/-- Reuse the renderer to manufacture a raw model
when only a display is given. The display allows us to come up
with models for the particular pieces of input needed by
the rendering lemmas. -/
lemma lifts : Lifts (report D) := by
  have wn := (af.gates J hp 0).nonneg
  obtain ⟨r, b⟩ := D.bay.exists_link
  let g : Hy (ℝ → Background ℝ) := Function.curry J.metric.lifts.model
  let c : Hy (ℝ → Conduit ℝ) := fun v => ⟨0, fun i => Function.curry (J.lifts i).model v, 0⟩
  have fine : Fine w (stepR (w + 1)) :=
    ⟨_, _, .mon (w + 1), .mon _, by linarith only [wn], by linarith only⟩
  refine ⟨fun x => Raw.data (stepR (w + 1)) r (g x.1) (c x.1) (crop r plain x.2),
    fun x _ y ry => ?_⟩
  let s : Hy (Shell ℝ) := ⟨r, g y.1, c y.1⟩
  have a : Rendering f D.bay (D.g x.1) (D.wall x.1) w s :=
    ⟨af.gates J hp x.1, b,
      fun _ _ _ h => J.metric.lifts.models (mem_univ _) (ry.fst.pair h),
      fun i _ z _ h => (J.lifts i).models z (ry.fst.pair h)⟩
  have t := a.data_reads fine (crop_room ..) (a.crop_model (mem_univ _) ry.snd)
  exact t

lemma dry : Dry (fun v => engine.zoom (D.shell v)) w := by
  have a := af.lifts J hp
  have b := af.hol J hp
  refine ⟨⟨a.fst, fun x => (b x).fst⟩, ⟨a.snd.fst, fun x => (b x).snd.fst⟩,
    ⟨a.snd.snd, fun x => (b x).snd.snd⟩, fun v l => ?_⟩
  have h := af.gates J hp v
  exact (h.data_price (crop_room D.bay l).wide).mono (by linarith only [h.cost_ge, h.nonneg])

end Admit

/-! ## Locality and time translation -/

lemma difTranslate {X Y : Type} [Pouch X] [Pouch Y] {x d : X} {f g : X → Y}
    (e : ∀ᶠ y in nhdsZ x, g (y + d) = f y) (v : X) :
    difZ g (x + d) v = difZ f x v := by
  have t : (fun y => g (y + d)) =ᶠ[nhdsZ x] f := e
  rw [← difZ_congr t, ← difZ_line, ← difZ_line (f := fun y => g (y + d))]
  simp only [add_right_comm x d]

namespace Same

def shift (t : K) (x : Launch K) : Launch K := ![x 0 + t, x 1, x 2]

lemma shift_eq (t : K) (x) : shift t x = x + ![t, 0, 0] :=
  ext3 rfl (add_zero _).symm (add_zero _).symm

lemma shift_foot (t : K) (x) :
    foot gloss (shift t x) = foot gloss x + ![t, 0, 0, 0] :=
  ext4 rfl (add_zero _).symm (add_zero _).symm (add_zero _).symm

lemma shift_base (B : Bay K) (t) (x) :
    B.start gloss (shift t x) = B.start gloss x + ![sign B * t, 0, 0, 0] := by
  rw [start_seat, start_seat, seat_eq, seat_eq]
  exact ext4 (mul_add ..) (add_zero _).symm (add_zero _).symm (add_zero _).symm

variable {B : Bay K} {g g' : Background K} {c c' : Conduit K} {l : Launch K} {t : K}
    (h : Same ⟨B, g, c⟩ ⟨B, g', c'⟩ l t)
include h

lemma metric_near : ∀ᶠ x in nhdsZ l,
    g' (B.start gloss (shift t x)) = g (B.start gloss x) ∧
    difZ g' (B.start gloss (shift t x)) = difZ g (B.start gloss x) := by
  have k := ((Tip.id l 0).start B).hol.contAtZ.tendsto
  filter_upwards [k.eventually h.metric, k.eventually (eventually_eventually_nhdsZ h.metric)]
    with x e d
  rw [shift_base]
  exact ⟨e, funext (difTranslate d)⟩

lemma pin_near : ∀ᶠ x in nhdsZ l, pin gloss c' (shift t x) = pin gloss c x := by
  have q (m) : ∀ᶠ x in nhdsZ l, notch gloss c' m (shift t x) = notch gloss c m x := by
    by_cases d : l ∈ due m
    · filter_upwards [(Tip.id l 0).footAt.hol.contAtZ.tendsto.eventually (h.wall d)] with x e
      change c'.F m _ = c.F m (foot gloss x) at e
      unfold notch slot normal
      rw [shift_foot, e]
      rfl
    filter_upwards [disc_mem_nhdsZ 0] with x a
    have z : mask gloss m (shift t x) = 0 := mask_zero (x := x) d a
    simp [notch, slot, z, mask_zero d a]
  filter_upwards [q false, q true] with x a b
  exact congrArg₂ (· + ·) a b

lemma primary_near : ∀ᶠ x in nhdsZ l,
    bolt B gloss g' c' (shift t x) = bolt B gloss g c x ∧
    tilt B gloss g' c' (shift t x) = tilt B gloss g c x := by
  filter_upwards [h.metric_near, h.pin_near] with x m p
  have G : form B gloss g' (shift t x) = form B gloss g x := by funext; unfold form; rw [m.1]
  have E : E₁ B gloss c' (shift t x) = E₁ B gloss c x := by unfold E₁ cE; rw [p]; rfl
  have A : A₁ B gloss c' (shift t x) = A₁ B gloss c x := by unfold A₁ cA; rw [p]; rfl
  have H : H₁ B gloss c' (shift t x) = H₁ B gloss c x := by unfold H₁ cH; rw [p]; rfl
  have e : E₂ B gloss g' c' (shift t x) = E₂ B gloss g c x := by
    unfold E₂ bendE pivot; rw [E, G, H]; rfl
  have a : A₂ B gloss g' c' (shift t x) = A₂ B gloss g c x := by
    unfold A₂ bendA pivot; rw [A, G, H]; rfl
  have r : ratio B gloss g' c' (shift t x) = ratio B gloss g c x := by
    simp only [ratio, rootDisc, discQ, ee, ea, aa, G, e, a]
  have b : bolt B gloss g' c' (shift t x) = bolt B gloss g c x := by
    simp only [bolt, tE, baseQ, plank, G, r, e, a]
  exact ⟨b, by unfold tilt; rw [G, b]; rfl⟩

lemma data_near : ∀ᶠ x in nhdsZ l, data B g' c' (shift t x) = data B g c x := by
  filter_upwards [h.metric_near, h.primary_near,
    eventually_eventually_nhdsZ h.primary_near] with x m p e
  have db : difZ (bolt B gloss g' c') (shift t x) = difZ (bolt B gloss g c) x := by
    rw [shift_eq]
    refine funext (difTranslate ?_)
    filter_upwards [e] with _ a
    rw [← shift_eq, a.1]
  have dt : difZ (tilt B gloss g' c') (shift t x) = difZ (tilt B gloss g c) x := by
    rw [shift_eq]
    refine funext (difTranslate ?_)
    filter_upwards [e] with _ a
    rw [← shift_eq, a.2]
  unfold data focus knob rate needle vane
  rw [p.1, p.2, m.1, m.2, db, dt]
  rfl

lemma table_near {f : Fee} (q : Purse f B) (hl : l ∈ field) :
    ∀ᶠ x in nhdsZ l, (fan B g' c').table (x + ![t, 0, 0]) = (fan B g c).table x := by
  filter_upwards [h.data_near, disc_mem_nhdsZ 0] with x d a
  rw [← shift_eq, q.table, q.table]
  have c : clamp gloss (shift t x) = shift t (clamp gloss x) := rfl
  rw [c, clamp_eq hl a, d]

end Same

/-- With launch data packaged, only single- and two-fan
geometric estimates remain for Lode. -/
lemma Admit.finish [TransferTheory] [FilterTheory] {f : Fee} {p : K} (af : Admit f p)
    (one : ∀ {B g c w}, Gate f B g c w → Good (fan B g c) c f.β w)
    (two : ∀ {B g g' c c' w w' d}, Pairing f B g g' c c' w w' d →
      ∀ {b}, b ∈ cabin → Drift (fan B g c) (fan B g' c') b d) :
    Firing engine p f.m f.E f.β := by
  refine ⟨fun h e => one (af h e), fun h e => af.link h e, fun j e => af.dry j e,
    fun j e _ l _ _ d => af.damp j e l d, ?_, ?_⟩
  · rintro ⟨B, g, c⟩ ⟨B', g', c'⟩ _ _ h hp _ eq _ hl _ t
    change B' = B at eq
    subst B'
    exact t.table_near (af h hp).toPurse hl
  · rintro ⟨B, g, c⟩ ⟨B', g', c'⟩ _ _ h hp h' eq _ t _ hb
    change B' = B at eq
    subst B'
    exact drift_all (af h hp) (af (S := ⟨B, g', c'⟩) h' hp) (fun k => two k hb) t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode
