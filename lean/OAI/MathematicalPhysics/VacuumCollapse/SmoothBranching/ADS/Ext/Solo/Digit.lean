module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BHardPorch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.Coupon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BDictMintBoost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Wage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Line

/-!
# Reading an ordinary slot

Contract for reading a leading pen interaction on a boosted slab.
Compare ADS bchirp. Given the WKB equations in physical coordinates
(`Coupon`), associate to one mask slot the corresponding cohesive family
of squarefree experiments (see `Line`). Normalize by arbitrary nonzero
constant costs for programs, together with the amplitude factors. The
mask mean itself reduces to slot integrals.

The prescription works exactly on the slab; coupling only through a
specified period cell, it charges the frozen seed, with actual detuned
phases and leg compensation. For applications to complementary poles,
a whole stencil of slots simultaneously fits polynomial estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pen DSL
open WZ (Slip Coupon Leaf)
open scoped Matrix

section
variable [Zoom] {s : Staff}

/-! ## Geometry of a reading -/

/-- A choice of wing and ruling, ruling time and proposed endpoints.
The base time gives the anchor; geometry is on the whole posed domain. -/
structure Seat where
  e : Bool
  z : K
  l : Launch K
  base : K
  pin : Bool → K

namespace Seat

variable (a : Seat) (k : Key) (p : Snap s K)

def chart : PoseChart :=
  p.hPose a.e a.z a.l

def tariff (k : Key) : Tariff where
  g := k.w 200
  p := k.w 2000
  w := k.w 104000
  h := k.w 109000
  N := k.w 200000

def scene (Λ : KC) : Scene where
  toTariff := tariff k
  D := (a.chart p).domain k
  left y := (a.chart p).endpt a.pin y false
  right y := (a.chart p).endpt a.pin y true
  hinge := (a.chart p).switch
  n := p.mill.n
  Λ := p.mill.α ^ 2 * Λ
  bg y := KC.cmat ((a.chart p).pulled p.nom y)
  μ y := KC.ofK ((a.chart p).quarter p.nom y ^ 2)
  Γ y := KC.cmat ((a.chart p).screen p.nom y)
  G y := KC.cmat (((a.chart p).screen p.nom y)⁻¹)
  pol y := KC.cmat ((a.chart p).pol y)
  amp y := KC.ofK (((a.chart p).quarter p.nom y)⁻¹)
  taper y := (a.chart p).taper y

def perch (t : K) : Spot :=
  (a.z, (a.l, a.base), t)

def anchor (i : s.Lane) (v : K) : Spot :=
  plot i a.z (a.l, a.base) v

def cm (i : s.Lane) (v : K) : K :=
  p.clkM a.e (a.anchor i v)

def actual (i : s.Lane) (v : K) (y : K4) : Spot :=
  (a.chart p).walk p y (bell i v)

variable (a : Seat) (u : Slip s)

abbrev stage := a.scene u.k u.snap u.Λ

/-- Prerequisites, besides readiness of the snapshot. -/
structure Fits : Prop where
  face : u.snap.face a.e (a.perch 0)
  clock : IntK (u.ct - u.snap.clkT a.e (a.perch 0))
  Λ : Price 0 u.Λ
  venue : u.venue = u.snap.nominal

end Seat

/-! ## Choosing a slot -/

/-- Lane number and how to bill for its programs:
ink is code times rate. Only signs used are tested. -/
structure Ticket (s : Staff) where
  i : s.Lane
  rate : Bool → KC
  code : Bool → K × K4 → KC

namespace Ticket

variable (t : Ticket s) (a : Seat) (u : Slip s)

/-- Condition on one ink. -/
structure Bills (n : Bool) : Prop where
  ne : t.rate n ≠ 0
  ink : u.ink t.i a.e n = t.rate n • t.code n
  lifts : Lifts (t.code n)
  shift (x) {z z'} : IntK (z' - z) → t.code n (z', x) = t.code n (z, x)
  price : Price (-u.k.w 1999) (t.code n)

structure Issued : Prop where
  batch : s.batch t.i = u.book
  drum (j) : u.pulse j t.i a.e ≠ 0
  ink : t.Bills a u u.neg
  muted : u.muted = true → t.Bills a u (!u.neg)

/-- Cost of a leaf. -/
def fee (j : u.Leaves) : KC :=
  u.pulse j t.i a.e * (if u.tints j then t.rate (Leaf.sign u.neg j) else 1)

def cost (I : Finset u.Leaves) : KC :=
  ∏ j ∈ I, t.fee a u j

def seed (q : Spot) (j : u.Leaves) : KC :=
  let n := Leaf.sign u.neg j
  glow u.snap a.e t.i q *
  if u.tints j then
    if u.solo then reg u.snap a.e t.i q (t.code n)
    else tint u.snap a.e t.i q n (t.code n)
  else 1

abbrev paint := u.snap.mill.paint t.i

def word (j : u.Leaves) : Fin 2 :=
  (t.paint u).pol (Leaf.species j)

end Ticket

/-- Signed frequencies. -/
def notes {solo : Bool} (w : Weights K) (neg : Bool) (j : Leaf solo) : KC :=
  KC.ofK (sign (Leaf.sign neg j) * w j.species)

/-- Band depends only on the indicated palette elements and inverse screen. -/
def radio (solo neg : Bool) (G : K4 → Mat K) (v : Velocity K) (w : Weights K)
    (optic : Bool) : Band (Leaf solo) where
  v j := KC.cvec (v j.species)
  refHz := notes w neg
  gauge I y :=
    let h := Leaf.voice neg I
    KC.cvec ((Armor.Moment.count v w h).gauge (G y) (optic = true ∧ h.label.Half))

namespace Ticket

variable (t : Ticket s) (a : Seat) (u : Slip s)

def band : Band u.Leaves :=
  radio u.solo u.neg (fun y => ((a.chart u.snap).screen u.snap.nom y)⁻¹)
    (t.paint u).t (t.paint u).wt (t.paint u).optic

def freq (v : K) : u.Leaves → KC :=
  notes (u.snap.weights a.e t.i (a.anchor t.i v)) u.neg

variable {u} (c : Coupon u)

def line (v : K) : Line u.Leaves where
  hz := t.freq a u v
  tune := t.freq a u v
  theta j := u.snap.part a.e t.i (a.anchor t.i v) (Leaf.voice u.neg {j})
  k j y := KC.cvec ((u.snap.counted a.e t.i (a.anchor t.i v)
    (Leaf.voice u.neg {j})).kx (a.chart u.snap) y)
  input j y := Pi.single (t.word u j) (t.seed a u (a.actual u.snap t.i v y) j)
  Y I y :=
    let d := a.chart u.snap
    (t.cost a u I)⁻¹ • (d.boostFrame y).metric (c.y (a.cm u.snap t.i v) I (d.hit y))

def lane : Lane u.Leaves where
  rad := 3
  line := t.line a c

end Ticket

/-! ## Guarantees -/

namespace Seat

open Set
variable (a : Seat) (u : Slip s)

-- local notation used in structures only

local notation "p" => u.snap
local notation "d" => a.chart u.snap

/-- Geometry and mask partition. No slot chosen yet. -/
structure Range : Prop where
  scene : (a.stage u).Good
  metric {y} : y ∈ (d).domain u.k → (a.stage u).bg y =
    ((d).boostFrame y).metric (u.venue ((d).hit y))
  volume {y} : y ∈ (d).domain u.k → (a.stage u).μ y =
    ((d).boostFrame y).volume (Raw.vol u.venue ((d).hit y))
  frame {y} : y ∈ (d).domain u.k → ((d).boostFrame y).Fit (u.k.w 400000)
  same {y i e cm} : y ∈ (d).domain u.k →
    (p).hardFoot e i ((d).hit y) u.ct cm → e = a.e
  mask {B R : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
      [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R] {f : K → B} {y} :
    y ∈ (d).domain u.k → PeriodicZ f → Lifts f → ∀ P : Finset s.Lane,
    (∀ cm, f cm ≠ 0 → ∃ i ∈ P, ∃ e, (p).hardFoot e i ((d).hit y) u.ct cm) →
      (integralZ unitZ fun z : Clock (Fin 1) => f (z 0)) =
        ∑ i ∈ P, Badge.step s.lanes • wash (fun v => f (a.cm p i v))

end Seat

namespace Ticket

variable (t : Ticket s) (a : Seat) {u : Slip s} (c : Coupon u)

section

variable (v : K)
local notation "p" => u.snap
local notation "d" => a.chart u.snap
local notation "Scope" => PoseChart.domain d u.k
local notation "q" => a.anchor t.i v
local notation "cm" => a.cm u.snap t.i v
local notation "r" => a.actual u.snap t.i v
local notation "l" => t.line a c v
local notation "liveSlot" => u.snap.live a.e t.i q

/-- Track a line through the pose. -/
structure Track : Prop where
  present {y} : y ∈ Scope → (u.present cm ((d).hit y) ↔ liveSlot)
  live {y} : y ∈ Scope → ((p).live a.e t.i (r y) ↔ liveSlot)
  hit (y) : (p).hit a.e (r y) = (d).hit y
  clkT (y) : IntK (u.ct - (p).clkT a.e (r y))
  clkM (y) : (p).clkM a.e (r y) = cm
  copy {y} : liveSlot → y ∈ Scope → ∀ I,
    (l).phase I y = (p).copy a.e t.i (Leaf.voice u.neg I) (r y)
  ratio {y} : liveSlot → y ∈ Scope → ∀ I,
    Hol (fun z => (l).phase I z / (p).rep a.e t.i (u.label I) (r z))
      (disc (u.k.w 105000) y)
  retouch (y z) : (p).retouch a.e (r y) (r z).a (r z).t = r z
  hol {y} : y ∈ Scope → Hol (fun z => ((r z).a, (r z).t)) (disc (u.k.w 105000) y)
  close {y z} : y ∈ Scope → z ∈ disc (u.k.w 105000) y →
    ((r z).a, (r z).t) ∈ disc (u.k.w 101000) ((r y).a, (r y).t)
  charge {y} : y ∈ Scope → ∀ I,
    ((d).boostFrame y).charge (c.F cm I ((d).hit y)) = t.cost a u I • (l).F (a.stage u) I y
  upper {y} : y ∈ Scope → ∀ I,
    let f := (d).boostFrame y
    let U := EE.Formal.upper (c.series cm) (MI.mark I)
    (f.α ^ 2 : KC) • (f.j⁻¹ * U ((d).hit y) * (f.j⁻¹)ᵀ) = t.cost a u I • (l).up I y
  solo : u.solo = true → ∀ y, (l).payment y = 1
  bill : u.solo = false → ∀ z,
    (l).payment (axis z) = bill p a.e t.i (plot t.i a.z (a.l, z) v) u.neg
  moment : u.solo = false →
    let V := (t.band a u).v
    (a.stage u).n • (∑ j, (l).hz j • Matrix.vecMulVec (V j) (V j)) =
      (sign u.neg : KC) • KC.cmat ((p).mix a.e t.i q)
  copy_axis (z I) :
    (l).phase I (axis z) =
      (p).copy a.e t.i (Leaf.voice u.neg I) (plot t.i a.z (a.l, z) v)

end

/-- Reading in the chosen slot. In particular one-slot vacuum density
if no other slot in the batch carries this sign. -/
structure Credit : Prop where
  rich : (t.lane a c).Rich (a.stage u) (t.band a u)
  track {v} : v ∈ bank → t.Track a c v
  vac : (∀ j ∈ u.pool, j ≠ t.i → u.ink j a.e u.neg = 0) →
    let d := a.chart u.snap
    let r := a.stage u
    ∀ y ∈ r.D, (d.boostFrame y).charge (c.vac (d.hit y)) =
      (Badge.step s.lanes * r.n^2 * t.cost a u Finset.univ) • (t.lane a c).mean r y

end Ticket

/-- Stencil assumptions besides those for the individual slots. -/
structure Relay {ι : Type} [Fintype ι] (swa : Swatch ι) (u : Slip s)
    (t : ι → Ticket s) : Prop where
  txn : u.solo = false
  code (i j) : (t i).code u.neg = (t j).code u.neg
  velocity (i j) : ((t i).paint u).t = ((t j).paint u).t
  solve (i j) : ((t i).paint u).solve = ((t j).paint u).solve
  D (i j) : ((t i).paint u).D = ((t j).paint u).D
  optic (i j) : ((t i).paint u).optic = ((t j).paint u).optic
  pol (i j) : ((t i).paint u).pol = ((t j).paint u).pol
  wt : Cyan (swa.step _ (add_nonneg swa.nonneg (u.k.pos 199).le)) 0
    (fun i => ((t i).paint u).wt)

end

class DigitTheory [Chief] : Prop where
  range [Zoom] {s : Staff} {a : Seat} {u : Slip s} :
    a.Fits u → u.snap.Ready u.k → a.Range u
  credit [Zoom] {s : Staff} {a : Seat} {u : Slip s} {c : Coupon u} {t : Ticket s} :
    a.Fits u → c.Good → t.Issued a u → t.Credit a c
  relay [Zoom] {s : Staff} {a : Seat} {u : Slip s} {c : Coupon u}
      {ι : Type} [Fintype ι] {swa : Swatch ι} {t : ι → Ticket s} :
    a.Fits u → c.Good → (∀ i, (t i).Issued a u) → Relay swa u t →
    ∀ v ∈ bank, Inked swa (a.stage u) (fun i => (t i).band a u)
      (fun i => (t i).line a c v)

/-! ## Helpers -/

variable [Zoom] {s : Staff} {a : Seat} {u : Slip s} {r : Stave.Gear}

theorem axis_eq (z : K) : axis z = PoseChart.axis z := rfl

theorem bank_zero : 0 ∈ bank :=
  ⟨by norm_num, by norm_num⟩

namespace Seat

theorem actual_axis (a : Seat) (p : Snap s K) (i : s.Lane) (v z : K) :
    a.actual p i v (axis z) = plot i a.z (a.l, z) v := by
  rw [actual, PoseChart.walk, PoseChart.jump, axis_eq, PoseChart.trans_axis, sub_self,
    add_zero, PoseChart.spot_axis]
  rfl

private theorem endpt_axis (a : Seat) (p : Snap s K) (z : K) (b : Bool)
    (h : (p.wing a.e).PinOk a.l b (a.pin b)) :
    (a.chart p).endpt a.pin (axis z) b = a.pin b := by
  rw [axis_eq, PoseChart.endpt, PoseChart.trans_axis, PoseChart.L_zero, Wing.placePin]
  exact ite_eq_left h

theorem left (a : Seat) (k : Key) (p : Snap s K) (Λ : KC)
    (h : (p.wing a.e).PinOk a.l false (a.pin false)) (z : K) :
    (a.scene k p Λ).left (axis z) = a.pin false :=
  a.endpt_axis p _ _ h

theorem right (a : Seat) (k : Key) (p : Snap s K) (Λ : KC)
    (h : (p.wing a.e).PinOk a.l true (a.pin true)) (z : K) :
    (a.scene k p Λ).right (axis z) = a.pin true :=
  a.endpt_axis p _ _ h

namespace Fits

theorem anchor (h : a.Fits u) (i : s.Lane) (v) : u.snap.face a.e (a.anchor i v) := h.face

theorem clk (h : a.Fits u) (i : s.Lane) (v) :
    IntK (u.ct - u.snap.clkT a.e (a.anchor i v)) := h.clock

variable [Armor.PorchTheory]

theorem porch (h : a.Fits u) (b : u.snap.Built u.k r) :
    (a.chart u.snap).Porch u.k r u.snap a.e (u.k.w 400000) :=
  (Armor.PorchTheory.chamber b h.face).porch

theorem chamber (h : a.Fits u) (b : u.snap.Built u.k r) (i : s.Lane) (v) :
    Armor.Chamber u.k r u.snap a.e (a.anchor i v) :=
  Armor.PorchTheory.chamber b (h.anchor i v)

end Fits
end Seat

namespace Ticket

namespace Issued

variable {t : Ticket s} (h : t.Issued a u)
include h

theorem pool : t.i ∈ u.pool :=
  u.mem_pool.mpr h.batch

theorem bills {j} (hj : u.tints j = true) : t.Bills a u (Leaf.sign u.neg j) := by
  rcases (u.tints_iff j).mp hj with hm | rfl
  · unfold Leaf.sign; split
    · exact h.muted hm
    exact h.ink
  rw [Leaf.sign_zero]; exact h.ink

theorem fee_ne (j) : t.fee a u j ≠ 0 := by
  refine mul_ne_zero (h.drum _) ?_
  split
  · exact (h.bills ‹_›).ne
  exact one_ne_zero

theorem cost_ne (I) : t.cost a u I ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun j _ => h.fee_ne j)

end Issued

open Finset

variable (t : Ticket s) (a : Seat)

private theorem prod_iso_aux {solo : Bool} (h : solo = true) (n muted : Bool) (f : Bool → KC) :
    (∏ j : Leaf solo, if muted || j == 0 then f (Leaf.sign n j) else 1) =
      f n * (if muted then f (!n) else 1) := by
  subst solo
  rw [show (univ : Finset (Leaf true)) = {0,1} from by decide, prod_pair (by decide)]
  cases muted <;> rfl

theorem prod_iso (h : u.solo = true) (f : Bool → KC) :
    (∏ j, if u.tints j then f (Leaf.sign u.neg j) else 1) =
      f u.neg * (if u.muted then f (!u.neg) else 1) :=
  prod_iso_aux h _ _ _

theorem prod_tx (h : u.solo = false) (f : Bool → KC) :
    (∏ j, if u.tints j then f (Leaf.sign u.neg j) else 1) = f u.neg := by
  have hm : u.muted ≠ true := fun e => by have := u.muted_solo e; simp [h] at this
  simp [u.tints_iff, hm, Leaf.sign_zero]

private theorem full_iso {solo : Bool} (h : solo = true) (n : Bool) (f : Fin 24 → Bool → KC) :
    (∏ j : Leaf solo, f j.species (Leaf.sign n j)) = f 0 n * f 0 (!n) := by
  subst solo
  rw [show (univ : Finset (Leaf true)) = {0,1} from by decide, prod_pair (by decide)]
  rfl

private theorem full_tx {solo : Bool} (h : solo = false) (n : Bool) (f : Fin 24 → Bool → KC) :
    (∏ j : Leaf solo, f j.species (Leaf.sign n j)) = ∏ j, f j n := by
  subst solo
  simp only [Leaf.sign, Bool.false_eq_true, false_and, ite_false]; rfl

theorem cost_tx (h : u.solo = false) :
    t.cost a u univ = (∏ j, u.drum t.i a.e j u.neg) * t.rate u.neg := by
  unfold cost fee WZ.Slip.pulse
  rw [prod_mul_distrib, prod_tx h, full_tx h]

theorem cost_iso (h : u.solo = true) :
    t.cost a u univ =
      (u.drum t.i a.e 0 u.neg * u.drum t.i a.e 0 (!u.neg)) *
      (t.rate u.neg * if u.muted then t.rate (!u.neg) else 1) := by
  unfold cost fee WZ.Slip.pulse
  rw [prod_mul_distrib, prod_iso h, full_iso h]

theorem seed_tx (h : u.solo = false) (q : Spot) :
    (∏ j, t.seed a u q j) =
      glow u.snap a.e t.i q ^ 24 * tint u.snap a.e t.i q u.neg (t.code u.neg) := by
  simp only [seed, h, Bool.false_eq_true, ite_false]
  rw [prod_mul_distrib, prod_tx h (fun n => tint u.snap a.e t.i q n (t.code n)),
    prod_const, card_univ, Leaf.card, h]

theorem seed_iso (h : u.solo = true) (q : Spot) :
    (∏ j, t.seed a u q j) =
      glow u.snap a.e t.i q ^ 2 *
      (reg u.snap a.e t.i q (t.code u.neg) *
        if u.muted then reg u.snap a.e t.i q (t.code (!u.neg)) else 1) := by
  simp only [seed, h, ite_true]
  rw [prod_mul_distrib, prod_iso h (fun n => reg u.snap a.e t.i q (t.code n)),
    prod_const, card_univ, Leaf.card, h]

variable (c : Coupon u) (v : K)

theorem input (j y) : (t.line a c v).input j y =
    Pi.single (t.word u j) (t.seed a u (a.actual u.snap t.i v y) j) := rfl

theorem tone (j y) : (t.line a c v).input j y (t.word u j) =
    t.seed a u (a.actual u.snap t.i v y) j := by rw [input, Pi.single_eq_same]

theorem window : (t.lane a c).window = bank := rfl

theorem avg {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (f : K → A) : (t.lane a c).avg f = wash f := rfl

namespace Track

variable {t a c v} (h : t.Track a c v)
include h

theorem pay_tx (hs : u.solo = false) (z : K) :
    (t.line a c v).payment (axis z) *
      (∏ j, (t.line a c v).input j (axis z) (t.word u j)) =
      wage u.snap a.e t.i (plot t.i a.z (a.l, z) v) u.neg (t.code u.neg) := by
  simp_rw [tone, a.actual_axis]
  rw [h.bill hs, seed_tx t a hs, wage, mul_assoc]

theorem pay_iso (hs : u.solo = true) (z : K) :
    (t.line a c v).payment (axis z) *
      (∏ j, (t.line a c v).input j (axis z) (t.word u j)) =
      let q := plot t.i a.z (a.l, z) v
      glow u.snap a.e t.i q ^ 2 *
      (reg u.snap a.e t.i q (t.code u.neg) *
        if u.muted then reg u.snap a.e t.i q (t.code (!u.neg)) else 1) := by
  simp_rw [tone, a.actual_axis]
  rw [h.solo hs, seed_iso t a hs, one_mul]

end Track
end Ticket

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo
