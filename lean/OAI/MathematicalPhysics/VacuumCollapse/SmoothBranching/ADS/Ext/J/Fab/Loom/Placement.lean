module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.LoomMill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJFabLoomRound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Motion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI

/-!
# Loom: physical placement

This file organizes the construction of a draft, and a seed for
each step choice, out of the following ingredients:

* charge assignment (including axial gaps and exact demands),
* pitch placement with a ray-height adjustment.

A `Line` is the data at the point where charges have been assigned
(supplied in the last part of this file). From it `Line.spin`
provides the final loom conclusion. The pitch ingredient, `Line.Control`, is proved
after the assembly theorem `Control.make`.

* **Placements.** Work in global pitches `y`. Mate pitch-splits
  for bond calibration depend on charges only. In positioning
  the waves, tuner moves can be shadowed by their mates (idle)
  without disturbing demands.
* **Levels.** Chosen tightly using shared action targets
  for bonded pairs; this ensures good central-limit behavior.
  Also restricted to multiples of Q to suppress their impact
  on phase congruences.
* **Heights and keys.** The height of a placement at each bay
  is the readout of the parabolic ray centered at that bay.
  Using the momentum constraints this differs from readout
  of cone height (ray at origin) by a known amount (torque).
  Thus the key conditions say that the heights reach a certain
  grid. We first land exactly on a nearby grid designed to be
  identical on copies -- pretending levels are zero, and no
  torque correction at priority bays. This stage is repeatable
  and is the one for making chirp choices. Then it turns out
  there's only an extremely tiny correction to make for the true
  grid with the final chirps.
* **Height control.** The pitch ingredient is: we have a
  placement, and can freely adjust heights (meeting targets
  within a specified valuation radius). This is done with two
  passes of tuner moves: early and late. Read after `Control.make`
  for the proof.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Loom

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section
open scoped DPrice

section
open scoped KArith

open ZoomCalc

variable [Zoom] [Request] [Design] [Forecast]

variable {m : Shop}

structure SetUp (s : Stage) (w : Weave m) (a : Art m) (t : ℝ) : Prop extends Mill s w where
  art : a.Valid s w t
  stage : s.Valid
  bounds : s.toPlane.Bounds

/-- Charge assignment. The last condition (ring) is the axial gap.
It's formulated on short words already, leaving the conversion from
inks to downstream. -/
structure Line (s : Stage) (w : Weave m) (a : Art m) (t : ℝ) extends SetUp s w a t where
  q : m.Wave → K
  lifts : Lifts q
  shadow (i) : Shadows (q i / s.n) (a.Q i)
  read (j) : m.rig.readout q j = (targetLab m s j).q
  rep : w.Repeats q
  exact (i) : w.color i = none → Free m i → q i / s.n = a.q i
  ring (v) : v.len ≤ s.storeCap → w.Local v → ¬ m.rig.Generated v →
    ExactPrice (-s.bandN) (v.dot q)

variable {s : Stage} {w : Weave m} {a : Art m} {t : ℝ}

namespace Line

variable (c : Line s w a t)

theorem n_pos (s : Stage) : 0 < s.n := mon_pos _

private theorem unpack {x : K} {r : ℝ} (h : Shadows (x / s.n) r) (hr : 0 < r) :
    0 < x ∧ ExactPrice (-s.bandN) x := by
  refine ⟨(div_pos_iff_of_pos_right (n_pos s)).mp (h.pos hr), ?_⟩
  simpa [div_mul_cancel₀ _ (n_pos s).ne'] using (h.exactPrice hr.ne').mul (n_price s)

theorem pos (i) : 0 < c.q i :=
  (unpack (c.shadow i) (c.art.positive i)).1

theorem price (i) : ExactPrice (-s.bandN) (c.q i) :=
  (unpack (c.shadow i) (c.art.positive i)).2

def δ (i : m.Wave) := c.q (m.bond i) - c.q i

theorem δ_shadow (i) :
    Shadows (c.δ i / s.n) (a.Q (m.bond i) - a.Q i) := by
  rw [δ, sub_div]
  exact (c.shadow _).sub (c.shadow i)

theorem δ_pos {i} (hi : m.first i = true) : 0 < c.δ i :=
  (unpack (c.δ_shadow i) (c.art.ratio i hi).1).1

theorem δ_price {i} (hi : m.first i = true) : ExactPrice (-s.bandN) (c.δ i) :=
  (unpack (c.δ_shadow i) (c.art.ratio i hi).1).2

/-- Positive pitch split for setting the prescribed tiny pole gap. -/
def split (i : m.Wave) : K :=
  K.sqrt ((m.setpoint s i - s.κ)/s.c * (c.δ i / (c.q i * c.q (m.bond i))))

theorem split_sq {i} (hi : m.first i = true) :
    (c.split i)^2 =
      (m.setpoint s i - s.κ)/s.c * (c.δ i / (c.q i * c.q (m.bond i))) := by
  have h : High 0 (m.setpoint s i) :=
    (ExactPrice.mon _).price.high (pole_pos s _)
  have hh := h.abs_lt c.bounds.κ.exactPrice.low
  rw [abs_of_pos c.bounds.κ_pos] at hh
  exact K.sq_sqrt (mul_pos (div_pos_of_neg_of_neg
    (sub_neg.mpr (abs_lt.mp hh).2) c.bounds.c_neg)
    (div_pos (c.δ_pos hi) (mul_pos (c.pos i) (c.pos _)))).le

theorem split_price {i} (hi : m.first i = true) :
    Price (s.ny 0.5) (c.split i) := by
  unfold split
  have h : Price 0 (m.setpoint s i) :=
    (ExactPrice.mon _).price.mono (pole_pos s _).le
  refine (Price.sqrt (p := s.bandN) ?_).mono (by eprice [s.weight_pos])
  dprice s.weight_pos [h, c.bounds.c.exactPrice, c.bounds.κ.exactPrice,
    c.δ_price hi, c.price i, c.price (m.bond i)]

def b (y : m.Wave → K) (i) := y i * c.q i

def x (y : m.Wave → K) : m.Chart :=
  fun i => (c.b y i, c.q i)

theorem pitch (y : m.Wave → K) (i) : (c.x y i).pitch = y i :=
  mul_div_cancel_right₀ _ (c.pos i).ne'

theorem dot_b (y : m.Wave → K) (v : Word m.Wave) :
    (v.dot (c.x y)).b = v.dot (c.b y) :=
  v.map_dot (AddMonoidHom.fst K K) _

theorem dot_q (y : m.Wave → K) (v : Word m.Wave) :
    (v.dot (c.x y)).q = v.dot c.q :=
  v.map_dot (AddMonoidHom.snd K K) _

/-- A placement, expressed in **global** pitches.
Doesn't specify any key equations yet. -/
structure Placed (y : m.Wave → K) : Prop where
  lifts : Lifts y
  shadow (i) : Shadows (y i - w.pos i) (a.Y i)
  read (j) : m.rig.readout (c.b y) j = (targetLab m s j).b
  bond (i) : m.first i = true → y (m.bond i) - y i = c.split i
  fine (i) : Free m i → m.first i = true →
    Price (s.ny 0.5) (y i - w.pos i - a.y i)

namespace Placed
variable {c} {y : m.Wave → K} (h : c.Placed y)
include h

theorem coord (j) :
    m.rig.readout (c.x y) j = targetLab m s j :=
  Prod.ext ((c.dot_b ..).trans (h.read j)) ((c.dot_q ..).trans (c.read j))

theorem xy : Lifts (c.x y) := (h.lifts.mul c.lifts).pair c.lifts

/-- In each incidence at a bay the position minus bay center
is infinitesimal. Pitches relative to that center inherit
the exact same shadow. -/
theorem site (j i) (hi : i ∈ (m.rig.demand j).support) :
    Shadows (y i - w.center j) (a.Y i) := by
  simpa using (h.shadow i).add (c.weave.demand j i hi)

theorem sep (j k l) (ne : k ≠ l) :
    ExactPrice 0 (y (m.rig.tuner j k) - y (m.rig.tuner j l)) := by
  have p (n) := h.site j _ (c.static.rig.tuner_mem j n)
  simpa using ((p k).sub (p l)).exactPrice (sub_ne_zero.mpr ((c.art.injective j).ne ne))

theorem fixed : m.Fixed s (c.x y) := by
  intro i hi
  have p := (c.pos i).ne'
  have q := (c.pos (m.bond i)).ne'
  have δ := (c.δ_pos hi).ne'
  rw [Shop.poleGap, Coord.offset_eq (x := c.x y i)
    (y := c.x y (m.bond i)) p q δ, pitch, pitch, h.bond i hi, c.split_sq hi]
  change s.κ + s.c * (c.q i * c.q (m.bond i) / c.δ i * _) = _
  rw [mul_left_comm (_/c.δ i), ← inv_div (c.q i * _) (c.δ i),
    mul_inv_cancel₀ (div_ne_zero (mul_ne_zero p q) δ), mul_one,
    mul_div_cancel₀ _ c.bounds.c_neg.ne, add_sub_cancel]

theorem fine_bond : ∀ i, Price (s.ny 0.5) (y (m.bond i) - y i) :=
  c.static.usable.around fun i hi => by
    have g := (h.bond i hi).symm ▸ c.split_price hi
    exact ⟨g, by rw [c.static.usable.inv i]; exact g.sub_symm⟩

theorem location (i) :
    |(c.x y i).pitch / mon (-s.belt)-m.crew.middle| ≤ 0.049 := by
  rw [pitch,c.crew]
  have d : High 0 ((y i-w.pos i)/mon (-s.belt)) := by
    dprice s.weight_pos [(h.shadow i).price]
  have b := d.abs_lt (show Low 0 (1/1000 : K) by dprice [])
  rw [abs_of_pos (show (0:K)<1/1000 by norm_num), sub_div] at b
  exact (abs_sub_le _ (w.pos i / mon (-s.belt)) _).trans
    ((add_le_add b.le (c.location i)).trans (by norm_num))

theorem close (i j) :
    Price 0 ((c.x y i).pitch - (c.x y j).pitch) ↔ Price 0 (w.pos i-w.pos j) := by
  rw [pitch,pitch]
  constructor <;> intro e
  · exact (h.shadow i).price.sub_symm.sub_trans (e.sub_trans (h.shadow j).price)
  · exact (h.shadow i).price.sub_trans (e.sub_trans (h.shadow j).price.sub_symm)

theorem cluster {v} (hv : w.Local v) : m.Cluster (c.x y) v.ink := by
  rintro ⟨_,i⟩ hi ⟨_,j⟩ hj
  exact (h.close i j).mpr
    (hv _ (Word.mem_support_iff.mpr ⟨_,hi⟩) _ (Word.mem_support_iff.mpr ⟨_,hj⟩))

theorem rings (g : Ink m.Wave) (hlen : g.card ≤ s.storeCap)
    (hc : m.Cluster (c.x y) g) (hn : ¬ m.Clear g) :
    m.Rings s (c.x y) g := by
  have cc i (hi : i ∈ g.word.support) u (hu : u ∈ g) :
      Price 0 ((c.x y i).pitch - (c.x y u.2).pitch) := by
    obtain ⟨b,hb⟩ := Word.mem_support_iff.mp hi
    exact hc (b,i) (Multiset.subset_of_le g.ink_word_le hb) u hu
  have q : ExactPrice (-s.bandN) (g.word.dot (c.x y)).q := by
    rw [dot_q]
    apply c.ring _ (g.len_word_le.trans hlen)
    · intro i hi j hj
      obtain ⟨b,hb⟩ := Word.mem_support_iff.mp hj
      exact (h.close i j).mp (cc i hi (b,j) (Multiset.subset_of_le g.ink_word_le hb))
    · exact fun t => hn (c.static.clear g (hlen.trans (by unfold horizon; eprice [s.weight_pos])) t)
  refine ⟨.inl q, fun _ => q, fun u hu => ?_⟩
  let p := (c.x y u.2).pitch
  let r : Coord →+ K :=
    AddMonoidHom.fst K K - (AddMonoidHom.mulLeft p).comp (AddMonoidHom.snd K K)
  have hr (v : Coord) (hv : v.q ≠ 0) : r v = (v.pitch - p)*v.q := by
    rw [sub_mul, Coord.pitch_mul hv]; rfl
  have val : Price (-s.bandN) (r (g.word.dot (c.x y))) := by
    rw [Word.map_dot]
    apply price_dot
    intro i hi
    rw [hr _ (c.pos i).ne']
    change Price _ ((_-_)*c.q i)
    simpa only [zero_add] using (cc i hi u hu).mul (c.price i).price
  rw [hr _ q.ne_zero] at val
  simpa [q.ne_zero] using val.div q.low

end Placed

/-! ## Level choice and the central-limit alignment -/

structure Rhythm (l : m.Wave → K) : Prop where
  lifts : Lifts l
  lattice (i) : IntK (l i / s.Q)
  err (i) : Limited ((l i - a.action i*c.q i)/s.n.sqrt)

structure Score (l : m.Wave → K) : Prop extends c.Rhythm l where
  repeat_level {i k} :
    c.q i = c.q k → a.action i = a.action k → l i = l k
  precise (i) : Price (s.fy (-s.ν)) (l i - a.action i*c.q i)

theorem sqrt_price (s : Stage) : ExactPrice (-s.bandN/2) s.n.sqrt :=
  (n_price s).sqrt (n_pos s).le

omit [Request] [Design] [Forecast] in
theorem round_lift {A R : Type} [Reps A R] [Tabular A] {f : A → K} (hf : Lifts f) :
    ∃ g : K → K, Lifts (fun i => g (f i)) ∧
      (∀ v, IntK (g v)) ∧ (∀ v, Price 0 (g v - v)) := by
  obtain ⟨d,l,r,t⟩ := round_table hf
  refine ⟨fun v => K.floor (v+d), Zed.lifts_val_iff.mpr t, fun _ => .floor _, fun v => ?_⟩
  refine Price.one.of_abs_le ?_
  rw [abs_one, abs_le]
  constructor
  · karith [l, K.lt_floor_add_one (v+d)]
  · karith [r, K.floor_le (v+d)]

theorem exists_score : ∃ l, c.Score l := by
  let f i := (a.action i*c.q i)/s.Q
  have p := c.stage.Q_pos.ne'
  obtain ⟨g,gl,gi,ge⟩ := round_lift (f := f)
    ((c.art.lifts_action.mul c.lifts).div (.const _) fun _ _ => p)
  let l i := g (f i)*s.Q
  have e (i) : Price (s.fy (-s.ν)) (l i - a.action i*c.q i) := by
    simpa only [sub_mul,f,div_mul_cancel₀ _ p,zero_add] using
      (ge (f i)).mul c.stage.Q_price
  refine ⟨l,⟨⟨gl.mul (.const _),?_,?_⟩,?_,e⟩⟩
  · intro i
    simpa [l,p] using gi (f i)
  · intro i
    apply High.shadows _ |>.limited
    dprice s.weight_pos [e i,sqrt_price s]
  · intro i k e₁ e₂; simp only [l,f,e₁,e₂]

namespace Rhythm
variable {c} {l : m.Wave → K} (h : c.Rhythm l)
include h

theorem step (u : m.Wave → K) (hu : Lifts u)
    (e : ∀ i, Det.Step s (u i)) :
    c.Rhythm (l+u) where
  lifts := h.lifts.add hu
  lattice i := by rw [Pi.add_apply, add_div]; exact (h.lattice i).add (e i).1
  err i := by
    rw [Pi.add_apply, add_sub_right_comm, add_div]
    refine (h.err i).add (Limited.one.of_abs_le ?_)
    have p : 0 < s.n.sqrt := K.sqrt_pos.mpr (n_pos s)
    rw [abs_one,abs_div,abs_of_pos p,div_le_one p]
    exact (e i).2

theorem int (i) : IntK (l i) := by
  simpa [div_mul_cancel₀ _ c.stage.Q_pos.ne'] using (h.lattice i).mul c.stage.int_Q

theorem shadow (i) :
    Shadows (l i / s.n) (a.I i * a.Q i) := by
  have e : Price (-s.bandN/2) (l i - a.action i*c.q i) := by
    simpa [div_mul_cancel₀ _ (sqrt_price s).ne_zero] using
      (h.err i).price.mul (sqrt_price s).price
  have d : High 0 ((l i - a.action i*c.q i)/s.n) := by
    dprice s.weight_pos [e,n_price s]
  simpa only [sub_div,mul_div_assoc,sub_add_cancel,zero_add] using
    d.shadows.add ((c.art.shadow_action i).mul (c.shadow i))

theorem unpack_level (i) :
    0 < l i ∧ ExactPrice (-s.bandN) (l i) :=
  unpack (h.shadow i) (mul_pos (c.art.action i) (c.art.positive i))

theorem increase {i} (hi : m.first i = true) : l i < l (m.bond i) := by
  have e := c.art.shadow_action (m.bond i)
  rw [c.art.action_bond] at e
  apply (div_lt_div_iff_of_pos_right (n_pos s)).mp
  apply (h.shadow i).lt (h.shadow _)
  rw [e.uniq (c.art.shadow_action i)]
  exact mul_lt_mul_of_pos_left (sub_pos.mp (c.art.ratio i hi).1) (c.art.action i)

theorem close (i) :
    Limited ((l i - l (m.bond i)*c.q i/c.q (m.bond i))/s.n.sqrt) := by
  let j := m.bond i
  have g : Limited (c.q i/c.q j) := by
    simpa [div_div_div_cancel_right₀ (n_pos s).ne'] using
      ((c.shadow i).div (c.shadow j) (c.art.positive j).ne').limited
  have k := (h.err i).sub ((h.err j).mul g)
  rw [show a.action j = a.action i from c.art.action_bond i,
    div_mul_eq_mul_div, ← sub_div, sub_mul, mul_assoc (a.action i),
    mul_div_cancel₀ _ (c.pos j).ne', sub_sub_sub_cancel_right] at k
  simpa only [mul_div_assoc] using k

end Rhythm

/-- The shop with its actual voices. -/
abbrev shop (_c : Line s w a t) (l : m.Wave → K) : Shop :=
  { m with voice := fun i => (a.spin i,l i,0) }

private theorem flip_limit {x : K} {r : ℝ} (h : Shadows (x / s.n) r) (hr : 0 < r) :
    Limited (s.n / x) := by
  simpa using (h.inv hr.ne').limited

namespace Placed

variable {c} {l y : m.Wave → K} (h : c.Placed y) (hl : c.Rhythm l)
include h hl

theorem pair {i} (hi : m.first i = true) :
    ((c.shop l).pair (c.x y) i).Valid s (t/2) (s.pole (m.weight i)) where
  fst := ⟨c.art.spin i, hl.int i, (hl.unpack_level i).1.le⟩
  snd := ⟨c.art.spin _, hl.int _, (hl.unpack_level _).1.le⟩
  pos := c.pos i
  lt := sub_pos.mp (c.δ_pos hi)
  ratio := by
    have p := ((c.δ_shadow i).div (c.shadow i) (c.art.positive i).ne').lt
      (Shadows.real _) ((div_lt_iff₀ (c.art.positive i)).mpr (c.art.ratio i hi).2)
    rw [div_div_div_cancel_right₀ (n_pos s).ne'] at p
    exact p
  charge := (c.shadow i).limited
  low := by
    change Limited (c.δ i)⁻¹
    apply High.shadows _ |>.limited
    dprice s.weight_pos [c.δ_price hi]
  spin := (c.art.spin_bond i).symm
  le_level := (hl.increase hi).le
  level := by
    let j := m.bond i
    change Limited (l j/c.q j)
    simpa [div_div_div_cancel_right₀ (n_pos s).ne'] using
      ((hl.shadow j).div (c.shadow j) (c.art.positive j).ne').limited
  central := .inr
    ⟨flip_limit (c.shadow i) (c.art.positive i),
     flip_limit (c.δ_shadow i) (c.art.ratio i hi).1, (hl.unpack_level _).1,
     flip_limit (hl.shadow _) (mul_pos (c.art.action _) (c.art.positive _)), hl.close i⟩
  gap := by
    let x := c.x y i
    let z := c.x y (m.bond i)
    have p := Coord.offset_eq (x := x) (y := z) (c.pos i).ne'
      (c.pos (m.bond i)).ne' (c.δ_pos hi).ne'
    rw [Det.Bond.Gap, mul_assoc, mul_div_assoc,mul_assoc]
    have e : s.κ + s.c*(x.offset z) = m.setpoint s i := h.fixed i hi
    rw [p] at e
    erw [e]
    exact ExactPrice.mon _

theorem seed (paid : (c.shop l).Paid s (c.x y)) : (c.shop l).Seed s t (c.x y) where
  toStatic := {
    c.static with
    structural := { c.static.structural with }
    priced := { c.static.priced with }
  }
  lifts := h.xy
  voice := c.art.lifts_spin.pair (hl.lifts.pair (.const _))
  paid := paid
  fixed := h.fixed
  spaced j k n ne := by rw [pitch, pitch]; exact h.sep j k n ne
  q_price i := by
    have team : (m.weight i).team = .tanner := (c.static.only i).trans c.crew
    change ExactPrice (toll s (m.weight i)) (c.q i)
    simpa [toll, Weight.high, team] using c.price i
  pair _ := h.pair hl
  location := h.location
  lock i := h.cluster (c.lock i)
  probe i := h.cluster (c.probe i)
  spacing _ _ h := (h c.crew).elim
  bucket i j e := c.weave.close i j ((h.close i j).mp e)
  rings g p q r := { h.rings g p q r with }

end Placed

def Repeats (_c : Line s w a t) (y : m.Wave → K) : Prop :=
  w.Repeats (fun i => y i - w.pos i)

/-- The **ray height** in the incidence frame. Each bay has
its own frame with origin at its center. -/
def height (y : m.Wave → K) (j : m.rig.Bay) : K :=
  m.rig.readout (fun i => c.q i*(y i-w.center j)^2) j

/-- Pitch ingredient. Start with a repeating placement; can change
heights arbitrarily at cost at most a specified amount (valuation
`p` nonnegative); if repeatability data on input, retain that too. -/
structure Control : Prop where
  start : ∃ y, c.Placed y ∧ c.Repeats y
  move {y p} : c.Placed y → 0 ≤ p → ∀ r : m.rig.Bay → K, Lifts r →
    (∀ j, Price p (r j - c.height y j)) →
    ∃ z, c.Placed z ∧ c.height z = r ∧
      (∀ i, Price p (c.b z i - c.b y i)) ∧
      (c.Repeats y → w.RepeatsBay r → c.Repeats z)

theorem draft {y l : m.Wave → K} (h : c.Placed y) (r : c.Repeats y)
    (hl : c.Score l) :
    Draft.Valid ⟨c.x y,l⟩ s w a where
  lifts := h.xy
  lifts_level := hl.lifts
  level i := ⟨(hl.unpack_level i).1.le,hl.int i⟩
  positive := c.pos
  readout := h.coord
  repeat_q _ _ e := congrArg (· / s.n) (c.rep _ _ e)
  repeat_y i j e := by rw [Draft.y,Draft.y,pitch,pitch]; exact r i j e
  repeat_level d := hl.repeat_level ((div_left_inj' (n_pos s).ne').mp d)
  shadow_q := c.shadow
  shadow_y i := by rw [Draft.y,pitch]; exact h.shadow i
  exact_q := c.exact
  fine_y i u v := by rw [Draft.y,pitch]; exact h.fine i u v
  fine_bond i := by
    rw [Draft.y,Draft.y,pitch,pitch,c.weave.bond,sub_sub_sub_cancel_right]; exact h.fine_bond i
  fine_action i := by
    change Price _ ((l i+1/2)/c.q i - _)
    rw [div_sub' (c.pos i).ne', add_sub_right_comm, mul_comm (c.q i)]
    dprice s.weight_pos [hl.precise i,c.price i]

end Line

/-! ## Torque and key accounting -/

omit [Request] [Design] [Forecast] in
theorem mul_dot {A : Type} (z : K) (v : Word A) (f : A → K) :
    z*v.dot f = v.dot (fun i => z*f i) :=
  v.map_dot (AddMonoidHom.mulLeft z) _

theorem SetUp.lab_lifts (h : SetUp s w a t) :
    Lifts (fun j => s.frame.lab (m.target j)) := by
  have l := h.static.target_lifts
  refine LiftsOn.pair (LiftsOn.pair ?_ ?_) ?_
  · exact (LiftsOn.const _).mul (((LiftsOn.const _).mul l.fst).add ((LiftsOn.const _).mul l.snd))
  · exact (LiftsOn.const _).mul l.snd
  · exact ((LiftsOn.const _).mul l.fst).add ((LiftsOn.const _).mul l.snd)

namespace Line
variable (c : Line s w a t)

/-- The torque contribution to cone height. -/
def torque (_c : Line s w a t) (j : m.rig.Bay) :=
  2*w.center j*(targetLab m s j).b - w.center j^2*(targetLab m s j).q

/-- The small torque on priority bays (zeroed out elsewhere). -/
def held (j : m.rig.Bay) := if w.priority j then c.torque j else 0

def rotation (_c : Line s w a t) (i : m.Wave) := a.spin i*s.Ω + s.Φ*(1/2)

def due (j : m.rig.Bay) :=
  (s.frame.lab (m.target j)).ell + m.rig.readout c.rotation j +
    s.c*(c.torque j-c.held j)

theorem torque_lifts : Lifts c.torque := by
  have k : Lifts w.center :=
    c.weave.pos_lifts.comp c.static.rig.pivot_lifts (Set.mapsTo_univ ..)
  have l := c.lab_lifts.fst
  exact (((LiftsOn.const _).mul k).mul l.fst).sub ((k.pow _).mul l.snd)

omit [Request] [Design] [Forecast] [Zoom] in
theorem branch {A R B S : Type} [Reps A R] [Reps B S] {p : A → Prop}
    [DecidablePred p] (hp : Lifts p) {f g : A → B} (hf : Lifts f) (hg : Lifts g) :
    Lifts (fun x => if p x then f x else g x) :=
  hp.split
    ((hf.mono (Set.subset_univ _)).congr fun _ h => (ite_eq_left h.2).symm)
    ((hg.mono (Set.subset_univ _)).congr fun _ h => (ite_eq_right h.2).symm)

theorem held_lifts : Lifts c.held :=
  branch (c.weave.priority_lifts.eq (.const _)) c.torque_lifts (.const _)

theorem due_lifts : Lifts c.due := by
  have l : Lifts c.rotation := (c.art.lifts_spin.mul (.const _)).add (.const _)
  exact (c.lab_lifts.snd.add (c.static.rig.readout_lifts l)).add
    ((LiftsOn.const _).mul (c.torque_lifts.sub c.held_lifts))

theorem due_rep : w.RepeatsBay c.due := by
  have r : w.Repeats c.rotation := by
    intro i j h; unfold rotation; rw [c.art.repeat_spin i j h]
  intro i j h
  unfold due held
  rw [ite_eq_left (c.weave.priority h).1, ite_eq_left (c.weave.priority h).2, sub_self,sub_self,
    c.weave.target i j h, c.weave.readout r i j h]

theorem held_price (j) : Price (fuzz s) (c.held j) := by
  rw [held]
  split
  case isFalse => exact .zero
  rename_i hj
  have h := c.weave.tiny j hj
  rw [torque,h.1,mul_zero,sub_zero]
  have p : Price (-s.belt) (w.center j) := c.weave.pos_bound _
  dprice s.weight_pos [p,h.2]

variable {y : m.Wave → K}

theorem height_rep (h : c.Repeats y) :
    w.RepeatsBay (c.height y) := by
  let f i := c.q i*(y i - w.pos i)^2
  have r : w.Repeats f := by
    intro i j e
    unfold f; rw [c.rep _ _ e, show y i - _ = _ from h i j e]
  have g (j) (hj : w.priority j = true) :
      c.height y j = m.rig.readout f j := by
    apply Word.dot_congr
    intro i hi
    unfold f
    rw [c.weave.point j i hj hi]
  intro i j e
  rw [g _ (c.weave.priority e).1,g _ (c.weave.priority e).2]
  exact c.weave.readout r _ _ e

variable {c}
theorem Placed.cone (h : c.Placed y) (j) :
    m.rig.readout (fun i => (c.x y i).cone) j = c.height y j + c.torque j := by
  rw [torque, ← h.read, ← c.read, height]
  unfold Rig.readout
  rw [mul_dot,mul_dot,← Word.dot_sub,← Word.dot_add]
  apply Word.dot_congr
  intro i _
  rw [Pi.add_apply,Pi.sub_apply, Coord.cone_eq,pitch]
  change c.b y i * _ = _
  unfold b
  karith

theorem Placed.height_lifts (h : c.Placed y) :
    Lifts (c.height y) := by
  have l : Lifts (fun i => (c.x y i).cone) :=
    Coord.lifts_cone.comp h.xy fun i _ => (c.pos i).ne'
  refine ((c.static.rig.readout_lifts l).sub c.torque_lifts).congr fun j _ => ?_
  dsimp only
  rw [h.cone,add_sub_cancel_right]

/-- First choose repeatable data, twisting against the due amounts exactly.
That is: as if zero levels, and torque not charged on priority bays. -/
theorem Control.draft_pitch (g : c.Control) :
    ∃ y, c.Placed y ∧ c.Repeats y ∧ ∀ j, IntK (c.due j + s.c*c.height y j) := by
  obtain ⟨y,h,hr⟩ := g.start
  let v j := c.due j + s.c*c.height y j
  have l : Lifts v := c.due_lifts.add ((LiftsOn.const _).mul h.height_lifts)
  obtain ⟨f,lf,hf,p⟩ := round_lift l
  let r j := (f (v j)-c.due j)/s.c
  have nc := c.bounds.c_neg.ne
  have lr : Lifts r := (lf.sub c.due_lifts).div (.const _) fun _ _ => nc
  have e (j) : Price 0 (r j-c.height y j) := by
    rw [show r j = _ from rfl, div_sub' nc, sub_sub]
    simpa using (p (v j)).div c.bounds.c.exactPrice.low
  obtain ⟨z,k,hz,_,rep⟩ := g.move h le_rfl r lr e
  refine ⟨z,k,rep hr ?_,fun j => ?_⟩
  · intro i j t; unfold r v; rw [c.due_rep i j t, c.height_rep hr i j t]
  · rw [hz,show r j = _ from rfl,mul_div_cancel₀ _ nc,add_sub_cancel]
    exact hf _

variable {l : m.Wave → K}

theorem Placed.paid (h : c.Placed y)
    (hφ : ∀ j, IntK (c.due j + s.c*(c.height y j+c.held j) + s.Φ*m.rig.readout l j)) :
    (c.shop l).Paid s (c.x y) where
  coord := h.coord
  twist j := by
    have t :
        m.rig.readout ((c.shop l).spinTax s) j =
          m.rig.readout c.rotation j + s.Φ*m.rig.readout l j := by
      unfold Rig.readout
      rw [mul_dot,← Word.dot_add]
      apply Word.dot_congr
      intro i _
      change a.spin i*s.Ω + s.Φ*(l i+1/2) = c.rotation i + _
      rw [rotation,mul_add]
      karith
    rw [Shop.key_readout c.pos,h.cone,t]
    refine (congrArg IntK ?_).mp (hφ j).neg
    unfold due
    karith

theorem Rhythm.rot_int (hl : c.Rhythm l) (j) :
    IntK ((s.P/s.Q)*m.rig.readout l j) := by
  unfold Rig.readout
  rw [mul_dot,Word.dot_def]
  refine Finset.sum_induction _ IntK (fun _ _ => IntK.add) IntK.zero ?_
  intro i _
  rw [div_mul_eq_mul_div,mul_div_assoc,zsmul_eq_mul]
  exact (IntK.intCast _).mul (c.stage.int_P.mul (hl.lattice i))

theorem Control.finalize (g : c.Control) (hl : c.Rhythm l)
    (h : c.Placed y) (k : ∀ j, IntK (c.due j + s.c*c.height y j)) :
    ∃ x, (c.shop l).Seed s t x ∧ ∀ i, Price (fuzz s) (x i - c.x y i) := by
  let r j := c.height y j - (c.held j + s.detune*m.rig.readout l j/s.c)
  have nc := c.bounds.c_neg.ne
  have lr : Lifts r := h.height_lifts.sub (c.held_lifts.add
    (((LiftsOn.const _).mul (c.static.rig.readout_lifts hl.lifts)).div
      (.const _) fun _ _ => nc))
  have p (j) : Price (fuzz s) (r j - c.height y j) := by
    have d : Price (-s.bandN) (m.rig.readout l j) :=
      price_dot _ fun i _ => (hl.unpack_level i).2.price
    unfold r
    rw [sub_right_comm, sub_self]
    dprice s.weight_pos [d,c.held_price j,c.stage.detune_price,c.bounds.c.exactPrice]
  obtain ⟨z,hz,hzr,close,_⟩ := g.move h (by eprice [s.weight_pos]) r lr p
  refine ⟨_,hz.seed hl (hz.paid ?_),fun i => ?_⟩
  · intro j
    rw [hzr]
    unfold r
    refine (congrArg IntK ?_).mp ((k j).add (hl.rot_int j))
    have e := mul_div_cancel₀ (s.detune * m.rig.readout l j) nc
    unfold Stage.detune at e ⊢
    karith [e]
  · refine price_prod_iff.mpr ⟨close i,?_⟩
    change Price _ (c.q i-c.q i)
    rw [sub_self]
    exact .zero

theorem Control.make (g : c.Control) :
    ∃ d : Draft m, d.Valid s w a ∧ d.Continues s a t := by
  obtain ⟨l,hl⟩ := c.exists_score
  obtain ⟨y,h,r,k⟩ := g.draft_pitch
  exact ⟨_, c.draft h r hl, fun u h₁ h₂ => g.finalize (hl.step u h₁ h₂) h k⟩

end Line

/-! ## Pitch placement -/

section Shadow

omit [Request] [Design] [Forecast]

/-- Pivots from the shadows of demands. -/
theorem pivot_shadow {A : Type} (v : Word A) (x : A) (hx : v x = 1)
    (f : A → K) (g : A → ℝ)
    (h : Shadows (v.dot f) (v.dot g))
    (k : ∀ i ∈ v.support, i ≠ x → Shadows (f i) (g i)) :
    Shadows (f x) (g x) := by
  classical
  have hm : x ∈ v.support := Finsupp.mem_support_iff.mpr (by rw [hx]; decide)
  rw [Word.dot_def,Word.dot_def,
    ← Finset.add_sum_erase _ _ hm,← Finset.add_sum_erase _ _ hm,hx,
    one_smul,one_smul] at h
  have r (i) (hi : i ∈ v.support.erase x) :
      Shadows (v i • f i) (v i • g i) := by
    obtain ⟨p,q⟩ := Finset.mem_erase.mp hi
    rw [zsmul_eq_mul,zsmul_eq_mul]
    exact (Shadows.intCast _).mul (k i q p)
  simpa using h.sub (Shadows.sum r)

omit [Request] [Design] [Forecast] in
theorem dot_div {A : Type} (v : Word A) (f : A → K) (x : K) :
    v.dot (fun i => f i / x) = v.dot f / x := by
  simpa only [div_eq_inv_mul] using (mul_dot x⁻¹ v f).symm

end Shadow

namespace SetUp

variable (h : SetUp s w a t)
include h

theorem pivot_unique {j i} (hi : i ∈ (m.rig.demand j).support) (ne : i ≠ m.rig.pivot j) :
    Free m i := by
  rintro ⟨k,rfl⟩
  exact Finsupp.mem_support_iff.mp hi (h.static.rig.away _ _ _
    (fun e => ne (congrArg _ e.symm)) (.inr (.inr rfl)))

theorem rep_post {f : m.rig.Bay → K} (hf : w.RepeatsBay f) :
    w.Repeats (m.rig.post f) := by
  intro i j e
  by_cases u : i ∈ Set.range m.rig.pivot
  · obtain ⟨k,rfl⟩ := u
    obtain ⟨l,r,rfl⟩ := h.weave.tuner e
    rw [h.static.rig.post_pivot, h.static.rig.post_pivot]
    exact hf k l r
  · have v : j ∉ Set.range m.rig.pivot := by
      rintro ⟨k,rfl⟩
      obtain ⟨l,_,rfl⟩ := h.weave.tuner (h.weave.symm e)
      exact u ⟨l,rfl⟩
    rw [m.rig.post_out _ u,m.rig.post_out _ v]

end SetUp

namespace Line
variable (c : Line s w a t)

def Touched (_c : Line s w a t) (d : m.Wave → K) : Prop :=
  ∀ i, i ∉ Set.range (Function.uncurry m.rig.tuner) → d i = 0

def shift (y d : m.Wave → K) (i) :=
  y i + (d i/c.q i + d (m.bond i)/c.q (m.bond i))

theorem shift_lifts {y d} (hy : Lifts y) (hd : Lifts d) :
    Lifts (c.shift y d) := by
  have l := hd.div c.lifts fun i _ => (c.pos i).ne'
  exact hy.add (l.add (l.comp c.static.usable.bond_lifts (Set.mapsTo_univ ..)))

theorem shift_rep {y d} (hy : c.Repeats y) (hd : w.Repeats d) :
    c.Repeats (c.shift y d) := by
  intro i j e
  have k := c.weave.bond_copy e
  dsimp only [shift]
  rw [add_sub_right_comm,show y i-_ = y j-_ from hy _ _ e,← add_sub_right_comm,
    hd _ _ e,hd _ _ k,c.rep _ _ e,c.rep _ _ k]

theorem shift_bond (y d) (i) :
    c.shift y d (m.bond i) - c.shift y d i = y (m.bond i) - y i := by
  rw [shift,shift,c.static.usable.inv i]
  karith

include c in
theorem idle {i j} (hi : i ∈ (m.rig.demand j).support) :
    m.bond i ∉ Set.range (Function.uncurry m.rig.tuner) := by
  rintro ⟨⟨k,l⟩,e⟩
  change m.rig.tuner k l = _ at e
  apply Finsupp.mem_support_iff.mp hi
  rw [← c.static.usable.inv i,← e]
  exact c.static.idle ..

theorem shift_eq (y) {d} (hd : c.Touched d)
    {i j} (hi : i ∈ (m.rig.demand j).support) :
    c.shift y d i = y i + d i/c.q i := by
  rw [shift,hd _ (c.idle hi),zero_div,add_zero]

theorem shift_read (y) {d} (hd : c.Touched d) :
    m.rig.readout (c.b (c.shift y d)) = m.rig.readout (c.b y) + m.rig.readout d := by
  rw [← Rig.readout_add]
  funext j
  apply Word.dot_congr
  intro i hi
  rw [b,Pi.add_apply,b,c.shift_eq y hd hi,add_mul,div_mul_cancel₀ _ (c.pos i).ne']

theorem post_touched (f) : c.Touched (m.rig.post f) := by
  intro i hi
  apply Rig.post_out
  rintro ⟨j,rfl⟩
  exact hi ⟨(j,0),rfl⟩

/-! ### Initial placement

Complete free pitches by calibrating bonded mates and balancing
every bay with its pivot. Existence at standard part guarantees the
realigned pitches have the right shadows. -/

def start (i) :=
  w.pos i + if m.first i then a.y i else a.y (m.bond i) + c.split (m.bond i)

theorem split_lifts : Lifts c.split := by
  have q := c.lifts.comp c.static.usable.bond_lifts (Set.mapsTo_univ ..)
  have v : Lifts (m.setpoint s) :=
    c.static.structural.lifts_weight.standard (fun z => mon (s.pole z))
  exact (((v.sub (.const _)).div (.const _) (fun _ _ => c.bounds.c_neg.ne)).mul
    ((q.sub c.lifts).div (c.lifts.mul q) fun i _ =>
      mul_ne_zero (c.pos i).ne' (c.pos _).ne')).sqrt

theorem split_rep : w.Repeats c.split := by
  intro i j e
  unfold split Shop.setpoint δ
  rw [c.rep _ _ e,c.rep _ _ (c.weave.bond_copy e),c.weave.weight _ _ e]

theorem start_lifts : Lifts c.start :=
  c.weave.pos_lifts.add (branch (c.static.first_lifts.eq (.const _))
    c.art.lifts_y ((c.art.lifts_y.add c.split_lifts).comp
      c.static.usable.bond_lifts (Set.mapsTo_univ ..)))

theorem start_rep : c.Repeats c.start := by
  intro i j e
  have k := c.weave.bond_copy e
  dsimp only [start]
  rw [add_sub_cancel_left,add_sub_cancel_left,c.weave.first _ _ e,c.art.repeat_y _ _ e,
    c.art.repeat_y _ _ k,c.split_rep _ _ k]

/-- Correction needed in horizontal momentum. -/
def makeUp (y : m.Wave → K) (j : m.rig.Bay) :=
  (targetLab m s j).b - m.rig.readout (c.b y) j

theorem makeUp_lifts {y} (hy : Lifts y) : Lifts (c.makeUp y) :=
  c.lab_lifts.fst.fst.sub (c.static.rig.readout_lifts (hy.mul c.lifts))

theorem site_read (y : m.Wave → K) (j : m.rig.Bay) (z : K) :
    m.rig.readout (fun i => (y i - z)*c.q i) j =
      m.rig.readout (c.b y) j - z*(targetLab m s j).q := by
  rw [← c.read]
  unfold Rig.readout
  rw [mul_dot,← Word.dot_sub]
  exact Word.dot_congr _ fun _ _ => sub_mul ..

theorem makeUp_rep {y} (hy : c.Repeats y) : w.RepeatsBay (c.makeUp y) := by
  let f i := (y i-w.pos i)*c.q i
  have r : w.Repeats f := fun i j e => congrArg₂ _ (hy _ _ e) (c.rep _ _ e)
  have g j (hj : w.priority j = true) : m.rig.readout (c.b y) j = m.rig.readout f j := by
    have e := c.site_read y j (w.center j)
    rw [(c.weave.tiny j hj).1,mul_zero,sub_zero] at e
    rw [← e]
    apply Word.dot_congr
    intro i hi; unfold f; rw [c.weave.point j i hj hi]
  intro i j e
  rw [makeUp,makeUp,g _ (c.weave.priority e).1,g _ (c.weave.priority e).2,
    c.weave.readout r _ _ e]
  unfold targetLab; rw [c.weave.target _ _ e]

/-- Shadow recovery. -/
theorem shadow_y (y : m.Wave → K)
    (read : ∀ j, m.rig.readout (c.b y) j = (targetLab m s j).b)
    (bond : ∀ i, m.first i = true → y (m.bond i)-y i = c.split i)
    (free : ∀ i, Free m i → m.first i = true → Shadows (y i - w.pos i) (a.Y i)) :
    ∀ i, Shadows (y i - w.pos i) (a.Y i) := by
  let P i := Shadows (y i - w.pos i) (a.Y i)
  have step i (hi : m.first i = true) (h : P i) : P (m.bond i) := by
    have g : High 0 (y (m.bond i)-y i) := by
      rw [bond i hi]
      exact (c.split_price hi).high (by eprice [s.weight_pos])
    unfold P
    rw [c.weave.bond,c.art.bond]
    simpa using g.shadows.add h
  refine c.static.usable.around fun i hi => ?_
  suffices p : P i from ⟨p,step i hi p⟩
  by_cases k : i ∈ Set.range m.rig.pivot
  swap; · exact free i k hi
  obtain ⟨j,rfl⟩ := k
  let f i := ((y i-w.center j)*c.q i)/s.n
  let g i := a.Y i*a.Q i
  have r : Shadows (f (m.rig.pivot j)) (g (m.rig.pivot j)) := by
    apply pivot_shadow (m.rig.demand j) _ (c.static.rig.own ..)
    · change Shadows _ (m.rig.readout g j)
      unfold f g
      rw [c.art.balance_b,dot_div]
      change Shadows (m.rig.readout _ j / _) _
      rw [c.site_read,read]
      exact c.weave.target_b j
    · intro i hi ne
      have p : P i := by
        cases h : m.first i
        · have hb : m.first (m.bond i) = true := by rw [c.static.second,h]; rfl
          have fr : Free m (m.bond i) := by
            rintro ⟨u,e⟩; exact c.idle hi ⟨(u,0),e⟩
          rw [← c.static.usable.inv i]
          exact step _ hb (free _ fr hb)
        · exact free i (c.pivot_unique hi ne) h
      unfold P at p
      unfold f; rw [mul_div_assoc]
      have s : Shadows (y i-w.center j) (a.Y i) := by
        simpa using p.add (c.weave.demand j i hi)
      exact s.mul (c.shadow i)
  let i := m.rig.pivot j
  have h := r.div (c.shadow i) (c.art.positive i).ne'
  change Shadows (((y i - w.pos i)*c.q i/s.n)/(c.q i/s.n)) (a.Y i*a.Q i/a.Q i) at h
  rw [div_div_div_cancel_right₀ (n_pos s).ne',mul_div_cancel_right₀ _ (c.pos i).ne',
    mul_div_cancel_right₀ _ (c.art.positive i).ne'] at h
  exact h

theorem place : ∃ y, c.Placed y ∧ c.Repeats y := by
  let f := c.makeUp c.start
  let d := m.rig.post f
  let y := c.shift c.start d
  have hd : c.Touched d := c.post_touched _
  have r j : m.rig.readout (c.b y) j = (targetLab m s j).b := by
    rw [c.shift_read c.start hd]
    unfold d
    rw [c.static.rig.readout_post,Pi.add_apply]
    unfold f makeUp
    rw [add_sub_cancel]
  have b i (hi : m.first i = true) : y (m.bond i)-y i = c.split i := by
    rw [c.shift_bond,start,start,c.static.second,hi,c.static.usable.inv,c.weave.bond]
    simp
  have g i (fr : Free m i) (hi : m.first i = true) : y i-w.pos i = a.y i := by
    have he : d (m.bond i) = 0 := by
      apply hd
      rintro ⟨⟨u,k⟩,e⟩
      have p : m.first (m.bond i) = false := by rw [c.static.second,hi]; rfl
      change m.rig.tuner u k = _ at e
      rw [← e,c.static.tuner_first] at p
      contradiction
    unfold y
    rw [shift,he,zero_div,add_zero,show d i = 0 from m.rig.post_out _ fr,zero_div,add_zero,
      start,ite_eq_left hi,add_sub_cancel_left]
  have ld := c.static.rig.post_lifts (c.makeUp_lifts c.start_lifts)
  have rd := c.rep_post (c.makeUp_rep c.start_rep)
  refine ⟨y, ⟨c.shift_lifts c.start_lifts ld, c.shadow_y y r b ?_, r,b,?_⟩,
    c.shift_rep c.start_rep rd⟩
  · intro i fr hi; rw [g i fr hi]; exact c.art.shadow_y i fr hi
  · intro i fr hi; rw [g i fr hi, sub_self]; exact .zero

/-! ### Small shifts -/

variable {c} {y z d : m.Wave → K} {p : ℝ}

theorem shift_small (pd : ∀ i, Price p (d i)) (i) :
    Price (p+s.bandN) (c.shift y d i-y i) := by
  rw [shift,add_sub_cancel_left]
  have e j : Price (p+s.bandN) (d j/c.q j) := by
    simpa using (pd j).div (c.price j).low
  exact (e i).add (e _)

theorem Placed.shift (h : c.Placed y) (hd : c.Touched d)
    (ld : Lifts d) (rd : m.rig.readout d = 0) (pd : ∀ i, Price 0 (d i)) :
    c.Placed (c.shift y d) where
  lifts := c.shift_lifts h.lifts ld
  shadow i := by
    have g := (shift_small (c := c) (y := y) pd i).high (q := 0)
      (by eprice [s.weight_pos])
    simpa using g.shadows.add (h.shadow i)
  read j := by rw [c.shift_read y hd,rd,add_zero]; exact h.read j
  bond i hi := by rw [c.shift_bond]; exact h.bond i hi
  fine i fr hi := by
    rw [← sub_add_cancel (c.shift y d i) (y i), add_sub_assoc,add_sub_assoc]
    exact ((shift_small pd i).mono (by eprice [s.weight_pos])).add (h.fine i fr hi)

theorem b_move (e : ∀ i, Price (p+s.bandN) (z i - y i)) (i) :
    Price p (c.b z i - c.b y i) := by
  rw [b,b,← sub_mul]
  simpa using (e i).mul (c.price i).price

theorem Placed.height_move (h : c.Placed y) (g : c.Placed z)
    (e : ∀ i, Price (p+s.bandN) (z i - y i)) (j) :
    Price p (c.height z j - c.height y j) := by
  rw [height,height,Rig.readout,Rig.readout,← Word.dot_sub]
  apply price_dot
  intro i hi
  rw [Pi.sub_apply,← mul_sub, sq_sub_sq, sub_sub_sub_cancel_right, mul_left_comm,
    mul_comm (c.q i), sub_mul]
  simpa only [zero_add,b] using
    ((g.site j i hi).price.add (h.site j i hi).price).mul (b_move (c := c) e i)

/-! ### Height pass arithmetic

Transfer `d` horizontal momentum from pivot to one other tuner
in a bay. The height change is
`2 * d * gap + d² * (q₁⁻¹ + q₂⁻¹)`. The gap is a unit. We
write the small continuous branch of the quadratic inverse
explicitly.
-/

def transfer (g b e : K) : K :=
  let v := e/g
  v / (1+(1+b*v/g).sqrt)

omit [Request] [Design] [Forecast] in
theorem plus_ne (x : K) : 1+x.sqrt ≠ 0 :=
  (add_pos_of_pos_of_nonneg zero_lt_one (K.sqrt_nonneg x)).ne'

omit [Request] [Design] [Forecast] in
theorem transfer_spec {g b e : K} (hg : ExactPrice 0 g) (hb : High 0 b)
    (hp : 0 ≤ p) (he : Price p e) :
    let d := transfer g b e
    Price p d ∧ 2*d*g+d^2*b=e := by
  let v := e/g
  have hv : Price p v := by simpa using he.div hg.low
  have r : High 0 (b*v/g) := by simpa using (hb.mul_price (hv.mono hp)).div hg.low
  have one : Low 0 (1:K) := by dprice []
  have h : 0 < 1+b*v/g := pos_near zero_lt_one one (by simpa)
  let x := (1+b*v/g).sqrt
  have k : Low 0 (1+x) := one.of_abs_le (by
    rw [abs_one]; exact (le_add_of_nonneg_right (K.sqrt_nonneg _)).trans (le_abs_self _))
  intro d
  constructor
  · change Price _ (v / (1+x)); simpa using hv.div k
  have f : d*(1+x)=v := div_mul_cancel₀ _ k.ne_zero
  have l : (x-1)*g=b*d := by
    apply mul_right_cancel₀ k.ne_zero
    have w : (x^2-1)*g=b*v := by
      rw [K.sq_sqrt h.le, add_sub_cancel_left,div_mul_cancel₀ _ hg.ne_zero]
    karith [w,f*b]
  have m : v*g=e := div_mul_cancel₀ _ hg.ne_zero
  karith [l*d,f*g,m]

variable (c)

def other : m.rig.Knob := ⟨1, by have := c.static.spares; omega⟩

abbrev knob (j : m.rig.Bay) := m.rig.tuner j c.other

theorem other_ne : c.other ≠ 0 := fun e => Nat.succ_ne_zero _ (congrArg Fin.val e)

def gap (y : m.Wave → K) (j) := y (c.knob j) - y (m.rig.pivot j)

def curvature (j) := (c.q (c.knob j))⁻¹ + (c.q (m.rig.pivot j))⁻¹

theorem curvature_high (j) : High 0 (c.curvature j) := by
  unfold curvature
  dprice s.weight_pos [c.price (c.knob j),c.price (m.rig.pivot j)]

theorem knob_lifts : Lifts c.knob :=
  c.static.rig.tuner_lifts.comp
    (.pair .id (.const c.other)) (Set.mapsTo_univ ..)

theorem gap_lifts (hy : Lifts y) : Lifts (c.gap y) :=
  (hy.comp c.knob_lifts (Set.mapsTo_univ ..)).sub
  (hy.comp c.static.rig.pivot_lifts (Set.mapsTo_univ ..))

theorem curvature_lifts : Lifts c.curvature := by
  have i := c.lifts.inv (fun i _ => (c.pos i).ne')
  exact (i.comp c.knob_lifts (Set.mapsTo_univ ..)).add
    (i.comp c.static.rig.pivot_lifts (Set.mapsTo_univ ..))

theorem gap_rep (hy : c.Repeats y) : w.RepeatsBay (c.gap y) := by
  intro i j e
  have h k := hy _ _ (c.weave.knobs e k)
  have g := congrArg₂ (· - ·) (h c.other) (h 0)
  have p k := c.weave.point i _ (c.weave.priority e).1 (c.static.rig.tuner_mem i k)
  have q k := c.weave.point j _ (c.weave.priority e).2 (c.static.rig.tuner_mem j k)
  simpa only [gap,p,q,sub_sub_sub_cancel_right] using g

theorem curvature_rep : w.RepeatsBay c.curvature := by
  intro i j e
  unfold curvature knob Rig.pivot
  rw [c.rep _ _ (c.weave.knobs e _),c.rep _ _ (c.weave.knobs e 0)]

/-- Transfer amount, only activated on the pass's assigned bays. -/
def amount (y : m.Wave → K) (r : m.rig.Bay → K) (b : Bool) (j) :=
  if m.rig.early j = b then transfer (c.gap y j) (c.curvature j) (r j-c.height y j) else 0

variable {c} {r : m.rig.Bay → K}

theorem Placed.gap_price (h : c.Placed y) (j) : ExactPrice 0 (c.gap y j) :=
  h.sep _ _ _ c.other_ne

theorem Placed.amount_lifts (h : c.Placed y) (lr : Lifts r) (b) :
    Lifts (c.amount y r b) := by
  apply branch (c.static.rig.early_lifts.eq (.const b)) _ (.const _)
  have g := c.gap_lifts h.lifts
  have v := (lr.sub h.height_lifts).div g (fun i _ => (h.gap_price i).ne_zero)
  have l := (c.curvature_lifts.mul v).div g (fun i _ => (h.gap_price i).ne_zero)
  exact v.div ((LiftsOn.const 1).add ((LiftsOn.const 1).add l).sqrt)
    (fun _ _ => plus_ne _)

theorem amount_rep (hy : c.Repeats y) (hr : w.RepeatsBay r) (b) :
    w.RepeatsBay (c.amount y r b) := by
  intro i j e
  unfold amount
  rw [c.weave.early i j e,c.gap_rep hy i j e,c.curvature_rep i j e,hr i j e,
    c.height_rep hy i j e]

/-! ### Applying simultaneous transfers -/

variable (c)

/-- Injecting transfers at one knob in each bay. -/
def inject (f : m.rig.Bay → K) : m.Wave → K :=
  Function.extend c.knob f 0

/-- Also correct *all* pivots after this injection. -/
def displacement (f : m.rig.Bay → K) : m.Wave → K :=
  c.inject f - m.rig.post (m.rig.readout (c.inject f))

theorem knob_inj : Function.Injective c.knob :=
  fun _ _ e => (c.static.rig.tuner_inj.mp e).1

variable {f : m.rig.Bay → K}

theorem inject_lifts (h : Lifts f) : Lifts (c.inject f) :=
  lifts_extend c.knob_lifts c.knob_inj h (.const _)

theorem inject_on (f) (j) : c.inject f (c.knob j) = f j :=
  c.knob_inj.extend_apply _ _ _

theorem inject_off (f) {i} (hi : i ∉ Set.range c.knob) : c.inject f i = 0 :=
  Function.extend_apply' _ _ _ hi

theorem inject_rep (h : w.RepeatsBay f) : w.Repeats (c.inject f) := by
  intro i j e
  by_cases u : i ∈ Set.range c.knob
  · obtain ⟨k,rfl⟩ := u
    obtain ⟨l,r,rfl⟩ := c.weave.tuner e
    rw [c.inject_on,c.inject_on]
    exact h _ _ r
  · have v : j ∉ Set.range c.knob := by
      rintro ⟨k,rfl⟩
      obtain ⟨l,_,rfl⟩ := c.weave.tuner (c.weave.symm e)
      exact u ⟨l,rfl⟩
    rw [c.inject_off f u,c.inject_off f v]

theorem displacement_lifts (h : Lifts f) : Lifts (c.displacement f) :=
  (c.inject_lifts h).sub (c.static.rig.post_lifts
    (c.static.rig.readout_lifts (c.inject_lifts h)))

theorem displacement_read (f) : m.rig.readout (c.displacement f) = 0 := by
  rw [displacement,Rig.readout_sub,c.static.rig.readout_post,sub_self]

theorem displacement_touched (f) : c.Touched (c.displacement f) := by
  intro i hi
  rw [displacement,Pi.sub_apply,c.post_touched _ i hi,sub_zero]
  apply c.inject_off
  rintro ⟨j,rfl⟩; exact hi ⟨(j,c.other),rfl⟩

theorem displacement_rep (h : w.RepeatsBay f) : w.Repeats (c.displacement f) :=
  fun _ _ e => congrArg₂ (· - ·) (c.inject_rep h _ _ e)
    (c.rep_post (c.weave.readout (c.inject_rep h)) _ _ e)

theorem displacement_price (h : ∀ j, Price p (f j)) (i) :
    Price p (c.displacement f i) := by
  rw [displacement,← c.static.rig.project_eq]
  apply price_dot
  intro x _
  by_cases u : x ∈ Set.range c.knob
  · obtain ⟨j,rfl⟩ := u
    rw [inject_on]; exact h j
  · rw [c.inject_off _ u]; exact .zero

theorem displacement_knob (f) (j) :
    c.displacement f (c.knob j) = f j := by
  rw [displacement,Pi.sub_apply,c.inject_on,m.rig.post_out,sub_zero]
  rintro ⟨i,e⟩
  exact c.other_ne (c.static.rig.tuner_inj.mp e.symm).2

theorem displacement_quiet {b : Bool} (off : ∀ k, m.rig.early k ≠ b → f k = 0)
    {j} (live : m.rig.early j = true ∨ b = false) {i}
    (hi : i ∈ (m.rig.demand j).support)
    (u : i ≠ c.knob j) (v : i ≠ m.rig.pivot j) :
    c.displacement f i = 0 := by
  rw [displacement,Pi.sub_apply,m.rig.post_out _ (c.pivot_unique hi v),sub_zero]
  by_cases k : i ∈ Set.range c.knob
  · obtain ⟨k,rfl⟩ := k
    rw [c.inject_on]
    apply off; intro e
    exact Finsupp.mem_support_iff.mp hi
      (c.static.rig.away _ _ _ (fun g => u (congrArg _ g.symm))
        (live.imp_right (fun r => .inl (e.trans r))))
  · exact c.inject_off _ k

/-- Cost of a two-tuner update, after reading against the demand. -/
theorem dot_two {j} (g : m.Wave → K)
    (off : ∀ i ∈ (m.rig.demand j).support,
      i ≠ c.knob j → i ≠ m.rig.pivot j → g i = 0) :
    (m.rig.demand j).dot g = g (c.knob j) + g (m.rig.pivot j) := by
  classical
  have ne : c.knob j ≠ m.rig.pivot j := fun e => c.other_ne (c.static.rig.tuner_inj.mp e).2
  rw [Word.dot_def,← Finset.add_sum_erase _ _ (c.static.rig.tuner_mem j c.other),
    Finset.sum_eq_single_of_mem (m.rig.pivot j)
      (Finset.mem_erase.mpr ⟨ne.symm,c.static.rig.tuner_mem j 0⟩),
    c.static.rig.own,c.static.rig.own,one_smul,one_smul]
  intro i hi v
  obtain ⟨u,h⟩ := Finset.mem_erase.mp hi
  rw [off i h u v,smul_zero]

omit [Request] [Design] [Forecast] in
private theorem height_step {q : K} (hq : q ≠ 0) (d y z : K) :
    q*(y+d/q-z)^2-q*(y-z)^2 = 2*d*(y-z)+d^2*q⁻¹ := by
  rw [add_sub_right_comm, add_sq]
  have e := mul_div_cancel₀ d hq
  simp only [div_eq_mul_inv] at *
  karith [e*(2*(y-z)+d*q⁻¹)]

theorem effect (y) {b : Bool} (off : ∀ k, m.rig.early k ≠ b → f k = 0)
    {j} (live : m.rig.early j = true ∨ b = false) :
    c.height (c.shift y (c.displacement f)) j - c.height y j =
      2*f j*c.gap y j + (f j)^2*c.curvature j := by
  have k := @displacement_quiet _ _ _ _ _ _ _ _ _ c f b off j live
  have e : c.displacement f (m.rig.pivot j) = -f j := by
    have n := congrFun (c.displacement_read f) j
    rw [Rig.readout,c.dot_two _ (@k),Pi.zero_apply,c.displacement_knob] at n
    exact eq_neg_of_add_eq_zero_right n
  rw [height,height,Rig.readout,Rig.readout,← Word.dot_sub,c.dot_two,
    Pi.sub_apply,Pi.sub_apply,
    c.shift_eq y (c.displacement_touched f) (c.static.rig.tuner_mem j c.other),
    c.shift_eq y (c.displacement_touched f) (c.static.rig.tuner_mem j 0),
    c.displacement_knob,e,
    height_step (c.pos _).ne',height_step (c.pos _).ne',gap,curvature]
  · karith
  · intro i h u v
    rw [Pi.sub_apply,c.shift_eq y (c.displacement_touched f) h,k h u v,zero_div,add_zero,
      sub_self]

variable {c}

/-- First adjust early bays (the resulting spillover into late
bays costs no more in valuation); then adjust late bays too,
leaving the early ones already correct. -/
theorem Placed.pass (h : c.Placed y) (hp : 0 ≤ p) (lr : Lifts r)
    (hr : ∀ j, Price p (r j - c.height y j))
    (b : Bool)
    (done : b = false → ∀ j, m.rig.early j = true → c.height y j = r j) :
    ∃ z, c.Placed z ∧
      (∀ j, m.rig.early j = true ∨ b = false → c.height z j = r j) ∧
      (∀ i, Price (p+s.bandN) (z i - y i)) ∧
      (c.Repeats y → w.RepeatsBay r → c.Repeats z) := by
  let f := c.amount y r b
  let d := c.displacement f
  have k j := transfer_spec (h.gap_price j) (c.curvature_high j) hp (hr j)
  have off j (e : m.rig.early j ≠ b) : f j = 0 := ite_eq_right e
  have pd : ∀ i, Price p (d i) := by
    apply c.displacement_price
    intro j
    unfold f amount
    split
    · exact (k j).1
    · exact .zero
  refine ⟨c.shift y d,?_,?_,shift_small pd,fun e r' =>
    c.shift_rep e (c.displacement_rep (amount_rep e r' b))⟩
  · exact h.shift (c.displacement_touched f)
      (c.displacement_lifts (h.amount_lifts lr b)) (c.displacement_read f)
      (fun i => (pd i).mono hp)
  · intro j hj
    suffices c.height (c.shift y d) j - c.height y j = r j - c.height y j from sub_left_inj.mp this
    unfold d
    rw [c.effect y off hj]
    unfold f amount
    split
    · exact (k j).2
    · rename_i ne
      have q : m.rig.early j = true ∧ b = false := by
        revert hj ne; cases m.rig.early j <;> cases b <;> simp
      simp [done q.2 j q.1]

variable (c)

theorem control : c.Control where
  start := c.place
  move h hp r lr hr := by
    obtain ⟨u,g,e,b,w⟩ := h.pass hp lr hr true (by simp)
    have k j := (hr j).sub_trans ((h.height_move g b j).sub_symm)
    obtain ⟨z,l,e',b',w'⟩ := g.pass hp lr k false (fun _ j hj => e j (.inl hj))
    exact ⟨z, l, funext (fun j => e' j (.inr rfl)),
      b_move (fun i => (b' i).sub_trans (b i)),fun a r => w' (w a r) r⟩

include c in
/-- Given charge assignment, the desired loom conclusion follows. -/
theorem spin :
    ∃ d : Draft m, d.Valid s w a ∧ d.Continues s a t := c.control.make

end Line

end

/-!
# Axial gaps and construction theorem

Here we assign axial charges; this completes the loom. We require
gaps on all short words local for pitch (except for row-span
words). To enforce them we'll put a small perturbation on charges
of colored waves, using Bang's method. The gap scale is quite
tight -- no valuation loss permissible -- so locality in this
step is very important.

* A weighting lemma via local ranks
* Locality and weight assignment
* Charge perturbation
-/

section

open ZoomCalc
open scoped Classical ZoomCalc.Tablet

/-! ## Local rank weighting

A table of tests. Each test has
1. an integer altitude;
2. incidence to an arbitrary set of columns.

Rank of a test is how many tests meet it (on some column)
and have altitude at most its own. Then we can assign positive
weights with

* sum per column ≤ 1,
* exact price zero for tests whose rank is of price zero.

Proof via finite representatives; we need the lemma on tables
with liftability.
-/

namespace Weighting

open Ultra

open Finset in
private theorem base {I : Type} (h : I → ℤ) (n : I → ℕ) (s : Finset I)
    (ok : ∀ i ∈ s, (s.filter (fun j => h j ≤ h i)).card ≤ n i) :
    ∑ i ∈ s, 1 / ((n i : ℝ)+1)^2 ≤ 1 - 1/((s.card : ℝ)+1) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e | e
    · simp [e]
    obtain ⟨i,hi,top⟩ := exists_max_image s h e
    have a := ok i hi
    rw [filter_true_of_mem top] at a
    have b := ih _ (erase_ssubset hi) (fun j hj =>
      (card_le_card (filter_subset_filter _ (erase_subset i s))).trans
        (ok j (mem_of_mem_erase hj)))
    set k : ℝ := (s.erase i).card + 1 with hk
    have ek : (s.card : ℝ) = k := by
      rw [hk]
      exact_mod_cast (card_erase_add_one hi).symm
    rw [ek,← sum_erase_add _ _ hi]
    have p : 0 < k := by positivity
    have z : k ≤ n i := by rw [← ek]; exact_mod_cast a
    calc
      _ ≤ (1 - 1/k) + 1/(k+1)^2 := add_le_add b <| one_div_le_one_div_of_le
        (by positivity) (by gcongr)
      _ ≤ _ := by field_simp; linarith

variable [Zoom] {I R : Type} [Reps I R] [Tabular I]

/-- `P (i,j)` for rank accounting. -/
def row (P : I × I → Prop) (i : I) : I → Prop := fun j => P (i,j)

variable {P : I × I → Prop} {Q : Hy (R × R → Prop)}

theorem rowTab (hp : Lifts P) (i : I) : Tabular (Subtype (row P i)) :=
  .subtype (hp.comp (.pair (.const i) .id) (Set.mapsTo_univ ..))

def rank (hp : Lifts P) (i : I) : K :=
  letI := rowTab hp i
  tabCard (Subtype (row P i))

def weight (hp : Lifts P) (i : I) : K := 1 / (rank hp i+1)^2

theorem rank_nonneg (hp : Lifts P) (i) : 0 ≤ rank hp i :=
  letI := rowTab hp i
  tabCard_nonneg

theorem weight_pos (hp : Lifts P) (i) : 0 < weight hp i := by
  have := rank_nonneg hp i
  unfold weight
  positivity

theorem models (hp : Models P Q) : Models (weight hp.lifts)
    (fun x => 1 / (((tableZ I).filter fun y => Q (x,y)).card + (1:ℝ))^2) := by
  intro i _ x hx
  have h : Models (row P i) (fun y => Q (x,y)) :=
    fun _ _ _ hy => hp.reads_univ (hx.pair hy)
  have := rowTab hp.lifts i
  have hr : Reads (rank hp.lifts i) (fun [UIdx] => (↑((tableZ I).filter fun y => Q (x,y)).card : ℝ)) :=
    ((tabulates I).filter h).reads_tabCard
  have := rank_nonneg hp.lifts i
  exact Reads.one.div ((hr.add .one).pow 2) (by positivity)

theorem lifts (hp : Lifts P) : Lifts (weight hp) :=
  (models hp.models).lifts

theorem low (hp : Lifts P) {i} (h : Price 0 (rank hp i)) :
    Low 0 (weight hp i) := by
  have := rank_nonneg hp i
  simpa [weight] using ExactPrice.one.low.div ((h.add .one).pow 2) (by positivity)

variable [GenericTheory]

open Finset in
theorem column (hp : Lifts P) {d : I → Zed} {hit : I → Prop}
    (hd : Lifts d) (hl : Lifts hit)
    (h : ∀ i j, hit i → hit j → d j ≤ d i → P (i,j)) :
    (∫ᶻ i, if hit i then weight hp i else 0 ∂tabZ I) ≤ 1 := by
  obtain ⟨Q,hq⟩ := hp
  obtain ⟨D,hd⟩ := hd
  obtain ⟨H,hl⟩ := hl
  let n : Hy (R → ℕ) := fun x => ((tableZ I).filter fun y => Q (x,y)).card
  have e : Ev (∀ x ∈ tableZ I, ∀ y ∈ tableZ I, H x → H y → D y ≤ D x → Q (x,y)) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_forall.mpr fun y => ev_imp.mpr fun hy =>
      ev_imp.mpr fun hx' => ev_imp.mpr fun hy' => ev_imp.mpr fun e => ?_
    obtain ⟨i,hi⟩ := (tabulates I).sound hx
    obtain ⟨j,hj⟩ := (tabulates I).sound hy
    exact (hq.reads_univ (hi.pair hj)).ev (h _ _ ((hl.reads_univ hi).of_ev hx')
      ((hl.reads_univ hj).of_ev hy')
      ((Zed.le_iff (hd.reads_univ hj) (hd.reads_univ hi)).mpr e))
  have m : Models (fun i => if hit i then weight hq.lifts i else 0)
      (fun x => if H x then 1/((n x : ℝ)+1)^2 else 0) := by
    intro i _ x hx
    have a := (hl.reads_univ hx).prop_iff
    dsimp only
    split
    · exact ((models hq).reads_univ hx).congr ((a.mp ‹_›).mono fun p => (ite_eq_left p).symm)
    · exact Reads.zero.congr ((ev_not.mpr (a.not.mp ‹_›)).mono fun p => (ite_eq_right p).symm)
  refine m.reads_tabInt.le .one (e.mono ?_)
  intro _ he
  rw [← sum_filter]
  refine (base D n _ ?_).trans (sub_le_self _ (by positivity))
  intro x hx
  refine card_le_card (fun y hy => ?_)
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,l⟩ := mem_filter.mp hy
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,he _ hx _ hy hx' hy' l⟩

end Weighting

/-! ## Word neighborhoods

A word hits an axial position either directly, or by way of
projection to free components (its shadow). In either case the
position is very near one of the original word letters. -/

variable [Zoom] {m : Shop}

def hit (v : Word m.Wave) (x : m.Wave) : Prop :=
  x ∈ v.support ∨ x ∈ (m.rig.shadow v).support

variable [Request] [Design] [Forecast] {s : Stage} {w : Weave m} {a : Art m} {t : ℝ}

abbrev Test (s : Stage) (m : Shop) := {v : Word m.Wave // v.len ≤ s.storeCap}

def cost (i : Test s m) (xy : m.Wave × m.Wave) : Zed :=
  if hit i.val xy.1 ∧ hit i.val xy.2 then |m.bucket xy.1 - m.bucket xy.2| else 0

namespace Mill

variable (M : Mill s w)
include M

theorem reach {v : Word m.Wave} {x} (hx : hit v x) :
    ∃ y ∈ v.support, Price 0 (w.pos x - w.pos y) := by
  rcases hx with hx|hx
  · exact ⟨_,hx,by rw [sub_self]; exact .zero⟩
  rw [Finsupp.mem_support_iff,Rig.shadow_apply] at hx
  by_contra! h
  apply hx
  refine (v.dot_congr (g := 0) ?_).trans v.dot_zero
  intro y hy
  have k := h y hy
  have ne : x ≠ y := by rintro rfl; rw [sub_self] at k; exact k .zero
  change m.rig.sensor y x = 0
  have z : Word.one y x = 0 := by rw [Word.one_apply,ite_eq_right ne.symm]
  by_cases u : y ∈ Set.range m.rig.pivot
  · obtain ⟨j,rfl⟩ := u
    rw [M.static.rig.sensor_on,Finsupp.sub_apply,z,sub_eq_zero]
    exact (not_ne_iff.mp (fun n => k (M.weave.demand j x (Finsupp.mem_support_iff.mpr n)).price)).symm
  · rw [m.rig.sensor_out u,z]

theorem close {v : Word m.Wave} (h : w.Local v) {x y} (hx : hit v x) (hy : hit v y) :
    w.Close x y := by
  obtain ⟨b,hb,u⟩ := M.reach hx
  obtain ⟨c,hc,z⟩ := M.reach hy
  exact M.weave.close _ _ (u.sub_trans ((h b hb c hc).sub_trans z.sub_symm))

section
variable {A R : Type} [Reps A R] {i : A → Test s m} {x : A → m.Wave} {U : Set A}

theorem lifts_hit (hi : LiftsOn i U) (hx : LiftsOn x U) :
    LiftsOn (fun b => hit (i b).val (x b)) U := by
  simp only [hit,Finsupp.mem_support_iff]
  exact ((hi.val.word_apply hx).ne (.const 0)).or
    (((M.static.rig.shadow_lifts.comp hi.val (Set.mapsTo_univ ..)).word_apply hx).ne (.const 0))

theorem lifts_cost {p : A → m.Wave × m.Wave} (hi : LiftsOn i U) (hp : LiftsOn p U) :
    LiftsOn (fun b => cost (i b) (p b)) U :=
  ((M.lifts_hit hi hp.fst).and (M.lifts_hit hi hp.snd)).if_then_else
    (Zed.lifts_abs ((M.static.bucket_lifts.comp hp.fst (Set.mapsTo_univ ..)).sub
      (M.static.bucket_lifts.comp hp.snd (Set.mapsTo_univ ..)))) (.const 0)

end

theorem cost_price (i : Test s m) (h : w.Local i.val) (p) : Price 0 (cost i p).val := by
  unfold cost
  split
  · rename_i k
    rw [Zed.val_abs,Zed.val_sub]
    exact (M.close h k.1 k.2).abs
  · rw [Zed.val_zero]
    exact .zero

end Mill

/-- Radius on tests, as used to compute weights. -/
structure Gauge (s : Stage) (w : Weave m) extends Mill s w where
  d : Test s m → Zed
  lifts : Lifts d
  nonneg (i) : 0 ≤ d i
  span (i) {x y} : hit i.val x → hit i.val y → |m.bucket x - m.bucket y| ≤ d i
  price (i) : w.Local i.val → Price 0 (d i).val

theorem cost_nonneg (i : Test s m) (p) : 0 ≤ cost i p := by
  unfold cost; split
  · exact abs_nonneg _
  · exact le_rfl

open Finset in
theorem cost_max [Nonempty m.Wave] (i : Test s m) : ∃ p, ∀ q, cost i q ≤ cost i p := by
  let u := i.val.support ∪ (m.rig.shadow i.val).support
  let p : m.Wave × m.Wave := Classical.ofNonempty
  obtain ⟨b,_,k⟩ := exists_max_image (insert p (u ×ˢ u)) (cost i) ⟨p,mem_insert_self ..⟩
  refine ⟨b,fun q => ?_⟩
  by_cases h : hit i.val q.1 ∧ hit i.val q.2
  · exact k _ (mem_insert_of_mem (mem_product.mpr ⟨mem_union.mpr h.1,mem_union.mpr h.2⟩))
  · rw [cost,ite_eq_right h]
    exact cost_nonneg ..

theorem Mill.gauge (M : Mill s w) : Nonempty (Gauge s w) := by
  cases isEmpty_or_nonempty m.Wave with
  | inl _ =>
    exact ⟨⟨M,fun _ => 0,.const _,fun _ => le_rfl,
      fun _ x => isEmptyElim x,fun _ _ => by rw [Zed.val_zero]; exact .zero⟩⟩
  | inr _ =>
    let P (r : (Test s m × _) × _) := cost r.1.1 r.2 ≤ cost r.1.1 r.1.2
    have l : LiftsOn P ((Set.univ ×ˢ Set.univ) ×ˢ Set.univ) :=
      Zed.lifts_le (M.lifts_cost (.fst (.fst .id)) (.snd .id))
        (M.lifts_cost (.fst (.fst .id)) (.snd (.fst .id)))
    obtain ⟨p,lp,g⟩ := l.all_tab.skolem_tab
    refine ⟨⟨M, fun i => cost i (p i), M.lifts_cost .id lp, fun i => cost_nonneg .., ?_,
      fun i hi => M.cost_price i hi _⟩⟩
    intro i x y hx hy
    have k : cost i (x,y) ≤ _ := g i trivial (cost_max i) (x,y)
    rwa [cost,ite_eq_left (show hit _ _ ∧ hit _ _ from ⟨hx,hy⟩)] at k

/-! ## Local weights -/

theorem Mill.count (M : Mill s w)
    (z r : Zed) (nr : 0 ≤ r) (pr : Price 0 r.val)
    {p : Test s m → Prop} [Tabular (Subtype p)]
    (h : ∀ i, p i → ∀ x ∈ i.val.support, |m.bucket x - z| ≤ r) :
    Price 0 (tabCard (Subtype p)) := by
  obtain ⟨D,σ,pD,lσ,inj⟩ := M.static.stamped
  let b x := m.bucket x - z
  let u x := if |b x| ≤ r then b x else 0
  have mem x : u x ∈ r.set := by
    rw [Zed.mem_set]
    unfold u; split
    · assumption
    · rwa [abs_zero]
  let enc (x) : r.set × D := (⟨_,mem x⟩,σ x)
  have lb : Lifts b := M.static.bucket_lifts.sub (.const z)
  have lu : Lifts u := (Zed.lifts_le (Zed.lifts_abs lb) (.const r)).if_then_else lb (.const _)
  have le : Lifts enc := (lu.subtype_mk mem).pair lσ
  let dec (a : r.set × D) := (a.1.val + z, a.2)
  let F (j : Subtype p) : {v : Word (r.set × D) // v.len ≤ s.storeCap} :=
    ⟨j.val.val.push enc,(Word.len_push_le ..).trans j.val.property⟩
  have lF : Lifts F :=
    .subtype_mk (.word_push (.val (.val .id)) (le.comp (.snd .id) (Set.mapsTo_univ ..))) _
  have k (j : Subtype p) :
      j.val.val.push (fun x => (m.bucket x,σ x)) = (F j).val.push dec := by
    dsimp only [F]
    rw [← Word.push_comp]
    refine Finsupp.mapDomain_congr (fun x hx => Prod.ext ?_ rfl)
    change m.bucket x = u x + z
    have n : |b x| ≤ r := h _ j.property x hx
    rw [show u x = m.bucket x - z from ite_eq_left n,sub_add_cancel]
  have injF : Function.Injective F := by
    intro i j e
    exact Subtype.ext (Subtype.ext (Word.push_injective inj (by rw [k,k,e])))
  refine Price.of_le ?_ tabCard_nonneg ((tabCard_le_of_inj lF injF).trans
    (((TabBound.exact _).prod (.exact _)).word _).bound)
  rw [Zed.card_set,max_eq_left]
  · have h : Price 0 (2*((r.val+r.val+1)*tabCard D)+1) := by
      dprice s.weight_pos [pr,pD]
    simpa using h.pow s.storeCap
  · have : 0 ≤ r.val := by exact_mod_cast nr
    positivity

namespace Gauge

variable (g : Gauge s w)

def record (p : Test s m × Test s m) : Prop :=
  g.d p.2 ≤ g.d p.1 ∧ ∃ x, hit p.1.val x ∧ hit p.2.val x

theorem record_lifts : Lifts g.record :=
  (Zed.lifts_le (g.lifts.comp (.snd .id) (Set.mapsTo_univ ..))
    (g.lifts.comp (.fst .id) (Set.mapsTo_univ ..))).and
      (LiftsOn.ex_tab
        ((g.lifts_hit (.fst (.fst .id)) (.snd .id)).and
          (g.lifts_hit (.snd (.fst .id)) (.snd .id))))

def wt := Weighting.weight g.record_lifts

theorem wt_pos (i) : 0 < g.wt i := Weighting.weight_pos _ _

theorem wt_lifts : Lifts g.wt := Weighting.lifts _

theorem wt_low (i : Test s m) (hi : w.Local i.val) : Low 0 (g.wt i) := by
  obtain ⟨z,c⟩ : ∃ z, ∀ x, hit i.val x → |m.bucket x - z| ≤ g.d i := by
    by_cases h : ∃ y, hit i.val y
    · obtain ⟨y,hy⟩ := h
      exact ⟨_,fun _ hx => g.span i hx hy⟩
    · exact ⟨0,fun _ hx => (h ⟨_,hx⟩).elim⟩
  have := Weighting.rowTab g.record_lifts i
  have k := g.price i hi
  refine Weighting.low _ (g.count z _ (add_nonneg (g.nonneg i) (g.nonneg i))
    (by rw [Zed.val_add]; exact k.add k) ?_)
  rintro j ⟨le,x,u,v⟩ y hy
  exact (abs_sub_le _ _ _).trans (add_le_add ((g.span j (.inl hy) v).trans le) (c x u))

theorem wt_column [GenericTheory] (x : m.Wave) :
    (∫ᶻ i, if hit i.val x then g.wt i else 0 ∂tabZ (Test s m)) ≤ 1 :=
  Weighting.column g.record_lifts g.lifts (g.lifts_hit .id (.const x))
    (fun _ _ u v h => ⟨h,x,u,v⟩)

end Gauge

/-! ## Charge perturbation

Work in normalized coordinates, dividing out the high frequency.
Perturb pitches *later* -- here, pitch enters only via the locality
geometry.

The initial charge assignment is obtained from the artists' data,
meeting demands exactly by projection and a particular solution at
pivots. We can further displace the free components by color, moving
the pivots with them so as not to disturb demands.
-/

section
omit [Request] [Design] [Forecast]

def dye (w : Weave m) (d : m.Wave → K) (x) :=
  Function.extend some d (fun _ => 0) (w.color x)

theorem dye_some {x c} (hx : w.color x = some c) (d) : dye w d x = d c := by
  rw [dye,hx]
  exact (Option.some_injective _).extend_apply ..

theorem dye_none {x} (hx : w.color x = none) (d) : dye w d x = 0 := by
  rw [dye,hx,Function.extend_apply' _ _ _ (by simp)]

/-- Free charge displacements, as sensed by test words. -/
def changeQ (w : Weave m) (v : Word m.Wave) (d : m.Wave → K) :=
  (m.rig.shadow v).dot (dye w d)

end

namespace SetUp

variable (h : SetUp s w a t)

def dueQ (_h : SetUp s w a t) (j : m.rig.Bay) :=
  (targetLab m s j).q / s.n

def baseQ := m.rig.post h.dueQ + m.rig.project a.q

def Q (d : m.Wave → K) := h.baseQ + m.rig.project (dye w d)

theorem baseQ_lifts : Lifts h.baseQ := by
  refine .add (h.static.rig.post_lifts ?_) (h.static.rig.project_lifts h.art.lifts_q)
  exact h.lab_lifts.fst.snd.div (.const _) (fun _ _ => (Line.n_pos s).ne')

variable (d : m.Wave → K)

theorem dot_Q (v : Word m.Wave) : v.dot h.baseQ + changeQ w v d = v.dot (h.Q d) := by
  rw [Q,Word.dot_add,changeQ,m.rig.shadow_dot]

theorem Q_lifts (ld : Lifts d) : Lifts (h.Q d) :=
  h.baseQ_lifts.add (h.static.rig.project_lifts
    ((lifts_extend (.opt_some .id) (Option.some_injective _) ld (.const 0)).comp
      h.weave.color_lifts (Set.mapsTo_univ ..)))

theorem Q_read : m.rig.readout (h.Q d) = h.dueQ := by
  simp only [Q,baseQ,m.rig.readout_add,h.static.rig.readout_post,h.static.rig.readout_project,
    add_zero]

theorem Q_free {x} (hx : Free m x) : h.Q d x = a.q x + dye w d x := by
  simp only [Q,baseQ,h.static.rig.project_eq,Pi.add_apply,Pi.sub_apply,m.rig.post_out _ hx,
    sub_zero,zero_add]

theorem Q_rep : w.Repeats (h.Q d) := by
  intro i j e
  have due : w.RepeatsBay h.dueQ := fun _ _ k => by
    simp only [dueQ,targetLab,h.weave.target _ _ k]
  have dye_rep : w.Repeats (dye w d) := fun _ _ k => by rw [dye,dye,h.weave.color _ _ k]
  have p {f : m.Wave → K} (k : w.Repeats f) : m.rig.project f i = m.rig.project f j := by
    simp only [h.static.rig.project_eq,Pi.sub_apply]
    rw [k i j e,h.rep_post (h.weave.readout k) i j e]
  simp only [Q,baseQ,Pi.add_apply,h.rep_post due i j e,p h.art.repeat_q,p dye_rep]

variable {d} (tiny : ∀ c, Shadows (d c) 0)
include tiny

theorem Q_shadow (x) : Shadows (h.Q d x) (a.Q x) := by
  have hf i (hi : Free m i) : Shadows (h.Q d i) (a.Q i) := by
    rw [h.Q_free d hi]
    have k : Shadows (dye w d i) 0 := by
      cases e : w.color i with
      | none => rw [dye_none e]; exact .zero
      | some c => rw [dye_some e]; exact tiny c
    simpa using (h.art.shadow_q i hi).add k
  by_cases hx : x ∈ Set.range m.rig.pivot
  · obtain ⟨j,rfl⟩ := hx
    refine pivot_shadow _ _ (h.static.rig.own j 0) _ _ ?_
      (fun i hi ne => hf i (h.pivot_unique hi ne))
    change Shadows (m.rig.readout (h.Q d) j) (m.rig.readout a.Q j)
    rw [h.Q_read,h.art.balance_q]
    exact h.weave.target_q j
  · exact hf x hx

theorem Q_response (v : Word m.Wave) : Shadows (v.dot (h.Q d)) ((m.rig.shadow v).dot a.Q) := by
  rw [Rig.shadow_dot,h.static.rig.project_fixed h.art.balance_q,Word.dot_def,Word.dot_def]
  simp only [zsmul_eq_mul]
  exact Shadows.sum fun i _ => (Shadows.intCast _).mul (h.Q_shadow tiny i)

/-- To get the axial price lower bounds it's enough to do so
on tests that see a color. For colorless tests use the true
genericity on shadows, built into the artists' data. -/
theorem Q_ring
    (gap : ∀ i : Test s m, w.Local i.val →
      ∀ x ∈ (m.rig.shadow i.val).support, ∀ c,
        w.color x = some c → Low 0 (i.val.dot (h.Q d)))
    (v : Word m.Wave) (hv : v.len ≤ s.storeCap) (hl : w.Local v)
    (ng : ¬ m.rig.Generated v) :
    ExactPrice 0 (v.dot (h.Q d)) := by
  have k := h.Q_response tiny v
  by_cases mono : ∀ x ∈ (m.rig.shadow v).support, w.color x = none
  · apply k.exactPrice
    intro e
    refine ng ((h.static.rig.shadow_eq_zero _).mp (h.art.generic _ e ?_ ?_ ?_))
    · exact fun x => (h.static.rig.shadow_le _ _).trans (Nat.mul_le_mul_right _ hv)
    · exact fun x hx => ⟨mono x hx, by
        rintro ⟨j,rfl⟩
        exact Finsupp.mem_support_iff.mp hx (h.static.rig.shadow_pivot ..)⟩
    · exact fun _ hx _ hy => h.close hl (.inr hx) (.inr hy)
  · push Not at mono
    obtain ⟨x,hx,wit⟩ := mono
    cases e : w.color x with
    | none => exact (wit e).elim
    | some c => exact ⟨k.price,gap ⟨v,hv⟩ hl x hx c e⟩

include h in
theorem assign (ld : Lifts d)
    (gap : ∀ i : Test s m, w.Local i.val →
      ∀ x ∈ (m.rig.shadow i.val).support, ∀ c,
        w.color x = some c → Low 0 (i.val.dot (h.Q d))) :
    Nonempty (Line s w a t) := by
  have nz := (Line.n_pos s).ne'
  exact ⟨{
    toSetUp := h
    q := fun x => s.n * h.Q d x
    lifts := (LiftsOn.const s.n).mul (h.Q_lifts d ld)
    shadow i := by rw [mul_div_cancel_left₀ _ nz]; exact h.Q_shadow tiny i
    read j := by
      rw [Rig.readout,←mul_dot]
      change s.n * m.rig.readout (h.Q d) j = _
      rw [h.Q_read,dueQ,mul_div_cancel₀ _ nz]
    rep := fun i j e => congrArg _ (h.Q_rep d i j e)
    exact i hi free := by rw [mul_div_cancel_left₀ _ nz,h.Q_free d free,dye_none hi,add_zero]
    ring v hv hl ng := by
      rw [← mul_dot]
      simpa using (n_price s).mul (h.Q_ring tiny gap v hv hl ng)
  }⟩

end SetUp

/-! ## Applying the plank lemma -/

open Motion

section
omit [Request] [Design] [Forecast]

theorem finitary (v : Word m.Wave) : Finitary (changeQ w v) := by
  simp only [show changeQ w v = fun d => (m.rig.shadow v).dot (dye w d) from rfl, Word.dot_def]
  refine Finitary.sum (fun x _ => ?_)
  cases hx : w.color x with
  | none =>
    simp only [dye_none hx]; exact .const _
  | some c =>
    simp only [dye_some hx]
    exact (Finitary.eval c).map _

theorem linear (v : Word m.Wave) : IsLinearMap K (changeQ w v) where
  map_add d e := by
    have k : dye w (d+e) = dye w d + dye w e := by
      funext x
      rw [Pi.add_apply]
      cases hx : w.color x with
      | none => simp [dye_none hx]
      | some c => simp [dye_some hx]
    simp only [changeQ,k,Word.dot_add]
  map_smul z d := by
    simp only [changeQ,smul_eq_mul,mul_dot]
    congr 1
    funext x
    cases hx : w.color x with
    | none => simp [dye_none hx]
    | some c => simp [dye_some hx]

theorem kick_eq (c x) :
    dye w (kick c) x = if w.color x = some c then 1 else 0 := by
  cases hx : w.color x with
  | none => simp [dye_none hx]
  | some k => simp [dye_some hx,kick]

end

namespace Mill

variable (M : Mill s w)
include M

theorem coeff_lifts :
    Lifts (fun p : Test s m × m.Wave => changeQ w p.1.val (kick p.2)) := by
  refine (M.static.rig.shadow_lifts.comp (.val (.fst .id)) (Set.mapsTo_univ ..)).word_dot ?_
  simp only [kick_eq]
  exact ((M.weave.color_lifts.comp (.snd .id) (Set.mapsTo_univ ..)).eq
    (.opt_some (.snd (.fst .id)))).if_then_else (.const _) (.const _)

/-- If the test is local and colored, we have an effective displacement. -/
theorem coeff_low {v : Word m.Wave} (hl : w.Local v)
    {x c} (hx : x ∈ (m.rig.shadow v).support) (hc : w.color x = some c) :
    Low 0 (changeQ w v (kick c)) := by
  rw [changeQ,Word.dot_def,Finset.sum_eq_single_of_mem x hx]
  · rw [kick_eq,ite_eq_left hc,zsmul_eq_mul,mul_one]
    exact ((Shadows.intCast _).exactPrice
      (by exact_mod_cast Finsupp.mem_support_iff.mp hx)).low
  · intro y hy ne
    have no : w.color y ≠ some c := fun e =>
      ne (M.weave.sparse e hc (M.close hl (.inr hy) (.inr hx)))
    rw [kick_eq,ite_eq_right no,smul_zero]

omit M in
def budget (s : Stage) := s.storeCap * (1 + depth s)

open Finset in
theorem coeff_bound (v : Word m.Wave) (hv : v.len ≤ s.storeCap)
    (c) (T : Finset m.Wave) (hT : ∀ x, w.color x = some c → x ∈ T) :
    |changeQ w v (kick c)| ≤ (budget s : K) * ∑ x ∈ T, (if hit v x then 1 else 0 : K) := by
  rw [changeQ,Word.dot_def]
  simp only [kick_eq,zsmul_eq_mul,mul_ite,mul_one,mul_zero,← sum_filter]
  let u := (m.rig.shadow v).support.filter (fun x => w.color x = some c)
  refine (abs_sum_le_sum_abs _ u).trans ?_
  rw [mul_sum]
  have eu : u ⊆ T.filter (hit v) := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hT _ b,.inr a⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg eu (fun _ _ _ => by positivity))
  refine sum_le_sum (fun x _ => ?_)
  rw [mul_one,← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast (M.static.rig.shadow_le v x).trans (Nat.mul_le_mul_right _ hv)

end Mill

namespace Gauge

variable [GenericTheory] (g : Gauge s w)
variable {e : K}

open Finset in
/-- Total cost in each color column is negligible: the
individual-wave columns have bounded sums of weights, and
there are genuinely finitely many waves of the color. -/
theorem tiny (pe : 0 < e) (he : Shadows e 0) (c : m.Wave) {z : K}
    (h : |z| ≤ ∫ᶻ i, |changeQ w i.val (kick c)| * |e * g.wt i| ∂tabZ (Test s m)) :
    Shadows z 0 := by
  let T := (g.weave.multiplicity c).toFinset
  let b : K := Mill.budget s
  let f x (i : Test s m) : K := if hit i.val x then g.wt i else 0
  have lim : Shadows ((b*e)*T.card) 0 := by
    simpa using ((Shadows.natCast (Mill.budget s)).mul he).mul (Shadows.natCast T.card)
  refine lim.of_abs_le (h.trans ?_)
  calc
    _ ≤ ∫ᶻ i, (b*e) * (∑ x ∈ T, f x i) ∂tabZ (Test s m) := by
      refine tabInt_mono
        ((g.coeff_lifts.comp (.pair .id (.const c)) (Set.mapsTo_univ ..)).abs.mul
          ((LiftsOn.const e).mul g.wt_lifts).abs)
        ((LiftsOn.const _).mul (LiftsOn.sum (fun x _ =>
          (g.lifts_hit .id (.const x)).if_then_else g.wt_lifts (.const _)))) ?_
      intro i
      refine (mul_le_mul_of_nonneg_right
        (g.coeff_bound i.val i.property c T
          (fun _ h => (Set.Finite.mem_toFinset _).mpr h))
        (abs_nonneg _)).trans ?_
      rw [abs_of_pos (mul_pos pe (g.wt_pos i)),mul_assoc,mul_assoc,mul_left_comm _ e (g.wt i),
        sum_mul]
      simp [ite_mul,f,b]
    _ ≤ _ := by
      rw [integralZ_const_mul, integralZ_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa using (sum_le_sum (s := T) (fun x _ => g.wt_column x))

end Gauge

omit [Request] [Design] [Forecast] in
theorem small : ∃ e : K, 0 < e ∧ Low 0 e ∧ Shadows e 0 := by
  have p := K.logSize_pos
  refine ⟨_,inv_pos.mpr p, ?_, shadows_iff.mpr (fun r hr => ?_)⟩
  · simpa using ExactPrice.logSize.inv.low
  · rw [map_zero,sub_zero,abs_of_pos (inv_pos.mpr p)]
    have pr : 0 < K.real r := (Shadows.real r).pos hr
    exact (inv_lt_comm₀ p pr).mpr (by simpa using K.real_lt_logSize (r⁻¹))

theorem SetUp.line [GenericTheory] (h : SetUp s w a t) : Nonempty (Line s w a t) := by
  obtain ⟨g⟩ := h.gauge
  obtain ⟨e,pe,le,he⟩ := small
  have b : Lifts (fun i : Test s m => i.val.dot h.baseQ) :=
    .word_dot (.val .id) (h.baseQ_lifts.comp (.snd .id) (Set.mapsTo_univ ..))
  obtain ⟨d,ld,tiny,gap⟩ := plank_forms (L := fun i : Test s m => changeQ w i.val)
    (fun i => finitary _) (fun i => linear _) g.coeff_lifts b
    ((LiftsOn.const e).mul g.wt_lifts)
  refine h.assign (fun c => g.tiny pe he c (tiny c)) ld (fun i hi x hx c hc => ?_)
  rw [← h.dot_Q]
  have k := (le.mul (g.wt_low i hi)).abs.mul ((g.coeff_low hi hx hc).pow 2)
  have p := mul_nonneg (abs_nonneg (e * g.wt i)) (sq_nonneg (changeQ w i.val (kick c)))
  simpa using k.of_abs_le ((abs_of_nonneg p).trans_le (gap i c))

omit [Zoom] in
public theorem makeLoom [PlaneTheory] [GenericTheory] : LoomTheory where
  weave hs _ hm ha := by
    obtain ⟨c⟩ := SetUp.line ⟨hm,ha,hs,hs.frame.plane.bounds⟩
    exact c.spin

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Fab.Loom.makeLoom

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Loom
