module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Breath
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Fan
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Shade.Reserve

/-!
# Choices of all depths for an arithmetic maneuver

We make the `Breath` choices and obtain adequate heights, guards and
payments. This file additionally ensures compatibility with the
uniform thresholds for all the cable systems (positive or negative).

An `Era` in this sense fixes the entire construction. The basic
input is an Epoch, a Theme (of matching base width) in its zone, and
a system of log cutoffs (which have to be chosen at the vertices to
be increasing enough — see `Crescendo`). In particular, we fix
these parameters throughout all positive and negative observations
of the instruments for this one theme. They needn't match between
themes.

In an Era we have all the **nominal data** of a `Song`, as long as
we specify the pair of depth numbers. For performing at placements
see the following files.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz

open P2 P4 P4.Snake P3.Stars Cable BSD.Bound Filter Epoch

/-- Three settings of positive simplices. -/
inductive Clef
| b
| l
| y
deriving Fintype

namespace Clef

abbrev voice : Clef → Voice
  | .b => .b
  | .l => .l
  | .y => .joint

abbrev keys (c : Clef) (t : Theme) : Finset ℝ :=
  match c with
  | .b => t.B
  | .l => t.L
  | .y => t.posLists

variable (c : Clef) (t : Theme)

abbrev axes := c.voice.axes t
abbrev Faces := SharedCat.Faces (c.keys t)

lemma sub : c.keys t ⊆ t.posLists :=
  match c with
  | .b => t.B_pos
  | .l => t.L_pos
  | .y => le_rfl

lemma here : c.keys t ⊆ c.axes t :=
  match c with
  | .b | .l => le_rfl
  | .y => t.pos_all

lemma tuned : t.Tuned (c.keys t) := t.good.pos.sub (c.sub t)

variable {t}

@[instance_reducible]
def star (i : c.Faces t) : Short (c.axes t) :=
  ⟨t.star i.val i.property.2, t.starShort (fun _ h => c.here t (i.property.1 h))
    (t.fast.trans (by unfold horizon; norm_num))⟩

lemma root (i : c.Faces t) : (c.star i).val.root = apex i := rfl

lemma le_star {i j : c.Faces t} (h : i ≤ j) : c.star i ≤ c.star j :=
  (c.tuned t).star_mono h j.property.1 _ _

lemma in_pos (i : c.Faces t) : apex i ∈ t.posLists :=
  c.sub t (apex_in i)

lemma in_all (i : c.Faces t) : apex i ∈ t.all :=
  t.pos_all (c.in_pos i)

end Clef

variable (e : Epoch) (t : Theme) (q : ℝ → ℝ)

@[instance_reducible]
def instruments : Instruments :=
  .atom (.plus e.V) q

@[instance_reducible]
def vhome (h : e.Zone t.all) (a : ↥t.A) :
    e.Vesper t (h.mono t.A_all) Motion.Place.cost :=
  ⟨instruments e q,a,id,.star⟩

@[instance_reducible]
def home (h : e.Zone t.all) (c : Clef) (i : c.Faces t) :=
  Roster.fixed e (h.mono (c.voice.sub t)) Bgt.orb_plasma (q (apex i)) (c.star i)

/-- Complete system of reservations for the link at these log cutoffs. -/
structure Era where
  crescendo : Crescendo t q
  zone : e.Zone t.all
  b : t.b = e.R.b
  bonus : ℝ → ℝ
  nonneg : 0 ≤ bonus
  reserve : Dawn.Shade.Reserve t bonus
  breath : Breath e t bonus
  cover (c : Clef) (i : c.Faces t) (p) : (home e t q zone c i).head p ≤ breath.z
  vcover (a : ↥t.A) : (vhome e t q zone a).headD ≤ breath.z

lemma beginEra (h : e.Zone t.all) (w : t.b = e.R.b) (qgood : Crescendo t q) :
    Nonempty (Era e t q) := by
  obtain ⟨bonus,pos,res⟩ := Dawn.Shade.exists_reserve t
  have hh : ∀ᶠ z in atTop, ∀ c : Clef, ∀ i : c.Faces t,
      ∀ p, (home e t q h c i).head p ≤ z := by
    rw [eventually_all]
    intro c
    rw [eventually_all]
    intro i
    obtain ⟨d,_,f⟩ := (home e t q h c i).head_bound
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (d * 1))]
      with z hz p
    exact Nat.cast_le.mp ((f p).trans hz)
  have hv : ∀ᶠ z in atTop, ∀ a : ↥t.A, (vhome e t q h a).headD ≤ z :=
    eventually_all.mpr (fun _ => eventually_ge_atTop _)
  obtain ⟨k,f,g⟩ := (hh.and hv).exists
  obtain ⟨br,s⟩ := breathe e t bonus k
  exact ⟨⟨qgood,h,w,bonus,pos,res,br,fun c i p => (f c i p).trans s,fun a => (g a).trans s⟩⟩

variable {I J : Type} {v : I → ℝ} {u : J → ℝ}

/-- Depths for positive and negative parts; within one unit. -/
structure Rhythm {I : Type} (v : I → ℝ) where
  top : Rise v
  low : Rise v
  close (i) : top i ≤ low i + 1 ∧ low i ≤ top i + 1

@[instance_reducible]
def Rhythm.reindex (r : Rhythm v) (f : J → I) (h : Lin u (v ∘ f)) : Rhythm u :=
  ⟨r.top.pull f h, r.low.pull f h, fun _ => r.close _⟩

namespace Era

variable {e t q} (E : Era e t q) (r : Rhythm v)

abbrev z := E.breath.z

@[instance_reducible]
def deepen (k : Rise v) : Rise v :=
  ⟨fun i => max (k i) E.z, by
    simpa only [Nat.cast_max] using k.bound.max (ExpLin.const _ (E.z : ℝ))⟩

@[instance_reducible] def d := E.deepen r.top
@[instance_reducible] def n := E.deepen r.low

lemma d_eq (i) : E.d r i = max (r.top i) E.z := rfl
lemma n_eq (i) : E.n r i = max (r.low i) E.z := rfl
lemma zd (i) : E.z ≤ E.d r i := le_max_right ..
lemma zn (i) : E.z ≤ E.n r i := le_max_right ..
lemma close (i) : E.d r i ≤ E.n r i + 1 ∧ E.n r i ≤ E.d r i + 1 := by
  rw [d_eq,n_eq]; have := r.close i; omega

@[instance_reducible]
def d' : Rise v :=
  ⟨fun i => surge t (E.d r i),
   ((E.d r).bound.mul (ExpLin.const _ 2)).of_le' fun i => by
     rw [abs_of_nonneg (by positivity)]
     exact_mod_cast surge_le t _⟩

lemma deeper : E.d r ≤ E.d' r := fun _ => le_surge ..

@[instance_reducible]
def high (x : ℝ) : Rise v :=
  ⟨fun i => E.breath.high x (E.n r i), by
    unfold Breath.high
    push_cast; exact (ExpLin.const ..).mul (E.n r).bound⟩

lemma top_le : r.top ≤ E.d r := fun _ => le_max_left ..

lemma low_le : r.low ≤ E.n r := fun _ => le_max_left ..

def level (x : ℝ) : Rise v := if x ∈ t.A then E.n r else E.d r

lemma level_neg {a} (ha : a ∈ t.A) : E.level r a = E.n r := ite_eq_left ha

lemma level_pos {x} (hx : x ∈ t.posLists) : E.level r x = E.d r := by
  apply ite_eq_right; intro ha
  rcases Finset.mem_union.mp hx with l|b
  · exact Finset.disjoint_left.mp t.trio.la.disjoint l ha
  · exact Finset.disjoint_left.mp t.trio.ab.disjoint ha b

lemma level_close (x i) : E.d r i ≤ E.level r x i + 1 ∧ E.level r x i ≤ E.d r i + 1 := by
  unfold level
  split
  · exact E.close r i
  · omega

/-- The song with these depth variations. -/
@[instance_reducible]
def song : Song e.toContext t v where
  zone := E.zone
  b := E.b
  coeff := instruments e q
  cap x := ⟨fun i => e.station.low (E.level r x i), e.diag_ctrl (E.level r x).bound.neg⟩
  fee _ := ⟨fun i => rate t (E.d r i), (ExpLin.const ..).mul (E.d r).bound⟩
  fee_nonneg _ _ := rate_nonneg ..
  bonus := E.bonus
  bonus_nonneg := E.nonneg
  switch l := .ins (E.crescendo _ l)
  pay l nz i := E.breath.payment l nz (E.zd r i)
    (E.level_close r _ i).1 (E.level_close r _ i).2

lemma fee (a i) : (E.song r).fee a i = rate t (E.d r i) := rfl

lemma cap (x i) : (E.song r).cap x i = e.station.low (E.level r x i) := rfl

lemma cap_pos {x} (hx : x ∈ t.posLists) (i) :
    (E.song r).cap x i = e.station.low (E.d r i) := by
  rw [cap,E.level_pos _ hx]

lemma cap_neg {a} (ha : a ∈ t.A) (i) :
    (E.song r).cap a i = e.station.low (E.n r i) := by
  rw [cap,E.level_neg _ ha]

/-- Across a positive edge the whole two-override square pays, even
at bumped depth `d'`. -/
lemma pay {x y} (hx : x ∈ t.posLists) (hy : y ∈ t.posLists) (lt : x < y) (m i) :
    ((t.clock (x,y)).primaryFee e.V).pay (e.square (E.d r) (E.high r x) m i) ≤
      e.square (E.d' r) (E.high r y) m i := by
  have nz : t.clock (x,y) ≠ 0 := by
    intro z
    have : 0 < (t.clock (x,y)).mass := by
      rw [t.clock_mass]; exact t.good.b_pos.trans (t.good.pos_thick hx hy lt)
    simp [z] at this
  exact E.breath.square ⟨t.pos_all hx,t.pos_all hy,lt⟩ nz
    (E.zd r i) (E.breath.start.trans_le (E.zn r i)) m

section
variable (p : I → Motion.Place) (hp : Lin v (fun i => (p i).cost))
variable (c : Clef) (i : c.Faces t)

include hp in
lemma pure : (Bgt.basic v).Orb (Docking.plate ∘ p) :=
  Bgt.orb_plasma.reindex (Bgt.change_basic _ hp)

/-- The fixed stellar roster at placements p. -/
@[instance_reducible]
def roster :=
  Roster.fixed e (E.zone.mono (c.voice.sub t)) (pure p hp) (q (apex i)) (c.star i)

lemma roster_gate {k : Rise v} (hk : E.d r ≤ k) (hk' : k ≤ E.d' r) :
    (E.roster p hp c i).Gate k (E.high r (apex i)) := by
  have h (j) : (E.roster p hp c i).head j ≤ E.z :=
    E.cover c i (p j)
  apply Roster.gate
  · exact fun j => (h j).trans ((E.zd r j).trans (hk j))
  · exact fun j => le_trans (Nat.add_le_add (h j) (Nat.mul_le_mul_left _ (hk' j)))
      (E.breath.hike (c.in_all i) (E.zn r j) (E.close r j).1)

lemma gate : (E.roster p hp c i).Gate (E.d r) (E.high r (apex i)) :=
  E.roster_gate _ _ _ _ _ le_rfl (E.deeper _)
lemma gate' : (E.roster p hp c i).Gate (E.d' r) (E.high r (apex i)) :=
  E.roster_gate _ _ _ _ _ (E.deeper _) le_rfl
end

end Era
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz
