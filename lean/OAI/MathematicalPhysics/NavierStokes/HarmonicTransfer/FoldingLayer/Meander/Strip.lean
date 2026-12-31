module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Meander.WronskianTurnParameter
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.CatAlgebra
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.ChartsAndJetBoundsForPillow
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Route


@[expose] public noncomputable section

open Filter Set
open scoped Topology

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Meander

open Analysis.AsymptoticField Meridian Meridian.Disk
open scoped FastNormed FastCol FastAv

variable [Scale]

section

open Meridian.Long

/-! ## Atlas -/

set_option backward.isDefEq.respectTransparency false in
/-- One of the three turns. -/
inductive Node
  | bot | top | far
  deriving DecidableEq, Fintype

def Node.side : Node → Bool | .bot => false | _ => true
def Node.lane : Node → Bool | .far => true | _ => false

def height (b : Bool) : 𝓡 := if b then 1/2 else 0
def column (i : Bool) : 𝓡 := if i then 1 else 1/2
-- Definitionally Tip.Turn.inward
def inward (b : Bool) : 𝓡 := if b then -1 else 1

/-- Center of a turn: a branch point. -/
def Node.pin (j : Node) : Plane := (column j.lane, height j.side)
def Node.width : Node → 𝓡
  | .bot => 1/2
  | .top => 1/2 - tilt/2
  | .far => tilt/2

def Node.flip (j : Node) (x : Plane) := j.pin - (x - j.pin)
/-- Insert a sign to treat lower and upper turns simultaneously.
By evenness we need not apply a sign on the input. -/
def edgeCore (b : Bool) (ν : 𝓡) (x : Plane) := inward b • corner ν x
def Node.turn (j : Node) (ν : 𝓡) (x : Plane) := j.pin + edgeCore j.side ν (x - j.pin)

inductive Zone
  | mid | turn (j : Node)

/-- Coordinate transverse to the tilted corridor. -/
def crossCut (x : Plane) := x.1 - tilt*x.2

/-- Inside an absolute bound with ordinary margin. -/
def Inside (x r : 𝓡) := Above (r - |x|)

structure Middle (τ : 𝓡) (x : Plane) : Prop where
  band : Inside (x.2 - 1/4) (1/4 - τ)
  tilt : Inside (crossCut x - 1/2) (1/2)

structure Node.Box (j : Node) (τ : 𝓡) (x : Plane) : Prop where
  narrow : Inside (x.1 - j.pin.1) (j.width - 4*τ)
  band : Inside (x.2 - j.pin.2) (3*τ)

/-- A zone's domain: a band in the tilted strip, or one of three node boxes.
These sets are open at ordinary scale. -/
def Zone.Box : Zone → 𝓡 → Plane → Prop
  | .mid => Middle
  | .turn j => j.Box

def Zone.map : Zone → 𝓡 → Plane → Plane
  | .mid, _ => id
  | .turn j, ν => j.turn ν

structure Width (τ : 𝓡) : Prop where
  fat : Fat τ
  small : τ ≤ 1/1000

structure Aspect (τ ν : 𝓡) : Prop extends Width τ where
  aspect : Fat ν
  fits : ν ≤ τ

/-! ## Box geometry -/

variable {τ r ν : 𝓡} {b : Bool} {i j : Node} {U V : Zone} {x y : Plane}

@[simp] lemma abs_inward (b) : |inward b| = 1 := by cases b <;> simp [inward]

lemma height_offset (b) : |height b - 1/4| = 1/4 := by cases b <;> norm_num [height]

lemma height_sep {b b'} (h : b ≠ b') : |height b - height b'| = 1/2 := by
  cases b <;> cases b' <;> first | contradiction | norm_num [height]

lemma column_sep {b b'} (h : b ≠ b') : |column b - column b'| = 1/2 := by
  cases b <;> cases b' <;> first | contradiction | norm_num [column]

lemma inward_ne (b) : inward b ≠ 0 := abs_ne_zero.mp (by simp)
lemma inward_mul (b) : inward b * inward b = 1 := by cases b <;> simp [inward]

lemma tilt_upper : tilt ≤ 1/10 := by linear_combination (tilt_eq + sq_nonneg tilt)/10
lemma tilt_lower : 0.08 ≤ tilt := by
  linear_combination (pow_le_pow_left₀ tilt_pos.le tilt_upper 2 - tilt_eq)/10

lemma tilt_lim : Limited tilt := by actrop [tilt_pos, tilt_upper]
lemma tilt_mul (r) : |tilt*r| ≤ |r| := by
  rw [abs_mul, abs_of_pos tilt_pos]
  exact mul_le_of_le_one_left (abs_nonneg _) (tilt_upper.trans (by norm_num))

lemma Width.pos (h : Width τ) : 0 < τ := h.fat.pos
lemma Width.inside (h : Width τ) {y} (e : |y| ≤ r - τ) : Inside y r :=
  Above.mono ⟨h.pos, h.fat.unit⟩ (le_sub_comm.mp e)

lemma abs_cross (a b c : 𝓡) : |b - c| ≤ |a - b| + |a - c| :=
  (abs_sub_comm b a) ▸ abs_sub_le b a c

namespace Inside

variable {u v : 𝓡}

lemma lt (h : Inside u r) : |u| < r := sub_pos.mp (Above.pos h)

lemma mono (h : Inside u r) (e : |v| ≤ |u|) : Inside v r :=
  Above.mono h (sub_le_sub_left e _)

lemma eventually (h : Inside u r) : ∀ᶠ w in aNhd u, Inside w r := by
  have g := Above.div_two h
  filter_upwards [(mag_basis u).mem_of_mem g] with w hw
  change cmag (w-u) < _ at hw
  rw [cmag_real] at hw
  apply g.mono
  linear_combination hw + abs_sub_abs_le_abs_sub w u

end Inside

lemma Node.Box.eventually (hx : j.Box τ x) : ∀ᶠ y in aNhd x, j.Box τ y := by
  have h := AvMapAt.id (x := x)
  filter_upwards [(h.fst.sub (.const j.pin.1)).tendsto.eventually hx.narrow.eventually,
    (h.snd.sub (.const j.pin.2)).tendsto.eventually hx.band.eventually] using fun y => mk

lemma Zone.Box.eventually (hx : U.Box τ x) : ∀ᶠ y in aNhd x, U.Box τ y := by
  cases U with
  | turn => exact Node.Box.eventually hx
  | mid =>
    change Middle τ x at hx
    have h := AvMapAt.id (x := x)
    have c : AvMapAt crossCut x := h.fst.sub (h.snd.smul_const tilt_lim)
    filter_upwards [(h.snd.sub (.const (1/4))).tendsto.eventually hx.band.eventually,
      (c.sub (.const (1/2))).tendsto.eventually hx.tilt.eventually] using fun y => Middle.mk

namespace Node

omit [Scale] in
lemma lane_ne (h : i ≠ j) (e : i.side = j.side) : i.lane ≠ j.lane := by
  cases i <;> cases j <;> first | contradiction | decide

lemma widths_sum (h : i ≠ j) (e : i.side = j.side) : i.width + j.width = 1/2 := by
  cases i <;> cases j <;> first | contradiction | simp [width]

lemma band_center (j : Node) : |crossCut j.pin - 1/2| + j.width = 1/2 := by
  cases j
  · change |1/2 - tilt*0 - 1/2| + 1/2 = _
    simp
  · change |1/2 - tilt*(1/2) - 1/2| + (1/2 - tilt/2) = _
    rw [abs_of_nonpos (by linear_combination tilt_pos/2)]; ring
  · change |1 - tilt*(1/2) - 1/2| + tilt/2 = _
    rw [abs_of_nonneg (by linear_combination tilt_upper/2)]; ring

lemma width_le (j) : width j ≤ 1/2 :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans_eq j.band_center

lemma width_low (j) : 0.04 ≤ width j := by
  cases j <;> unfold width
  · norm_num
  · linear_combination tilt_upper/2
  · linear_combination tilt_lower/2

lemma center (j) : Center (pin j) := by
  have a (i) : column i + column i ∈ cInt := by
    cases i <;> norm_num [column]
  have b (i) : height i + height i ∈ cInt := by
    cases i <;> norm_num [height]
  exact ⟨a _, b _⟩

lemma pin_lim (j) : Limited (pin j) := by
  unfold pin column height
  split <;> split <;> actrop

lemma pinBox (j : Node) (h : Width τ) : j.Box τ j.pin :=
  ⟨h.inside (by rw [sub_self, abs_zero]; linear_combination 5*h.small + j.width_low),
    h.inside (by rw [sub_self, abs_zero]; linear_combination 2*h.pos)⟩

lemma Box.flipBox (hx : j.Box τ x) : j.Box τ (j.flip x) := by
  constructor
  · exact hx.narrow.mono (by simp [flip, abs_sub_comm])
  · exact hx.band.mono (by simp [flip, abs_sub_comm])

lemma flip_deck (j) (x) : Deck (x + flip j x) := by
  rw [show x + flip j x = j.pin+j.pin by unfold flip; abel]
  exact center j

lemma apart (h : i ≠ j) (e : i.side = j.side) :
    |i.pin.1 - j.pin.1| = i.width + j.width := by
  rw [widths_sum h e]
  exact column_sep (lane_ne h e)

lemma Box.unique (hx : i.Box τ x) (hy : j.Box τ x) (h : Width τ) : i = j := by
  have same : i.side = j.side := by
    by_contra n
    have e : |i.pin.2 - j.pin.2| = 1/2 := height_sep n
    apply lt_irrefl (0 : 𝓡)
    linear_combination abs_cross x.2 i.pin.2 j.pin.2 - e + hx.band.lt + hy.band.lt + 6*h.small
  by_contra n
  apply lt_irrefl (0 : 𝓡)
  linear_combination abs_cross x.1 i.pin.1 j.pin.1 - apart n same +
    hx.narrow.lt + hy.narrow.lt + 8*h.pos

end Node

/-- All boxes sit in this strip, a region univalent modulo translations. -/
structure InStrip (x : Plane) : Prop where
  band : |x.2 - 1/4| < 1/2
  tilt : |crossCut x - 1/2| < 1/2

private lemma flank {a b c : 𝓡} (ha : |a - c| < 1/2) (hb : |b - c| ≤ 1/2) :
    |a - b| < 1 :=
  (abs_sub_le a c b).trans_lt (by rw [abs_sub_comm c]; linear_combination ha + hb)

/-- Also allow one point on the boundary of the strip (to rule out deck points). -/
lemma InStrip.eq (hx : InStrip x) (hy : |y.2 - 1/4| ≤ 1/2)
    (t : |crossCut y - 1/2| ≤ 1/2) (e : Deck (x-y)) : x = y := by
  have g : x.2 = y.2 := sub_eq_zero.mp (cInt_eq_zero e.2 (flank hx.band hy))
  have l : x.1 - y.1 = crossCut x - crossCut y := by simp [crossCut, g]
  exact Prod.ext (sub_eq_zero.mp (cInt_eq_zero e.1 (l.symm ▸ flank hx.tilt t))) g

lemma InStrip.noDeck (hx : InStrip x) : ¬Deck x := by
  intro d
  have e : x = 0 := hx.eq (by norm_num) (by norm_num [crossCut]) (by rwa [sub_zero])
  have := hx.tilt
  norm_num [e, crossCut] at this

lemma InStrip.vertical (hx : InStrip x) : |x.2| ≤ 1 := by
  nth_rw 1 [← sub_add_cancel x.2 (1/4)]
  exact (abs_add_le ..).trans
    (by rw [abs_of_pos (by norm_num : (0 : 𝓡) < 1/4)]; linear_combination hx.band)

lemma InStrip.horizontal (hx : InStrip x) : |x.1| ≤ 2 := by
  rw [show x.1 = (crossCut x - 1/2) + 1/2 + Long.tilt*x.2 by unfold crossCut; ring]
  exact (abs_add_le ..).trans ((add_le_add (abs_add_le ..) (tilt_mul _)).trans (by
    rw [abs_of_pos (one_half_pos (α := 𝓡))]
    linear_combination hx.tilt + hx.vertical))

lemma InStrip.limited (hx : InStrip x) : Limited x := by
  cases x; actrop [hx.vertical, hx.horizontal]

lemma Node.Box.strip (hx : j.Box τ x) (h : Width τ) : InStrip x := by
  constructor
  · have e : |j.pin.2 - 1/4| = 1/4 := height_offset _
    exact (abs_sub_le _ j.pin.2 _).trans_lt (by
      linear_combination e + hx.band.lt + 3*h.small)
  · rw [show crossCut x - 1/2 =
      crossCut j.pin - 1/2 + (x.1 - j.pin.1) + tilt*(j.pin.2 - x.2) by unfold crossCut; ring]
    refine (abs_add_le ..).trans_lt ((add_le_add (abs_add_le ..) (tilt_mul _)).trans_lt ?_)
    rw [abs_sub_comm j.pin.2]
    linear_combination hx.narrow.lt + hx.band.lt + h.pos + j.band_center

lemma Middle.strip (hx : Middle τ x) (h : Width τ) : InStrip x :=
  ⟨hx.band.lt.trans (by linear_combination h.pos), hx.tilt.lt⟩

lemma Zone.Box.strip (hx : U.Box τ x) (h : Width τ) : InStrip x := by
  cases U
  · exact Middle.strip hx h
  · exact Node.Box.strip hx h

/-- Signed inward depth. -/
def depth (b : Bool) (z : 𝓡) := inward b * (z - height b)

lemma depth_lb (b) (z) : 1/4 - |z - 1/4| ≤ depth b z := by
  cases b <;> dsimp [depth, inward, height]
  · linear_combination neg_le_abs (z - 1/4)
  · linear_combination le_abs_self (z - 1/4)

lemma Middle.noDeck (hx : Middle τ x) (hy : Middle τ y) (h : Width τ) : ¬Deck (x+y) := by
  intro e
  obtain ⟨a, b⟩ := abs_lt.mp hx.band.lt
  obtain ⟨c, d⟩ := abs_lt.mp hy.band.lt
  have z : 0 < x.2 + y.2 := by linear_combination a + c + 2*h.pos
  exact z.ne' (cInt_eq_zero e.2 (by
    rw [abs_of_pos z]
    linear_combination b + d + 2*h.pos))

/-- If opposite lifts both lie in the atlas and one is in a turn box,
these lifts can only be related by its flip. -/
lemma Node.Box.cut (hx : j.Box τ x) (hy : InStrip y) (h : Width τ)
    (e : Deck (x+y)) : j.flip x = y :=
  (hx.flipBox.strip h).eq hy.band.le hy.tilt.le <| by simpa using (j.flip_deck x).sub e

/-! ## The maps -/

@[simp] lemma edgeCore_neg (b ν x) : edgeCore b ν (-x) = edgeCore b ν x := by
  simp [edgeCore]

lemma edgeCore_inj (hν : 0 < ν) (e : edgeCore b ν x = edgeCore b ν y) :
    x = y ∨ x = -y :=
  Corner.inj hν (smul_right_injective _ (inward_ne _) e)

lemma edgeCore_chart (b) (hν : Fat ν) (hx : Limited x) (hu : 1 ≼ₐ cmag x) :
    Chart (edgeCore b ν) x 1 := by
  have c := Corner.chart hν hx hu
  unfold edgeCore
  cases b
  · simpa [inward] using c
  · simpa [inward] using (Chart.negId c.limited).comp c

lemma Chart.then {f g : Plane → Plane} {a b : 𝓡} (hf : Chart f x a)
    (hg : Chart g (f x) b) : Chart (fun y => g (f y)) x (b*a) := hg.comp hf

namespace Node

@[simp] lemma turn_flip (j : Node) (ν x) : j.turn ν (j.flip x) = j.turn ν x := by
  have e : j.flip x - j.pin = -(x-j.pin) := by unfold flip; abel
  rw [turn, e, edgeCore_neg]; rfl

lemma turn_inj (hν : 0 < ν) (e : j.turn ν x = j.turn ν y) :
    x = y ∨ j.flip x = y := by
  rcases edgeCore_inj hν (add_left_cancel e) with h|h
  · exact .inl (sub_left_inj.mp h)
  · right; rw [flip, h]; abel

lemma Box.pay (hx : j.Box τ x) (h : Aspect τ ν) : ν*|x.1 - j.pin.1| ≤ τ :=
  (mul_le_of_le_one_right h.aspect.pos.le (by
    linear_combination hx.narrow.lt + j.width_le + 4*h.pos)).trans h.fits

lemma Box.mid (hx : j.Box τ x) (hm : Middle τ x) (h : Aspect τ ν) : j.turn ν x = x := by
  let a := inward j.side
  have p : ν * |(a • (x - j.pin)).1| ≤ depth j.side x.2 := by
    simp only [Prod.smul_fst, Prod.fst_sub, a, smul_eq_mul, abs_mul, abs_inward, one_mul]
    linear_combination hx.pay h + hm.band.lt + depth_lb j.side x.2
  have e : corner ν (a • (x - j.pin)) = corner ν (x - j.pin) := by
    unfold a; generalize x-j.pin = z; cases j.side <;> simp [inward]
  rw [turn, edgeCore, ← e, Corner.leg h.aspect.pos p]
  unfold a; rw [smul_smul, inward_mul, one_smul, add_sub_cancel]

lemma Box.turnBox (hx : j.Box τ x) (h : Aspect τ ν) : j.Box τ (j.turn ν x) := by
  obtain ⟨f, g⟩ := Corner.bounds h.aspect.pos (x - j.pin)
  simp only [Prod.fst_sub, Prod.snd_sub] at f g
  have a := hx.narrow.mono f
  constructor
  · simpa [Inside, turn, edgeCore, abs_mul] using a
  · suffices Inside (corner ν (x-j.pin)).2 (3*τ) by
      simpa [Inside, turn, edgeCore, abs_mul]
    rcases le_max_iff.mp g with l|l
    · exact hx.band.mono l
    · exact h.inside ((l.trans (hx.pay h)).trans (by linear_combination h.pos))

end Node

namespace Zone.Box

private lemma from_turn (hx : i.Box τ x) (hy : V.Box τ y) (h : Aspect τ ν) :
    i.turn ν x = V.map ν y ↔ Deck (x-y) ∨ Deck (x+y) := by
  have same (b : i.Box τ y) : i.turn ν y = V.map ν y := by
    cases V
    · exact b.mid hy h
    · cases b.unique hy h.toWidth; rfl
  constructor
  · intro e
    have t := hx.turnBox h
    rw [e] at t
    have b : i.Box τ y := by
      cases V
      · exact t
      · cases t.unique (Node.Box.turnBox hy h) h.toWidth; exact hy
    rw [← same b] at e
    rcases Node.turn_inj h.aspect.pos e with rfl|rfl
    · left; rw [sub_self]; exact deck_zero
    · exact .inr (i.flip_deck x)
  · have s := hy.strip h.toWidth
    rintro (e|e)
    · cases (hx.strip h.toWidth).eq s.band.le s.tilt.le e
      exact same hx
    · cases hx.cut s h.toWidth e
      exact (i.turn_flip ν x).symm.trans (same hx.flipBox)

/-- Agreement precisely up to deck and sign. -/
lemma fiber (hx : U.Box τ x) (hy : V.Box τ y) (h : Aspect τ ν) :
    U.map ν x = V.map ν y ↔ Deck (x-y) ∨ Deck (x+y) := by
  cases U with
  | turn => exact from_turn hx hy h
  | mid =>
    cases V with
    | turn j =>
      change _ = j.turn ν y ↔ _
      rw [eq_comm, from_turn hy hx h, add_comm]
      exact or_congr (by constructor <;> intro d <;> simpa using d.neg) Iff.rfl
    | mid =>
      have s := hy.strip h.toWidth
      change x = y ↔ _
      rw [or_iff_left (Middle.noDeck hx hy h.toWidth)]
      exact ⟨by rintro rfl; rw [sub_self]; exact deck_zero,
        (hx.strip h.toWidth).eq s.band.le s.tilt.le⟩

/-- There is at most one branch point in a zone, and then only
if the zone is a turn and the branch is exactly its pin. -/
lemma center (hx : U.Box τ x) (h : Width τ) (hx' : Center x) :
    ∃ i, U = .turn i ∧ x = i.pin := by
  cases U with
  | mid => exact False.elim (Middle.noDeck hx hx h hx')
  | turn i =>
    refine ⟨i, rfl, ?_⟩
    have e := Node.Box.cut hx (hx.strip h) h hx'
    have v : (2 : 𝓡) • (x - i.pin) = 0 := by
      calc
        _ = x - i.flip x := by rw [two_smul, Node.flip]; abel
        _ = 0 := by rw [e, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp v).resolve_left (by norm_num))

lemma near (hx : U.Box τ x) (h : Width τ) (hy : Center y) (e : x ≈ₛ y) :
    ∃ i, U = .turn i ∧ y = i.pin := by
  have b : U.Box τ y := e.symm.mem hx.eventually
  exact b.center h hy

lemma image (hx : U.Box τ x) (h : Aspect τ ν) :
    U.Box τ (U.map ν x) := by
  cases U
  · exact hx
  · exact Node.Box.turnBox hx h

lemma clearance (hx : U.Box τ x) (h : Aspect τ ν)
    (hy : Center y) (ha : Limited r) (hc : r ≼ₐ cmag (x-y)) :
    r ≼ₐ cmag (U.map ν x - y) := by
  by_cases e : U.map ν x ≈ₛ y
  · obtain ⟨i, rfl, rfl⟩ := (hx.image h).near h.toWidth hy e
    simp only [map, Node.turn, add_sub_cancel_left]
    simp [edgeCore, cmag_smul]
    ctrop [hc, Corner.lower h.aspect (x-i.pin)]
  · actrop [e, ha]

lemma chart (hx : U.Box τ x) (h : Aspect τ ν) (hc : Clear x) :
    Chart (U.map ν) x 1 := by
  have g := Chart.id (hx.strip h.toWidth).limited
  cases U with
  | mid => exact g
  | turn i =>
    have hu : 1 ≼ₐ cmag (x - i.pin) := by
      actrop [(clear_iff.mp hc) _ i.center]
    have f := g.sub_right i.pin_lim
    have k := f.then (edgeCore_chart i.side h.aspect f.limited hu)
    exact (k.add_left i.pin_lim).congJac (mul_one _)

end Zone.Box

end

/-!
## Fitting a disk in the meander

We cover a disk (with room on both sides): still away from the
outer boundary, yet containing all required markings. After a
large but ordinary cat iterate, lifts of the disk automatically
avoid a straight corridor. This lets us fit the disk onto the atlas
of the screen. The same iterate also prepares the tangents.
-/

open Long Function

/-! ## The screen linear map -/

def screen (t : 𝓡) : Plane →L[𝓡] Plane :=
  (ContinuousLinearEquiv.prodComm 𝓡 𝓡 𝓡).toContinuousLinearMap.comp (cat t)

lemma screen_apply (t x) : screen t x = (cat t x).swap := rfl

structure Iterate (t : 𝓡) : Prop where
  int : t ∈ cInt
  log : t ≼ₐ clogN
  time : 0 ≤ t
  lim : Limited (advance t)

namespace Iterate

variable {t} (h : Iterate t)
include h

lemma one : 1 ≤ advance t := advance_zero ▸ advance_mono h.log h.time
lemma pos : 0 < advance t := zero_lt_one.trans_le h.one
lemma fat : Fat (advance t) := fat_one.mono h.lim h.one

lemma bij : Bijective (screen t) :=
  (Equiv.prodComm 𝓡 𝓡).bijective.comp (cat_bij h.log)

lemma deck (x) : Deck (screen t x) ↔ Deck x := by
  rw [← cat_deck_iff h.log h.int x]
  exact and_comm

lemma center (x) : Center (screen t x) ↔ Center x := by
  unfold Center
  rw [← map_add, h.deck]

lemma back (x) : rad (cat (-t) x) ≤ advance t * rad x := by
  simpa [abs_of_nonneg h.time] using rad_cat x (t := -t) (by ctrop [h.log])

lemma size (x) : rad (screen t x) ≼ₐ rad x ∧ rad x ≼ₐ rad (screen t x) := by
  rw [screen_apply, show rad (cat t x).swap = rad (cat t x) by simp [rad, rsq, add_comm]]
  have hn := h.back (cat t x)
  rw [cat_neg_cat _ h.log] at hn
  have k := rad_cat x h.log
  rw [abs_of_nonneg h.time] at k
  constructor <;> ptrop [hn, k, h.lim]

lemma chart {x} (hx : Limited x) : Chart (screen t) x (-1) := by
  have av : AvRegAt (cat t) x := by
    have e1 : Limited eu := by ptrop [rad_eu]
    have e2 : Limited ev := by ptrop [rad_ev]
    have e3 := h.fat.inv.limited
    have e4 := h.lim
    change AvRegAt (fun y => stretch _ _ y) _
    simp_rw [stretch_apply, u_eq_dot, v_eq_dot]
    fun_prop
  have sw : Chart Prod.swap (cat t x) (-1) := by
    have i := AvRegAt.id av.limited
    refine ⟨i.snd.prod i.fst, ?_⟩
    unfold jac Prod.swap
    rw [((hasFDerivAt_snd (𝕜 := 𝓡)).prodMk hasFDerivAt_fst).fderiv]
    simp [wedge]
  have c := sw.comp (Chart.mk av (jac_cat x h.log))
  exact c.congJac (mul_one _)

omit h in
lemma large {r} (hr : Limited r) (l : 1 < r) :
    ∃ t, Iterate t ∧ r ≤ advance t := by
  obtain ⟨t, k, i, u, l'⟩ := exists_advance (mul_pos (zero_lt_one.trans l) base_pos)
  have le := le_of_mul_le_mul_right l' base_pos
  have time : 0 ≤ t := le_of_not_ge (fun e => (l.trans_le le).not_ge (advance_zero ▸
    advance_mono (by ctrop) e))
  exact ⟨_, ⟨i, k, time, by actrop [hr, l, le, u, base_pos, base_ub]⟩, le⟩

omit h in section

private lemma eu_pos : 0 < eu.1 := by
  simpa [eu] using inv_pos_of_pos (csqrt_pos.mpr (by positivity : 0 < 1 + tilt^2))

private lemma eu_vert : eu.2 = tilt * eu.1 := by simp [eu, mul_comm]

private lemma eu_y : |eu.2| ≤ 1/10 := by
  rw [eu_vert, abs_mul, abs_of_pos tilt_pos]
  exact (mul_le_of_le_one_right tilt_pos.le (rad_eu ▸ abs_fst_le_rad eu)).trans tilt_upper

private lemma eu_x : 3/4 ≤ eu.1 := by
  have g := rad_le eu
  rw [rad_eu, abs_of_pos eu_pos] at g
  linear_combination g + eu_y

end

lemma tangent {b : 𝓡} (hb : |b| ≤ 1/4) :
    let z := screen t (eu + b • ev)
    Fat z.2 ∧ |z.1| ≤ z.2 := by
  let w := ((advance t)⁻¹ * b) • ev
  have p := h.pos
  have k : rad w ≤ 1/4 := by
    rw [rad_smul, rad_ev, mul_one, abs_mul, abs_inv, abs_of_pos p]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ h.one)).trans hb
  have e : screen t (eu + b • ev) = (advance t • eu + w).swap := by
    simp [screen_apply, cat, stretch_apply, w]
  rw [e]
  change Fat (advance t * eu.1 + w.1) ∧ |advance t * eu.2 + w.2| ≤ _
  have g : advance t/2 ≤ advance t * eu.1 + w.1 := by
    linear_combination advance t * eu_x + h.one/4 + k + (abs_le.mp (abs_fst_le_rad w)).1
  refine ⟨(h.fat.div fat_two).mono (by ptrop [rad_eu, h.lim, k]) g,
    (abs_add_le ..).trans (le_trans ?_ g)⟩
  rw [abs_mul, abs_of_pos p]
  linear_combination advance t * eu_y + 2*h.one/5 + k + abs_snd_le_rad w

/-- In a thin slit, a point is the sum of a short unstable vector
(shrunk going back) and a `crossCut` error (horizontal after swap). -/
lemma slit (y : Plane) (hs : |y.1| ≤ 1) :
    rad (cat (-t) y) ≤ 2/advance t + advance t * |crossCut y.swap| := by
  let c := y.1 / eu.1
  have hc : |c| ≤ 2 := by
    rw [abs_div, abs_of_pos eu_pos, div_le_iff₀ eu_pos]
    exact hs.trans (by linear_combination 2*eu_x)
  let z : Plane := (0, crossCut y.swap)
  have e : cat (-t) y = cat (-t) (c • eu) + cat (-t) z := by
    have l : c * eu.1 = y.1 := div_mul_cancel₀ _ eu_pos.ne'
    rw [← map_add]
    congr 1
    ext <;> simp [z, l, crossCut, eu_vert, ← mul_left_comm tilt c]
  rw [e]
  refine (rad_add_le ..).trans ?_
  have I : rad (cat (-t) (c • eu)) ≤ 2/advance t := by
    have axis : cat (-t) eu = advance (-t) • eu := by simp [cat, stretch_apply]
    rw [map_smul, axis, rad_smul, rad_smul, rad_eu, mul_one, advance_neg h.log, abs_inv,
      abs_of_pos h.pos, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hc (inv_pos.mpr h.pos).le
  exact add_le_add I ((h.back z).trans (mul_le_mul_of_nonneg_left
    (by simpa [z] using rad_le z) h.pos.le))

end Iterate

/-- Turn any ordinary vacancy into a straight empty corridor. -/
lemma corridor {r : 𝓡} (hr : Fat r) :
    ∃ t τ, Iterate t ∧ Width τ ∧ ∀ x, r ≤ rad x →
      |(screen t x).2| ≤ 1 → 7*τ ≤ |crossCut (screen t x)| := by
  have need := (fat_num 4).div hr
  obtain ⟨t, h, a⟩ := Iterate.large (fat_one.add need).limited (lt_add_of_pos_right _ need.pos)
  have shorten : 2/advance t ≤ r/2 := by
    have b := (div_le_iff₀ hr.pos).mp ((le_add_of_nonneg_left zero_le_one).trans a)
    rw [div_le_iff₀ h.pos]
    linear_combination b / 2
  have half := (hr.div fat_two).div h.fat
  refine ⟨_, _, h, ⟨(fat_one.div (fat_num 1000)).min (half.div (fat_num 7)), min_le_left ..⟩, ?_⟩
  intro x hx hs
  apply ((le_div_iff₀' (fat_num 7).pos).mp (min_le_right ..)).trans
  have g := h.slit (cat t x) hs
  rw [cat_neg_cat _ h.log] at g
  rw [div_le_iff₀' h.pos, screen_apply]
  linear_combination hx + shorten + g

/-! ## Choosing disk and avoidance parameters -/

/-- The whole exterior, where our area extension will be exact. -/
structure Mark (outer inner : 𝓡) (x : Plane) : Prop where
  deck {k} : Deck k → outer ≤ rad (x-k)
  center {k} : Center k → inner ≤ rad (x-k)

/-- Setup for meander. Includes an inner and larger disk in the pillow
image plane (squared radii a, b). -/
structure Slot (p : Pillow) (d o i : 𝓡) extends Geo.Ready d o i where
  good : p.Good
  t : 𝓡
  τ : 𝓡
  a : 𝓡
  b : 𝓡
  iterate : Iterate t
  width : Width τ
  a_fat : Fat a
  gap : Fat (b-a)
  inside : b < 1
  marked {x} : Mark o i x →
    rsq (p.proj x) ≤ a
  /-- Straight corridor guaranteed by our choice of iterate. -/
  avoid {x} : ¬ Deck x → rsq (p.proj x) ≤ b →
    |(screen t x).2| ≤ 1 → 7*τ ≤ |crossCut (screen t x)|

variable {p : Pillow} {d o i : 𝓡} {x : Plane}

lemma Mark.not_deck (m : Mark
    o i x) (ho : 0 < o) : ¬ Deck x := fun h =>
  ho.not_ge (by simpa using m.deck h)

lemma slot (hp : p.Good) (r : Geo.Ready d o i) : Nonempty
    (Slot p d o i) := by
  obtain ⟨K, k, u⟩ : ∃ K, Fat K ∧ p.Depth K := by
    obtain ⟨C, hc, h⟩ := hp.depth_large
    rcases le_total C 1 with l|l
    · exact ⟨_, fat_one, h _ l⟩
    · exact ⟨_, fat_one.mono hc l, h _ le_rfl⟩
  have ofat : Fat o := ⟨r.outer_pos, by ctrop [r.outer_pos, r.outer_small], r.outer_fat⟩
  have half := fat_one.div fat_two
  -- e: depth of our smaller disk
  let e := min (1/2) (o^2/K)
  have f : Fat e := half.min ((ofat.pow 2).div k)
  have a : Fat (1-e) := half.mono (limited_one.sub f.limited)
    (le_sub_comm.mpr ((min_le_left ..).trans (by norm_num)))
  obtain ⟨t, τ, h, v, away⟩ :=
    corridor
    (half.min ((f.div fat_two).div k))
  refine ⟨r, hp, t, τ, _, 1-e/2, h, v, a,
    by rw [sub_sub_sub_cancel_left, sub_half]; exact f.div fat_two,
    sub_lt_self _ (half_pos f.pos), ?_, ?_⟩
  · intro x m
    obtain ⟨z, hz, w⟩ := deck_reduce x
    have n := sub_ne_zero.mpr (show x ≠ z from fun e => m.not_deck r.outer_pos (e ▸ hz))
    rw [le_sub_comm, ← hp.deck x hz.neg, ← sub_eq_add_neg]
    apply (min_le_right ..).trans
    rw [div_le_iff₀' k.pos]
    apply le_trans _ (u _ w n).2
    rw [← sq_rad]
    exact pow_le_pow_left₀ r.outer_pos.le (m.deck hz) _
  · intro x nd deep
    apply away
    rcases le_total (1/2) (rad x) with l|l
    · exact (min_le_left ..).trans l
    have n : x ≠ 0 := by rintro rfl; exact nd deck_zero
    apply (min_le_right ..).trans
    rw [div_le_iff₀' k.pos]
    apply ((le_sub_comm.mp deep).trans (u _ ((cmag_le_rad _).trans l) n).1).trans
    rw [← sq_rad, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (rad_nonneg _) (l.trans (by norm_num))) k.pos.le

/-! ## Finding representatives -/

namespace Slot

variable (s : Slot p d o i)

lemma le : s.a ≤ s.b := sub_nonneg.mp s.gap.pos.le

/-- Near the top, there is a second gap since an integer translate
must also avoid the corridor. This splits that band in two. -/
private lemma classify {z : Plane} {τ : 𝓡} (h : Width τ) (hz : z.2 ∈ Icc 0 (1/2))
    (l : 7*τ ≤ crossCut z) (r : 7*τ ≤ 1 - crossCut z)
    (t : 7*τ ≤ |crossCut z - (1 - tilt)|) :
    ∃ U : Zone, U.Box τ z := by
  have turn (j : Node) (a : |z.2 - j.pin.2| ≤ 2*τ)
      (b : |crossCut z - crossCut j.pin| ≤ j.width - 7*τ) : ∃ U : Zone, U.Box τ z := by
    refine ⟨.turn j, h.inside ?_, h.inside (by linear_combination a)⟩
    rw [show z.1 - j.pin.1 = crossCut z - crossCut j.pin + tilt*(z.2 - j.pin.2) by
      unfold crossCut; ring]
    exact (abs_add_le ..).trans ((add_le_add b ((tilt_mul _).trans a)).trans_eq (by ring))
  have k : |crossCut z - 1/2| ≤ 1/2 - 7*τ :=
    abs_le.mpr ⟨by linear_combination l, by linear_combination r⟩
  rcases le_total z.2 (2*τ) with a|a
  · apply turn .bot
    · change |z.2 - 0| ≤ _
      rwa [sub_zero, abs_of_nonneg hz.1]
    · change |crossCut z - (1/2 - tilt*0)| ≤ _
      rw [mul_zero, sub_zero]; exact k
  rcases le_total (2*τ) (1/2 - z.2) with b|b
  · exact ⟨.mid, h.inside (abs_le.mpr ⟨by linear_combination a, by linear_combination b⟩),
      h.inside (by linear_combination k + 6*h.pos)⟩
  have top : |z.2 - 1/2| ≤ 2*τ := by
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hz.2)]
  rcases le_abs.mp t with e|e
  · apply turn .far top
    change |crossCut z - (1 - tilt*(1/2))| ≤ tilt/2 - 7*τ
    exact abs_le.mpr ⟨by linear_combination e, by linear_combination r⟩
  · apply turn .top top
    change |crossCut z - (1/2 - tilt*(1/2))| ≤ 1/2 - tilt/2 - 7*τ
    exact abs_le.mpr ⟨by linear_combination l, by linear_combination e⟩

private lemma box {z : Plane}
    (hz : z.2 ∈ Icc 0 (1/2)) (hc : crossCut z ∈ Icc 0 1)
    (avoid : ∀ k, Deck k → |(z-k).2| ≤ 1 → 7*s.τ ≤ |crossCut (z-k)|) :
    ∃ U : Zone, U.Box s.τ z := by
  have hs : |z.2| ≤ 1 := (abs_of_nonneg hz.1).trans_le (hz.2.trans (by norm_num))
  apply Slot.classify s.width hz
  · have := avoid _ deck_zero
    rw [sub_zero, abs_of_nonneg hc.1] at this
    exact this hs
  · rw [← abs_of_nonneg (sub_nonneg.mpr hc.2), abs_sub_comm,
      show crossCut z - 1 = crossCut (z - (1, 0)) by simp [crossCut]; ring]
    exact avoid _ ⟨one_mem _, zero_mem _⟩ (by simpa using hs)
  · rw [show crossCut z - (1-tilt) = crossCut (z - (1, 1)) by simp [crossCut]; ring]
    apply avoid _ ⟨one_mem _, one_mem _⟩
    change |z.2 - 1| ≤ 1
    exact abs_le.mpr ⟨by linear_combination hz.1, by linear_combination hz.2⟩

/-- Coverage by zones over the larger disk. -/
lemma representative {y} (hy : rsq y ≤ s.b) :
    ∃ x, ¬Deck x ∧ p.proj x = y ∧ ∃ U : Zone,
      U.Box s.τ (screen s.t x) := by
  let lift (z) := ∃ x, ¬Deck x ∧ p.proj x = y ∧ screen s.t x = z
  have sub {z} (hz : lift z) {k} (hk : Deck k) : lift (z-k) := by
    obtain ⟨x, n, e, rfl⟩ := hz
    obtain ⟨d, rfl⟩ := s.iterate.bij.2 k
    have hn := ((s.iterate.deck _).mp hk).neg
    exact ⟨x + -d, fun t => n ((deck_add_iff hn).mp t), (s.good.deck x hn).trans e,
      by simp [sub_eq_add_neg]⟩
  have get : ∃ z, lift z ∧ z.2 ∈ Icc 0 (1/2) := by
    obtain ⟨x, n, e⟩ := s.good.onto (hy.trans_lt s.inside)
    obtain ⟨k, hk, h⟩ := exists_nearest_cInt (screen s.t x).2
    let z := screen s.t x - (0, k)
    have hz : lift z := sub ⟨x, n, e, rfl⟩ ⟨zero_mem _, hk⟩
    have hs : |z.2| ≤ 1/2 := h
    rcases le_total 0 z.2 with l|l
    · exact ⟨_, hz, l, (abs_le.mp hs).2⟩
    obtain ⟨X, t, g, hX⟩ := hz
    exact ⟨-z, ⟨-X, fun h => t (by simpa using h.neg), (s.good.even X).trans g,
      by rw [map_neg, hX]⟩,
      neg_nonneg.mpr l, (neg_le_abs _).trans hs⟩
  obtain ⟨z, hz, hs⟩ := get
  let w := z - (cfloor (crossCut z), 0)
  have hw : lift w := sub hz ⟨cfloor_mem _, zero_mem _⟩
  have v : crossCut w ∈ Icc 0 1 := by
    rw [show crossCut w = crossCut z - cfloor (crossCut z) by simp [w, crossCut]; ring]
    exact ⟨sub_nonneg.mpr (cfloor_le _), (sub_lt_iff_lt_add'.mpr (lt_cfloor_add_one _)).le⟩
  obtain ⟨x, n, e, hx⟩ := hw
  refine ⟨_, n, e, ?_⟩
  rw [hx]
  apply s.box (by simpa [w] using hs) v
  intro k hk
  obtain ⟨x', n', e', hx'⟩ := sub (show lift w from ⟨_, n, e, hx⟩) hk
  rw [← hx']
  exact s.avoid n' (e'.symm ▸ hy)

end Slot
end OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Meander
