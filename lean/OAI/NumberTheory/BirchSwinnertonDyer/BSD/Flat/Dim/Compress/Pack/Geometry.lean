module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Pack.Slots

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Repacked geometry

Complete each slot matching to a fixed-point-free permutation on
doubled slots. Put all actual movement in layer zero, so only the
forward matched edges will matter for routing.

The second half proves quality (energy and tail) bounds.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Pack

open Finset
open scoped Classical

@[expose] public section
namespace Spec
variable (p : Spec) (i : p.Input)

/-! ## Shape -/

abbrev House := Bool × p.Slot

abbrev dst : Shape p.q where
  B := p.House
  nonempty := ⟨(false, ⟨0, Nat.mul_pos (by decide) Fintype.card_pos⟩)⟩
  h := p.S.h - p.r
  d := 2 * p.S.d
  dpos := Nat.mul_pos (by decide) p.S.dpos

lemma dst_B_card : Fintype.card p.dst.B = 4 * p.N := by
  change Fintype.card (Bool × Fin (2 * p.N)) = _
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, ← mul_assoc]
  rfl

lemma dst_a : p.dst.a = 8 * p.S.d * p.N * Fintype.card p.Y := by
  unfold Shape.a Shape.Arc Shape.Cell
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod, p.dst_B_card]
  change 2 * p.S.d * (4 * p.N * Fintype.card p.Y) = _
  rw [show 8 = 2 * 4 from rfl]
  ac_rfl

lemma arc_ratio : p.dst.a * p.R = 8 * p.S.a := by
  rw [p.arc_card, p.dst_a]; ac_rfl

/-! ## Permutations -/

/-- Matched involution across layers. -/
def swap (c : p.Dye) (a : p.House) : p.House :=
  match p.find i a.1 (c,a.2) with
  | none => a
  | some z => (!a.1, p.endpoint i (!a.1) z)

lemma swap_record (z : p.Record) (b : Bool) :
    p.swap i (p.color i z) (b, p.endpoint i b z) =
      (!b, p.endpoint i (!b) z) := by
  have h := p.find_key i b z
  rw [key] at h
  simp only [swap, h, endpoint_canon]

lemma swap_invo (c : p.Dye) : Function.Involutive (p.swap i c) := by
  rintro ⟨b,s⟩
  cases h : p.find i b (c,s) with
  | none =>
    have h' : p.swap i c (b,s) = (b,s) := by simp [swap,h]
    rw [h', h']
  | some z =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((p.find_eq i).mp h).2
    rw [swap_record, swap_record, Bool.not_not]

/-- Vertical flip. -/
def vertical : Equiv.Perm p.House where
  toFun a := (!a.1, a.2)
  invFun a := (!a.1, a.2)
  left_inv a := by simp
  right_inv a := by simp

def perm (c : p.Dye) : Equiv.Perm p.House :=
  (Function.Involutive.toPerm _ (p.swap_invo i c)).trans p.vertical

lemma perm_record (z : p.Record) (b : Bool) :
    p.perm i (p.color i z) (b, p.endpoint i b z) =
      (b, p.endpoint i (!b) z) := by
  change p.vertical (p.swap ..) = _
  rw [swap_record]
  simp [vertical]

lemma perm_diff (c : p.Dye) (a : p.House) : p.perm i c a ≠ a := by
  rcases a with ⟨b,s⟩
  cases h : p.find i b (c,s) with
  | none =>
    change p.vertical (p.swap i c (b,s)) ≠ _
    simp [swap,h,vertical]
  | some z =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((p.find_eq i).mp h).2
    rw [perm_record]
    intro he
    cases b
    · exact p.tgt_ne_src i z (congrArg Prod.snd he)
    · exact p.tgt_ne_src i z (congrArg Prod.snd he.symm)

/-- Displacement. Only layer 0 matched matters, so ignore layer. -/
def displace (c : p.Dye) (a : p.House) : p.Y :=
  match p.find i false (c,a.2) with
  | none => 0
  | some z => p.rest (p.best i) (i.g.offset z.1.1 z.1.2)

def grid : Grid p.dst :=
  Grid.ofBase (p.perm i) (p.displace i) (p.perm_diff i)

lemma grid_record (z : p.Record) (y : p.Y) :
    (p.grid i).step (p.color i z) ((false, p.src i z), y) =
      ((false, p.tgt i z), p.rest (p.best i) (i.g.offset z.1.1 z.1.2) + y) := by
  have h : p.find i false (p.color i z,p.src i z) = some (p.canon i z) :=
    p.find_key i false z
  rw [grid, Grid.ofBase_step]
  refine Prod.ext (p.perm_record i z false) ?_
  simp only [displace, h]
  rfl

/-! ## Movement and routing -/

def move (v : p.S.Cell) : p.dst.Cell :=
  ((false, p.slot i v.1 (p.word v.2)), p.rest (p.best i) v.2)

lemma move_shift : ShiftEq p.L (p.move i) :=
  fun _ _ => Prod.ext rfl (p.rest_shift ..)

lemma move_eq {v v' : p.S.Cell} (h : p.move i v = p.move i v')
    (hw : p.word v.2 = p.word v'.2) : v = v' :=
  Prod.ext ((p.slot_eq_iff i).mp (congrArg Prod.snd (congrArg Prod.fst h))).1
    (p.lane_ext (p.best i) hw (congrArg Prod.snd h))

def recOf (e : p.S.Arc) : p.Record :=
  ((e.1,e.2.1),p.word e.2.2)

def route (e : p.S.Arc) : p.dst.Arc :=
  (p.color i (p.recOf e), p.move i e.2)

lemma route_shift : ShiftEq p.L (p.route i) :=
  fun e u => Prod.ext rfl (p.move_shift i e.2 u)

lemma route_end (e : p.S.Arc) (b : Bool) :
    (p.grid i).place (b,p.route i e) = p.move i (i.g.place (b,e)) := by
  cases b
  · rfl
  rw [Grid.place_tgt, Grid.place_tgt, i.g.step_eq]
  calc
    _ = ((false,p.tgt i (p.recOf e)),
        p.rest (p.best i) (i.g.offset e.1 e.2.1) + p.rest (p.best i) e.2.2) :=
      p.grid_record i _ _
    _ = _ := by
      simp only [move, word_add, rest_add]
      rfl

/-- Route used by one member of group. -/
def via (g : p.GroupIdx) (w : p.T) := p.route i (p.degroup (p.best i) (g,w))

lemma via_formula (g : p.GroupIdx) (w : p.T) :
    p.via i g w = (p.color i (g.1,w), (false, p.slot i g.1.2 w), g.2) := by
  simp [via, route, degroup, recOf, move]

lemma via_separates {g g' : p.GroupIdx} {w w' : p.T}
    (h : p.via i g w = p.via i g' w') : g = g' := by
  simp only [via_formula, color, Prod.mk.injEq, Equiv.apply_eq_iff_eq, slot_eq_iff] at h
  obtain ⟨⟨_,hc⟩, ⟨_,hb,_⟩, hy⟩ := h
  exact Prod.ext (Prod.ext hc hb) hy

lemma via_heavy (g : p.GroupIdx) (h : p.heavy i g.1.2 = true) :
    Function.Injective (p.via i g) := by
  intro w w' hw
  simp only [via_formula, Prod.mk.injEq, slot_eq_iff, p.k_heavy i _ h, cut_zero] at hw
  exact hw.2.1.2.2

/-! ## Layout -/

abbrev frame : Frame Motif.point p.S where
  dst := p.dst
  O := Bool × p.C × p.B × Binary p.S.h
  keep := fun _ e => Empty.elim e
  crowd := 2 * p.S.d * p.R

lemma fits_frame (cap d' : ℕ) (hd : 2 * p.S.d = d')
    (h8 : 8 ≤ cap) (hc : 2 * p.S.d * p.R ≤ cap) (hr : p.r ≤ cap) :
    FitsFrame cap d' p.frame where
  degree := hd
  high_le := Nat.sub_le ..
  high_ge := by
    change p.S.h ≤ p.S.h - p.r + cap
    omega
  arcs := calc
    _ ≤ p.dst.a * p.R := Nat.le_mul_of_pos_right _ Fintype.card_pos
    _ = 8 * p.S.a := p.arc_ratio
    _ ≤ _ := Nat.mul_le_mul_right _ h8
  crowd := hc

def toInc : p.frame.Occ ≃ p.S.Inc :=
  (Rows.split p.L (X := p.S.Inc)).symm

def which : p.frame.Dem ≃ p.S.Inc where
  toFun d := p.toInc d.2
  invFun j := ((), p.toInc.symm j)
  left_inv _ := Prod.ext rfl (p.toInc.symm_apply_apply _)
  right_inv _ := p.toInc.apply_symm_apply _

lemma which_shift : ShiftEq p.L p.which :=
  fun _ _ => rfl

def loc (a : p.frame.Role) : p.dst.Cell :=
  p.move i (i.g.place (p.toInc a.2))

lemma loc_shift : ShiftEq p.L (p.loc i) := by
  intro a u
  change p.move i (i.g.place (Rows.shift (p.toInc a.2) u)) = _
  rw [i.g.shift_place, p.move_shift]
  rfl

lemma crowd (pt : Motif.point.P) (v : p.dst.Cell) :
    Nat.card {o // p.loc i (pt,o) = v} ≤ p.frame.crowd := by
  calc
    _ ≤ Nat.card (p.S.Slot × p.T) := by
      refine Nat.card_le_card_of_injective
        (fun o => (Grid.slot (p.toInc o.val), p.word (i.g.place (p.toInc o.val)).2)) ?_
      intro a b h
      apply Subtype.ext
      apply p.toInc.injective
      apply i.g.slotEquiv.injective
      exact Prod.ext (Prod.mk.inj h).1
        (p.move_eq i (a.prop.trans b.prop.symm) (Prod.mk.inj h).2)
    _ = _ := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_fin]

def routing : Routing p.frame where
  grid := p.grid i
  move := p.move i
  loc := p.loc i
  bypass e := .inr (p.route i e)
  bank s := Empty.elim s.1
  move_shift := p.move_shift i
  loc_shift := p.loc_shift i
  bypass_shift e u := congrArg Sum.inr (p.route_shift i e u)
  bank_shift s := Empty.elim s.1
  supply e := Empty.elim e
  crowd := p.crowd i

def layout : Layout p.frame i.g where
  which := p.which
  rt _ := p.routing i
  which_shift := p.which_shift
  near _ _ _ := rfl
  far _ _ o := p.route_end i (p.toInc o).2 (p.toInc o).1
  exposed _ e := Empty.elim e

end Spec
end

/-! ## Quality

Incoming wires at any one new arc all come from the same full group.
Thus on non-heavy bases we can charge all squared tail in one group
to the single squared tail of the group's total load.
-/

def loss (s x : ℝ) := max (x - s) 0 ^ 2

lemma loss_zero {s : ℝ} (hs : 0 ≤ s) : loss s 0 = 0 := by
  rw [loss, max_eq_right (sub_nonpos.mpr hs)]
  norm_num

lemma loss_bound {s a : ℝ} (ha : a ≤ s) (x : ℝ) : loss s x ≤ (x - a)^2 := by
  rw [loss]
  rcases le_total (x-s) 0 with h|h
  · rw [max_eq_right h]
    simpa using sq_nonneg (x-a)
  · rw [max_eq_left h]
    gcongr

lemma loss_add {s x y : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    loss s x + loss s y ≤ loss s (x+y) := by
  calc
    _ ≤ (max (x-s) 0 + max (y-s) 0)^2 := by
      unfold loss
      rw [add_sq]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    _ ≤ _ := by
      unfold loss
      gcongr
      rw [← max_add_add_right, add_max, add_max]
      have h₁ := le_max_left (x+y-s) 0
      have h₂ := le_max_right (x+y-s) 0
      exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))

lemma loss_sum {A : Type} {f : A → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (nn : ∀ a, 0 ≤ f a) (S : Finset A) :
    ∑ a ∈ S, loss s (f a) ≤ loss s (∑ a ∈ S, f a) := by
  induction S using Finset.induction_on with
  | empty => simp [loss_zero hs]
  | @insert a S h ih =>
    rw [sum_insert h, sum_insert h]
    exact (add_le_add (le_refl _) ih).trans
      (loss_add hs (nn a) (sum_nonneg fun b _ => nn b))

lemma loss_single {A : Type} [Fintype A] {s : ℝ} (hs : 0 ≤ s)
    (f : A → ℝ) (hf : ∀ a b, f a ≠ 0 → f b ≠ 0 → a = b) :
    loss s (∑ a, f a) = ∑ a, loss s (f a) := by
  by_cases h : ∀ a, f a = 0
  · simp [h, loss_zero hs]
  push Not at h
  obtain ⟨a,ha⟩ := h
  have h0 (b : A) (_ : b ∈ univ) (hne : b ≠ a) : f b = 0 :=
    by_contra fun hb => hne (hf b a hb ha)
  rw [sum_eq_single_of_mem a (mem_univ _) h0]
  symm
  exact sum_eq_single_of_mem a (mem_univ _) (fun b hb e => by rw [h0 b hb e, loss_zero hs])

namespace Spec
variable (p : Spec) (i : p.Input)

def piece (g : p.GroupIdx) (w : p.T) : ℝ := i.w (p.degroup (p.best i) (g,w))

lemma piece_energy :
    ∑ g, ∑ w, p.piece i g w ^ 2 = ∑ e, (i.w e : ℝ)^2 := by
  conv => rhs; rw [← Equiv.sum_comp (p.degroup (p.best i)), Fintype.sum_prod_type]
  rfl

/-- Contribution from one group to arc load. -/
def part (g : p.GroupIdx) (a : p.dst.Arc) :=
  ∑ w, if p.via i g w = a then p.piece i g w else 0

lemma part_nn (g : p.GroupIdx) (a : p.dst.Arc) : 0 ≤ p.part i g a :=
  sum_nonneg fun w _ => by split; exact Nat.cast_nonneg _; exact le_rfl

lemma part_hit (g : p.GroupIdx) (a : p.dst.Arc) (h : p.part i g a ≠ 0) :
    ∃ w, p.via i g w = a := by
  obtain ⟨w,_,hw⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨w, by_contra fun e => hw (_root_.ite_eq_right e)⟩

lemma part_total (g : p.GroupIdx) : ∑ a, p.part i g a = p.total i g := by
  unfold part
  rw [sum_comm]
  change _ = ∑ w, p.piece i g w
  simp

def out := (p.routing i).direct i.w

lemma out_eq (a : p.dst.Arc) : (p.out i a : ℝ) = ∑ g, p.part i g a := by
  rw [out, Routing.direct, Nat.cast_sum]
  calc
    _ = ∑ e : p.S.Arc, if p.route i e = a then (i.w e : ℝ) else 0 := by
      rw [← sum_filter]
      symm
      apply sum_subtype
      intro e
      rw [mem_filter_univ]
      exact (Sum.inr.injEq ..).to_iff.symm
    _ = _ := by
      rw [← Equiv.sum_comp (p.degroup (p.best i)), Fintype.sum_prod_type]
      rfl

/-- No loss in first accounting by full group: at most one
contributing group at each new arc. -/
lemma byGroup {s : ℝ} (hs : 0 ≤ s) :
    ∑ a, loss s (p.out i a) = ∑ g, ∑ a, loss s (p.part i g a) := by
  conv => rhs; rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [out_eq]
  apply loss_single hs
  intro g g' h h'
  obtain ⟨_,rfl⟩ := p.part_hit i g a h
  obtain ⟨_,he⟩ := p.part_hit i _ _ h'
  exact p.via_separates i he.symm

lemma group_loss {s : ℝ} (hs : 0 ≤ s) (g : p.GroupIdx) :
    ∑ a, loss s (p.part i g a) ≤ loss s (p.total i g) := by
  rw [← part_total]
  exact loss_sum hs (p.part_nn i g) _

lemma group_loss_heavy {s : ℝ} (hs : 0 ≤ s) (g : p.GroupIdx)
    (hh : p.heavy i g.1.2 = true) :
    ∑ a, loss s (p.part i g a) ≤ ∑ w, p.piece i g w ^ 2 := by
  calc
    _ = ∑ a, ∑ w, loss s (if p.via i g w = a then p.piece i g w else 0) := by
      apply sum_congr rfl
      intro a _
      apply loss_single hs
      intro u v hu hv
      have hu' : p.via i g u = a := by_contra fun e => hu (_root_.ite_eq_right e)
      have hv' : p.via i g v = a := by_contra fun e => hv (_root_.ite_eq_right e)
      exact p.via_heavy i g hh (hu'.trans hv'.symm)
    _ = ∑ w, loss s (p.piece i g w) := by
      rw [sum_comm]
      simp [apply_ite (loss s), loss_zero hs]
    _ ≤ _ := sum_le_sum fun w _ => by simpa using loss_bound hs (p.piece i g w)

lemma energy_unnorm :
    ∑ a, (p.out i a : ℝ) ^ 2 ≤ p.R * ∑ e, (i.w e : ℝ)^2 := by
  calc
    _ = ∑ a, loss 0 (p.out i a) := by simp [loss]
    _ ≤ _ := by
      rw [p.byGroup i le_rfl, ← piece_energy, mul_sum]
      apply sum_le_sum
      intro g _
      refine (p.group_loss i le_rfl g).trans ((loss_bound le_rfl _).trans ?_)
      rw [sub_zero]
      change (∑ w, p.piece i g w) ^ 2 ≤ _
      simpa only [card_univ] using (sq_sum_le_card_mul_sum_sq (s := univ) (f := p.piece i g))

lemma tail_unnorm {s : ℝ} (hs : 0 ≤ s)
    (hs' : ∀ t, p.heavy i t.2 = false → Mixer.center (p.load i t) ≤ s) :
    ∑ a, loss s (p.out i a) ≤ 4 * ∑ e, (i.w e : ℝ)^2 := by
  calc
    _ ≤ ∑ g, ((p.total i g - Mixer.center (p.load i g.1)) ^ 2 +
                 ∑ w, p.piece i g w ^ 2) := by
      rw [p.byGroup i hs]
      apply sum_le_sum
      intro g _
      cases h : p.heavy i g.1.2
      · exact le_add_of_le_of_nonneg
          ((p.group_loss i hs g).trans (loss_bound (hs' g.1 h) _)) (by positivity)
      · exact (p.group_loss_heavy i hs g h).trans (le_add_of_nonneg_left (sq_nonneg _))
    _ ≤ _ := by
      rw [sum_add_distrib, piece_energy, show (4 : ℝ) = 3 + 1 by norm_num, add_mul, one_mul]
      gcongr
      exact p.variance_bound i

lemma cutoff (cap : ℕ) (hc : 8 * p.S.d * factor p.S.d p.r ≤ cap)
    (t : p.Table) (h : p.heavy i t.2 = false) :
    Mixer.center (p.load i t) ≤ cap * p.X / (p.dst.a : ℝ) := by
  rw [center_eq, div_le_div_iff₀ (by positivity) (by exact_mod_cast p.dst.a_pos)]
  norm_cast
  rw [p.dst_a]
  calc
    _ = 8 * p.S.d * (p.N * p.mass i t) * Fintype.card p.Y := by ac_rfl
    _ ≤ 8 * p.S.d * (factor p.S.d p.r * p.X) * Fintype.card p.Y :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (p.light_mass i t h))
    _ ≤ _ := by
      rw [← Nat.mul_assoc _ _ p.X]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)

public theorem packed (cap : ℕ) (hc : 8 * p.S.d * factor p.S.d p.r ≤ cap)
    (η : ℝ) (hr : 32 ≤ η * p.R) :
    Packed cap 8 η i (p.layout i) := by
  intro _
  have ratio : (p.dst.a : ℝ) * p.R = 8 * p.S.a := by exact_mod_cast p.arc_ratio
  constructor
  · change p.dst.a * ∑ a, (p.out i a : ℝ)^2 ≤ _
    refine (mul_le_mul_of_nonneg_left (p.energy_unnorm i) (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc, ratio, mul_assoc]
    exact mul_le_mul_of_nonneg_left i.load (by norm_num)
  · let s : ℝ := cap * p.X / (p.dst.a : ℝ)
    change p.dst.a * ∑ a, loss s (p.out i a) ≤ _
    refine (mul_le_mul_of_nonneg_left (p.tail_unnorm i (by positivity)
      (p.cutoff i cap hc)) (Nat.cast_nonneg _)).trans ?_
    apply le_of_mul_le_mul_right _ (show 0 < (p.R : ℝ) by unfold R; positivity)
    rw [mul_right_comm (p.dst.a : ℝ), ratio, mul_right_comm η]
    calc
      _ = 32 * Energy p.S i.w := by unfold Energy; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left i.load (by norm_num : (0:ℝ) ≤ 32)).trans
        (mul_le_mul_of_nonneg_right hr (sq_nonneg _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Pack.Spec
