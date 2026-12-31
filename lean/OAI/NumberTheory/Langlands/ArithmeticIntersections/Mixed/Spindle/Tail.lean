module

import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Box
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Source
public import OAI.NumberTheory.Langlands.Mor.SatMono
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Saturated slots at broad widths
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

open scoped Ac
open Arith

variable {R : Arith}

noncomputable section

def tailLift {A X Y : R.C} (i : Mor X Y) (f : Mor A Y) : Mor A X :=
  open Classical in if h : ∃ g, g ≫ₐ i = f then h.choose else 0

private theorem lift_eq {A X Y : R.C} {i : Mor X Y} {f : Mor A Y}
    (m : i.Monic) (h : f.range ≤ i.range) : tailLift i f ≫ₐ i = f := by
  have k := m.exists_lift f h
  rw [tailLift, dite_eq_left k]
  exact k.choose_spec

section
variable (s : Spindle R) (B C : Box 0.54)

@[instance_reducible]
def tail (w : ℝ) : R.Bundle :=
  Bundle.of ((s.X w).sat (s.box w B)).obj

def inTail (w : ℝ) : Mor (s.tail B w).obj (s.X w).obj :=
  ((s.X w).sat (s.box w B)).incl

def step (p : Nat.Primes) (u w : ℝ) : Mor (s.tail B w).obj (s.tail B u).obj :=
  tailLift (s.inTail B u) (s.inTail B w ≫ₐ s.radT p u w)

def up (w : ℝ) : Mor (s.tail C w).obj (s.tail B w).obj :=
  tailLift (s.inTail B w) (s.inTail C w)

end

end

variable {P : PrimePlaces R} {s : Spindle R} {r : ℝ}
  {B C D : Box 0.54} {p q : Nat.Primes} {u v w : ℝ}

theorem inTail_monic : (s.inTail B w).Monic := Sb.incl_monic _

theorem inTail_range : (s.inTail B w).range = (s.X w).sat (s.box w B) :=
  Sb.range_incl _

theorem fit (hle : C ≤ B) (hw : B.mass < w) : C.mass < w :=
  lt_of_le_of_lt (mul_le_mul hle.2 (sub_le_sub hle.1.2 hle.1.1) C.band.len_pos.le B.pos.le) hw

theorem width (hw : B.mass < w) : 0 ≤ w := (B.mass_pos.trans hw).le

namespace BoxValid

variable (h : s.BoxValid P r)
include h

theorem rat (hw : B.mass < w) : (s.X w).Rational (s.box w B) := by
  obtain ⟨d,hd⟩ := h.affine B
  rw [← Bundle.d_ne_bot, hd w hw]
  exact (EReal.bot_lt_coe _).ne'

theorem sat (hw : B.mass < w) : (s.inTail B w).SatMono :=
  ⟨inTail_monic, by rw [inTail_range]; exact (h.rat hw).isSat.2⟩

theorem rk (hw : B.mass < w) : R.rk (s.tail B w).obj = r * B.mass := by
  change R.rk ((s.X w).sat (s.box w B)).obj = _
  rw [← Bundle.rank_fiber, (h.rat hw).fiber_sat, h.box_rank hw]

theorem d_eq (hw : B.mass < w) :
    (s.X w).d (s.box w B) = R.deg (s.tail B w).obj :=
  (h.rat hw).d_eq

theorem tail_degree (B) : ∃ d, ∀ w, B.mass < w →
    R.deg (s.tail B w).obj = d - r * B.moment * w := by
  obtain ⟨d,hd⟩ := h.affine B
  exact ⟨d, fun w hw => EReal.coe_eq_coe_iff.mp ((h.d_eq hw).symm.trans (hd w hw))⟩

theorem up_in (hle : C ≤ B) (hw : B.mass < w) :
    s.up B C w ≫ₐ s.inTail B w = s.inTail C w :=
  lift_eq inTail_monic (by
    rw [inTail_range, inTail_range, (h.rat (fit hle hw)).sat_le_sat (h.rat hw)]
    exact h.box_mono hle hw (fit hle hw))

theorem up_sat (hle : C ≤ B) (hw : B.mass < w) : (s.up B C w).SatMono := by
  constructor
  · exact Mor.Monic.of_seq (g := s.inTail B w) (by rw [h.up_in hle hw]; exact inTail_monic)
  · have hi := R.isBundle_quot_pull (s.inTail B w) _ (h.sat (fit hle hw)).bundle
    rw [← h.up_in hle hw, Mor.range_seq, inTail_monic.pull_push] at hi
    exact hi

theorem box_radT (p) (B) (hu : 0 ≤ u) (le : u ≤ w) :
    ((s.X w).map (s.X u) (s.radT p u w)).push (s.box w B) = s.box u B :=
  h.box_push B (hop p hu le)

theorem step_in (p) (hu : B.mass < u) (le : u ≤ w) :
    s.step B p u w ≫ₐ s.inTail B u = s.inTail B w ≫ₐ s.radT p u w :=
  lift_eq inTail_monic (by
    rw [Mor.range_seq, inTail_range, inTail_range, (h.rat hu).le_sat_iff,
      Bundle.fiber_push (s.X w) (s.X u), (h.rat (hu.trans_le le)).fiber_sat,
      h.box_radT p B (width hu) le])

theorem step_id (p) (hu : B.mass < u) : s.step B p u u = aid _ := by
  rw [← (inTail_monic (s := s) (B := B) (w := u)).cancel, h.step_in p hu le_rfl,
    radT_self h.shaft p (width hu), Mor.seq_aid, Mor.aid_seq]

theorem step_tr (p) (hu : B.mass < u) (huv : u ≤ v) (hvw : v ≤ w) :
    s.step B p v w ≫ₐ s.step B p u v = s.step B p u w := by
  rw [← (inTail_monic (s := s) (B := B) (w := u)).cancel, Mor.seq_assoc, h.step_in p hu huv,
    ← Mor.seq_assoc, h.step_in p (hu.trans_le huv) hvw, Mor.seq_assoc,
    radT_trans h.shaft p (width hu) huv hvw, h.step_in p hu (huv.trans hvw)]

theorem step_sq (p q) {v'} (hu : B.mass < u) (huv : u ≤ v) (huv' : u ≤ v')
    (eq : v-u = w-v') :
    s.step B q v w ≫ₐ s.step B p u v = s.step B p v' w ≫ₐ s.step B q u v' := by
  have hv : v ≤ w := by linarith
  have hv' : v' ≤ w := by linarith
  rw [← (inTail_monic (s := s) (B := B) (w := u)).cancel, Mor.seq_assoc, h.step_in p hu huv,
    ← Mor.seq_assoc, h.step_in q (hu.trans_le huv) hv, Mor.seq_assoc,
    radT_comm h.shaft p q (width hu) huv huv' eq,
    Mor.seq_assoc, h.step_in q hu huv', ← Mor.seq_assoc _ _ (s.radT q u v'),
    ← h.step_in p (hu.trans_le huv') hv', Mor.seq_assoc]

theorem up_id (hw : B.mass < w) : s.up B B w = aid _ :=
  (inTail_monic (s := s) (B := B) (w := w)).cancel.mp (by
    rw [h.up_in le_rfl hw, Mor.aid_seq])

theorem up_tr (hc : C ≤ B) (hd : D ≤ C) (hw : B.mass < w) :
    s.up C D w ≫ₐ s.up B C w = s.up B D w :=
  (inTail_monic (s := s) (B := B) (w := w)).cancel.mp (by
    rw [Mor.seq_assoc, h.up_in hc hw, h.up_in hd (fit hc hw), h.up_in (hd.trans hc) hw])

theorem up_step (p) (hc : C ≤ B) (hu : B.mass < u) (le : u ≤ w) :
    s.up B C w ≫ₐ s.step B p u w = s.step C p u w ≫ₐ s.up B C u :=
  (inTail_monic (s := s) (B := B) (w := u)).cancel.mp (by
    rw [Mor.seq_assoc, h.step_in p hu le, ← Mor.seq_assoc,
      h.up_in hc (hu.trans_le le), Mor.seq_assoc, h.up_in hc hu, h.step_in p (fit hc hu) le])

theorem in_range (hw : B.mass < w) :
    ((s.tail B w).map (s.X w) (s.inTail B w)).range = s.box w B := by
  rw [← Bundle.fiber_range, inTail_range, (h.rat hw).fiber_sat]

theorem step_gen (p) (hu : B.mass < u) (le : u ≤ w) :
    (R.η.map (s.step B p u w)).IsIso := by
  have mi : ((s.tail B u).map (s.X u) (s.inTail B u)).Monic :=
    (Bundle.monic_map_iff ..).mpr inTail_monic
  have ep : ((s.tail B w).map (s.tail B u) (s.step B p u w)).Epic := by
    rw [Mor.epic_iff_range, ← top_le_iff, ← mi.push_le_push, Mor.push_top, h.in_range hu,
      ← Mor.range_seq, Bundle.map_seq_map, h.step_in p hu le, Bundle.map_seq _ (s.X w),
      Mor.range_seq, h.in_range (hu.trans_le le), h.box_radT p B (width hu) le]
  have e : (R.η.map (s.step B p u w)).Epic := by
    change (aid _ ≫ₐ R.η.map (s.step B p u w) ≫ₐ aid _).Epic at ep
    simpa using ep
  have k := (len_faithful R.G).epic_iff.mp e
  refine (len_faithful R.G).isIso_iff.mpr ⟨k.trans ?_, k⟩
  exact (h.rk hu).trans (h.rk (hu.trans_le le)).symm

end BoxValid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
