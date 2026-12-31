module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.GeoPermit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCkMarker
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Elementary beam and license lemmas

Bilateral gap estimates, endpoint transfer at the *same* cost, etc.
(Ch, Ck).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

public section

open scoped Ultra.Grow Ultra.UPar
open Ultra

/-! ## Gap -/

theorem axisErr_comm (k q : V 4) : axisErr k q = axisErr q k := by
  rw [axisErr, axisErr, norm_sub_rev, add_comm]

theorem axisErr_nonneg (k q : V 4) : 0 ≤ axisErr k q :=
  le_min (norm_nonneg _) (norm_nonneg _)

theorem axisErr_self (k : V 4) : axisErr k k = 0 := by
  rw [axisErr, sub_self, norm_zero, min_eq_left (norm_nonneg _)]

theorem axisErr_neg (k q : V 4) : axisErr k (-q) = axisErr k q := by
  rw [axisErr, axisErr, norm_neg, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg, min_comm]

theorem axisErr_neg_left (k q : V 4) : axisErr (-k) q = axisErr k q := by
  rw [axisErr_comm, axisErr_neg, axisErr_comm]

theorem axisErr_cases (k q : V 4) :
    axisErr k q = dirErr k q ∨ axisErr k q = dirErr k (-q) := by
  unfold dirErr
  rw [norm_neg, smul_neg, sub_neg_eq_add]
  exact min_choice _ _

theorem axisErr_triangle (k q r : V 4) :
    axisErr k r ≤ axisErr k q + axisErr q r := by
  have via (q r : V 4) : axisErr k r ≤ dirErr k q + dirErr q r :=
    (axisErr_le_dirErr k r).trans (norm_sub_le_norm_sub_add_norm_sub _ _ _)
  have near (q : V 4) : axisErr k r ≤ dirErr k q + axisErr q r := by
    rcases axisErr_cases q r with h | h
    · rw [h]; exact via q r
    · rw [h, ← axisErr_neg k]; exact via q (-r)
  rcases axisErr_cases k q with h | h
  · rw [h]; exact near q
  · rw [h, ← axisErr_neg_left q]; exact near (-q)

theorem dirErr_le_rel {k : V 4} (hk : k ≠ 0) (q : V 4) :
    dirErr k q ≤ 2 * ‖k - q‖ / ‖k‖ :=
  (le_div_iff₀ (norm_pos_iff.mpr hk)).mpr (dirErr_le k q)

namespace Beam
variable (a b c : Beam)

theorem neg_x : a.neg.x = a.x := rfl
theorem neg_k : a.neg.k = -a.k := rfl
theorem neg_freq : a.neg.freq = a.freq := norm_neg _
theorem neg_neg : a.neg.neg = a := Beam.ext rfl (_root_.neg_neg _)

theorem gap_comm : a.gap b = b.gap a := by
  rw [gap, gap, norm_sub_rev, axisErr_comm]

theorem gap_self : a.gap a = 0 := by
  rw [gap, sub_self, norm_zero, axisErr_self, add_zero]

theorem gap_neg : a.gap b.neg = a.gap b := by
  rw [gap, gap, neg_x, neg_k, axisErr_neg]

theorem gap_neg_left : a.neg.gap b = a.gap b := by
  rw [gap_comm, gap_neg, gap_comm]

theorem pos_le_gap : ‖a.x - b.x‖ ≤ a.gap b := le_add_of_nonneg_right (axisErr_nonneg ..)

theorem time_le_gap : |a.time - b.time| ≤ a.gap b :=
  (norm_le_pi_norm (a.x - b.x) 0).trans (a.pos_le_gap b)

theorem gap_nonneg : 0 ≤ a.gap b := (norm_nonneg _).trans (a.pos_le_gap b)

theorem gap_triangle : a.gap c ≤ a.gap b + b.gap c := by
  unfold gap
  rw [add_add_add_comm ‖a.x - b.x‖]
  exact add_le_add (norm_sub_le_norm_sub_add_norm_sub ..) (axisErr_triangle ..)

theorem gap_le_diff (h : a.k ≠ 0) :
    a.gap b ≤ 2 * a.diff b a.freq := by
  rw [diff, mul_add, ← mul_div_assoc]
  exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) one_le_two)
    ((axisErr_le_dirErr ..).trans (dirErr_le_rel h _))

end Beam

variable {B : Budget} {r : Hy ℝ} {b b' b'' : Hy Beam}

private theorem step (b b' b'' : Hy Beam) :
    b.gap b'' ≲ b.gap b' + b'.gap b'' :=
  Bound.of_le (.of_forall (Beam.gap_nonneg ..)) (.of_forall (Beam.gap_triangle ..))

theorem gap_trans (h : b.gap b' ≲[B] r) (h' : b'.gap b'' ≲[B] r) :
    b.gap b'' ≲[B] r := by
  ugrow [step b b' b'', h, h']

theorem gap_trans_strict (h : b.gap b' ≺[B] r) (h' : b'.gap b'' ≺[B] r) :
    b.gap b'' ≺[B] r := by
  ugrow [step b b' b'', h, h']

theorem time_bound_gap (b b' : Hy Beam) :
    b.time - b'.time ≲[B] b.gap b' :=
  B.of_bound (.of_abs_le (.of_forall ((Beam.time_le_gap ..).trans (le_abs_self _))))

/-! ## Licenses under endpoint perturbations -/

variable [Scale] {a c v : Hy ℝ}

theorem OnBeam.transfer (h : OnBeam a b b'') (g : b.gap b' ≲[sub] hh ^ a)
    (n : Ev (b'.k ≠ 0)) :
    OnBeam a b' b'' :=
  ⟨n, gap_trans (by simpa only [Beam.gap_comm] using g) h.2⟩

theorem OnBeam.of_le (h : OnBeam a b b') (ok : Scale.Ok) (e : Ev (c ≤ a)) :
    OnBeam c b b' :=
  ⟨h.1, h.2.trans (ok.rpow_le e)⟩

variable [Clock] [Drum]

theorem RayRel.nonzero (h : RayRel a b b') : Ev (b.k ≠ 0) ∧ Ev (b'.k ≠ 0) := by
  obtain ⟨_, _, _, -, -, h, g⟩ := h
  exact ⟨h.1, g.1⟩

theorem RayRel.transfer (h : RayRel a b b')
    {c c' : Hy Beam} (g : b.gap c ≲[sub] hh ^ a) (g' : b'.gap c' ≲[sub] hh ^ a)
    (n : Ev (c.k ≠ 0)) (n' : Ev (c'.k ≠ 0)) :
    RayRel a c c' := by
  obtain ⟨_, _, _, p, q, l, r⟩ := h
  exact ⟨_, _, _, p, q, l.transfer g n, r.transfer g' n'⟩

theorem RayRel.of_le (h : RayRel a b b') (ok : Scale.Ok) (e : Ev (c ≤ a)) :
    RayRel c b b' := by
  obtain ⟨_, _, _, p, q, l, r⟩ := h
  exact ⟨_, _, _, p, q.of_le ok e, l.of_le ok e, r.of_le ok e⟩

theorem Seen.nonzero (h : Seen b) : Ev (b.k ≠ 0) := by
  obtain ⟨_, _, _, -, h, -⟩ := h
  exact h.1

theorem Seen.transfer (h : Seen b) (g : b.gap b' ≲[sub] hh ^ (0.15 : ℝ))
    (n : Ev (b'.k ≠ 0)) :
    Seen b' := by
  obtain ⟨_, _, _, p, q, r⟩ := h
  exact ⟨_, _, _, p, q.transfer g n, r⟩

variable [Badges] [Ribbons] [Built]

theorem Fired.of_le {s t : Hy ℝ} {f : Hy Track}
    (h : Fired a v s t f) (ok : Scale.Ok) (e : Ev (c ≤ a)) :
    Fired c v s t f :=
  ⟨h.1, h.2.1.of_le ok e, h.2.2⟩

theorem Fire.nonzero (h : Fire a v b) : Ev (b.k ≠ 0) := by
  obtain ⟨_, _, _, -, h⟩ := h
  exact h.1

theorem Fire.transfer (h : Fire a v b) (g : b.gap b' ≲[sub] hh ^ a)
    (n : Ev (b'.k ≠ 0)) :
    Fire a v b' := by
  obtain ⟨_, _, _, p, q⟩ := h
  exact ⟨_, _, _, p, q.transfer g n⟩

theorem Fire.of_le (h : Fire a v b) (ok : Scale.Ok) (e : Ev (c ≤ a)) :
    Fire c v b := by
  obtain ⟨_, _, _, p, q⟩ := h
  exact ⟨_, _, _, p.of_le ok e, q.of_le ok e⟩

theorem Catch.nonzero (h : Catch a v b) : Ev (b.k ≠ 0) := by
  obtain ⟨_, _, _, -, h⟩ := h
  exact h.1

theorem Catch.transfer (h : Catch a v b) (g : b.gap b' ≲[sub] hh ^ a)
    (n : Ev (b'.k ≠ 0)) :
    Catch a v b' := by
  obtain ⟨_, _, _, p, q⟩ := h
  exact ⟨_, _, _, p, q.transfer g n⟩

theorem Catch.of_le (h : Catch a v b) (ok : Scale.Ok) (e : Ev (c ≤ a)) :
    Catch c v b := by
  obtain ⟨_, _, _, p, q⟩ := h
  exact ⟨_, _, _, p.of_le ok e, q.of_le ok e⟩

omit [Scale] in
theorem imprint_neg [UIdx] (b b' : Beam) :
    imprint b b'.neg ↔ imprint b b' := by
  simp only [imprint, Beam.neg_k, ne_eq, neg_eq_zero, Beam.neg_freq, Beam.gap_neg_left]

omit [Scale] in
theorem imprint_neg_left [UIdx] (b b' : Beam) :
    imprint b.neg b' ↔ imprint b b' := by
  simp only [imprint, Beam.time, Beam.neg_x, Beam.neg_k, ne_eq, neg_eq_zero, Beam.gap_neg_left]

/-! ## License prices -/

variable [BuiltOK]
open Param

theorem Fired.price {s t : Hy ℝ} {f : Hy Track}
    (h : Fired a v s t f) :
    Std YY v ∧ Ev (Param.a ≤ v ∧ v ≤ aG) := by
  obtain ⟨_, p, _, -, -, -, -, -, phit, -, he, -⟩ := h.2.2
  constructor
  · have sl : Std YY circuit.links :=
      BuiltOK.std_layout.map (fun l => l.links)
    have se : Std YY p.link :=
      (sl.map (fun s => (s : Set _))).of_mem_finite (.of_forall (Finset.finite_toSet _)) phit.1
    have sv : Std YY volts := by upar
    have sh : Std YY (layout.after volts p.link.src) := by ustd [se, sv, BuiltOK.std_layout]
    exact sh.congr he.right
  · have hl : Ev (Param.a ≤ aW ∧ aW ≤ aG) := by upar
    filter_upwards [he.right, BuiltOK.valid, hl] with i he h' hv
    rw [← he]
    have loc : volts.Valid := ⟨hv.1.trans hv.2, hv.2⟩
    exact ⟨(le_min le_rfl hv.1).trans (h'.le_after loc _),
      (layout.after_le loc _).trans (layout.before_le loc _)⟩

theorem Fire.price (h : Fire a v b) :
    Std YY v ∧ Ev (Param.a ≤ v ∧ v ≤ aG) := by
  obtain ⟨_, _, _, h, -⟩ := h
  exact h.price

theorem Catch.price (h : Catch a v b) :
    Std YY v ∧ Ev (Param.a ≤ v ∧ v ≤ aG) := by
  obtain ⟨_, _, _, h, -⟩ := h
  exact h.price

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
