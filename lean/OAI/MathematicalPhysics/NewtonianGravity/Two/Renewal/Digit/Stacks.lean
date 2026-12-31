module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Primitives
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Est

@[expose] public section
noncomputable section

/-!
# The reversible circuit for masked swaps

Our geometry will implement a random access button operating on one
two-bit digit and a couple of global bits. Here we show this is adequate
for swapping any masked patterns (as required for `Live`).

We implement a pattern test with a clean-scratch conjunction: the
second bit of each digit is scratch space for saving a partial result.
Then we reverse this computation.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit

/-- Two global bits: carry and flag. -/
abbrev Rotor := Bool × Bool

/-- The fragment visible to a gate: one digit and the rotor. -/
abbrev Latch := Glyph × Rotor

namespace Circuit

open Function

abbrev State (W : Type) := (W → Glyph) × Rotor

variable {W : Type}

/-- Clean data bits with carry set; flag can be specified too. -/
def ready (m : W → Bool) (flag : Bool) : State W :=
  (fun i => (m i, false), true, flag)

abbrev Button (W : Type) := W × Equiv.Perm Latch

/-- A gate on one digit plus rotor, leaving all other digits alone. -/
def press (b : Button W) (s t : State W) : Prop :=
  b.2 (s.1 b.1, s.2) = (t.1 b.1, t.2) ∧ ∀ j, j ≠ b.1 → s.1 j = t.1 j

lemma reverse {i : W} {π : Equiv.Perm Latch} {s t : State W}
    (h : press (i, π) s t) : press (i, π.symm) t s :=
  ⟨π.symm_apply_eq.mpr h.1.symm, fun j e => (h.2 j e).symm⟩

private lemma cancel (a b : Bool) : (a ^^ b ^^ b) = a := by
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-! ## Pattern detector -/

private def copyCarry : Equiv.Perm Latch where
  toFun x := (x.1, x.2.1, x.2.2 ^^ x.2.1)
  invFun x := (x.1, x.2.1, x.2.2 ^^ x.2.1)
  left_inv _ := Prod.ext rfl (Prod.ext rfl (cancel ..))
  right_inv _ := Prod.ext rfl (Prod.ext rfl (cancel ..))

private def save (p : Bool → Bool) : Equiv.Perm Latch where
  toFun
    | ((x, y), c, f) => ((x, c), y ^^ (c && p x), f)
  invFun
    | ((x, c), d, f) => ((x, d ^^ (c && p x)), c, f)
  left_inv _ := Prod.ext (Prod.ext rfl (cancel ..)) rfl
  right_inv _ := Prod.ext rfl (Prod.ext (cancel ..) rfl)

/-- Toggle flag if all tests pass (when carried in). -/
lemma detector [Nonempty W] (p : W → Bool → Bool) (l : List W) (nd : l.Nodup) :
    ∃ gates : List (Button W), gates.length = 2*l.length + 1 ∧
      ∀ (m : W → Glyph) (c f : Bool), (∀ i ∈ l, (m i).2 = false) →
        Steps press gates (m, c, f)
          (m, c, f ^^ (c && l.all (fun i => p i (m i).1))) := by
  classical
  induction l with
  | nil =>
    refine ⟨[(Classical.ofNonempty, copyCarry)], rfl, fun m c f _ => ?_⟩
    rw [List.all_nil, Bool.and_true]
    exact Steps.single ⟨rfl, fun _ _ => rfl⟩
  | cons i l ih =>
    obtain ⟨ni, nl⟩ := List.nodup_cons.mp nd
    obtain ⟨gates, len, run⟩ := ih nl
    let π := save (p i)
    refine ⟨(i, π) :: (gates ++ [(i, π.symm)]), ?_, fun m c f h => ?_⟩
    · rw [List.length_cons, List.length_append, len]
      rfl
    · obtain ⟨hi, hl⟩ := List.forall_mem_cons.mp h
      let m' := update m i ((m i).1, c)
      let d := c && p i (m i).1
      have main (j : W) : (m' j).1 = (m j).1 := by
        by_cases e : j = i
        · simp only [m', e, update_self]
        · rw [show m' j = m j from update_of_ne e _ _]
      have first (flag) : press (i, π) (m, c, flag) (m', d, flag) := by
        refine ⟨?_, fun j e => (update_of_ne e _ _).symm⟩
        change (((m i).1, c), (m i).2 ^^ d, flag) = (m' i, d, flag)
        simp only [hi, Bool.false_xor, m', update_self]
      have fresh (j) (hj : j ∈ l) : (m' j).2 = false := by
        have e : j ≠ i := by rintro rfl; exact ni hj
        rw [show m' j = m j from update_of_ne e _ _, hl j hj]
      have mid := run m' d f fresh
      simp only [main] at mid
      rw [List.all_cons, ← Bool.and_assoc]
      exact Steps.cons (first f) (mid.append (Steps.single (reverse (first _))))

/-! ## Masked toggles -/

private def flip (bit : Bool) : Equiv.Perm Latch where
  toFun p := ((p.1.1 ^^ (p.2.2 && bit), p.1.2), p.2)
  invFun p := ((p.1.1 ^^ (p.2.2 && bit), p.1.2), p.2)
  left_inv _ := Prod.ext (Prod.ext (cancel ..) rfl) rfl
  right_inv _ := Prod.ext (Prod.ext (cancel ..) rfl) rfl

private lemma flips (mask : W → Bool) (l : List W) (nd : l.Nodup) (m n : W → Bool)
    (flag : Bool) (changeBit : ∀ i ∈ l, n i = (m i ^^ (flag && mask i)))
    (same : ∀ i ∉ l, m i = n i) :
    Steps press (l.map fun i => (i, flip (mask i))) (ready m flag) (ready n flag) := by
  classical
  induction l generalizing m with
  | nil =>
    rw [show m = n from funext fun i => same i List.not_mem_nil]
    exact Steps.nil _
  | cons i l ih =>
    obtain ⟨ni, nl⟩ := List.nodup_cons.mp nd
    obtain ⟨hi, hl⟩ := List.forall_mem_cons.mp changeBit
    let m' := update m i (n i)
    refine Steps.cons ?_ (ih nl m' ?_ ?_)
    · refine ⟨Prod.ext (Prod.ext ?_ rfl) rfl, fun j e => Prod.ext (update_of_ne e _ _).symm rfl⟩
      exact hi.symm.trans (update_self i (n i) m).symm
    · intro j hj
      have e : j ≠ i := by rintro rfl; exact ni hj
      rw [show m' j = m j from update_of_ne e _ _, hl j hj]
    · intro j hj
      by_cases e : j = i
      · subst j; exact update_self ..
      · exact (update_of_ne e _ _).trans (same j (mt List.mem_cons.mp (not_or.mpr ⟨e, hj⟩)))

/-- Flip any mask of data bits, controlled by flag. -/
lemma paint [Fintype W] (mask : W → Bool) :
    ∃ gates : List (Button W), gates.length = Nat.card W ∧
      ∀ (m n : W → Bool) flag, (∀ i, n i = (m i ^^ (flag && mask i))) →
        Steps press gates (ready m flag) (ready n flag) := by
  refine ⟨_, ?_, fun m n flag eq => flips mask Finset.univ.toList (Finset.nodup_toList _)
    m n flag (fun i _ => eq i) (fun i h => (h (Finset.mem_toList.mpr (Finset.mem_univ i))).elim)⟩
  rw [List.length_map, Finset.length_toList, Finset.card_univ, Nat.card_eq_fintype_card]

/-! ## Separated encodings and masked swaps -/

variable {X Y : Type} {code : X × Y → W → Bool}

/-- Each bit depends on one factor. -/
def Split (code : X × Y → W → Bool) : Prop :=
  ∀ i, (free ×ᵥ free) (fun p => code p i)

private lemma Split.flatten (s : Split code) (i) :
    (∃ g : X → Bool, ∀ x y, code (x, y) i = g x) ∨
    (∃ g : Y → Bool, ∀ x y, code (x, y) i = g y) := by
  rcases s i with ⟨g, _, h⟩ | ⟨g, _, h⟩
  · exact .inl ⟨g, fun x y => congrFun h (x, y)⟩
  · exact .inr ⟨g, fun x y => congrFun h (x, y)⟩

/-- Per-wire test to match value a on the first factor. -/
private lemma Split.test (s : Split code) (a : X) (i) :
    ∃ p : Bool → Bool, ∀ x y, p (code (x, y) i) = true ↔ code (x, y) i = code (a, y) i := by
  rcases s.flatten i with ⟨g, h⟩ | ⟨g, h⟩
  · exact ⟨fun b => b == g a, fun x y => by rw [beq_iff_eq, h a]⟩
  · exact ⟨fun _ => true, fun x y => iff_of_true rfl (by rw [h, h])⟩

/-- Per-wire mask bit to toggle one pattern to the other. -/
private lemma Split.toggle (s : Split code) (a b : X) (i) :
    ∃ m : Bool, ∀ y, code (b, y) i = (code (a, y) i ^^ m) := by
  rcases s.flatten i with ⟨g, h⟩ | ⟨g, h⟩
  · exact ⟨g a ^^ g b, fun y => by
      rw [h, h, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]⟩
  · exact ⟨false, fun y => by rw [h, h, Bool.xor_false]⟩

variable [DecidableEq X] [Nonempty W]

private lemma flag [Fintype W] (s : Split code) (hi : Injective code) (a : X) :
    ∃ gates : List (Button W), gates.length = 2*Nat.card W + 1 ∧
      ∀ x y f, Steps press gates (ready (code (x, y)) f)
        (ready (code (x, y)) (f ^^ decide (x = a))) := by
  choose p hp using s.test a
  obtain ⟨gates, len, h⟩ := detector p Finset.univ.toList (Finset.nodup_toList _)
  rw [Finset.length_toList, Finset.card_univ, ← Nat.card_eq_fintype_card] at len
  refine ⟨gates, len, fun x y f => ?_⟩
  have eq : Finset.univ.toList.all (fun i => p i (code (x, y) i)) = decide (x = a) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
    simp only [hp, Finset.mem_toList, Finset.mem_univ, forall_const]
    simp only [← funext_iff, hi.eq_iff, Prod.mk.injEq, and_true]

  rw [← eq, ← Bool.true_and (Finset.univ.toList.all _)]
  exact h _ _ _ (fun _ _ => rfl)

/-- Swap masked patterns with a short reversible circuit.
Expose `a` and `b` on the flag, flip the mask, then expose them
again to clear the flag. -/
theorem swap [Finite W] (s : Split code) (hi : Injective code) (a b : X) :
    ∃ gates : List (Button W), gates.length ≤ 9*Nat.card W + 4 ∧
      ∀ x y, Steps press gates (ready (code (x, y)) false)
        (ready (code (Equiv.swap a b x, y)) false) := by
  by_cases h : a = b
  · subst b
    rw [Equiv.swap_self]
    exact ⟨[], Nat.zero_le _, fun _ _ => Steps.nil _⟩
  let := Fintype.ofFinite W
  obtain ⟨l, ll, left⟩ := flag s hi a
  obtain ⟨r, lr, right⟩ := flag s hi b
  choose mask hm using s.toggle a b
  obtain ⟨p, lp, paint⟩ := paint mask
  let lit x := decide (x = a) ^^ decide (x = b)
  have both x y f : Steps press (l ++ r) (ready (code (x, y)) f)
      (ready (code (x, y)) (f ^^ lit x)) := by
    unfold lit
    rw [← Bool.xor_assoc]
    exact (left x y f).append (right ..)
  refine ⟨(l ++ r) ++ p ++ (l ++ r), ?_, fun x y => ?_⟩
  · simp only [List.length_append, ll, lr, lp]
    omega
  · have la : lit a = true := by simp [lit, h]
    have lb : lit b = true := by simp [lit, Ne.symm h]
    have eq : lit (Equiv.swap a b x) = lit x ∧
        ∀ i, code (Equiv.swap a b x, y) i = (code (x, y) i ^^ (lit x && mask i)) := by
      by_cases e : x = a
      · rw [e, Equiv.swap_apply_left, la, lb]
        exact ⟨rfl, fun i => by rw [Bool.true_and]; exact hm i y⟩
      by_cases g : x = b
      · rw [g, Equiv.swap_apply_right, lb, la]
        exact ⟨rfl, fun i => by rw [Bool.true_and, hm i y, cancel]⟩
      rw [Equiv.swap_apply_of_ne_of_ne e g, show lit x = false by simp [lit, e, g]]
      exact ⟨rfl, fun _ => by rw [Bool.false_and, Bool.xor_false]⟩
    have start := both x y false
    have finish := both (Equiv.swap a b x) y (lit x)
    rw [Bool.false_xor] at start
    rw [eq.1, Bool.xor_self] at finish
    exact (start.append (paint _ _ _ eq.2)).append finish

open Exec

variable {d : ℕ}

/-- What the geometry has to implement. -/
def Clickable (s : Stock d) (place : State W → Aut d) (cost : ℕ) : Prop :=
  ∀ g : Button W, ∃ ts : List s.Tok, ts.length ≤ cost ∧
    (∀ t ∈ ts, s.internal t) ∧
    ∀ u v, press g u v → s.sealed ts (place u) (place v)

/-- Lift circuit swaps to geometry. -/
theorem lower [Finite W] (split : Split code) (hi : Injective code)
    {s : Stock d} {place : State W → Aut d} {cost : ℕ}
    (moves : Clickable s place cost)
    (budget : (9*Nat.card W + 4) * cost ≤ resolution s.n)
    (a b : X) :
    ∃ ts : List s.Tok, ts.length ≤ resolution s.n ∧
      (∀ t ∈ ts, s.internal t) ∧
      ∀ x y, s.sealed ts (place (ready (code (x, y)) false))
        (place (ready (code (Equiv.swap a b x, y)) false)) := by
  choose script len clean run using moves
  obtain ⟨gates, hl, h⟩ := swap split hi a b
  refine ⟨gates.flatMap script,
    (length_flat_le len gates).trans ((Nat.mul_le_mul_right _ hl).trans budget), ?_, ?_⟩
  · intro t ht
    obtain ⟨g, _, h⟩ := List.mem_flatMap.mp ht
    exact clean g t h
  · exact fun x y => (h x y).flatMap (fun hv => run _ _ _ hv)

end Circuit

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit

/-! # Geometry of the two stacks -/

open ContinuousLinearMap renaming map_sub → clm_sub, map_add → clm_add, map_smul → clm_smul

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit

open Exec

open Function Metric Set

variable {d : ℕ}

/-- The two sides q (false) and p (true). -/
def side : Bool → PC d →L[ℝ] Rn d
  | false => .fst ..
  | true => .snd ..

lemma side_ext {x y : PC d} (h : ∀ r, side r x = side r y) : x = y :=
  Prod.ext (h false) (h true)

lemma side_ext' (r : Bool) {x y : PC d}
    (h : side r x = side r y) (h' : side (!r) x = side (!r) y) : x = y := by
  cases r
  · exact Prod.ext h h'
  · exact Prod.ext h' h

lemma norm_side_le (r) (x : PC d) : ‖side r x‖ ≤ ‖x‖ := by
  cases r
  · exact norm_fst_le x
  · exact norm_snd_le x

lemma norm_sides (r) (x : PC d) :
    ‖x‖ = max ‖side r x‖ ‖side (!r) x‖ := by
  cases r
  · rfl
  · exact max_comm ..

def sides (x : Bool → Rn d) : PC d := (x false, x true)

lemma side_sides (r) (x : Bool → Rn d) : side r (sides x) = x r := by cases r <;> rfl

lemma sides_dyad {x : Bool → Rn d} (h : ∀ r i, IsDyad (x r i)) : DyadPoint (sides x) :=
  ⟨h false, h true⟩

/-- The fractional scale after n digits. -/
def unit (n : ℕ) : ℝ := ((16 : ℝ) ^ n)⁻¹

lemma unit_pos (n) : 0 < unit n := inv_pos.mpr (pow_pos (by est) _)

lemma unit_le (n) : unit n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by est))

lemma unit_zero : unit 0 = 1 := by rw [unit, pow_zero, inv_one]

lemma unit_add (m n) : unit (m+n) = unit m * unit n := by
  rw [unit, pow_add, mul_inv]
  rfl

lemma unit_succ (n) : unit (n+1) = unit n * 16⁻¹ := by
  rw [unit_add, show unit 1 = 16⁻¹ by rw [unit, pow_one]]

private lemma dyad_fourth : IsDyad 4⁻¹ := ⟨2, 1, by norm_num⟩
private lemma dyad_sixteenth : IsDyad 16⁻¹ := ⟨4, 1, by norm_num⟩

/-! ## Digit stacks -/

def number (g : Glyph) := g.1.toNat + 2 * g.2.toNat

variable [NeZero d]

/-- Digit 0 .. 3 on the first axis. -/
def mark (g : Glyph) : Rn d := Pi.single 0 (number g)

lemma mark_zero : mark (false, false) = (0 : Rn d) := by
  rw [mark, show number (false, false) = 0 from rfl, Nat.cast_zero, Pi.single_zero]

lemma norm_mark (g) : ‖(mark g : Rn d)‖ ≤ 3 := by
  rw [mark, Pi.norm_single, Real.norm_eq_abs, Nat.abs_cast]
  have h : ∀ g, number g ≤ 3 := by decide
  exact_mod_cast h g

lemma dyad_mark (g) (i : Fin d) : IsDyad (mark g i) := by
  rw [mark, Pi.single_apply]
  split
  · exact .natCast _
  · exact .zero

lemma mark_sep {g g'} (h : g ≠ g') : 1 ≤ ‖(mark g : Rn d) - mark g'‖ := by
  rw [mark, mark, ← Pi.single_sub, Pi.norm_single, Real.norm_eq_abs]
  have sep : ∀ g g', g ≠ g' → 1 ≤ |(number g : ℤ) - number g'| := by decide
  exact_mod_cast sep g g' h

/-- Prepend the digits of a stack. -/
def stack : List Glyph → Rn d → Rn d
  | [], u => u
  | g :: l, u => (16:ℝ)⁻¹ • (mark g + stack l u)

def value (l : List Glyph) : Rn d := stack l 0

lemma stack_empty (u : Rn d) : stack [] u = u := rfl

lemma value_empty : value [] = (0 : Rn d) := rfl

lemma stack_cons (g l) (u : Rn d) :
    stack (g :: l) u = (16:ℝ)⁻¹ • (mark g + stack l u) := rfl

lemma value_cons (g l) :
    (value (g :: l) : Rn d) = (16:ℝ)⁻¹ • (mark g + value l) := rfl

lemma stack_eq (l) (u : Rn d) :
    stack l u = value l + unit l.length • u := by
  induction l with
  | nil => rw [stack_empty, value_empty, zero_add, List.length_nil, unit_zero, one_smul]
  | cons g l ih =>
    rw [stack_cons, ih, value_cons, List.length_cons, unit_succ]
    vector

lemma value_append (l l') :
    (value (l ++ l') : Rn d) = value l + unit l.length • value l' := by
  rw [← stack_eq]
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append, value_cons, ih, stack_cons]

lemma dyad_value (l) (i : Fin d) : IsDyad (value l i) := by
  induction l with
  | nil => exact .zero
  | cons _ _ ih => exact dyad_sixteenth.mul ((dyad_mark _ i).add ih)

lemma norm_stack_lt (l) {u : Rn d} (hu : ‖u‖ < 1/4) : ‖stack l u‖ < 1/4 := by
  induction l with
  | nil => exact hu
  | cons g l ih =>
    rw [stack_cons]
    est [norm_mark (d := d) g, ih]

lemma norm_value_lt (l) : ‖(value l : Rn d)‖ < 1/4 :=
  norm_stack_lt l (by rw [norm_zero]; est)

lemma stack_unique {l l' : List Glyph} (hlen : l.length = l'.length)
    {u u' : Rn d} (hu : ‖u‖ < 1/4) (hu' : ‖u'‖ < 1/4)
    (e : stack l u = stack l' u') : l = l' := by
  induction l generalizing l' with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons g l ih =>
    cases l' with
    | nil => exact (Nat.succ_ne_zero _ hlen).elim
    | cons g' l' =>
      rw [stack_cons, stack_cons] at e
      have h := smul_right_injective _ (by est : (16:ℝ)⁻¹ ≠ 0) e
      obtain rfl : g = g' := by
        by_contra hn
        have hs := mark_sep (d := d) hn
        rw [show (mark g : Rn d) - mark g' = stack l' u' - stack l u by vector [h]] at hs
        est [norm_stack_lt l hu, norm_stack_lt l' hu', hs]
      rw [ih (Nat.succ.inj hlen) (add_left_cancel h)]

/-! ## Windows -/

abbrev Tape := Bool → List Glyph

def center (t : Tape) : PC d := sides fun r => value (t r)

lemma side_center (r) (t : Tape) : side r (center t : PC d) = value (t r) :=
  side_sides ..

lemma dyad_center (t : Tape) : DyadPoint (center t : PC d) :=
  sides_dyad (fun _ => dyad_value _)

def pane (d : ℕ) : Set (PC d) := {z | ‖z‖ < 1/4}

def splice (t : Tape) : Aut d :=
  (stretch (unit (t false).length) (unit (t true).length)).trans
    (Equiv.addLeft (center t))

lemma side_splice (r t) (z : PC d) :
    side r (splice t z) = stack (t r) (side r z) := by
  rw [splice, Equiv.trans_apply, stretch_apply (unit_pos _).ne' (unit_pos _).ne',
    stack_eq]
  cases r <;> rfl

lemma splice_bound (t : Tape) : IsAffineBound 1 (splice (d := d) t) :=
  ((stretchBound (unit_pos _).ne' (unit_pos _).ne').trans (.addLeft _)).mono <| by
    rw [mul_one, abs_of_pos (unit_pos _), abs_of_pos (unit_pos _)]
    exact max_le (unit_le _) (unit_le _)

lemma splice_small (t : Tape) {z} (hz : z ∈ pane d) : ‖splice t z‖ < 1/4 := by
  have h r := norm_stack_lt (t r) ((norm_side_le r z).trans_lt hz)
  rw [norm_sides false, side_splice, side_splice]
  exact max_lt (h _) (h _)

def window (o : PC d) (t : Tape) : Aut d := (splice t).trans (Equiv.addLeft o)

lemma window_apply (o : PC d) (t) (z) : window o t z = o + splice t z := rfl

lemma window_bound (o : PC d) (t) : IsAffineBound 1 (window o t) :=
  ((splice_bound t).trans (.addLeft o)).mono (one_mul _).le

lemma window_fits (o : PC d) (t) : MapsTo (window o t) (pane d) (ball o 1) := by
  intro z hz
  rw [mem_ball, dist_eq_norm, window_apply, add_sub_cancel_left]
  exact (splice_small t hz).trans (by est)

lemma window_unique {t t' : Tape} (hlen : ∀ r, (t r).length = (t' r).length)
    {o : PC d} {z z' : PC d} (hz : z ∈ pane d) (hz' : z' ∈ pane d)
    (e : window o t z = window o t' z') : t = t' := by
  rw [window_apply, window_apply] at e
  funext r
  have h := congrArg (side r) (add_left_cancel e)
  rw [side_splice, side_splice] at h
  exact stack_unique (hlen r) ((norm_side_le r z).trans_lt hz) ((norm_side_le r z').trans_lt hz') h

/-! ## Layout -/

def bead (r : Bool) (g : Glyph) : PC d :=
  sides fun s => if s = r then (4:ℝ)⁻¹ • mark g else 0

lemma bead_here (r g) : side r (bead r g : PC d) = (4:ℝ)⁻¹ • mark g := by
  rw [bead, side_sides, ite_eq_left rfl]

lemma bead_there (r g) : side (!r) (bead r g : PC d) = 0 := by
  rw [bead, side_sides, ite_eq_right]
  cases r <;> decide

open Classical in
def lamp {p : Problem d} (z : Zone p) : Zone p → Bool :=
  fun i => decide (z = i)

omit [NeZero d] in
lemma lamp_injective {p : Problem d} : Injective (lamp (p := p)) := by
  intro z y e
  have h := congrFun e y
  simpa [lamp] using h

/-- Key holds the rotor and the zone lamps; a clean spot just lights
the lamp for that zone. -/
def rack (p : Problem d) : Stand p where
  Key := Circuit.State (Zone p)
  spot :=
    ⟨fun z => Circuit.ready (lamp z) false,
     fun _ _ h => lamp_injective
       (congrArg (fun x : Circuit.State (Zone p) => fun i => (x.1 i).1) h)⟩
  bead := bead

lemma norm_bead (r g) : ‖(bead r g : PC d)‖ ≤ 3/4 := by
  rw [norm_sides r, bead_here, bead_there, norm_zero]
  est [norm_mark (d := d) g]

lemma rack_valid {p : Problem d} (hp : p.Valid) : (rack p).Valid where
  finite := by
    have := hp.finite.to_subtype
    exact inferInstanceAs (Finite (Circuit.State (Zone p)))
  dyad r g := by
    change DyadPoint (bead r g : PC d)
    rw [bead]
    apply sides_dyad
    intro s i
    split
    · exact dyad_fourth.mul (dyad_mark g i)
    · exact .zero
  bound := norm_bead
  sep r {g g'} h := by
    change _ ≤ dist (bead r g : PC d) (bead r g')
    rw [dist_eq_norm]
    refine le_trans ?_ (norm_side_le r _)
    rw [clm_sub, bead_here, bead_here, ← smul_sub, norm_smul, Real.norm_eq_abs]
    est [mark_sep (d := d) h]

/-- Add a prefix on one side. -/
def addStack (r : Bool) (l : List Glyph) (t : Tape) : Tape :=
  update t r (l ++ t r)

lemma addStack_here (r l t) : addStack r l t r = l ++ t r := update_self ..

lemma addStack_there (r l t) : addStack r l t (!r) = t (!r) :=
  update_of_ne (by cases r <;> decide) _ _

lemma addStack_nil (r t) : addStack r [] t = t :=
  update_eq_self ..

lemma addStack_append (r l l' t) :
    addStack r (l ++ l') t = addStack r l (addStack r l' t) := by
  simp only [addStack, update_self, update_idem, List.append_assoc]

lemma addStack_comm (r l l' t) :
    addStack (!r) l' (addStack r l t) = addStack r l (addStack (!r) l' t) := by
  have h : (!r) ≠ r := by cases r <;> decide
  rw [addStack, addStack_there]
  unfold addStack
  rw [update_of_ne h.symm]
  exact update_comm h.symm ..

/-! ## Loupe -/

private def half (r : Bool) (x : PC d) : PC d :=
  (factor r • x.1, (factor r)⁻¹ • x.2)

omit [NeZero d] in
private lemma half_here (r) (x : PC d) : side r (half r x) = (4:ℝ) • side r x := by
  cases r
  · rfl
  · exact congrArg (· • x.2) (inv_inv (4:ℝ))

omit [NeZero d] in
private lemma half_there (r) (x : PC d) :
    side (!r) (half r x) = (4:ℝ)⁻¹ • side (!r) x := by cases r <;> rfl

omit [NeZero d] in
private lemma half_inv (r) (x : PC d) : half (!r) (half r x) = x := by
  apply side_ext' (!r)
  · rw [half_here, half_there, smul_inv_smul₀ (by est)]
  · rw [half_there, Bool.not_not, half_here, inv_smul_smul₀ (by est)]

/-- Half diagonal magnification about hub explodes a leading
cell into buttons; all other cells and data carried uniformly. -/
private lemma focus (r g t) (z : PC d) :
    half r (splice (addStack r [g] t) z) =
      bead r g + (4:ℝ)⁻¹ • splice t z := by
  apply side_ext' r
  · rw [half_here, side_splice, addStack_here, List.singleton_append, stack_cons,
        clm_add, bead_here, clm_smul, side_splice]
    vector
  · rw [half_there, side_splice, addStack_there,
        clm_add, bead_there, zero_add, clm_smul, side_splice]

/-- Placement under the magnifier about a button center. -/
private def loupe (x : PC d) (t : Tape) : Aut d :=
  (splice t).trans (scaled x 4⁻¹)

private lemma loupe_apply (x : PC d) (t) (z) :
    loupe x t z = x + (4:ℝ)⁻¹ • splice t z :=
  scaled_apply x (by est) _

private lemma loupe_half (o : PC d) (r g t z) :
    loupe (o + bead r g) t z = o + half r (splice (addStack r [g] t) z) := by
  rw [loupe_apply, add_assoc, focus]

private lemma loupe_bound (x : PC d) (t) : IsAffineBound 1 (loupe x t) :=
  ((splice_bound t).trans (.scaled x (by est : (4:ℝ)⁻¹ ≠ 0))).mono (by est)

private lemma button (x : PC d) (t) :
    MapsTo (loupe x t) (pane d) (ball x (1/16)) := by
  intro z hz
  rw [mem_ball, dist_eq_norm, loupe_apply, add_sub_cancel_left]
  est [splice_small t hz]

private lemma loupe_fits (o : PC d) (r g t) :
    MapsTo (loupe (o + bead r g) t) (pane d) (ball o 1) := by
  intro z hz
  rw [mem_ball, dist_eq_norm, loupe_apply, add_assoc, add_sub_cancel_left]
  est [norm_bead (d := d) r g, splice_small t hz]

variable {s : Stock d} {A : ℕ} {o : PC d} {ts : List s.Tok}

/-- Motion paths on the pane, budgeted for a macro. -/
abbrev runAt (s : Stock d) (A : ℕ) := Steps (s.motion (pane d) (A + 1))

omit [NeZero d] in
lemma Stock.acts.place {F : PC d → PC d} (h : s.acts A ts o F)
    {f : Aut d} (ha : IsAffineBound 1 f) (hm : MapsTo f (pane d) (ball o 1)) :
    ∃ g : Aut d, (∀ z, g (o + z) = o + F z) ∧ runAt s A ts f (f.trans g) :=
  let ⟨g, e, p⟩ := h
  ⟨g, e, (p.motion_pre ha hm).motion_mono (by est)⟩

private lemma focus_in {r} (h : s.acts A ts o (half r)) (g t) :
    runAt s A ts
      (window o (addStack r [g] t))
      (loupe (o + bead r g) t) := by
  obtain ⟨f, e, p⟩ := h.place (window_bound o (addStack r [g] t)) (window_fits ..)
  have eq : (window o (addStack r [g] t)).trans f = loupe (o + bead r g) t :=
    Equiv.ext (fun z => by rw [Equiv.trans_apply, window_apply, e, loupe_half])
  rwa [eq] at p

private lemma focus_out {r} (h : s.acts A ts o (half (!r))) (g t) :
    runAt s A ts
      (loupe (o + bead r g) t)
      (window o (addStack r [g] t)) := by
  obtain ⟨f, e, p⟩ := h.place (loupe_bound _ _) (loupe_fits o r g t)
  have eq : (loupe (o + bead r g) t).trans f = window o (addStack r [g] t) :=
    Equiv.ext (fun z => by rw [Equiv.trans_apply, loupe_half, e, half_inv, window_apply])
  rwa [eq] at p

private lemma via {x y : PC d} {u : s.Tok}
    (h : s.fits (ball x (1/16)) u (.refl _) (Equiv.addRight (y - x))) (t) :
    runAt s A [u] (loupe x t) (loupe y t) := by
  refine Steps.single ⟨(loupe_bound x t).mono (by est), ?_⟩
  have eq : (loupe x t).trans (Equiv.addRight (y - x)) = loupe y t := by
    refine Equiv.ext fun z => ?_
    change loupe x t z + (y - x) = _
    rw [loupe_apply, loupe_apply]
    vector
  rw [← eq]
  exact (h.pre (button x t) :)

/-! ## Braid -/

variable {hub : (rack s.req).Key → PC d}

/-- Token constraints and budget. -/
structure Budgeted (s : Stock d) (hub : (rack s.req).Key → PC d)
    (q : Bool) (cost : ℕ) (ts : List s.Tok) : Prop where
  length : ts.length ≤ cost
  safe : ∀ t ∈ ts, s.safe q (hub (rack s.req).work) t

lemma Budgeted.nil {q} : Budgeted s hub q 0 [] := ⟨le_rfl, List.forall_mem_nil _⟩

lemma Budgeted.append {q i j us} (a : Budgeted s hub q i ts) (b : Budgeted s hub q j us) :
    Budgeted s hub q (i+j) (ts ++ us) :=
  ⟨List.length_append.trans_le (Nat.add_le_add a.length b.length),
    List.forall_mem_append.mpr ⟨a.safe, b.safe⟩⟩

lemma Budgeted.mono {q i j} (a : Budgeted s hub q i ts) (h : i ≤ j) : Budgeted s hub q j ts :=
  ⟨a.length.trans h, a.safe⟩

def braidCost (A : ℕ) := A + 1 + A

namespace Mounted

variable (h : Mounted s (rack s.req) A hub)
include h

lemma braid (q r r' : Bool) (π : Equiv.Perm ((rack s.req).Key × Glyph))
    (hq : q = true → π = .refl _) :
    ∃ ts, Budgeted s hub q (braidCost A) ts ∧
      ∀ k g k' g', (q = true → k = (rack s.req).white) → π (k, g) = (k', g') →
      ∀ t, runAt s A ts
        (window (hub k) (addStack r [g] t))
        (window (hub k') (addStack r' [g'] t)) := by
  obtain ⟨l, ll, sl, focus⟩ := h.diag q r
  obtain ⟨u, su, hop⟩ := h.hop q r r' π hq
  obtain ⟨v, lv, sv, widen⟩ := h.diag q (!r')
  refine ⟨l ++ [u] ++ v,
    (Budgeted.append (Budgeted.append ⟨ll, sl⟩
      ⟨le_rfl, fun _ hu => List.mem_singleton.mp hu ▸ su⟩) ⟨lv, sv⟩ :),
    fun k g k' g' hk e t => ?_⟩
  have hk' (b : q = true) : k' = (rack s.req).white := by
    rw [hq b] at e
    exact (congrArg Prod.fst e.symm).trans (hk b)
  have hs := hop (k, g) hk
  rw [e] at hs
  exact ((focus_in (focus k hk) g t).append (via hs t)).append
    (focus_out (widen k' hk') g' t)

/-! ## Burrow -/

/-- Pop the leading n digits by repeated braids, in fixed cost per digit. -/
lemma burrow (q r : Bool) (n : ℕ) :
    ∃ ts, Budgeted s hub q (n * braidCost A) ts ∧
      ∀ k, (q = true → k = (rack s.req).white) →
      ∀ l : List Glyph, l.length = n → ∀ t, runAt s A ts
        (window (hub k) (addStack r l t))
        (window (hub k) (addStack (!r) l.reverse t)) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    refine ⟨[], .nil, fun k _ l len t => ?_⟩
    rw [List.length_eq_zero_iff.mp len, List.reverse_nil, addStack_nil, addStack_nil]
    exact Steps.nil _
  | succ n ih =>
    obtain ⟨more, hm, dig⟩ := ih
    obtain ⟨one, ho, pop⟩ := h.braid q r (!r) (.refl _) (fun _ => rfl)
    rw [Nat.succ_mul, Nat.add_comm]
    refine ⟨one ++ more, ho.append hm, fun k hk l len t => ?_⟩
    cases l with
    | nil => cases len
    | cons g l =>
      have p := pop k g k g hk rfl (addStack r l t)
      rw [← addStack_append, addStack_comm] at p
      rw [List.reverse_cons, addStack_append]
      exact p.append (dig k hk l (Nat.succ.inj len) _)

lemma burrow_back (q r : Bool) (n : ℕ) :
    ∃ ts, Budgeted s hub q (n * braidCost A) ts ∧
      ∀ k, (q = true → k = (rack s.req).white) →
      ∀ l : List Glyph, l.length = n → ∀ t, runAt s A ts
        (window (hub k) (addStack (!r) l.reverse t))
        (window (hub k) (addStack r l t)) := by
  obtain ⟨ts, hs, dig⟩ := h.burrow q (!r) n
  refine ⟨ts, hs, fun k hk l len t => ?_⟩
  simpa only [Bool.not_not, List.reverse_reverse] using
    dig k hk l.reverse ((List.length_reverse ..).trans len) t

end Mounted

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit

open Exec

open Set Metric

variable {d : ℕ} {s : Stock d} {A : ℕ}

/-! ## Size parameters -/

def depth (C n : ℕ) := (3*C - 8) * n

def clickCost (A T : ℕ) := T * braidCost A + braidCost A + T * braidCost A

/-- Depth at which lanes are stored. -/
abbrev Stock.T (s : Stock d) := depth s.C s.n

/-- Depth used to zoom for stroke. -/
abbrev Stock.k (s : Stock d) := zoom s.C s.n

structure Large (s : Stock d) (A : ℕ) : Prop where
  valid : s.req.Valid
  C : 100000000 ≤ s.C
  lanes : s.lanes.w + 1 ≤ s.n
  lb : 16 + 8*s.n ≤ resolution s.n
  alphabet : Nat.card s.Tok + 2 ≤ resolution s.n
  ports : Nat.card s.cfg.Port ≤ resolution s.n
  radius : s.req.q.radius ≤ s.cfg.N
  bound : (A:ℝ) + 1 ≤ s.cfg.N
  budget : (9 * (Nat.card (Zone s.req) + 2*s.T) + 4) * clickCost A s.T ≤ resolution s.n

section
open Filter

private lemma budget_bound (A d₀ Z : ℕ) :
    ∀ᶠ n in atTop,
      (9 * (Z + 2*(d₀*n)) + 4) * clickCost A (d₀*n) ≤ resolution n := by
  filter_upwards [linear_bound (9*Z + 4) (9*2*d₀),
    linear_bound (braidCost A) (d₀ * braidCost A + d₀ * braidCost A)] with n h g
  rw [Nat.mul_add, ← Nat.mul_assoc 2, ← Nat.mul_assoc 9 (2*d₀),
      ← Nat.mul_assoc 9, Nat.add_right_comm, clickCost, Nat.add_comm _ (braidCost A),
      Nat.add_assoc (braidCost A), Nat.mul_right_comm d₀, ← Nat.add_mul]
  exact (Nat.mul_le_mul h g).trans_eq (mul_pow 4 4 n).symm

theorem large {C : ℕ} (hc : 100000000 ≤ C) {req : Problem d} (hp : req.Valid)
    (A : ℕ) (lanes : Lanes d) (Tok : Type) (radius : ℝ) :
    ∀ᶠ n in atTop, ∀ slot air,
      Large { n, C, req, lanes, Tok, radius, slot, air } A := by
  have h : Tendsto resolution atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have r := (tendsto_natCast_atTop_atTop (R := ℝ)).comp h
  filter_upwards [eventually_ge_atTop (lanes.w + 1), linear_bound 16 8,
    h.eventually (eventually_ge_atTop (Nat.card Tok + 2)),
    h.eventually (eventually_ge_atTop (Nat.card req.doors)),
    r.eventually (eventually_ge_atTop req.q.radius),
    r.eventually (eventually_ge_atTop ((A:ℝ) + 1)),
    budget_bound A (3*C-8) (Nat.card (Zone req))] with n hl lb ht hz hr ha hb slot air
  exact ⟨hp, hc, hl, lb.trans (Nat.pow_le_pow_left (by decide) _), ht, hz, hr, ha, hb⟩

end

namespace Large

variable (H : Large s A)
include H

lemma pos : 0 < s.n := (Nat.zero_lt_succ _).trans_le H.lanes

lemma n_le : s.n ≤ resolution s.n := by have := H.lb; omega

lemma high : 16 ≤ s.cfg.N := by
  have h : 16 ≤ resolution s.n := (Nat.le_add_right ..).trans H.lb
  unfold Config.N
  exact_mod_cast h

lemma one : 1 ≤ s.cfg.N := (by est : (1:ℝ) ≤ 16).trans H.high

lemma N : 0 < s.cfg.N := zero_lt_one.trans_le H.one

lemma radix_ge : 1 ≤ s.cfg.M := one_le_pow₀ H.one

lemma M : 0 < s.cfg.M := zero_lt_one.trans_le H.radix_ge

lemma ell_pos : 0 < s.cfg.ell := mul_pos (pow_pos H.N _) (inv_pos.mpr H.M)

lemma depth_pos : 0 < s.T :=
  Nat.mul_pos (by have := H.C; omega) H.pos

lemma click : clickCost A s.T ≤ resolution s.n :=
  (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)).trans H.budget

lemma band (i : s.cfg.Port) : i.val.band s.cfg.M false ⊆ s.cfg.room := by
  intro z hz
  have hbox := (H.valid.door _ i.prop).band_box H.radix_ge false hz
  have h : z ∈ closedBall 0 s.req.q.radius := H.valid.room ⟨_, i.prop, _, hbox⟩
  exact closedBall_subset_closedBall (H.radius.trans (le_self_pow₀ H.one (by decide))) h

omit H in
lemma unit_mul (s : Stock d) (j : ℕ) : unit (j*s.n) = (s.cfg.N ^ j)⁻¹ := by
  change ((16:ℝ) ^ _)⁻¹ = (((↑(16 ^ s.n : ℕ)):ℝ) ^ j)⁻¹
  rw [Nat.mul_comm j, pow_mul, Nat.cast_pow, Nat.cast_ofNat]

lemma unit_depth : unit s.T = s.cfg.N ^ 8 * s.cfg.M⁻¹ := by
  change unit ((3*s.C - 8)*s.n) = s.cfg.N ^ 8 * (s.cfg.N ^ (3*s.C))⁻¹
  rw [unit_mul, pow_sub₀ _ H.N.ne', mul_inv_rev, inv_inv]
  have := H.C; omega

lemma ell : s.cfg.ell = unit s.k ^ 3 := by
  change s.cfg.N ^ 24 * (s.cfg.N ^ (3*s.C))⁻¹ = unit ((s.C - 8)*s.n) ^ 3
  rw [unit_mul, inv_pow, ← pow_mul,
      show (s.C - 8)*3 = 3*s.C - 24 by omega, pow_sub₀ _ H.N.ne', mul_inv_rev, inv_inv]
  have := H.C; omega

end Large

/-! ## Digital states -/

open Circuit

namespace Stock

variable (s : Stock d)

abbrev Wire := Zone s.req ⊕ Bool × Fin s.T

abbrev State := Circuit.State s.Wire

def key (x : s.State) : Circuit.State (Zone s.req) :=
  (x.1 ∘ Sum.inl, x.2)

def tape (x : s.State) : Tape :=
  fun r => List.ofFn fun i => x.1 (.inr (r, i))

lemma tape_length (x : s.State) (r) : (s.tape x r).length = s.T :=
  List.length_ofFn

lemma state_ext {x y : s.State} (hk : s.key x = s.key y) (ht : s.tape x = s.tape y) :
    x = y := by
  refine Prod.ext (funext ?_) (congrArg Prod.snd hk :)
  rintro (i | ⟨r, j⟩)
  · exact congrFun (congrArg Prod.fst hk) i
  · exact congrFun (List.ofFn_injective (congrFun ht r)) j

variable [NeZero d]

/-- Placement of a digital state, in pane units. -/
def display (hub : (rack s.req).Key → PC d) (x : s.State) : Aut d :=
  window (hub (s.key x)) (s.tape x)

/-- Scale sealed data for the pane. -/
def feed : Aut d :=
  scaled 0 (s.cfg.N ^ 8)⁻¹

/-- Placement of a digital state, in data units. -/
def pose (hub : (rack s.req).Key → PC d) (x : s.State) : Aut d :=
  s.feed.trans (s.display hub x)

end Stock

namespace Large

variable (H : Large s A)
include H

lemma feed_apply (z) : s.feed z = (s.cfg.N ^ 8)⁻¹ • z := by
  rw [Stock.feed, scaled_apply _ (inv_ne_zero (pow_ne_zero _ H.N.ne')), zero_add]

lemma feed_fits : MapsTo s.feed s.cfg.room (pane d) := by
  intro z hz
  rw [H.feed_apply]
  have h : ‖z‖ ≤ s.cfg.N ^ 5 := mem_closedBall_zero_iff.mp hz
  change ‖_‖ < _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos H.N 8)),
      inv_mul_lt_iff₀ (pow_pos H.N 8), show 8 = 5 + 3 by rfl, pow_add, mul_assoc]
  refine h.trans_lt (lt_mul_of_one_lt_right (pow_pos H.N _) ?_)
  have h' : s.cfg.N ≤ s.cfg.N ^ 3 := le_self_pow₀ H.one (by decide)
  est [h', H.high]

lemma feed_size : IsAffineBound (s.cfg.N ^ 8)⁻¹ s.feed :=
  (.mono (.scaled _ (inv_ne_zero (pow_ne_zero _ H.N.ne')))
    (abs_of_pos (inv_pos.mpr (pow_pos H.N _))).le)

lemma feed_cost : (s.cfg.N ^ 8)⁻¹ * (A + 1 : ℝ) ≤ (s.cfg.N ^ 7)⁻¹ := by
  rw [inv_mul_le_iff₀ (pow_pos H.N 8), pow_succ' _ 7,
      mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ H.N.ne'), mul_one]
  exact H.bound

variable [NeZero d] {hub : (rack s.req).Key → PC d}

lemma sealed {ts} {x y} (p : runAt s A ts (s.display hub x) (s.display hub y)) :
    s.sealed ts (s.pose hub x) (s.pose hub y) :=
  (p.motion_pre H.feed_size H.feed_fits).motion_mono H.feed_cost

lemma tight (x) : Tight s.cfg.N (s.pose hub x) :=
  (H.feed_size.trans ((window_bound _ _).mono
    (le_add_of_nonneg_left (Nat.cast_nonneg A)))).mono H.feed_cost

lemma fits_pose (x) : MapsTo (s.pose hub x) s.cfg.room (ball (hub (s.key x)) 1) := by
  intro z hz
  rw [Stock.pose, Equiv.trans_apply, Stock.display]
  exact window_fits _ _ (H.feed_fits hz)

lemma idle (x) {t} (ht : s.idle (hub (s.key x)) t) :
    s.tight t (s.pose hub x) (s.pose hub x) :=
  ⟨H.tight x, (Stock.fits.pre ht (H.fits_pose x) :)⟩

lemma pose (x z) :
    s.pose hub x z = (hub (s.key x) + center (s.tape x)) + s.cfg.M⁻¹ • z := by
  rw [Stock.pose, Equiv.trans_apply, H.feed_apply, Stock.display, window_apply, add_assoc]
  refine congrArg _ (side_ext fun r => ?_)
  rw [side_splice, stack_eq, clm_add, side_center, s.tape_length,
      clm_smul, clm_smul, smul_smul, H.unit_depth, mul_right_comm,
      mul_inv_cancel₀ (pow_ne_zero _ H.N.ne'), one_mul]

lemma separate (h : Mounted s (rack s.req) A hub) :
    Pairwise (fun x y => Disjoint
      (s.pose hub x '' s.cfg.room) (s.pose hub y '' s.cfg.room)) := by
  intro x y ne
  apply disjoint_left.mpr
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
  have hk : s.key x = s.key y := by
    by_contra hk
    exact disjoint_left.mp (h.disjoint hk) (H.fits_pose x hu) (e ▸ H.fits_pose y hv)
  refine ne (s.state_ext hk (window_unique (fun r =>
    (s.tape_length _ r).trans (s.tape_length _ r).symm)
    (H.feed_fits hu) (H.feed_fits hv) (o := hub (s.key y)) ?_))
  simp only [Stock.pose, Equiv.trans_apply, Stock.display, hk] at e
  exact e.symm

end Large

/-! ## Button access -/

namespace Access

private lemma slit {n : ℕ} (i : Fin n) (x y : Fin n → Glyph)
    (h : ∀ j, j ≠ i → x j = y j) :
    ∃ l r, l.length = i.val ∧
      List.ofFn x = l ++ x i :: r ∧ List.ofFn y = l ++ y i :: r := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ (f := y)]
    cases i using Fin.cases with
    | zero =>
      have e : (fun j : Fin n => x j.succ) = (fun j => y j.succ) :=
        funext fun j => h _ (Fin.succ_ne_zero _)
      rw [e]
      exact ⟨[], _, rfl, rfl, rfl⟩
    | succ i =>
      obtain ⟨l, r, hl, ex, ey⟩ := ih i _ _ (fun j ne => h _ (Fin.succ_injective _ |>.ne ne))
      rw [ex, ey, h 0 (Ne.symm (Fin.succ_ne_zero _))]
      exact ⟨y 0 :: l, r, congrArg Nat.succ hl, rfl, rfl⟩

private def readCell (r : Bool) (i : Fin s.T) (x : s.State) :=
  x.1 (.inr (r, i))

private def Local (r : Bool) (i : Fin s.T)
    (π : Equiv.Perm (Circuit.State (Zone s.req) × Glyph))
    (x y : s.State) : Prop :=
  π (s.key x, readCell r i x) = (s.key y, readCell r i y) ∧
    ∀ a j, (a, j) ≠ (r, i) → readCell a j x = readCell a j y

private lemma transport {X Y : Type} (e : X ≃ Latch × Y) (p : Equiv.Perm Latch) :
    ∃ π : Equiv.Perm X,
      ∀ x y, p (e x).1 = (e y).1 → (e x).2 = (e y).2 → π x = y :=
  ⟨e.trans ((p.prodCongr (.refl _)).trans e.symm), fun _ _ ha hb =>
    e.symm_apply_eq.mpr (Prod.ext ha hb)⟩

/-- A circuit button can be implemented by a permutation on a key
together with one designated tape digit, leaving other digits alone. -/
private lemma localize (i₀ : Fin s.T) (b : Button s.Wire) :
    ∃ r i π, ∀ x y, press b x y → Local r i π x y := by
  rcases b with ⟨w, p⟩
  cases w with
  | inr ij =>
    obtain ⟨r, i⟩ := ij
    let e : Circuit.State (Zone s.req) × Glyph ≃ Latch × (Zone s.req → Glyph) :=
      ⟨fun v => ((v.2, v.1.2), v.1.1),
       fun w => ((w.2, w.1.2), w.1.1), fun _ => rfl, fun _ => rfl⟩
    obtain ⟨π, act⟩ := transport e p
    refine ⟨r, i, π, fun x y h => ⟨act _ _ h.1 ?_, ?_⟩⟩
    · exact funext fun j => h.2 (.inl j) (by simp)
    · exact fun _ _ ne => h.2 _ (fun eq => ne (Sum.inr.inj eq))
  | inl z =>
    classical
    let e : Circuit.State (Zone s.req) × Glyph ≃ Latch × _ :=
      (Equiv.prodAssoc _ _ _).trans <|
      ((Equiv.piSplitAt z (fun _ => Glyph)).prodCongr (.refl _)).trans <|
        Equiv.prodProdProdComm _ _ _ _
    obtain ⟨π, act⟩ := transport e p
    refine ⟨false, i₀, π, fun x y h => ?_⟩
    have same r i : readCell r i x = readCell r i y :=
      h.2 (.inr (r, i)) (by simp)
    refine ⟨act _ _ h.1 (Prod.ext ?_ (same false i₀)), fun _ _ _ => same _ _⟩
    exact funext fun j => h.2 (.inl j.val) (fun eq => j.prop (Sum.inl.inj eq))

private lemma cut {r i π} {x y : s.State} (h : Local r i π x y) :
    ∃ l t, l.length = i.val ∧
      s.tape x = addStack r l (addStack r [readCell r i x] t) ∧
      s.tape y = addStack r l (addStack r [readCell r i y] t) := by
  obtain ⟨l, rest, hl, ex, ey⟩ := slit i (readCell r · x) (readCell r · y)
    (fun j ne => h.2 _ _ (fun eq => ne (congrArg Prod.snd eq :)))
  refine ⟨l, Function.update (s.tape x) r rest, hl, ?_, ?_⟩
  · simp only [addStack, Function.update_self, Function.update_idem, List.singleton_append]
    change s.tape x r = _ at ex
    rw [← ex, Function.update_eq_self]
  · funext k
    simp only [addStack, Function.update_self, Function.update_idem, List.singleton_append]
    by_cases e : k = r
    · rw [e, Function.update_self]
      exact ey
    · rw [Function.update_of_ne e]
      exact (congrArg List.ofFn (funext fun j => h.2 k j
        (fun eq => e (congrArg Prod.fst eq :)))).symm

variable [NeZero d] {hub : (rack s.req).Key → PC d}

/-- Random access in a linear slot budget. -/
theorem click (H : Large s A) (h : Mounted s (rack s.req) A hub) :
    Clickable s (s.pose hub) (clickCost A s.T) := by
  intro b
  obtain ⟨r, i, π, horiz⟩ := localize ⟨0, H.depth_pos⟩ b
  obtain ⟨go, bg, send⟩ := h.burrow false r i.val
  obtain ⟨mid, bm, act⟩ := h.braid false r r π (by simp)
  obtain ⟨back, bb, recv⟩ := h.burrow_back false r i.val
  have bound : Budgeted s hub false (clickCost A s.T) (go ++ mid ++ back) :=
    let le := Nat.mul_le_mul_right (braidCost A) i.isLt.le
    ((bg.mono le).append bm).append (bb.mono le)
  refine ⟨_, bound.length, fun _ ht => (bound.safe _ ht).1, fun x y press => H.sealed ?_⟩
  have hh := horiz x y press
  obtain ⟨l, t, len, ex, ey⟩ := cut hh
  have move := act _ _ _ _ (by simp) hh.1 (addStack (!r) l.reverse t)
  rw [← addStack_comm, ← addStack_comm _ [readCell r i y]] at move
  rw [Stock.display, Stock.display, ex, ey]
  exact ((send _ (by simp) _ len _).append move).append (recv _ (by simp) _ len _)

end Access

variable [NeZero d] {hub : (rack s.req).Key → PC d}

/-- Masked transpositions. -/
theorem Mounted.swap (h : Mounted s (rack s.req) A hub) (H : Large s A)
    {X Y : Type} [DecidableEq X] {code : X × Y → s.Wire → Bool}
    (split : Split code) (hi : Function.Injective code)
    (a b : X) :
    ∃ ts : List s.Tok, ts.length ≤ resolution s.n ∧
      (∀ t ∈ ts, s.internal t) ∧
      ∀ x y, s.sealed ts (s.pose hub (ready (code (x, y)) false))
        (s.pose hub (ready (code (Equiv.swap a b x, y)) false)) := by
  have := H.valid.finite.to_subtype
  have : Nonempty s.Wire := ⟨.inl none⟩
  refine lower split hi (Access.click H h) ?_ a b
  rw [Stock.Wire, Nat.card_sum, Nat.card_prod, Nat.card_fin,
    show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card]; rfl]
  exact H.budget

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit
