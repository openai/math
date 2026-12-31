module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.RAM.Control

/-!
# The light-register toolbox

A light register value (`Light`) is available with space linear in an
implicit scale, hence with bit length also bounded on that scale. Such
values support arithmetic, iteration, and search.

We also give some operations on large values with more explicit costs;
these will be used for space-rate computations. Finally we give a stack
encoding and a lemma for small interpreters.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC.RAM

open Filter

universe u
variable {α : Type u} {E : Env α} {f g w : α → ℕ}

theorem Width.of_bound {len s : α → ℕ} {x}
    (hs : Le E s w)
    (hb : ∀ᶠ a in E.l, ∀ i ≤ len a, (x a i).size ≤ s a) :
    Width E len w x := by
  intro _ _ _ e _ hi
  exact (hs.lift e).mono (((e.tendsto.eventually hb).and hi).mono fun _ h => h.1 _ h.2)

theorem Le.smaller (h : Small E f) (hg : ∀ᶠ a in E.l, g a ≤ f a) : Small E g :=
  h.mono (hg.mono fun _ => Nat.size_le_size)

theorem Small.const (k : ℕ) : Small E (fun _ => k) := Thin.const _

theorem lightLoop (len : α → ℕ) (x y : α → ℕ → ℕ)
    (wx : Narrow E len x) (wy : Narrow E len y)
    (hx : Light E (fun a => x a 0)) (hy : Light E (fun a => y a 0))
    (go : ∀ {β : Type u} {F : Env β} {p}, Extends E F p → ∀ {i : β → ℕ},
      (∀ᶠ a in F.l, i a ≤ len (p a)) →
      Light F (fun a => x (p a) (i a)) →
      Light F (fun a => y (p a) (i a)) →
      Light F (fun a => flag (i a < len (p a))))
    (next : ∀ {β : Type u} {F : Env β} {p}, Extends E F p → ∀ {i : β → ℕ},
      (∀ᶠ a in F.l, i a < len (p a)) →
      Light F (fun a => x (p a) (i a)) →
      Light F (fun a => y (p a) (i a)) →
      Light F (fun a => x (p a) (i a+1)) ∧ Light F (fun a => y (p a) (i a+1))) :
    Light E (fun a => x a (len a)) ∧ Light E (fun a => y a (len a)) :=
  ⟨Can.loop _ _ _ wx wy hx hy go next,
   Can.loop _ _ _ wy wx hy hx (fun e _ h y x => go e h x y)
    (fun e _ h y x => (next e h x y).symm)⟩

/-! ### Bootstrapping increment and decrement -/

namespace Carry

/-- Increment (`b`) or decrement (`!b`). -/
def adjust (b : Bool) (x : ℕ) := if b then x+1 else x-1

def go (b : Bool) (x : ℕ) := x ≠ 0 ∧ x.testBit 0 = b

variable {b : Bool} {x : ℕ}

theorem carry (h : go b x) :
    adjust b x = 2 * adjust b (x/2) + (!b).toNat := by
  cases b <;> simp [adjust, go] at * <;> omega

theorem stop (h : ¬ go b x) :
    adjust b x = 2 * (x/2) + b.toNat := by
  cases b <;> simp [adjust, go] at * <;> omega

theorem size_adjust (b x) : (adjust b x).size ≤ x.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self x
  unfold adjust
  split <;> omega

theorem go_light (b) (h : Light E f) : Light E (fun a => flag (go b (f a))) := by
  have low : Light E (fun a => flag ((f a).testBit 0 = b)) := by
    cases b
    · exact h.low.isTrue.not.flag_congr (Eventually.of_forall fun _ => by simp)
    · exact h.low.isTrue
  apply (h.isZero.ite Can.zero low).congr
  refine Eventually.of_forall fun a => ?_
  dsimp only [go]
  split
  · rename_i he; exact (flag_false (fun h => h.1 he)).symm
  · rename_i he; rw [and_iff_right he]

def shift (x i : ℕ) := x / 2^i

theorem shift_zero (x) : shift x 0 = x := by simp [shift]

theorem shift_succ (x i) : shift x (i+1) = shift x i / 2 := by
  rw [shift, shift, pow_succ, Nat.div_div_eq_div_mul]

theorem size_shift (x i) : (shift x i).size ≤ x.size :=
  Nat.size_le_size (Nat.div_le_self ..)

theorem exists_stop (b x) :
    ∃ k ≤ Nat.size x, ∀ i ≤ k, go b (shift x i) ↔ i < k := by
  classical
  have h : ¬ go b (shift x x.size) :=
    fun hg => hg.1 (Nat.div_eq_of_lt (Nat.lt_size_self _))
  have he : ∃ i, ¬ go b (shift x i) := ⟨_, h⟩
  refine ⟨Nat.find he, Nat.find_min' he h, fun i hi => ⟨?_, ?_⟩⟩
  · exact fun hg => lt_of_le_of_ne hi (fun e => Nat.find_spec he (e ▸ hg))
  · exact fun hlt => of_not_not (Nat.find_min he hlt)

def mark : ℕ → ℕ
  | 0 => 0
  | i+1 => 2 * mark i + 1

theorem size_mark (i) : (mark i).size ≤ i := by
  induction i with
  | zero => exact le_of_eq Nat.size_zero
  | succ i ih => exact (size_push _ true).trans (Nat.succ_le_succ ih)

theorem mark_zero (i) : mark i = 0 ↔ i = 0 := by
  cases i <;> simp [mark]

theorem light (b) (h : Light E f) : Light E (fun a => adjust b (f a)) := by
  choose k kb hk using fun a => exists_stop b (f a)
  -- Propagate to the high bits, keeping a unary marker.
  have down : Light E (fun a => shift (f a) (k a)) ∧ Light E (fun a => mark (k a)) := by
    refine lightLoop k (fun a => shift (f a)) (fun _ => mark) ?_ ?_ ?_ Can.zero ?_ ?_
    · exact Width.of_bound h.small (Eventually.of_forall fun _ _ _ => size_shift ..)
    · exact Width.of_bound h.small (Eventually.of_forall fun _ _ hi =>
        (size_mark _).trans (hi.trans (kb _)))
    · simp only [shift_zero]; exact h
    · intro _ _ _ _ _ hi hx _
      exact (go_light b hx).flag_congr (hi.mono fun _ => hk _ _)
    · intro _ _ _ _ _ _ hx hy
      simp only [shift_succ]
      exact ⟨hx.half, hy.push true⟩

  -- Reverse, emitting adjusted bits.
  let x a i := adjust b (shift (f a) (k a - i))
  let y a i := mark (k a - i)
  suffices Light E (fun a => x a (k a)) by simpa only [x, Nat.sub_self, shift_zero] using this
  refine (lightLoop k x y ?_ ?_ ?_ down.2 ?_ ?_).1
  · exact Width.of_bound (h.small.plus (Thin.const 1))
      (Eventually.of_forall fun _ _ _ => (size_adjust ..).trans (Nat.succ_le_succ (size_shift ..)))
  · exact Width.of_bound h.small (Eventually.of_forall fun _ _ _ =>
      (size_mark _).trans ((Nat.sub_le ..).trans (kb _)))
  · exact (down.1.half.push b).congr (Eventually.of_forall fun a =>
      (stop (mt (hk a _ le_rfl).mp (lt_irrefl _))).symm)
  · intro _ _ _ _ _ _ _ hy
    apply hy.isZero.not.flag_congr
    exact Eventually.of_forall fun _ => by simp [y, mark_zero, Nat.sub_eq_zero_iff_le]
  · intro _ _ p _ i hi hx hy
    have step : ∀ᶠ a in _, k (p a) - i a = k (p a) - (i a + 1) + 1 :=
      hi.mono fun _ _ => by omega
    constructor
    · apply (hx.push (!b)).congr
      refine (hi.and step).mono fun a ⟨hi, e⟩ => ?_
      dsimp only [x]
      rw [e, shift_succ]
      exact (carry ((hk _ _ (Nat.sub_le ..)).mpr (by omega))).symm
    · apply hy.half.congr
      refine step.mono fun _ e => ?_
      dsimp only [y]
      rw [e, mark]
      omega

end Carry

namespace Can

theorem inc (h : Light E f) : Light E (fun a => f a + 1) := Carry.light true h
theorem dec (h : Light E f) : Light E (fun a => f a - 1) := Carry.light false h

variable {b len : α → ℕ}

/-- Iteration with a light count. Step also gets the remaining count. -/
theorem countdown (x : α → ℕ → ℕ) (hl : Light E len) (wx : Width E len w x)
    (hx : Can E b (fun a => x a 0))
    (next : ∀ {β : Type u} {F : Env β} {p}, Extends E F p → ∀ {i : β → ℕ},
      (∀ᶠ a in F.l, i a < len (p a)) →
      Light F (fun a => len (p a) - i a) →
      Can F (fun a => w (p a)) (fun a => x (p a) (i a)) →
      Can F (fun a => b (p a)) (fun a => x (p a) (i a+1))) :
    Can E (fun a => w a + b a) (fun a => x a (len a)) := by
  refine Can.loop len x (fun a i => len a - i) wx ?_ hx hl.up ?_ ?_
  · exact Width.of_bound hl.small (Eventually.of_forall fun _ _ _ =>
      Nat.size_le_size (Nat.sub_le ..))
  · intro _ _ _ _ _ _ _ hy
    exact (hy.isZero.not.flag_congr (Eventually.of_forall fun _ => by omega)).up
  · intro _ _ _ e _ hi hx hy
    refine ⟨next e hi hy hx, ?_⟩
    simp only [← Nat.sub_sub]
    exact hy.dec.up

theorem add (hf : Light E f) (hg : Light E g) : Light E (fun a => f a + g a) := by
  refine countdown (w := fun _ => 0) (fun a i => f a + i) hg ?_ hf ?_
  · apply Width.of_bound ((hf.small.plus hg.small).plus (Thin.const 1))
    refine Eventually.of_forall fun _ _ hi => (size_add ..).trans
      (Nat.succ_le_succ (max_le (Nat.le_add_right ..)
        ((Nat.size_le_size hi).trans (Nat.le_add_left ..))))
  · exact fun _ _ _ _ hx => hx.inc

theorem sub (hf : Light E f) (hg : Light E g) : Light E (fun a => f a - g a) := by
  refine countdown (w := fun _ => 0) (fun a i => f a - i) hg ?_ hf ?_
  · exact Width.of_bound hf.small (Eventually.of_forall fun _ _ _ =>
      Nat.size_le_size (Nat.sub_le ..))
  · intro _ _ _ _ _ _ _ hx
    simp only [← Nat.sub_sub]
    exact hx.dec

theorem le (hf : Light E f) (hg : Light E g) : Light E (fun a => flag (f a ≤ g a)) :=
  (hf.sub hg).isZero.flag_congr (Eventually.of_forall fun _ => Nat.sub_eq_zero_iff_le)

theorem lt (hf : Light E f) (hg : Light E g) : Light E (fun a => flag (f a < g a)) :=
  (hg.le hf).not.flag_congr (Eventually.of_forall fun _ => not_le)

theorem eq (hf : Light E f) (hg : Light E g) : Light E (fun a => flag (f a = g a)) :=
  ((hf.sub hg).add (hg.sub hf)).isZero.flag_congr (Eventually.of_forall fun _ => by omega)

theorem min (hf : Light E f) (hg : Light E g) : Light E (fun a => min (f a) (g a)) :=
  (hf.le hg).ite hf hg

theorem iterate (x : α → ℕ → ℕ) (hl : Light E len) (wx : Narrow E len x)
    (hx : Light E (fun a => x a 0))
    (next : ∀ {β : Type u} {F : Env β} {p}, Extends E F p → ∀ {i : β → ℕ},
      Light F i → (∀ᶠ a in F.l, i a < len (p a)) →
      Light F (fun a => x (p a) (i a)) → Light F (fun a => x (p a) (i a+1))) :
    Light E (fun a => x a (len a)) := by
  refine countdown x hl wx hx ?_
  intro _ _ _ e _ hi hy
  exact next e (((hl.lift e).sub hy).congr (hi.mono fun _ h =>
    Nat.sub_sub_self h.le)) hi

theorem mul (hf : Light E f) (hg : Light E g) : Light E (fun a => f a * g a) := by
  refine iterate (fun a i => f a * i) hg ?_ ?_ ?_
  · exact Width.of_bound (hf.small.plus hg.small)
      (Eventually.of_forall fun _ _ hi => (size_mul ..).trans
        (Nat.add_le_add_left (Nat.size_le_size hi) _))
  · simp only [mul_zero]; exact zero
  · intro _ _ _ e _ _ _ hx
    simp only [Nat.mul_succ]
    exact hx.add (hf.lift e)

theorem twoPow (hf : Light E f) (hs : Thin E f) : Light E (fun a => 2 ^ f a) := by
  refine iterate (fun _ i => 2 ^ i) hf ?_ (const _) ?_
  · exact Width.of_bound (hs.plus (Thin.const 1))
      (Eventually.of_forall fun _ _ hi => Nat.size_pow.trans_le (Nat.succ_le_succ hi))
  · intro _ _ _ _ _ _ _ hx
    simp only [pow_succ]
    exact hx.mul (const 2)

/-- Search by incrementing, given size bound on the answer and the
ability to test whether we're there yet. -/
theorem search (sf : Small E f)
    (go : ∀ {β : Type u} {F : Env β} {p}, Extends E F p → ∀ {i : β → ℕ},
      Light F i → (∀ᶠ a in F.l, i a ≤ f (p a)) →
      Light F (fun a => flag (i a < f (p a)))) :
    Light E f := by
  have w : Narrow E f (fun _ i => i) :=
    Width.of_bound sf (Eventually.of_forall fun _ _ => Nat.size_le_size)
  exact Can.loop f _ _ w w (b := fun _ => 0) zero zero
    (fun e _ hi hx _ => go e hx hi)
    (fun _ _ _ hx _ => ⟨hx.inc, hx.inc⟩)

private theorem div_pos (hf : Light E f) (hg : Light E g)
    (hp : ∀ᶠ a in E.l, 0 < g a) : Light E (fun a => f a / g a) := by
  refine search (hf.small.smaller (Eventually.of_forall fun _ => Nat.div_le_self ..)) ?_
  intro _ _ _ e _ hi _
  apply ((hi.inc.mul (hg.lift e)).le (hf.lift e)).flag_congr
  exact (e.tendsto.eventually hp).mono fun _ hp => (Nat.le_div_iff_mul_le hp).symm

theorem div (hf : Light E f) (hg : Light E g) : Light E (fun a => f a / g a) := by
  apply hg.branch
  · exact zero.congr (E.mem_on.mono fun a ha => by
      change g a = 0 at ha
      simp [ha])
  · exact div_pos (hf.on _) (hg.on _) (E.mem_on.mono fun _ => Nat.pos_of_ne_zero)

theorem mod (hf : Light E f) (hg : Light E g) : Light E (fun a => f a % g a) := by
  simp only [Nat.mod_eq_sub_mul_div]
  exact hf.sub (hg.mul (hf.div hg))

theorem bitLength (hf : Light E f) : Light E (fun a => (f a).size) := by
  apply search (hf.small.smaller (Eventually.of_forall fun _ => size_le_self _))
  intro _ _ _ e i hi hle
  exact ((hi.twoPow ((hf.lift e).small.mono hle)).le (hf.lift e)).flag_congr
    (Eventually.of_forall fun _ => Nat.lt_size.symm)

theorem cut (hf : Light E f) (hg : Light E g) :
    Light E (fun a => if f a < (g a).size then 2 ^ f a else 0) := by
  apply (hf.lt hg.bitLength).cases
  · exact ((hf.on _).twoPow ((hg.on _).small.mono
      (E.mem_on.mono fun _ => le_of_lt))).congr
      (E.mem_on.mono fun _ h => (ite_eq_left h).symm)
  · exact zero.congr (E.mem_on.mono fun _ h => (ite_eq_right h).symm)

theorem quick {q} (hq : Quick q) {k} (hf : Light E f) (hg : Light E g) (hk : Light E k) :
    Light E (fun a => q (f a) (g a) (k a)) := by
  induction hq with
  | n => exact hf
  | i => exact hg
  | j => exact hk
  | const => exact const _
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b
  | div _ _ a b => exact a.div b
  | size _ a => exact a.bitLength
  | cut _ _ a b => exact a.cut b

/-! ### Access to large registers -/

/-- One bit of a budgeted register, spending twice the budget. -/
theorem testBit (hf : Can E w f) (hg : Light E g) :
    Can E (fun a => w a + w a) (fun a => ((f a).testBit (g a)).toNat) := by
  have h : Can E (fun a => w a + w a) (fun a => Carry.shift (f a) (g a)) := by
    refine countdown (w := w) (b := w) (fun a => Carry.shift (f a)) hg ?_ ?_ ?_
    · exact Width.of_bound hf.size (Eventually.of_forall fun _ _ _ => Carry.size_shift ..)
    · simp only [Carry.shift_zero]; exact hf
    · intro _ _ _ _ _ _ _ hx
      simp only [Carry.shift_succ]
      exact hx.half
  simpa only [Carry.shift, Nat.testBit_div_two_pow, Nat.zero_add] using h.low

private theorem push_shift (x i : ℕ) :
    2 * Carry.shift x (i+1) + (x.testBit i).toNat = Carry.shift x i := by
  rw [Carry.shift_succ, Carry.shift, Nat.testBit_eq_decide_div_mod_eq]
  generalize x / 2^i = y
  by_cases h : y%2 = 1
  · rw [decide_eq_true h, Bool.toNat_true]; omega
  · rw [decide_eq_false h, Bool.toNat_false]; omega

/-- Assemble a register by computing its bits. Pay twice the register's
size budget plus the cost of one bit. -/
theorem word (sf : Le E (fun a => (f a).size) w)
    (hl : Light E len) (h : ∀ᶠ a in E.l, (f a).size ≤ len a)
    (read : ∀ {β : Type u} {F : Env β} {p}, Extends E F p → ∀ {i : β → ℕ},
      Light F i → Can F (fun a => b (p a)) (fun a => ((f (p a)).testBit (i a)).toNat)) :
    Can E (fun a => b a + w a + w a) f := by
  let x a j := Carry.shift (f a) (len a - j)
  suffices Can E (fun a => w a + (b a + w a)) (fun a => x a (len a)) by
    simpa only [x, Nat.sub_self, Carry.shift_zero, Nat.add_comm _ (_ + _)] using this
  refine countdown x hl (Width.of_bound sf (Eventually.of_forall fun _ _ _ =>
    Carry.size_shift ..)) ?_ ?_
  · exact zero.congr (h.mono fun _ h => (Nat.div_eq_of_lt (Nat.size_le.mp h)).symm)
  · intro _ _ p e i hi rem cur
    have hd := read e rem.dec
    refine ((cur.of_le (Le.of_le (Eventually.of_forall fun _ =>
      Nat.le_add_left ..))).pushBit
        (hd.of_le (Le.of_le (Eventually.of_forall fun _ => Nat.le_add_right ..)))).congr ?_
    refine hi.mono fun a h => ?_
    dsimp only [x]
    rw [show len (p a) - i a = len (p a) - (i a + 1) + 1 by omega, Nat.add_sub_cancel]
    exact push_shift ..

end Can

/-! ### Stack encoding

`cell x y` uses ≤ `2 * x.size + 1` new bits before the tail:
zeros (`x.size` times), then one, then `x`. (Low to high.) Thus
stacks occupy linear space in total payload plus number of cells.
-/

theorem tz_stop (n : ℕ) : ∃ i : ℕ, (i = n.size ∨ n.testBit i = true) :=
  ⟨_, .inl rfl⟩

def trailing (n : ℕ) : ℕ := Nat.find (tz_stop n)

theorem trailing_size (n) : trailing n ≤ n.size :=
  Nat.find_min' _ (.inl rfl)

theorem trailing_mul (i t : ℕ) : trailing (2^i * (2*t+1)) = i := by
  have hbit : (2^i * (2*t+1)).testBit i = true := by
    rw [Nat.testBit_two_pow_mul, decide_eq_true le_rfl, Bool.true_and, Nat.sub_self,
      Nat.testBit_zero]
    exact decide_eq_true (by omega)
  have hs : i < (2^i * (2*t+1)).size :=
    Nat.lt_size.mpr (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine Nat.le_antisymm (Nat.find_min' _ (.inr hbit)) (le_of_not_gt fun h => ?_)
  have htz := Nat.find_spec (tz_stop (2^i * (2*t+1)))
  rcases htz with he | hb
  · exact (h.trans hs).ne he
  · rw [Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq] at hb
    exact (not_le_of_gt h) hb.1

theorem lt_trailing {n i} (h : i ≤ trailing n) :
    i < trailing n ↔ ¬ (i = n.size ∨ n.testBit i = true) := by
  refine ⟨fun hi => Nat.find_min _ hi, fun hn => lt_of_le_of_ne h ?_⟩
  rintro rfl
  exact hn (Nat.find_spec (tz_stop n))

theorem Can.trailing (hf : Light E f) : Light E (fun a => RAM.trailing (f a)) := by
  refine search (hf.bitLength.small.smaller
    (Eventually.of_forall fun _ => trailing_size _)) ?_
  intro _ _ p e i hi hle
  have hx := hf.lift e
  apply ((hi.eq hx.bitLength).ite (Can.const 0) (hx.testBit hi).isTrue.not).congr
  refine hle.mono fun a h => ?_
  dsimp only
  rw [propext (lt_trailing h)]
  split
  · exact (flag_false (fun hn => hn (.inl ‹_›))).symm
  · rename_i he
    rw [or_iff_right he]

def marker (n : ℕ) := 2 ^ trailing n

theorem Can.marker (hf : Light E f) : Light E (fun a => RAM.marker (f a)) :=
  hf.trailing.twoPow (hf.small.mono (Eventually.of_forall fun _ => trailing_size _))

/-- Pack and project functions with strategically opaque implementations. -/
structure StackOps where
  cell : ℕ → ℕ → ℕ
  front : ℕ → ℕ
  rest : ℕ → ℕ
  cell_def : ∀ x y, cell x y = 2^x.size * (2 * (2^x.size * y + x) + 1)
  front_def : ∀ n, front n = (n / marker n / 2) % marker n
  rest_def : ∀ n, rest n = (n / marker n / 2) / marker n

opaque stackOps : StackOps := {
  cell x y := 2^x.size * (2 * (2^x.size * y + x) + 1)
  front n := (n / marker n / 2) % marker n
  rest n := (n / marker n / 2) / marker n
  cell_def _ _ := rfl
  front_def _ := rfl
  rest_def _ := rfl
}

def cell := stackOps.cell
def front := stackOps.front
def rest := stackOps.rest

theorem size_cell (x y) : (cell x y).size ≤ y.size + (2 * x.size + 1) := by
  rw [cell, stackOps.cell_def, Nat.size_le,
    show y.size + _ = x.size + ((x.size + y.size) + 1) by omega,
    pow_add, pow_succ', pow_add]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
  have h : 2^x.size * y + x < 2^x.size * 2^y.size :=
    lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_size_self x) _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (Nat.lt_size_self y))
  omega

theorem cell_ne (x y) : cell x y ≠ 0 := by
  rw [cell, stackOps.cell_def]
  exact (Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)).ne'

theorem front_cell (x y) : front (cell x y) = x := by
  rw [front, stackOps.front_def, cell, stackOps.cell_def, marker, trailing_mul,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
    Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt (by decide : 1 < 2),
    Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_size_self _)]

theorem rest_cell (x y) : rest (cell x y) = y := by
  rw [rest, stackOps.rest_def, cell, stackOps.cell_def, marker, trailing_mul,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
    Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt (by decide : 1 < 2),
    Nat.add_zero, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (Nat.lt_size_self _),
    Nat.add_zero]

theorem rest_le (n) : rest n ≤ n := by
  rw [rest, stackOps.rest_def]
  exact (Nat.div_le_self ..).trans ((Nat.div_le_self ..).trans (Nat.div_le_self ..))

namespace Can

theorem cell (hf : Light E f) (hg : Light E g) : Light E (fun a => RAM.cell (f a) (g a)) := by
  have q := hf.bitLength.twoPow hf.small
  simp only [RAM.cell, stackOps.cell_def]
  exact q.mul (((q.mul hg).add hf).push true)

theorem front (hf : Light E f) : Light E (fun a => RAM.front (f a)) := by
  simp only [RAM.front, stackOps.front_def]
  exact (hf.div hf.marker).half.mod hf.marker

theorem rest (hf : Light E f) : Light E (fun a => RAM.rest (f a)) := by
  simp only [RAM.rest, stackOps.rest_def]
  exact (hf.div hf.marker).half.div hf.marker

end Can

/-! ### Evaluation with a stack

A common use for a stack is as state of a small interpreter. We'll just see
a raw numerical transition map here, with 0 and 1 as halt states. `ok`
can describe any side conditions for correctness of evaluating the transition,
such as validity of the decoded state.
-/

inductive Trace (step : ℕ → ℕ) (ok : ℕ → Prop) (w : ℕ) : ℕ → ℕ → Prop
  | done {x} : x.size ≤ w → x < 2 → Trace step ok w x x
  | next {x z} : x.size ≤ w → 2 ≤ x → ok x → Trace step ok w (step x) z →
      Trace step ok w x z

theorem Trace.path {step ok w x z} (h : Trace step ok w x z) :
    z < 2 ∧ ∃ k, step^[k] x = z ∧ (∀ i ≤ k, (step^[i] x).size ≤ w) ∧
      (∀ i, i < k → 2 ≤ step^[i] x ∧ ok (step^[i] x)) := by
  induction h with
  | done hx hz =>
    refine ⟨hz, 0, rfl, ?_, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    rintro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact hx
  | next hx h2 h _ ih =>
    obtain ⟨hz, k, he, hb, hv⟩ := ih
    refine ⟨hz, k+1, (Function.iterate_succ_apply ..).trans he, ?_, ?_⟩
    · rintro (_|i) hi
      · exact hx
      rw [Function.iterate_succ_apply]
      exact hb _ (Nat.le_of_succ_le_succ hi)
    · rintro (_|i) hi
      · exact ⟨h2, h⟩
      rw [Function.iterate_succ_apply]
      exact hv _ (Nat.lt_of_succ_lt_succ hi)

theorem Can.trace {step : α → ℕ → ℕ} {ok : α → ℕ → Prop} (hf : Light E f)
    (hw : Thin E w)
    (ht : ∀ a, Trace (step a) (ok a) (w a) (f a) (g a))
    (next : ∀ {β : Type u} {F : Env β} {p}, Extends E F p →
      ∀ {x}, Light F x → (∀ᶠ a in F.l, ok (p a) (x a)) →
        Light F (fun a => step (p a) (x a))) :
    Light E g := by
  choose k he hb hv using fun a => (ht a).path.2
  let X a i := (step a)^[i] (f a)
  suffices Light E (fun a => X a (k a)) from this.congr (Eventually.of_forall he)
  refine Can.loop k X (fun _ _ => 0) (Width.of_bound hw (Eventually.of_forall hb))
    (fun _ _ _ _ _ _ => Small.const 0) hf Can.zero ?_ ?_
  · intro _ _ p _ i hi hx _
    apply ((const 2).le hx).flag_congr
    refine hi.mono fun a h => ?_
    rcases lt_or_eq_of_le h with hlt | heq
    · exact iff_of_true (hv (p a) _ hlt).1 hlt
    · rw [heq]
      apply iff_of_false _ (lt_irrefl _)
      unfold X; rw [he]
      exact not_le_of_gt (ht _).path.1
  · intro _ _ _ e _ hi hx _
    simp only [X, Function.iterate_succ_apply']
    exact ⟨next e hx (hi.mono fun _ h => (hv _ _ h).2), Can.zero⟩

end OAI.MathematicalPhysics.NewtonianGravity.NC.RAM
