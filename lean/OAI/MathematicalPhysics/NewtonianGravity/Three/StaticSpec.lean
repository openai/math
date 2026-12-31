module

public import OAI.MathematicalPhysics.NewtonianGravity.Setting
public import OAI.MathematicalPhysics.NewtonianGravity.Three.MacroCore
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Tactic.Positivity

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD

abbrev Stacks (d : ℕ) := Axis d → ℕ

-- Opaque to avoid reducing large powers and numerals in unification.
opaque digitWidth : {w : ℕ // w = 16384} := ⟨_, rfl⟩

/-- Number of radix bits. Large to keep the redundancy costs small (2^14
instead of 2^20 in the manuscript). -/
def k : ℕ := digitWidth.1

/-- Bits of payload per symbol. -/
def b : ℕ := k - 6

lemma k_val : k = 16384 := digitWidth.2
lemma b_val : b = 16378 := by rw [b, k_val]

/-- Alphabet size. -/
def alphabet : ℕ := 2 ^ b

/-- Radix of the coordinates. -/
def radix : ℕ := 2 ^ k

/-- Low digit. -/
def top (s : ℕ) : ℕ := s % alphabet

/-- Strip low digit. -/
def tail (s : ℕ) : ℕ := s / alphabet

/-- Push digit. -/
def push (d s : ℕ) : ℕ := s * alphabet + d

/-- Stack truncated by popping `i` times. -/
def drop (i s : ℕ) : ℕ := s / alphabet ^ i

/-- Center of a stack (with cutoff at `n` symbols) in tablet units. -/
noncomputable def center : ℕ → ℕ → ℝ
| 0, _ => 0
| n + 1, s => ((top s : ℝ) + center n (tail s)) / radix

end OAI.MathematicalPhysics.NewtonianGravity.Three.CD

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

namespace Knobs

def tabBits (K : Knobs) (n : ℕ) := ⌈0.00001 * K.A * n⌉₊

def tablet (K : Knobs) (n : ℕ) : ℝ := (2 ^ K.tabBits n)⁻¹

end Knobs

namespace CD

variable {d : ℕ}

/-- Center after reversing the initial segment of length `n`. -/
def revCenter (n s : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (top (drop i s) : ℝ) / radix ^ (n - i)

/-- Number of readable digits at each axis. -/
abbrev Lens (d : ℕ) := Axis d → ℕ

/-- Size constraint on a tuple of stacks with described lengths. -/
def Fits (l : Lens d) (s : Stacks d) : Prop :=
  ∀ a, (s a).size ≤ b * l a

/-- Drain prescription. Per pair: no driver or one, `false` for q and `true` for p. -/
abbrev Drivers (d : ℕ) := Fin d → Option Bool

namespace Drivers

def selected (g : Drivers d) : Axis d → Bool
  | .inl i => g i == some false
  | .inr i => g i == some true

/-- Gain exponent on q: draining rescales offsets there by two to this
power. The p exponent is its negative. -/
def expo (g : Drivers d) (h : ℕ) (i : Fin d) : ℤ :=
  match g i with
  | none => 0
  | some false => k * h
  | some true => -(k * h)

end Drivers

variable (K : Knobs) (n : ℕ)

/-- Recommended offset width for stack height `h`. -/
def room (h : ℕ) : ℝ := K.tablet n / (8 * radix ^ h)

/-- Offset box for reading stacks. -/
def box (l : Lens d) : Set (Pairs d ℂ) :=
  {z | ∀ a, ‖z a‖ ≤ room K n (l a)}

/-- Centers of stack locations in working W units. -/
def anchors (l : Lens d) (s : Stacks d) : Pairs d ℝ :=
  fun a => K.tablet n * center (l a) (s a)

/-- Placement for the given stack lengths. -/
def place (l : Lens d) (s : Stacks d) : Lift d ℂ :=
  Lift.center (fun a => anchors K n l s a)

/-- Centers after draining all designated axes (initially same height on all axes). -/
def after (h : ℕ) (s : Stacks d) (g : Drivers d) : Pairs d ℝ :=
  fun a =>
    bif g.selected a then 0
    else bif g.selected a.swap then
      K.tablet n * (revCenter h (s a.swap) + center h (s a) / radix ^ h)
    else K.tablet n * center h (s a)

/-- Placement of original offsets, with gains, after draining designated axes. -/
def drained (h : ℕ) (s : Stacks d) (g : Drivers d) : Lift d ℂ :=
  Lift.center (fun a => (after K n h s g a : ℂ)) * CB.diag (g.expo h)

end CD
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Default static layout

Sections CC, CD, CK.3. In each of the first two pairs we pack one
mass and half of the yaw word, with the yaw in the tail of the
position stack. For terminal delivery the transfers can start
immediately, with no preparatory permutation.

For transmission through a raw call (§CD), we will use default
position and momentum stripes on *opposite* sides of the call.
We split each mass into three parts in order of significance:
a short seed and high and low blocks. The two stripes are as follows,
the leftmost field at the top. Each mass field starts with its most
significant bit (put at the low end of an alphabet symbol):

  q : low  | seed | yaw bits
  p : high | seed

This describes `stripe`; we will also pad, with whole zero digits on top.
The seed duplication is as in the manuscript; after the seed,
instead of alternating suffix bits, we give a whole batch to one
stripe, then a batch to the other. Knowing either stripe and a
prefix of the other gives the seed and at least as many more mass bits
as there are bits of each stack in the prefix (before padding),
until full recovery of the masses.

* `layout`: default stacks.
* `recover`: recover the setting from its header and default stacks.
* `room`: sufficient capacity for large size indices.
* `layout_p_stable`, `layout_q_stable`: effect of yaw changes.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CK

open Filter NC

variable {D : Dim}

/-! ### Widths -/

section
variable (k : Knobs) (n : ℕ)

def trim := ⌈(0.79 / (4 * CD.k) * k.A) * n⌉₊
def depth := 4 * trim k n
def capacity := CD.b * depth k n

lemma trim_bounds :
    0.79 / (4 * CD.k) * k.A * n ≤ trim k n ∧
      (trim k n : ℝ) ≤ 0.79 / (4 * CD.k) * k.A * n + 1 :=
  ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩

/-- Unit of reservation in digits (~0.001 depth). -/
def unitD := ⌈(0.001 / CD.k * k.A) * n⌉₊

/-- Unit of reservation in bits. -/
def unitB := CD.b * unitD k n

lemma unitD_bounds :
    0.001 / CD.k * k.A * n ≤ unitD k n ∧
      (unitD k n : ℝ) ≤ 0.001 / CD.k * k.A * n + 1 :=
  ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩

/-- Width conditions. -/
structure Room : Prop where
  mass : k.massBits n ≤ 1041 * unitB k n
  yaw : k.yawBits n ≤ 2 * (501 * unitB k n)
  fits : 783 * unitB k n ≤ capacity k n
  trim : CD.b * trim k n ≤ 281 * unitB k n

private lemma widths (a x t u m y : ℝ) (h : 3000000000 ≤ a * x)
    (ht : 0.79 / (4 * 16384) * a * x ≤ t)
    (ht' : t ≤ 0.79 / (4 * 16384) * a * x + 1)
    (hu : 0.001 / 16384 * a * x ≤ u)
    (hu' : u ≤ 0.001 / 16384 * a * x + 1)
    (hm : m < 1.04 * a * x + 1)
    (hy : y < a * x + 1) :
    m ≤ 1041 * (16378 * u) ∧ y ≤ 2 * (501 * (16378 * u)) ∧
    783 * (16378 * u) ≤ 16378 * (4 * t) ∧ 16378 * t ≤ 281 * (16378 * u) := by
  exact ⟨by est [h, hu, hm], by est [h, hu, hy],
    by est [h, hu', ht], by est [h, hu, ht']⟩

lemma room : ∀ᶠ n in atTop, Room k n := by
  filter_upwards [eventually_ge_atTop ⌈3000000000 / k.A⌉₊] with n hn
  have h := (div_le_iff₀' (by positivity : 0 < k.A)).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
  obtain ⟨t1, t2⟩ := trim_bounds k n
  obtain ⟨u1, u2⟩ := unitD_bounds k n
  rw [CD.k_val, Nat.cast_ofNat] at t1 t2 u1 u2
  obtain ⟨a, b, c, d⟩ := widths _ _ _ _ (k.massBits n) (k.yawBits n) h t1 t2 u1 u2
    (Nat.ceil_lt_add_one (by positivity)) (Nat.ceil_lt_add_one (by positivity))
  constructor <;> simp only [capacity, unitB, CD.b_val]
  · exact_mod_cast a
  · exact_mod_cast b
  · exact_mod_cast c
  · exact_mod_cast d

end

/-! ### Stripes -/

def massCol (s : Setting D) (a : Fin D.d) : ℕ :=
  if a.val = 0 then s.m0 else s.m1

def msb (width x j : ℕ) : Bool :=
  decide (j < width) && x.testBit (width - 1 - j)

def qWord (u width x y a : ℕ) :=
  bits (782 * u) fun i =>
    if i < 265 * u then msb width x (776 * u + i) -- low
    else if i < 281 * u then msb width x (i - 265 * u) -- seed
    else y.testBit (2 * (i - 281 * u) + a)

def pWord (u width x : ℕ) :=
  bits (776 * u) fun i =>
    if i < 760 * u then msb width x (16 * u + i) -- high
    else msb width x (i - 760 * u) -- seed

/-- Words in one stripe: q (`true`) or p (`false`). -/
def stripe (k : Knobs) (n : ℕ) (s : Setting D) (q : Bool) (a : Fin D.d) : ℕ :=
  if a.val < 2 then
    bif q then qWord (unitB k n) (k.massBits n) (massCol s a) s.yaw a.val
    else pWord (unitB k n) (k.massBits n) (massCol s a)
  else 0

lemma stripe_size (k : Knobs) (n : ℕ) (s : Setting D) (q) (a) :
    (stripe k n s q a).size ≤ 782 * unitB k n := by
  rw [stripe]
  split
  · cases q <;> dsimp only [Bool.cond_true, Bool.cond_false, qWord, pWord]
    · exact (size_bits ..).trans (Nat.mul_le_mul_right _ (by decide))
    · exact size_bits ..
  · simp

/-- Source for mass bit number `j` (numbering from MSB).
Use the seed from the near stripe, indicated by `here`. -/
def source (u : ℕ) (here : Bool) (j : ℕ) : Bool × ℕ :=
  if j < 16 * u then (here, (bif here then 265 * u else 760 * u) + j)
  else if j < 776 * u then (false, j - 16 * u)
  else (true, j - 776 * u)

/-- Recovery gain used in CD. -/
lemma source_lt {u : ℕ} {here} {j len : ℕ} (hj : j < 16 * u + len)
    (h : (source u here j).1 ≠ here) : (source u here j).2 < len := by
  unfold source at h ⊢
  split
  · rename_i h'
    exact (h (by rw [ite_eq_left h'])).elim
  split <;> dsimp <;> omega

private lemma readSource (u width x y a : ℕ) (here : Bool) (j : ℕ) (hj : j < 1041 * u) :
    (bif (source u here j).1 then qWord u width x y a else pWord u width x).testBit
      (source u here j).2 = msb width x j := by
  rw [source]
  split
  · cases here
    · simp only [Bool.cond_false, pWord, testBit_bits]
      rw [ite_eq_left (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
    · simp only [Bool.cond_true, qWord, testBit_bits]
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        Nat.add_sub_cancel_left]
  split
  · simp only [Bool.cond_false, pWord, testBit_bits]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.add_sub_of_le (by omega)]
  · simp only [Bool.cond_true, qWord, testBit_bits]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.add_sub_of_le (by omega)]

section
variable (k : Knobs) (n : ℕ)

/-- Decoder for one mass using the given seed stripe. -/
def getMass (w : Bool → ℕ) (here : Bool) : ℕ :=
  bits (k.massBits n) fun i =>
    let j := k.massBits n - 1 - i
    let p := source (unitB k n) here j
    (w p.1).testBit p.2

lemma getMass_size (w) (here) : (getMass k n w here).size ≤ k.massBits n := by
  rw [getMass]; exact size_bits ..

/-- Recovery also under partial availability of the opposite stripe. -/
lemma getMass_bit (hr : Room k n) (s : Setting D) (a : Fin D.d) (ha : a.val < 2)
    (w : Bool → ℕ) (here) (len : ℕ)
    (hw : ∀ q j, (q = here ∨ j < len) → (w q).testBit j = (stripe k n s q a).testBit j)
    (i : ℕ) (hi : i < k.massBits n) (hj : k.massBits n - 1 - i < 16 * unitB k n + len) :
    (getMass k n w here).testBit i = (massCol s a).testBit i := by
  rw [getMass, testBit_bits, ite_eq_left hi]
  dsimp only
  rw [hw _ _ (or_iff_not_imp_left.mpr (source_lt hj)), stripe, ite_eq_left ha]
  have h : k.massBits n - 1 - i < k.massBits n := by omega
  rw [readSource _ _ _ _ _ _ _ (lt_of_lt_of_le h hr.mass), msb, decide_eq_true h,
    Bool.true_and, Nat.sub_sub_self (by omega)]

lemma getMass_full (hr : Room k n) (s : Setting D) (hs : s.Fits k n)
    (a : Fin D.d) (ha : a.val < 2) (here) :
    getMass k n (fun q => stripe k n s q a) here = massCol s a := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rcases lt_or_ge i (k.massBits n) with hi | hi
  · exact getMass_bit k n hr s a ha _ here (k.massBits n) (fun _ _ _ => rfl) i hi (by omega)
  · rw [testBit_of_size_le ((getMass_size ..).trans hi)]
    have h : (massCol s a).size ≤ k.massBits n := by
      rw [massCol]
      split
      · exact hs.m0
      · exact hs.m1
    rw [testBit_of_size_le (h.trans hi)]

def axis0 (D : Dim) : Fin D.d := ⟨0, lt_of_lt_of_le (by decide) D.two_le⟩
def axis1 (D : Dim) : Fin D.d := ⟨1, D.two_le⟩

def yawLane (D : Dim) (i : ℕ) : Fin D.d :=
  ⟨i % 2, lt_of_lt_of_le (Nat.mod_lt _ (by decide)) D.two_le⟩

lemma getMass_stripe0 (hr : Room k n) (s : Setting D) (hs : s.Fits k n) (here) :
    getMass k n (fun q => stripe k n s q (axis0 D)) here = s.m0 := by
  rw [getMass_full k n hr s hs _ (show 0 < 2 from by decide)]
  rfl

lemma getMass_stripe1 (hr : Room k n) (s : Setting D) (hs : s.Fits k n) (here) :
    getMass k n (fun q => stripe k n s q (axis1 D)) here = s.m1 := by
  rw [getMass_full k n hr s hs _ (show 1 < 2 from by decide)]
  rfl

def unpack (h : Header D) (w : Bool → Fin D.d → ℕ) : Setting D where
  head := h
  m0 := getMass k n (fun q => w q (axis0 D)) true
  m1 := getMass k n (fun q => w q (axis1 D)) true
  yaw := bits (k.yawBits n) fun i => (w true (yawLane D i)).testBit (281 * unitB k n + i / 2)

lemma unpack_stripe (hr : Room k n) (s : Setting D) (hs : s.Fits k n) :
    unpack k n s.head (stripe k n s) = s := by
  refine Setting.ext rfl (getMass_stripe0 k n hr s hs true)
    (getMass_stripe1 k n hr s hs true) ?_
  dsimp only [unpack]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_bits]
  split
  · rename_i hi
    have hi' := lt_of_lt_of_le hi hr.yaw
    rw [stripe, ite_eq_left (show (yawLane D i).val < 2 from Nat.mod_lt _ (by decide)), Bool.cond_true,
      qWord, testBit_bits]
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left,
      show 2 * (i / 2) + (yawLane D i).val = i from Nat.div_add_mod i 2]
  · rename_i hi
    exact (testBit_of_size_le (hs.yaw.trans (le_of_not_gt hi))).symm

end

/-! ### Default stacks -/

section
variable (k : Knobs) (n : ℕ)

/-- Default layout. Uses a unit of leading zeros on position. -/
def layout (s : Setting D) : CD.Stacks D.d
  | .inl a => (2 ^ unitB k n * stripe k n s true a) % 2 ^ capacity k n
  | .inr a => stripe k n s false a % 2 ^ capacity k n

lemma layout_size (s : Setting D) (a : Axis D.d) :
    (layout k n s a).size ≤ capacity k n := by
  rw [Nat.size_le]
  cases a <;> rw [layout] <;> exact Nat.mod_lt _ (Nat.two_pow_pos _)

lemma layout_q (hr : Room k n) (s : Setting D) (a) :
    layout k n s (.inl a) = 2 ^ unitB k n * stripe k n s true a := by
  rw [layout]
  apply Nat.mod_eq_of_lt
  calc
    _ < 2 ^ unitB k n * 2 ^ (782 * unitB k n) :=
        Nat.mul_lt_mul_of_pos_left (Nat.size_le.mp (stripe_size ..)) (Nat.two_pow_pos _)
    _ = 2 ^ (783 * unitB k n) := by rw [← pow_add, Nat.succ_mul 782, Nat.add_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hr.fits

lemma layout_p (hr : Room k n) (s : Setting D) (a) :
    layout k n s (.inr a) = stripe k n s false a := by
  rw [layout]
  apply Nat.mod_eq_of_lt
  exact Nat.size_le.mp ((stripe_size ..).trans
    ((Nat.mul_le_mul_right _ (by decide : 782 ≤ 783)).trans hr.fits))

/-- Recover a setting from its header and default stacks. -/
def recover (h : Header D) (ss : CD.Stacks D.d) : Setting D :=
  unpack k n h fun q a => bif q then ss (.inl a) / 2 ^ unitB k n else ss (.inr a)

lemma recover_layout (hr : Room k n) (s : Setting D) (hs : s.Fits k n) :
    recover k n s.head (layout k n s) = s := by
  refine Eq.trans (congrArg (unpack k n s.head) ?_) (unpack_stripe k n hr s hs)
  funext q a
  cases q
  · exact layout_p k n hr s _
  · rw [Bool.cond_true, layout_q k n hr, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

lemma layout_p_stable (hr : Room k n) (s t : Setting D)
    (h0 : s.m0 = t.m0) (h1 : s.m1 = t.m1) (p : Fin D.d) :
    layout k n s (.inr p) = layout k n t (.inr p) := by
  rw [layout_p k n hr, layout_p k n hr]
  simp only [stripe, Bool.cond_false, massCol, h0, h1]

private lemma prefix_bits {x y b u : ℕ} (h : ∀ j < b * u, x.testBit j = y.testBit j) :
    x % (2 ^ b) ^ u = y % (2 ^ b) ^ u := by
  rw [← pow_mul]
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hj : j < b * u
  · rw [h _ hj]
  · rw [decide_eq_false hj]
    rfl

lemma layout_q_stable (hr : Room k n) (s t : Setting D)
    (h0 : s.m0 = t.m0) (h1 : s.m1 = t.m1) (p : Fin D.d) :
    layout k n s (.inl p) % CD.alphabet ^ trim k n =
    layout k n t (.inl p) % CD.alphabet ^ trim k n := by
  apply prefix_bits
  intro j hj
  rw [layout_q k n hr, layout_q k n hr,
    Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul]
  have h : j - unitB k n < 281 * unitB k n := (Nat.sub_le ..).trans_lt (hj.trans_le hr.trim)
  have e : (stripe k n s true p).testBit (j - unitB k n) =
      (stripe k n t true p).testBit (j - unitB k n) := by
    simp only [stripe, Bool.cond_true, massCol, h0, h1]
    split
    · rw [qWord, testBit_bits, qWord, testBit_bits, ite_eq_left h, ite_eq_left h]
    · rfl
  rw [e]

end
end OAI.MathematicalPhysics.NewtonianGravity.Three.CK

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD
open Macro CB NC Filter

variable {d : ℕ} {A : Alphabet d}

/-- The usual size discipline. -/
def Large {α : Type} (C : Ctx α) (n : α → ℕ) : Prop :=
  (∀ a, n a = C.n a) ∧ Tendsto n C.l atTop

/-- Active memory allowance in the query interface. -/
def cap (K : Knobs) (n : ℕ) := 2 * K.width n / 3

/-- Query memory with target bit zeroed. -/
def blank (target mem : ℕ) : ℕ :=
  Rev.toggle mem target (mem.testBit target)

/-- Format validity for a query. -/
structure ValidQ (K : Knobs) (n tgt : ℕ) (l : Lens d) (mem : ℕ) (s : Stacks d) :
    Prop where
  target : tgt < cap K n
  heights (a) : l a ≤ n
  memory : mem.size ≤ cap K n
  fits : Fits l s

def qLen (K : Knobs) (n : ℕ) := 2 ^ ⌈K.lo 32970 * n⌉₊
def drainLen (K : Knobs) (n : ℕ) := 2 ^ ⌈K.lo 32950 * n⌉₊

variable (E : Engine A) (K : Knobs)

/-- Static query compiler.

`returns` is a success predicate for the compiled bit algorithm. Usually
one has a family of valid query data, with the desired answer computable
at low rate from this data. Then `compile` provides a *single* program
with this predicate throughout (asymptotically). Preparing and using
a program are separate here so they can be done in different contexts.

The target bit of the input memory is blanked **only for the bit algorithm**.
The query itself toggles by the result, also when the target was initially set.
-/
structure Reader where
  query (n prog extra tgt : ℕ) (l : Lens d) : Plan d
  returns (n prog extra tgt : ℕ) (l : Lens d) (mem : ℕ) (s : Stacks d) (bit : Bool) : Prop
  length (n prog extra tgt l) : (query n prog extra tgt l).length = qLen K n
  index {α : Type} {C : Ctx α} {n p x t : α → ℕ} {l : α → Lens d}
      (large : Large C n) (hp : Runs .nc C p)
      (hx : Runs .nc C x) (ht : Runs .nc C t) (hl : Runs .nc C l) :
    Index .nc C (fun i => query (n i) (p i) (x i) (t i) (l i))
  compile {α : Type} {f : Filter α} {n x t : α → ℕ} {l : α → Lens d}
      {m : α → ℕ} {s : α → Stacks d} {bit : α → Bool}
      (hn : Tendsto n f atTop) (hx : IsPoly f n (fun i => (x i).size))
      (valid : ∀ᶠ i in f, ValidQ K (n i) (t i) (l i) (m i) (s i))
      (easy : ∀ C : Ctx α, C.n = n → C.l = f →
        Runs .nc C x → Runs .nc C t → Runs .nc C l →
        Runs .nc C (fun i => blank (t i) (m i)) → Runs .nc C s →
        Runs (.rate (K.lo 32995)) C bit) :
    ∃ p : ℕ, ∀ᶠ i in f, returns (n i) p (x i) (t i) (l i) (blank (t i) (m i)) (s i) (bit i)
  exec {α : Type} {C : Ctx α} {n p x t : α → ℕ} {l : α → Lens d}
      {m : α → ℕ} {s : α → Stacks d} {bit : α → Bool} {r r' : ℝ}
      (budget : r + K.lo 32900 ≤ r') (hr : 0 ≤ r)
      (large : Large C n) (hp : Runs .nc C p)
      (hx : Runs .nc C x) (ht : Runs .nc C t) (hl : Runs .nc C l)
      (hm : Runs (.rate r) C m) (hs : Runs (.rate r) C s)
      (ok : ∀ᶠ i in C.l, ValidQ K (n i) (t i) (l i) (m i) (s i) ∧
        returns (n i) (p i) (x i) (t i) (l i) (blank (t i) (m i)) (s i) (bit i)) :
    Exec (.rate r') C (fun i => E.fmt (K.width (n i)))
      (fun i => query (n i) (p i) (x i) (t i) (l i))
      (fun i => box K (n i) (l i))
      (fun i => ⟨m i, place K (n i) (l i) (s i)⟩)
      (fun i => ⟨Rev.toggle (m i) (t i) (bit i), place K (n i) (l i) (s i)⟩)

/-- Drain compiler. -/
structure Drainer where
  drain (n h : ℕ) (g : Drivers d) : Plan d
  length (n h g) : (drain n h g).length = drainLen K n
  index {α : Type} {C : Ctx α} {n h : α → ℕ} {g : α → Drivers d}
      (large : Large C n) (hh : Runs .nc C h) (hg : Runs .nc C g) :
    Index .nc C (fun i => drain (n i) (h i) (g i))
  exec {α : Type} {C : Ctx α} {n h : α → ℕ} {g : α → Drivers d}
      {m : α → ℕ} {s : α → Stacks d} {r r' : ℝ}
      (budget : r + K.lo 32850 ≤ r') (hr : 0 ≤ r)
      (large : Large C n) (hh : Runs .nc C h) (hg : Runs .nc C g)
      (hm : Runs (.rate r) C m) (hs : Runs (.rate r) C s)
      (ok : ∀ᶠ i in C.l, h i ≤ n i ∧ (m i).size ≤ K.width (n i) / 2 ∧
        Fits (fun _ => h i) (s i)) :
    Exec (.rate r') C (fun i => E.fmt (K.width (n i)))
      (fun i => drain (n i) (h i) (g i))
      (fun i => box K (n i) (fun _ => h i))
      (fun i => ⟨m i, place K (n i) (fun _ => h i) (s i)⟩)
      (fun i => ⟨m i, drained K (n i) (h i) (s i) (g i)⟩)

/-- Static subroutines. -/
def StaticSpec : Prop :=
  ∀ {d : ℕ} (_ : 2 ≤ d) {A : Alphabet d} (_ : A.bands = alphabet)
    (E : Engine A), E.Spec →
    ∀ᶠ K in hierarchy, Nonempty (Reader E K) ∧ Nonempty (Drainer E K)

end OAI.MathematicalPhysics.NewtonianGravity.Three.CD
