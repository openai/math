module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Bits
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Divide and conquer, and natural arithmetic

* `Each.iter`: table version of `Runs.iter`.
* `Runs.fold`: aggregate with associative combine and controlled
  output-size growth.
* `Runs.sum_range`, `Runs.prod_range`: commutative monoid versions.
* Natural arithmetic: iterated sum and product, division via finite
  geometric approximation, binomial coefficients, evaluating Quick.

Avoiding any chicken-and-egg with variable-length lists: we don't yet
know how to assemble their codes (this will be an application of the
fold theorem). We temporarily use a table format with uniform slot
width. A table of polynomial size is interchangeable with random
access, so we can update a whole table at each iteration.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open Filter

universe u
variable {α : Type u} {β γ : Type*} {m : Mode}

variable {C : Ctx α} {len : α → ℕ}
variable [Encode β]

/-! ### Temporary tables -/

@[irreducible]
private def slots (l w : ℕ) (f : ℕ → β) : ℕ :=
  bits (l*w) fun j => (code (f (j/w))).testBit (j%w)

private theorem size_slots (l w : ℕ) (f : ℕ → β) :
    (slots l w f).size ≤ l*w := by
  rw [slots]
  exact size_bits ..

private theorem testBit_slots {l w : ℕ} (f : ℕ → β) {i j : ℕ}
    (hi : i < l) (hj : j < w) :
    (slots l w f).testBit (i*w+j) = (code (f i)).testBit j := by
  have h : i*w+j < l*w :=
    (Nat.add_lt_add_left hj _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi)
  have hw : 0 < w := Nat.zero_le _ |>.trans_lt hj
  rw [slots, testBit_bits, ite_eq_left h, Nat.mul_comm i, Nat.mul_add_div hw, Nat.div_eq_of_lt hj,
    Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

private theorem read_slots {l w : ℕ} {f : ℕ → β} {i : ℕ} (hi : i < l)
    (hb : (code (f i)).size ≤ w) :
    (slots l w f >>> (i*w)) % 2^w = code (f i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < w
  · rw [decide_eq_true hj, Bool.true_and, testBit_slots _ hi hj]
  · rw [decide_eq_false hj, Bool.false_and, testBit_of_size_le (hb.trans (Nat.le_of_not_gt hj))]

variable {w : α → ℕ} {f : α → ℕ → β}

private theorem Each.build (hf : Each m C len f) (hl : Runs m C len) (bl : C.Poly len)
    (hw : Runs m C w) (bw : C.Poly w) :
    Runs m C (fun a => slots (len a) (w a) (f a)) := by
  simp only [slots]
  apply (hl.mulPoly hw bl bw).bits (bl.mul bw)
  intro δ D p e j hj hj'
  have bj := (e.poly (bl.mul bw)).mono (hj'.mono fun _ => Nat.le_of_lt)
  have w' := hw.lift e
  have hi := hj.up.divPoly w' bj (e.poly bw)
  apply Runs.testBit
  · apply Runs.encode
    apply Each.get (hf.lift e) (e.poly bl) hi
    filter_upwards [hj'] with a h
    have : 0 < w (p a) := Nat.pos_of_ne_zero (by intro hz; rw [hz, Nat.mul_zero] at h; omega)
    exact (Nat.div_lt_iff_lt_mul this).mpr h
  · simp only [Nat.mod_eq_sub_mul_div]
    exact hj.up.sub (w'.mulPoly hi (e.poly bw) (bj.div _))

private theorem Each.of_slots (bl : C.Poly len) (hw : Runs m C w) (bw : C.Poly w)
    (hb : ∀ᶠ a in C.l, ∀ j < len a, (code (f a j)).size ≤ w a)
    (h : Runs m C (fun a => slots (len a) (w a) (f a))) :
    Each m C len f := by
  intro δ D p e j hj hj'
  have bj := (e.poly bl).mono (hj'.mono fun _ => Nat.le_of_lt)
  have w' := hw.lift e
  apply Runs.of_encode
  refine (((h.lift e).shiftRight (hj.up.mulPoly w' bj (e.poly bw))).low w').congr ?_
  filter_upwards [hj', e.tendsto.eventually hb] with _ h₁ h₂
  exact read_slots h₁ (h₂ _ h₁)

/-- Iteration updating a whole table. Stage number below `n`. -/
theorem Each.iter (x : α → ℕ → ℕ → β) {n : α → ℕ}
    (hl : Runs m C len) (bl : C.Poly len)
    (hn : Runs m C n) (bn : Polylog C.l C.n n)
    (bx : ∃ k : ℕ, ∀ᶠ a in C.l, ∀ i ≤ n a, ∀ j < len a,
      (code (x a i j)).size ≤ (C.n a + 2)^k)
    (hs : Each m C len (fun a => x a 0))
    (hstep : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p →
      Runs .nc D (fun a => len (p a)) →
      ∀ {i}, Runs .nc D i → (∀ᶠ a in D.l, i a < n (p a)) →
      Each .nc D (fun a => len (p a)) (fun a => x (p a) (i a)) →
      Each .nc D (fun a => len (p a)) (fun a => x (p a) (i a+1))) :
    Each m C len (fun a => x a (n a)) := by
  obtain ⟨k, hk⟩ := bx
  let w a := (C.n a + 2)^k
  have hw : Runs .nc C w := Runs.base k
  have bw : C.Poly w := IsPoly.base k
  let st (a : α) (i : ℕ) := (len a, slots (len a) (w a) (x a i))
  apply of_slots bl hw.up bw (hk.mono fun _ h => h _ le_rfl)
  suffices Runs m C (fun a => st a (n a)) from this.snd
  apply Runs.iter st hn bn
  · obtain ⟨k', hk'⟩ := (IsPoly.const 2).mul (bl.size.max (bl.mul bw))
    refine ⟨k', hk'.mono fun _ h _ _ => (size_code_pair ..).trans (le_trans ?_ h)⟩
    exact Nat.mul_le_mul_left _ (max_le_max le_rfl (size_slots ..))
  · exact hl.pair (hs.build hl bl hw.up bw)
  · intro δ D p e i hi hi' h
    have step : Each .nc D (fun a => len (p a)) (fun a => x (p a) (i a+1)) := by
      apply hstep e h.fst hi hi'
      refine of_slots (e.poly bl) (hw.lift e) (e.poly bw) ?_ h.snd
      filter_upwards [hi', e.tendsto.eventually hk] with _ hi'' hk'
      exact hk' _ hi''.le
    exact h.fst.pair (step.build h.fst (e.poly bl) (hw.lift e) (e.poly bw))

/-! ### Parallel folding -/

/-- Convenient growth condition on a binary operation. -/
def LinearSize (op : β → β → β) : Prop :=
  ∃ r : ℕ, ∀ x y, (code (op x y)).size ≤ r * (max (code x).size (code y).size + 1)

omit [Encode β] in
section

private def block (n : ℕ) (f : ℕ → β) (i j : ℕ) : List β :=
  ((((List.range n).map f).drop j).take (2 ^ i))

private theorem block_zero (n : ℕ) (f : ℕ → β) (j : ℕ) :
    block n f 0 j = if j < n then [f j] else [] := by
  rw [block]
  split
  · rw [Nat.pow_zero, List.take_one, List.head?_drop, List.getElem?_map,
      List.getElem?_range ‹_›]
    rfl
  · rw [List.drop_eq_nil_iff.mpr _, List.take_nil]
    rw [List.length_map, List.length_range]
    omega

private theorem block_succ (n : ℕ) (f : ℕ → β) (i j : ℕ) :
    block n f (i+1) j = block n f i j ++ block n f i (min (j + 2^i) n) := by
  simp only [block]
  rw [Nat.pow_succ, Nat.mul_two, List.take_add, List.drop_drop]
  by_cases h : j+2^i ≤ n
  · rw [min_eq_left h]
  · have e : ((List.range n).map f).length = n := by rw [List.length_map, List.length_range]
    rw [min_eq_right (by omega), List.drop_eq_nil_iff.mpr e.le,
      List.drop_eq_nil_iff.mpr (e.le.trans (by omega : n ≤ j+2^i))]

private theorem block_last (n : ℕ) (f : ℕ → β) :
    block n f n.size 0 = (List.range n).map f := by
  rw [block, List.drop_zero, List.take_of_length_le]
  rw [List.length_map, List.length_range]
  exact (Nat.lt_size_self n).le

end

theorem IsPoly.pow_size {l : Filter α} {n f : α → ℕ}
    (h : IsPoly l n f) (k : ℕ) :
    IsPoly l n (fun a => k ^ (f a).size) := by
  apply ((((IsPoly.const 2).mul h).add (.const 1)).pow k.size).mono
  refine Eventually.of_forall fun _ => (Nat.pow_le_pow_left (Nat.lt_size_self k).le _).trans ?_
  rw [← pow_mul, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (two_pow_size_le _) _

/-- Aggregate a sequence using a combine operation that is NC and grows code
length (plus one) by at most a constant factor. -/
theorem Runs.fold (hl : Runs m C len) (bl : C.Poly len) (hf : Each m C len f)
    (agg : List β → β) (op : β → β → β)
    (hsingle : ∀ b, agg [b] = b)
    (happend : ∀ l k, agg (l ++ k) = op (agg l) (agg k))
    (hop : ∀ {δ : Type u} {D : Ctx δ} {x y},
      Runs .nc D x → Runs .nc D y → Runs .nc D (fun a => op (x a) (y a)))
    (hb : LinearSize op) :
    Runs m C (fun a => agg ((List.range (len a)).map (f a))) := by
  let x a i j := agg (block (len a) (f a) i j)
  have step a i j : x a (i+1) j = op (x a i j) (x a i (min (j + 2^i) (len a))) := by
    dsimp only [x]
    rw [block_succ, happend]
  have leaf : Each m C (fun a => (len a).succ) (fun a => x a 0) := by
    intro δ D p e j hj _
    apply (hj.up.lt (hl.lift e)).cases
    · refine (hf (e.trans (Ext.on ..)) (hj.on _) D.mem_on).congr
        (D.mem_on.mono fun a (h : j a < len (p a)) => ?_)
      dsimp only [x]
      rw [block_zero, ite_eq_left h, hsingle]
    · refine (const (agg [])).congr (D.mem_on.mono fun _ h => ?_)
      dsimp only [x]
      rw [block_zero, ite_eq_right h]
  suffices h : Each m C (fun a => (len a).succ) (fun a => x a (len a).size) by
    refine (h.get_nc (Runs.const 0) (Eventually.of_forall fun _ => Nat.succ_pos _)).congr
      (Eventually.of_forall fun _ => congrArg agg (block_last ..))
  refine Each.iter x hl.succ bl.succ hl.size bl.size_polylog ?_ leaf ?_
  · obtain ⟨r, hr⟩ := hb
    obtain ⟨k, hk⟩ := leaf.small hl.succ.small
    obtain ⟨k', hk'⟩ := (bl.pow_size (r+1)).mul (IsPoly.base k).succ
    refine ⟨k', ?_⟩
    filter_upwards [hk, hk'] with a ha ha'
    have key (i j : ℕ) (hj : j < (len a).succ) :
        (code (x a i j)).size + 1 ≤ (r+1)^i * ((C.n a + 2)^k + 1) := by
      induction i generalizing j with
      | zero =>
        rw [pow_zero, one_mul]
        exact Nat.succ_le_succ (ha j hj)
      | succ i ih =>
        rw [step, pow_succ', mul_assoc, Nat.succ_mul]
        apply Nat.add_le_add
        · apply (hr ..).trans
          apply Nat.mul_le_mul_left
          rw [← max_add_add_right]
          exact max_le (ih _ hj) (ih _ (Nat.lt_succ_of_le (min_le_right ..)))
        · exact Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)
    exact fun i hi j hj => (Nat.le_of_succ_le (key i j hj)).trans
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) hi)).trans ha')
  · intro δ D p e hl' i hi hi' h δ' D' q e' j hj hj'
    have l' : Runs .nc D (fun a => len (p a)) := hl'.pred
    have shift := hi.two_pow ((e.poly bl.size).mono (hi'.mono fun _ => Nat.le_of_lt))
    exact (hop (h e' hj hj') (h e' ((hj.add (shift.lift e')).minNat (l'.lift e'))
      (Eventually.of_forall fun _ => Nat.lt_succ_of_le (min_le_right ..)))).congr
      (Eventually.of_forall fun _ => (step ..).symm)

theorem Runs.prod_range [CommMonoid β] (hl : Runs m C len) (bl : C.Poly len)
    (hf : Each m C len f)
    (hop : ∀ {δ : Type u} {D : Ctx δ} {x y : δ → β},
      Runs .nc D x → Runs .nc D y → Runs .nc D (fun a => x a * y a))
    (hb : LinearSize (fun x y : β => x * y)) :
    Runs m C (fun a => ∏ j ∈ Finset.range (len a), f a j) :=
  hl.fold bl hf List.prod (· * ·)
    (fun _ => List.prod_singleton) (fun _ _ => List.prod_append) hop hb

theorem Runs.sum_range [AddCommMonoid β] (hl : Runs m C len) (bl : C.Poly len)
    (hf : Each m C len f)
    (hop : ∀ {δ : Type u} {D : Ctx δ} {x y : δ → β},
      Runs .nc D x → Runs .nc D y → Runs .nc D (fun a => x a + y a))
    (hb : LinearSize (fun x y : β => x + y)) :
    Runs m C (fun a => ∑ j ∈ Finset.range (len a), f a j) :=
  hl.fold bl hf List.sum (· + ·)
    (fun _ => List.sum_singleton) (fun _ _ => List.sum_append) hop hb

/-! ### Natural number arithmetic -/

theorem sum_testBit (x n : ℕ) :
    (∑ i ∈ Finset.range n, if x.testBit i then 2^i else 0) = x % 2^n := by
  induction n with
  | zero => rw [pow_zero, Nat.mod_one, Finset.sum_range_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, Nat.mod_mul,
      Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2^n) with h | h <;> simp [h]

private theorem mul_bits (x y : ℕ) :
    (∑ i ∈ Finset.range y.size, if y.testBit i then x <<< i else 0) = x*y := by
  have h := sum_testBit y y.size
  rw [Nat.mod_eq_of_lt (Nat.lt_size_self _)] at h
  conv_rhs => rw [← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.shiftLeft_eq, mul_ite, mul_zero]

theorem linearSize_add_nat : LinearSize (fun x y : ℕ => x + y) :=
  ⟨1, fun x y => by rw [one_mul]; exact size_add x y⟩

theorem linearSize_mul_nat : LinearSize (fun x y : ℕ => x * y) :=
  ⟨2, fun x y => (size_mul x y).trans (by rw [code_nat, code_nat]; omega)⟩

namespace Runs

variable {x y : α → ℕ}

@[nc] theorem sum_nat (hl : Runs m C len) (bl : C.Poly len)
    {f : α → ℕ → ℕ} (hf : Each m C len f) :
    Runs m C (fun a => ∑ j ∈ Finset.range (len a), f a j) :=
  hl.sum_range bl hf add linearSize_add_nat

@[nc] theorem mul (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a * y a) := by
  simp only [← mul_bits (x := x _) (y := y _)]
  apply hy.size.sum_nat hy.polySize
  intro δ D p e i hi hil
  exact (((hy.lift e).testBit hi.up).eq (const true)).ite
    ((hx.lift e).shiftLeft hi.up ((e.poly hy.polySize).mono (hil.mono fun _ => Nat.le_of_lt)))
    (const 0)

@[nc] theorem prod_nat (hl : Runs m C len) (bl : C.Poly len)
    {f : α → ℕ → ℕ} (hf : Each m C len f) :
    Runs m C (fun a => ∏ j ∈ Finset.range (len a), f a j) :=
  hl.prod_range bl hf mul linearSize_mul_nat

@[nc] theorem pow (hx : Runs m C x) (hy : Runs m C y) (by' : C.Poly y) :
    Runs m C (fun a => x a ^ y a) :=
  (hy.prod_nat by' (f := fun a _ => x a) (fun e _ _ _ => hx.lift e)).congr
    (Eventually.of_forall fun _ => by rw [Finset.prod_const, Finset.card_range])

end Runs

/-! ### Division

For y positive, let `b=2^size(y)` and `t=size(x)`. Use a length-`t`
geometric sum to approximate real `(x+1)/y` **strictly from below** on grid `1/b^t`.
Since the error is at most `1/y`, shifting to the integer part gives
integer `x/y` exactly (no final correction).
-/

private theorem exact_floor {x y d t e : ℕ} (hy : 0 < y)
    (ht : t*y + e = (x+1)*d) (he : 0 < e) (he' : e ≤ d) : t/d = x/y := by
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_right _ hy
    rw [mul_right_comm]
    apply (Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)).trans
    rw [Nat.succ_mul] at ht
    omega
  · apply lt_of_mul_lt_mul_right _ (Nat.zero_le y)
    rw [mul_right_comm (x/y+1)]
    have h : x + 1 ≤ (x/y+1)*y := by rw [mul_comm]; exact Nat.lt_mul_div_succ x hy
    exact (show t*y < (x+1)*d by omega).trans_le (Nat.mul_le_mul_right _ h)

private def geom (b r t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range t, b ^ i * r ^ (t - 1 - i)

theorem two_pow_size_le_double {n : ℕ} (hn : 0 < n) : 2 ^ n.size ≤ 2*n := by
  cases h : n.size with
  | zero => rw [pow_zero]; omega
  | succ i =>
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.lt_size.mp (by rw [h]; exact Nat.lt_succ_self _))

private theorem div_formula (x y : ℕ) (hy : 0 < y) :
    ((x+1) * geom (2^y.size) (2^y.size-y) x.size) / 2^(y.size*x.size) = x/y := by
  rw [pow_mul]
  let b := 2 ^ y.size
  let r := b-y
  let t := x.size
  have hb : y < b := Nat.lt_size_self _
  have hr : 0 < r := Nat.sub_pos_of_lt hb
  have hr' : 2*r ≤ b := by
    have : b ≤ 2*y := two_pow_size_le_double hy
    dsimp only [r]
    omega
  have id : geom b r t * y + r^t = b^t := by
    have h := geom_sum₂_mul_add y r t
    rw [show y+r=b by dsimp only [r]; omega] at h
    exact h
  change (x+1) * geom b r t / b^t = _
  apply exact_floor (e := (x+1) * r^t) hy
  · rw [mul_assoc, ← mul_add, id]
  · exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hr)
  · calc
      _ ≤ 2^t * r^t := Nat.mul_le_mul_right _ (Nat.lt_size_self _)
      _ = (2*r)^t := (mul_pow ..).symm
      _ ≤ b^t := Nat.pow_le_pow_left hr' _

namespace Runs

variable {x y : α → ℕ}

private theorem runs_geom (hx : Runs m C x) (hy : Runs m C y)
    (hl : Runs m C len) (bl : C.Poly len) :
    Runs m C (fun a => geom (x a) (y a) (len a)) := by
  apply hl.sum_nat bl
  intro δ D p e i hi hil
  exact ((hx.lift e).pow hi.up ((e.poly bl).mono (hil.mono fun _ => Nat.le_of_lt))).mul
    ((hy.lift e).pow (((hl.lift e).sub (const _)).sub hi.up) (((e.poly bl).sub _).sub _))

@[nc] theorem div (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a / y a) := by
  have hb := hy.size.two_pow hy.polySize
  have hg := hb.runs_geom (hb.sub hy) hx.size hx.polySize
  have h := (hx.succ.mul hg).div_two_pow (hy.size.mul hx.size)
  refine ((hy.eq (const 0)).ite (const 0) h).congr (Eventually.of_forall fun a => ?_)
  split
  · rw [‹y a = 0›, Nat.div_zero]
  · exact div_formula _ _ (Nat.pos_of_ne_zero ‹_›)

@[nc] theorem mod (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a % y a) := by
  simp only [Nat.mod_eq_sub_mul_div]
  exact hx.sub (hy.mul (hx.div hy))

/-! ### More arithmetic -/

@[nc] theorem dvd (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a ∣ y a) := by
  simp only [Nat.dvd_iff_mod_eq_zero]
  exact (hy.mod hx).eq (const _)

@[nc] theorem ascFactorial (hx : Runs m C x) (hy : Runs m C y) (by' : C.Poly y) :
    Runs m C (fun a => (x a).ascFactorial (y a)) := by
  simp only [Nat.ascFactorial_eq_prod_range]
  exact hy.prod_nat by' (fun e _ hi _ => (hx.lift e).add hi.up)

@[nc] theorem descFactorial (hx : Runs m C x) (hy : Runs m C y) (by' : C.Poly y) :
    Runs m C (fun a => (x a).descFactorial (y a)) := by
  simp only [Nat.descFactorial_eq_prod_range]
  exact hy.prod_nat by' (fun e _ hi _ => (hx.lift e).sub hi.up)

@[nc] theorem factorial (hx : Runs m C x) (bx : C.Poly x) :
    Runs m C (fun a => (x a).factorial) := by
  simp only [← Nat.descFactorial_self]
  exact hx.descFactorial hx bx

@[nc] theorem choose (hx : Runs m C x) (hy : Runs m C y) (by' : C.Poly y) :
    Runs m C (fun a => (x a).choose (y a)) := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  exact (hx.descFactorial hy by').div (hy.factorial by')

theorem of_le (bx : C.Poly x) (h : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p →
    ∀ {i}, Runs .nc D i → D.Poly i → Runs m D (fun a => x (p a) ≤ i a)) :
    Runs m C x := by
  obtain ⟨l, hl, bl, hlt⟩ := poly_majorant (m := m) bx
  exact hl.of_least bl (p := fun a i => x a ≤ i)
    (fun e _ hi hil => h e hi ((e.poly bl).mono (hil.mono fun _ => Nat.le_of_lt)))
    (hlt.mono fun _ hx => ⟨hx, le_rfl, fun _ _ => id⟩)

end Runs

theorem clog_le_iff (b n i : ℕ) :
    Nat.clog b n ≤ i ↔ b ≤ 1 ∨ n ≤ b ^ i := by
  by_cases h : b ≤ 1
  · rw [Nat.clog_of_left_le_one h]
    exact ⟨fun _ => Or.inl h, fun _ => Nat.zero_le _⟩
  rw [Nat.clog_le_iff_le_pow (Nat.lt_of_not_ge h), or_iff_right h]

theorem clog_le_size (b n : ℕ) : Nat.clog b n ≤ n.size := by
  rw [clog_le_iff]
  exact or_iff_not_imp_left.mpr fun h =>
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_left (Nat.lt_of_not_ge h) _)

theorem log_le_iff (b n i : ℕ) :
    Nat.log b n ≤ i ↔ b ≤ 1 ∨ n < b ^ (i+1) := by
  by_cases h : b ≤ 1
  · rw [Nat.log_of_left_le_one h]
    exact ⟨fun _ => Or.inl h, fun _ => Nat.zero_le _⟩
  rw [or_iff_right h]
  by_cases hn : n = 0
  · rw [hn, Nat.log_zero_right]
    exact iff_of_true (Nat.zero_le _) (Nat.pow_pos (by omega))
  rw [← Nat.lt_succ_iff, Nat.log_lt_iff_lt_pow (Nat.lt_of_not_ge h) hn]

namespace Runs

variable {x y : α → ℕ}

@[nc] theorem clog (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => Nat.clog (x a) (y a)) := by
  apply of_le (hy.polySize.mono (Eventually.of_forall fun _ => clog_le_size ..))
  intro δ D p e i hi bi
  simp only [clog_le_iff]
  exact ((hx.lift e).le (const 1)).or ((hy.lift e).le ((hx.lift e).pow hi.up bi))

@[nc] theorem log (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => Nat.log (x a) (y a)) := by
  apply of_le (hy.polySize.mono (Eventually.of_forall fun _ =>
    (Nat.log_le_clog ..).trans (clog_le_size ..)))
  intro δ D p e i hi bi
  simp only [log_le_iff]
  exact ((hx.lift e).le (const 1)).or ((hy.lift e).lt ((hx.lift e).pow hi.succ.up bi.succ))

@[nc] theorem log2 (hx : Runs m C x) : Runs m C (fun a => (x a).log2) := by
  simp only [Nat.log2_eq_log_two]
  exact (const _).log hx

/-- If the result has polynomial bit length, the exponent bound can be dropped. -/
theorem pow_small (hx : Runs m C x) (hy : Runs m C y)
    (b : C.Small (fun a => x a ^ y a)) :
    Runs m C (fun a => x a ^ y a) := by
  apply (hx.lt (const 2)).cases
  · refine (((hy.on _).eq (const 0)).ite (const 1) (hx.on _)).congr
      (C.mem_on.mono fun a (h : x a < 2) => ?_)
    split
    · rw [‹y a = 0›, pow_zero]
    · rcases show x a = 0 ∨ x a = 1 by omega with h | h
      · rw [h, zero_pow ‹_›]
      · rw [h, one_pow]
  · apply (hx.on _).pow (hy.on _)
    apply (b.filter_mono inf_le_left).mono
    exact C.mem_on.mono fun _ h => (Nat.lt_size.mpr (Nat.pow_le_pow_left
      (Nat.le_of_not_lt h) _)).le

end Runs

/-! ### Evaluating uniformity functions -/

theorem Quick.runs {q : ℕ → ℕ → ℕ → ℕ} (hq : Quick q) {x y z : α → ℕ}
    (hx : Runs m C x) (hy : Runs m C y) (hz : Runs m C z) :
    Runs m C (fun a => q (x a) (y a) (z a)) := by
  induction hq with
  | n => exact hx
  | i => exact hy
  | j => exact hz
  | const => exact Runs.const _
  | add _ _ h k => exact h.add k
  | sub _ _ h k => exact h.sub k
  | mul _ _ h k => exact h.mul k
  | div _ _ h k => exact h.div k
  | size _ h => exact h.size
  | cut _ _ h k =>
    apply (h.lt k.size).ite_on _ (Runs.const _)
    apply (h.on _).two_pow
    apply (k.on _).polySize.mono
    exact C.mem_on.mono fun _ => Nat.le_of_lt

namespace Uniform

variable {F : ℕ → Circuit} {x i j : α → ℕ}

theorem width_runs (h : Uniform F) (hx : Runs m C x) :
    Runs m C (fun a => (F (x a)).width) :=
  h.width.runs hx hx hx

theorem depth_runs (h : Uniform F) (hx : Runs m C x) :
    Runs m C (fun a => (F (x a)).depth) :=
  h.depth.runs hx hx hx

theorem left_runs (h : Uniform F) (hx : Runs m C x)
    (hi : Runs m C i) (hj : Runs m C j) :
    Runs m C (fun a => (F (x a)).left (i a) (j a)) :=
  h.left.runs hx hi hj

theorem right_runs (h : Uniform F) (hx : Runs m C x)
    (hi : Runs m C i) (hj : Runs m C j) :
    Runs m C (fun a => (F (x a)).right (i a) (j a)) :=
  h.right.runs hx hi hj

theorem op_runs (h : Uniform F) (hx : Runs m C x)
    (hi : Runs m C i) (hj : Runs m C j) :
    Runs m C (fun a => (F (x a)).op (i a) (j a)) :=
  h.op.runs hx hi hj

end Uniform

end OAI.MathematicalPhysics.NewtonianGravity.NC
