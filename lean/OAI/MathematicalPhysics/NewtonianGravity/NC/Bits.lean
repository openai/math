module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonCore
import Mathlib.Data.Nat.Bitwise

/-!
# Bounded search, and operations on binary words

The first arithmetic layer. The primitive `Runs.quickPoly` makes very
small numbers (poly *value*) easy. We can tabulate (`Runs.bits`) and hence
quantify over such numbers; this gives search rules, and the ordinary
word operations (poly *length*) through addition/subtraction.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open Filter

universe u
variable {α : Type u} {β γ : Type*} {m : Mode}

variable {C : Ctx α} {x y len : α → ℕ}

namespace Runs

/-! ### Small indices -/

theorem addPoly (hx : Runs m C x) (hy : Runs m C y)
    (bx : C.Poly x) (by' : C.Poly y) :
    Runs m C (fun a => x a + y a) :=
  quickPoly (.add .n .i) hx hy (const 0) bx by' (IsPoly.const 0)

theorem subPoly (hx : Runs m C x) (hy : Runs m C y)
    (bx : C.Poly x) (by' : C.Poly y) :
    Runs m C (fun a => x a - y a) :=
  quickPoly (.sub .n .i) hx hy (const 0) bx by' (IsPoly.const 0)

theorem mulPoly (hx : Runs m C x) (hy : Runs m C y)
    (bx : C.Poly x) (by' : C.Poly y) :
    Runs m C (fun a => x a * y a) :=
  quickPoly (.mul .n .i) hx hy (const 0) bx by' (IsPoly.const 0)

theorem divPoly (hx : Runs m C x) (hy : Runs m C y)
    (bx : C.Poly x) (by' : C.Poly y) :
    Runs m C (fun a => x a / y a) :=
  quickPoly (.div .n .i) hx hy (const 0) bx by' (IsPoly.const 0)

private theorem ltPoly (hx : Runs m C x) (hy : Runs m C y)
    (bx : C.Poly x) (by' : C.Poly y) :
    Runs m C (fun a => x a < y a) :=
  ((hy.subPoly hx by' bx).ne (const 0)).iff_congr
    (Eventually.of_forall fun a => by omega)

theorem base (k : ℕ) : Runs m C (fun a => (C.n a + 2)^k) := by
  induction k with
  | zero => simpa only [pow_zero] using const (m := m) (C := C) 1
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mulPoly (n.addPoly (const 2) .self (.const _))
      (.base _) (IsPoly.self.add (.const _))

theorem poly_majorant (bx : C.Poly x) :
    ∃ y, Runs m C y ∧ C.Poly y ∧ ∀ᶠ a in C.l, x a < y a := by
  obtain ⟨k, hk⟩ := bx
  exact ⟨_, (base k).addPoly (const 1) (.base _) (.const _),
    (IsPoly.base _).add (.const _), hk.mono fun _ => Nat.lt_succ_of_le⟩

/-! ### Bounded quantification and search -/

@[nc] theorem bits (hl : Runs m C len) (bl : C.Poly len)
    {f : α → ℕ → Bool} (hf : Each m C len f) :
    Runs m C (fun a => bits (len a) (f a)) := by
  refine of_testBit (bl.mono (Eventually.of_forall fun _ => size_bits ..)) ?_
  intro δ D p e i hi bi
  simp only [code_nat, testBit_bits]
  apply (hi.up.ltPoly (hl.lift e) bi (e.poly bl)).ite_on _ (const _)
  exact hf (e.trans (Ext.on ..)) (hi.on _) D.mem_on

variable {p : α → ℕ → Prop}

@[nc] theorem forall_lt (hl : Runs m C len) (bl : C.Poly len)
    (hp : Each m C len p) :
    Runs m C (fun a => ∀ i < len a, p a i) := by
  classical
  refine ((hl.bits bl (f := fun a i => Decidable.decide (¬ p a i))
    (fun e _ hi hil => (hp e hi hil).not.decide)).eq (const 0)).iff_congr
      (Eventually.of_forall fun a => ⟨?_, ?_⟩)
  · intro h i hi
    have h' := congrArg (Nat.testBit · i) h
    simpa only [testBit_bits, ite_eq_left hi, Nat.zero_testBit, decide_eq_false_iff_not, not_not]
      using h'
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_bits, Nat.zero_testBit]
    split
    · exact decide_eq_false (not_not.mpr (h i ‹_›))
    · rfl

@[nc] theorem exists_lt (hl : Runs m C len) (bl : C.Poly len)
    (hp : Each m C len p) :
    Runs m C (fun a => ∃ i < len a, p a i) :=
  (hl.forall_lt bl (p := fun a i => ¬ p a i) (fun e _ hi hil => (hp e hi hil).not)).not.iff_congr
    (Eventually.of_forall fun _ => by simp)

theorem and_on {p q : α → Prop} (hp : Runs m C p)
    (hq : Runs m (C.on {a | p a}) q) :
    Runs m C (fun a => p a ∧ q a) :=
  hp.cases ((hp.on _).and hq)
    (of_eventually_not (C.mem_on.mono fun _ h h' => h h'.1))

theorem of_true {b : α → Bool} (h : Runs m C (fun a => b a = true)) :
    Runs m C b :=
  h.decide.congr (Eventually.of_forall fun _ => by simp only [Bool.decide_eq_true])

/-- Search for any witness enabling computation. -/
theorem search (hl : Runs m C len) (bl : C.Poly len)
    (hp : Each m C len p)
    (hex : ∀ᶠ a in C.l, ∃ i < len a, p a i)
    [Encode β] {z : α → β}
    (hz : ∀ {δ : Type u} {D : Ctx δ} {q}, Ext C D q → ∀ {i}, Runs .nc D i →
      (∀ᶠ a in D.l, i a < len (q a)) →
      (∀ᶠ a in D.l, p (q a) (i a)) →
      Runs m D (fun a => z (q a))) :
    Runs m C z := by
  apply of_testBit
  · -- the same hypotheses already give a size bound
    let B := C.over len hl.small
    have hi : ∀ᶠ a in B.l, a.2 < len a.1 :=
      C.eventually_over.mpr (Eventually.of_forall fun _ _ => id)
    obtain ⟨k, hk⟩ := (hz ((Ext.over hl.small).trans (Ext.on B {a | p a.1 a.2}))
      ((index _).on _) (hi.filter_mono inf_le_left) B.mem_on).small
    refine ⟨k, ?_⟩
    filter_upwards [hex, C.eventually_over.mp (B.eventually_on.mp hk)] with a ha hb
    obtain ⟨i, hi', hp'⟩ := ha
    exact hb i hi' hp'
  intro δ D q e j hj _
  apply of_true
  refine ((hl.lift e).exists_lt (e.poly bl)
    (p := fun a i => p (q a) i ∧ (code (z (q a))).testBit (j a) = true) ?_).iff_congr ?_
  · intro δ' D' q' e' i hi hil
    refine (hp (e.trans e') hi hil).and_on ?_
    exact ((hz ((e.trans e').trans (Ext.on ..)) (hi.on _)
      (hil.filter_mono inf_le_left) D'.mem_on).encode.testBit
        (((hj.lift e').on _).up)).eq (const true)
  · filter_upwards [e.tendsto.eventually hex] with a ha
    obtain ⟨i, hi, h⟩ := ha
    exact ⟨fun ⟨_, _, _, t⟩ => t, fun t => ⟨i, hi, h, t⟩⟩

/-- Outside NC, when already computing a small index, we may assume
NC access to it in extensions. -/
theorem enable (hx : Runs m C x) (bx : C.Poly x)
    [Encode β] {z : α → β}
    (hz : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p →
      Runs .nc D (fun a => x (p a)) → Runs m D (fun a => z (p a))) :
    Runs m C z := by
  obtain ⟨l, hl, bl, blt⟩ := poly_majorant (m := m) bx
  exact hl.search bl (p := fun a i => i = x a)
    (fun e _ hi _ => hi.up.eq (hx.lift e)) (blt.mono fun _ h => ⟨_, h, rfl⟩)
    (fun e _ hi _ he => hz e (hi.congr he))

/-- Characterize a polynomial number by testing equality. -/
theorem of_eq (bx : C.Poly x)
    (h : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p → ∀ {i}, Runs .nc D i →
      D.Poly i → Runs m D (fun a => i a = x (p a))) :
    Runs m C x := by
  obtain ⟨l, hl, bl, blt⟩ := poly_majorant (m := m) bx
  exact hl.search bl (p := fun a i => i = x a)
    (fun e _ hi hil => h e hi ((e.poly bl).mono (hil.mono fun _ => Nat.le_of_lt)))
    (blt.mono fun _ h => ⟨_, h, rfl⟩)
    (fun _ _ hi _ he => hi.up.congr he)

end Runs

namespace Each

variable [Encode β] {f : α → ℕ → β}

theorem get_poly (h : Each m C len f) {i} (hi : Runs m C i) (bi : C.Poly i)
    (hil : ∀ᶠ a in C.l, i a < len a) :
    Runs m C (fun a => f a (i a)) :=
  hi.enable bi fun e hi' => h e hi' (e.tendsto.eventually hil)

/-- The index need not be NC if the range is polynomial. -/
theorem get (h : Each m C len f) (bl : C.Poly len)
    {i} (hi : Runs m C i) (hil : ∀ᶠ a in C.l, i a < len a) :
    Runs m C (fun a => f a (i a)) :=
  h.get_poly hi (bl.mono (hil.mono fun _ => Nat.le_of_lt)) hil

end Each

/-! ### Width, comparison, bitwise -/

private theorem predPoly {l : Filter α} {n} (bx : IsPoly l n x) :
    IsPoly l n (fun a => x a - 1) :=
  bx.mono (Eventually.of_forall fun _ => Nat.sub_le ..)

theorem shiftRight_zero_iff (w i : ℕ) : w >>> i = 0 ↔ w.size ≤ i := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff, Nat.size_le,
    or_iff_right (Nat.ne_of_gt (Nat.two_pow_pos _))]

private theorem bool_xor (x y : Bool) : (x ^^ y) = false ↔ x = y := by
  cases x <;> cases y <;> decide

/-- Compare at the top differing bit, using XOR. -/
theorem lt_iff_high {x y i : ℕ} (hi : i = (x ^^^ y).size - 1) :
    x < y ↔ x.testBit i = false ∧ y.testBit i = true := by
  have hh (j : ℕ) (hj : i < j) : x.testBit j = y.testBit j := by
    rw [← bool_xor, ← Nat.testBit_xor]
    exact testBit_of_size_le (by omega)
  refine ⟨fun h => ?_, fun h => Nat.lt_of_testBit i h.1 h.2 hh⟩
  have hpos : (x ^^^ y).size ≠ 0 := by
    intro he
    refine h.ne (Nat.eq_of_testBit_eq fun j => ?_)
    rw [← bool_xor, ← Nat.testBit_xor, Nat.size_eq_zero.mp he, Nat.zero_testBit]
  have hd : (x ^^^ y).testBit i = true :=
    Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
      (Nat.lt_size.mp (by omega)) (Nat.size_le.mp (by omega))
  rw [Nat.testBit_xor] at hd
  generalize hx : x.testBit i = a, hy : y.testBit i = b at hd
  cases a <;> cases b
  · contradiction
  · exact ⟨rfl, rfl⟩
  · exact (h.asymm (Nat.lt_of_testBit i hy hx fun j hj => (hh j hj).symm)).elim
  · contradiction

namespace Runs

private theorem shiftRightPoly (hx : Runs m C x) (hy : Runs m C y) (by' : C.Poly y) :
    Runs m C (fun a => x a >>> y a) := by
  apply of_testBit (hx.polySize.mono (Eventually.of_forall fun _ =>
    Nat.size_le_size (Nat.shiftRight_le ..)))
  intro δ D p e i hi bi
  simp only [code_nat, Nat.testBit_shiftRight]
  exact (hx.lift e).testBit ((hy.lift e).addPoly hi.up (e.poly by') bi)

@[nc] theorem size (hx : Runs m C x) : Runs m C (fun a => (x a).size) := by
  refine of_eq hx.polySize ?_
  intro δ D p e i hi bi
  have h := hx.lift e
  have hi' : Runs m D (fun a => i a - 1) :=
    hi.up.subPoly (const 1) bi (.const _)
  refine (((h.shiftRightPoly hi.up bi).eq (const 0)).and
    ((hi.up.eq (const 0)).or ((h.shiftRightPoly hi' (predPoly bi)).ne (const 0))))
    |>.iff_congr (Eventually.of_forall fun a => ?_)
  rw [shiftRight_zero_iff, ne_eq, shiftRight_zero_iff]
  omega

@[nc] theorem bitwise (hx : Runs m C x) (hy : Runs m C y) {f : Bool → Bool → Bool}
    (hf : f false false = false) :
    Runs m C (fun a => Nat.bitwise f (x a) (y a)) := by
  apply of_testBit
  · apply (hx.polySize.max hy.polySize).mono
    refine Eventually.of_forall fun _ =>
      Nat.size_le.mpr (Nat.lt_pow_two_of_testBit _ fun i hi => ?_)
    rw [code_nat, Nat.testBit_bitwise hf,
      testBit_of_size_le ((le_max_left ..).trans hi),
      testBit_of_size_le ((le_max_right ..).trans hi), hf]
  intro δ D p e i hi _
  simp only [code_nat, Nat.testBit_bitwise hf]
  exact ((hx.lift e).testBit hi.up).finite_bind
    (g := fun a b => f b ((y (p a)).testBit (i a)))
    (fun b => ((hy.lift e).testBit hi.up).finite (f b))

@[nc] theorem land (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a &&& y a) :=
  (hx.bitwise hy (f := Bool.and) rfl).congr (Eventually.of_forall fun _ =>
    Nat.eq_of_testBit_eq fun _ => (Nat.testBit_bitwise rfl ..).trans (Nat.testBit_and ..).symm)

@[nc] theorem lor (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a ||| y a) :=
  (hx.bitwise hy (f := Bool.or) rfl).congr (Eventually.of_forall fun _ =>
    Nat.eq_of_testBit_eq fun _ => (Nat.testBit_bitwise rfl ..).trans (Nat.testBit_or ..).symm)

@[nc] theorem xor (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a ^^^ y a) :=
  (hx.bitwise hy (f := Bool.xor) rfl).congr (Eventually.of_forall fun _ =>
    Nat.eq_of_testBit_eq fun _ => (Nat.testBit_bitwise rfl ..).trans (Nat.testBit_xor ..).symm)

@[nc] theorem lt (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a < y a) :=
  let h := hx.xor hy
  let hi := h.size.subPoly (const 1) h.polySize (.const _)
  (((hx.testBit hi).eq (const false)).and ((hy.testBit hi).eq (const true))).iff_congr
    (Eventually.of_forall fun _ => (lt_iff_high rfl).symm)

@[nc] theorem le (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a ≤ y a) :=
  (hy.lt hx).not.iff_congr (Eventually.of_forall fun _ => not_lt)

@[nc] theorem gt (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a > y a) := hy.lt hx

@[nc] theorem ge (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a ≥ y a) := hy.le hx

@[nc] theorem minNat (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => min (x a) (y a)) :=
  ((hx.le hy).ite hx hy).congr (Eventually.of_forall fun _ => (min_def ..).symm)

@[nc] theorem maxNat (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => max (x a) (y a)) :=
  ((hx.le hy).ite hy hx).congr (Eventually.of_forall fun _ => (max_def ..).symm)

/-- Keep the low `y` bits. -/
theorem low (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a % 2 ^ y a) := by
  apply of_testBit (hx.polySize.mono (Eventually.of_forall fun _ =>
    Nat.size_le_size (Nat.mod_le ..)))
  intro δ D p e i hi _
  simp only [code_nat, Nat.testBit_mod_two_pow]
  exact (hi.up.lt (hy.lift e)).decide.bool_and ((hx.lift e).testBit hi.up)

theorem two_pow (hx : Runs m C x) (bx : C.Poly x) :
    Runs m C (fun a => 2 ^ x a) := by
  apply of_testBit
  · simpa only [Ctx.Small, code_nat, Nat.size_pow] using bx.add (.const 1)
  intro δ D p e i hi _
  simp only [code_nat, Nat.testBit_two_pow]
  exact ((hx.lift e).eq hi.up).decide

end Runs

/-! ### Subtraction and addition -/

private theorem sub_borrow {x y d : ℕ} (hy : y ≤ x) (hd : 0 < d) :
    x/d = (x-y)/d + y/d + (if x%d < y%d then 1 else 0) := by
  obtain ⟨a, rfl⟩ : ∃ a, x = a+y := ⟨_, (Nat.sub_add_cancel hy).symm⟩
  have ha := Nat.mod_lt a hd
  have hy' := Nat.mod_lt y hd
  rw [Nat.add_sub_cancel, Nat.add_div hd, Nat.add_mod_eq_sub]
  congr 1
  split
  · rw [ite_eq_right (by omega : ¬ a % d + y % d < d), ite_eq_left (by omega)]
  · rw [ite_eq_left (by omega : a % d + y % d < d), ite_eq_right (by omega)]

private theorem parity_add (a b : ℕ) :
    decide ((a+b)%2 = 1) = (decide (a%2 = 1) ^^ decide (b%2 = 1)) := by
  rw [Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one a with h|h <;>
    rcases Nat.mod_two_eq_zero_or_one b with h'|h' <;> rw [h, h'] <;> decide

theorem testBit_sub {x y : ℕ} (hy : y ≤ x) (i : ℕ) :
    (x-y).testBit i =
      (x.testBit i ^^ decide (x%2^i < y%2^i) ^^ y.testBit i) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  rw [sub_borrow hy (Nat.two_pow_pos _), parity_add, parity_add]
  let p := x%2^i < y%2^i
  have he : decide ((if p then 1 else 0)%2 = 1) = decide p := by split <;> simp_all
  rw [he]
  exact (by decide : ∀ a b c : Bool, a = (((a ^^ b) ^^ c) ^^ c ^^ b)) _ _ _

namespace Runs

@[nc] theorem sub (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a - y a) := by
  apply of_testBit (hx.polySize.mono (Eventually.of_forall fun _ =>
    Nat.size_le_size (Nat.sub_le ..)))
  intro δ D p e i hi _
  have X := hx.lift e
  have Y := hy.lift e
  have xc := (X.testBit hi.up).bool_xor ((X.low hi.up).lt (Y.low hi.up)).decide
  refine ((Y.le X).ite (xc.bool_xor (Y.testBit hi.up)) (const false)).congr
    (Eventually.of_forall fun _ => ?_)
  rw [code_nat]
  split
  · exact (testBit_sub ‹_› _).symm
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge ‹_›), Nat.zero_testBit]

@[nc] theorem add (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a + y a) := by
  obtain ⟨w, hw, bw, b⟩ := poly_majorant (m := m) (hx.polySize.max hy.polySize)
  have ht := hw.two_pow bw
  refine (ht.sub ((ht.sub hx).sub hy)).congr (b.mono fun a ha => ?_)
  have hs := Nat.size_le.mp ((size_add (x a) (y a)).trans ha)
  rw [Nat.sub_sub, Nat.sub_sub_self hs.le]

@[nc] theorem succ (hx : Runs m C x) :
    Runs m C (fun a => (x a).succ) :=
  hx.add (const 1)

@[nc] theorem pred (hx : Runs m C x) :
    Runs m C (fun a => (x a).pred) := by
  simp only [Nat.pred_eq_sub_one]
  exact hx.sub (const _)

@[nc] theorem shiftRight (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a >>> y a) := by
  apply of_testBit (hx.polySize.mono (Eventually.of_forall fun _ =>
    Nat.size_le_size (Nat.shiftRight_le ..)))
  intro δ D p e i hi _
  simp only [code_nat, Nat.testBit_shiftRight]
  exact (hx.lift e).testBit ((hy.lift e).add hi.up)

theorem div_two_pow (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a / 2 ^ y a) := by
  simp only [← Nat.shiftRight_eq_div_pow]
  exact hx.shiftRight hy

theorem shiftLeft_small (hx : Runs m C x) (hy : Runs m C y)
    (b : C.Small (fun a => x a <<< y a)) :
    Runs m C (fun a => x a <<< y a) := by
  apply of_testBit b
  intro δ D p e i hi _
  simp only [code_nat, Nat.testBit_shiftLeft]
  exact (hi.up.ge (hy.lift e)).decide.bool_and
    ((hx.lift e).testBit (hi.up.sub (hy.lift e)))

@[nc] theorem shiftLeft (hx : Runs m C x) (hy : Runs m C y) (by' : C.Poly y) :
    Runs m C (fun a => x a <<< y a) := by
  apply hx.shiftLeft_small hy
  apply (hx.polySize.add (by'.add (.const 1))).mono
  refine Eventually.of_forall fun _ => ?_
  dsimp only
  rw [code_nat, Nat.shiftLeft_eq, ← Nat.size_pow]
  exact size_mul ..

theorem pow_mul (hx : Runs m C x) (hy : Runs m C y) (bx : C.Poly x) :
    Runs m C (fun a => 2 ^ x a * y a) :=
  (hy.shiftLeft hx bx).congr (Eventually.of_forall fun _ => by rw [Nat.shiftLeft_eq, mul_comm])

-- High priority: these do *not* need the power itself to be small.
attribute [nc 2000] low div_two_pow

/-! ### Further search rules -/

variable {p : α → ℕ → Prop}

@[nc] theorem forall_le (hl : Runs m C len) (bl : C.Poly len)
    (hp : Each m C (fun a => len a + 1) p) :
    Runs m C (fun a => ∀ i ≤ len a, p a i) :=
  (hl.succ.forall_lt (bl.add (.const 1)) hp).iff_congr
    (Eventually.of_forall fun _ => by simp only [Nat.lt_succ_iff])

@[nc] theorem exists_le (hl : Runs m C len) (bl : C.Poly len)
    (hp : Each m C (fun a => len a + 1) p) :
    Runs m C (fun a => ∃ i ≤ len a, p a i) :=
  (hl.succ.exists_lt (bl.add (.const 1)) hp).iff_congr
    (Eventually.of_forall fun _ => by simp only [Nat.lt_succ_iff])

theorem of_unique (hl : Runs m C len) (bl : C.Poly len)
    (hp : Each m C len p)
    (hx : ∀ᶠ a in C.l, x a < len a ∧ p a (x a) ∧
      ∀ i < len a, p a i → i = x a) :
    Runs m C x := by
  refine hl.search bl hp (hx.mono fun _ h => ⟨_, h.1, h.2.1⟩) ?_
  intro δ D q e i hi hil hip
  refine hi.up.congr ?_
  filter_upwards [hil, hip, e.tendsto.eventually hx] with _ h h' hx'
  exact hx'.2.2 _ h h'

theorem of_least (hl : Runs m C len) (bl : C.Poly len)
    (hp : Each m C len p)
    (hx : ∀ᶠ a in C.l, x a < len a ∧ p a (x a) ∧
      ∀ i < len a, p a i → x a ≤ i) :
    Runs m C x := by
  apply hl.of_unique bl (p := fun a i => p a i ∧ ∀ j < len a, p a j → i ≤ j)
  · intro δ D q e i hi hil
    exact (hp e hi hil).and ((hl.lift e).forall_lt (e.poly bl)
      (fun g _ hj hjl => (hp (e.trans g) hj hjl).imp (((hi.lift g).le hj).up)))
  · exact hx.mono fun _ h => ⟨h.1, h.2, fun _ hil hi =>
      Nat.le_antisymm (hi.2 _ h.1 h.2.1) (h.2.2 _ hil hi.1)⟩

/-- Search existentially. -/
theorem witness (hl : Runs m C len) (bl : C.Poly len)
    (hp : Each m C len p)
    (hex : ∀ᶠ a in C.l, ∃ i < len a, p a i) :
    ∃ i, Runs m C i ∧ ∀ᶠ a in C.l, i a < len a ∧ p a (i a) := by
  classical
  let i a := if h : ∃ j < len a, p a j then Nat.find h else 0
  refine ⟨i, hl.of_least bl hp (hex.mono fun a h => ?_), hex.mono fun a h => ?_⟩
  · rw [show i a = Nat.find h from dite_eq_left h]
    exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2,
      fun _ h₁ h₂ => Nat.find_min' h ⟨h₁, h₂⟩⟩
  · rw [show i a = Nat.find h from dite_eq_left h]
    exact Nat.find_spec h

/-! ### Options and sums -/

end Runs

theorem code_some [Encode α] (x : α) : code (some x) = code x + 1 := rfl
theorem code_none [Encode α] : code (none : Option α) = 0 := rfl

theorem code_inl [Encode α] [Encode β] (x : α) :
    code (.inl x : α ⊕ β) = 2 * code x := rfl

theorem code_inr [Encode α] [Encode β] (x : β) :
    code (.inr x : α ⊕ β) = 2 * code x + 1 := rfl

namespace Runs

variable [Encode β] [Encode γ] {o : α → Option β} {b : α → β}

@[nc] theorem mk_some (h : Runs m C b) : Runs m C (fun a => some (b a)) :=
  of_encode h.encode.succ

@[nc] theorem isSome (h : Runs m C o) : Runs m C (fun a => (o a).isSome) :=
  of_true ((h.ne (const none)).iff_congr
    (Eventually.of_forall fun _ => Option.isSome_iff_ne_none.symm))

@[nc] theorem isNone (h : Runs m C o) : Runs m C (fun a => (o a).isNone) :=
  h.isSome.bool_not.congr (Eventually.of_forall fun a => by cases o a <;> rfl)

theorem of_some (h : Runs m C o) (he : ∀ᶠ a in C.l, o a = some (b a)) :
    Runs m C b :=
  of_encode (h.encode.pred.congr (he.mono fun _ e => by
    rw [e, code_some, Nat.pred_succ]))

@[nc] theorem option_get (h : Runs m C o) {hs : ∀ a, (o a).isSome} :
    Runs m C (fun a => (o a).get (hs a)) :=
  h.of_some (Eventually.of_forall fun _ => (Option.some_get _).symm)

theorem option_cases (h : Runs m C o) {z : α → γ}
    (hn : Runs m (C.on {a | o a = none}) z)
    (hs : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p → ∀ {v},
      Runs m D v → (∀ᶠ a in D.l, o (p a) = some (v a)) →
      Runs m D (fun a => z (p a))) :
    Runs m C z := by
  apply (h.eq (const none)).cases hn
  apply of_subtype_on
  exact hs (Ext.pull _ _) ((h.pull _).option_get
    (hs := fun a => Option.isSome_iff_ne_none.mpr a.2))
    (Eventually.of_forall fun _ => (Option.some_get _).symm)

@[nc] theorem getD (h : Runs m C o) (hb : Runs m C b) :
    Runs m C (fun a => (o a).getD (b a)) := by
  apply h.option_cases
  · exact (hb.on _).congr (C.mem_on.mono fun a (ha : o a = none) => by rw [ha]; rfl)
  · exact fun _ _ hv he => hv.congr (he.mono fun _ e => by rw [e]; rfl)

@[nc] theorem option_bind (h : Runs m C o) {f : α → β → Option γ}
    (hf : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p → ∀ {v},
      Runs m D v → (∀ᶠ a in D.l, o (p a) = some (v a)) →
      Runs m D (fun a => f (p a) (v a))) :
    Runs m C (fun a => (o a).bind (f a)) := by
  apply h.option_cases
  · exact (const none).congr (C.mem_on.mono fun a (ha : o a = none) => by rw [ha]; rfl)
  · exact fun e _ hv he => (hf e hv he).congr (he.mono fun _ eq => by rw [eq]; rfl)

@[nc] theorem option_map (h : Runs m C o) {f : α → β → γ}
    (hf : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p → ∀ {v},
      Runs m D v → (∀ᶠ a in D.l, o (p a) = some (v a)) →
      Runs m D (fun a => f (p a) (v a))) :
    Runs m C (fun a => (o a).map (f a)) :=
  (h.option_bind (f := fun a b => some (f a b)) (fun e _ hv he => (hf e hv he).mk_some)).congr
    (Eventually.of_forall fun a => by cases o a <;> rfl)

theorem double (h : Runs m C x) : Runs m C (fun a => 2 * x a) := by
  simp only [Nat.two_mul]
  exact h.add h

theorem div_two (h : Runs m C x) : Runs m C (fun a => x a / 2) :=
  h.div_two_pow (const 1)

theorem mod_two (h : Runs m C x) : Runs m C (fun a => x a % 2) :=
  h.low (const 1)

variable {s : α → β ⊕ γ} {c : α → γ}

@[nc] theorem inl (h : Runs m C b) : Runs m C (fun a => Sum.inl (b a) : α → β ⊕ γ) :=
  of_encode h.encode.double

@[nc] theorem inr (h : Runs m C c) : Runs m C (fun a => Sum.inr (c a) : α → β ⊕ γ) :=
  of_encode h.encode.double.succ

theorem of_inl (h : Runs m C s) (he : ∀ᶠ a in C.l, s a = .inl (b a)) : Runs m C b :=
  of_encode (h.encode.div_two.congr (he.mono fun _ e => by rw [e, code_inl]; omega))

theorem of_inr (h : Runs m C s) (he : ∀ᶠ a in C.l, s a = .inr (c a)) : Runs m C c :=
  of_encode (h.encode.div_two.congr (he.mono fun _ e => by rw [e, code_inr]; omega))

@[nc] theorem isLeft (h : Runs m C s) : Runs m C (fun a => (s a).isLeft) :=
  of_true ((h.encode.mod_two.eq (const 0)).iff_congr
    (Eventually.of_forall fun a => by cases s a <;> simp [code_inl, code_inr]))

@[nc] theorem isRight (h : Runs m C s) : Runs m C (fun a => (s a).isRight) :=
  h.isLeft.bool_not.congr (Eventually.of_forall fun a => by cases s a <;> rfl)

@[nc] theorem getLeft (h : Runs m C s) {hl : ∀ a, (s a).isLeft} :
    Runs m C (fun a => (s a).getLeft (hl a)) :=
  h.of_inl (Eventually.of_forall fun _ => (Sum.inl_getLeft _ _).symm)

@[nc] theorem getRight (h : Runs m C s) {hr : ∀ a, (s a).isRight} :
    Runs m C (fun a => (s a).getRight (hr a)) :=
  h.of_inr (Eventually.of_forall fun _ => (Sum.inr_getRight _ _).symm)

theorem sum_cases (h : Runs m C s) {η : Type*} [Encode η] {z : α → η}
    (hl : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p → ∀ {v},
      Runs m D v → (∀ᶠ a in D.l, s (p a) = .inl (v a)) → Runs m D (fun a => z (p a)))
    (hr : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p → ∀ {v},
      Runs m D v → (∀ᶠ a in D.l, s (p a) = .inr (v a)) → Runs m D (fun a => z (p a))) :
    Runs m C z := by
  apply (h.isLeft.eq (const true)).cases <;> apply of_subtype_on
  · exact hl (Ext.pull _ _) ((h.pull _).getLeft (hl := fun a => a.2))
      (Eventually.of_forall fun _ => (Sum.inl_getLeft _ _).symm)
  · exact hr (Ext.pull _ _) ((h.pull _).getRight (hr := fun a => Sum.not_isLeft.mp a.2))
      (Eventually.of_forall fun _ => (Sum.inr_getRight _ _).symm)

end Runs

/-! ### Some polynomial bounds

Automation for `IsPoly` conservative: add, mul, max, constant powers,
succ / pred. We don't recursively force the inputs to be polynomial e.g.
for size, subtraction, division.
-/

namespace IsPoly

variable {l : Filter α} {n : α → ℕ}

@[nc] theorem succ (h : IsPoly l n x) : IsPoly l n (fun a => (x a).succ) :=
  h.add (.const 1)

@[nc] theorem pred (h : IsPoly l n x) : IsPoly l n (fun a => (x a).pred) := by
  simp only [Nat.pred_eq_sub_one]
  exact predPoly h

theorem sub (h : IsPoly l n x) (y : α → ℕ) : IsPoly l n (fun a => x a - y a) :=
  h.mono (Eventually.of_forall fun _ => Nat.sub_le ..)

theorem div (h : IsPoly l n x) (y : α → ℕ) : IsPoly l n (fun a => x a / y a) :=
  h.mono (Eventually.of_forall fun _ => Nat.div_le_self ..)

theorem mod (h : IsPoly l n x) (y : α → ℕ) : IsPoly l n (fun a => x a % y a) :=
  h.mono (Eventually.of_forall fun _ => Nat.mod_le ..)

theorem size_add (hx : IsPoly l n (fun a => (x a).size)) (hy : IsPoly l n (fun a => (y a).size)) :
    IsPoly l n (fun a => (x a + y a).size) :=
  ((hx.max hy).add (.const _)).mono (Eventually.of_forall fun _ => NC.size_add ..)

theorem size_mul (hx : IsPoly l n (fun a => (x a).size)) (hy : IsPoly l n (fun a => (y a).size)) :
    IsPoly l n (fun a => (x a * y a).size) :=
  (hx.add hy).mono (Eventually.of_forall fun _ => NC.size_mul ..)

end IsPoly

end OAI.MathematicalPhysics.NewtonianGravity.NC
