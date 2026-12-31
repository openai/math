module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow.Linear
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rules for `ugrow`
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

set_option autoImplicit false

@[expose] public section

noncomputable section

open Real

/-! Convert multiplicative comparisons to additive comparisons. -/

lemma via_eq {b : Budget} {x y z w : Hy ℝ} (h : z ≲[b] w)
    (hx : Ev (x = z)) (hy : Ev (y = w)) : x ≲[b] y :=
  (b.of_bound (.of_ev_eq hx)).trans (h.trans (b.of_bound (.of_ev_eq (hy.mono fun h => h.symm))))

def tol (b : Budget) : Tolerance where
  le x y := exp x ≲[b] exp y
  of_le h := b.of_bound (.of_le (.of_forall (exp_pos _).le) (h.mono fun h => exp_le_exp.mpr h))
  trans := Budget.Bound.trans
  add h g := via_eq (h.mul g) (.of_forall (exp_add ..)) (.of_forall (exp_add ..))

lemma sub_base (b : Budget) : Tolerance.Sub (tol Budget.base) (tol b) :=
  fun _ _ h => Budget.Bound.mono h (Budget.base_le b)

lemma sub_tol (b c : Budget) (h : b ≤ c) : Tolerance.Sub (tol b) (tol c) :=
  fun _ _ g => Budget.Bound.mono g h

lemma sub_trans (a b c : Tolerance) (h : a.Sub b) (g : b.Sub c) : a.Sub c :=
  fun _ _ k => g (h k)

def NZ (x : Seq) : Prop := Ev (x inferInstance ≠ 0)
def P (x : Seq) : Prop := Ev (0 ≤ x inferInstance)
def N (x : Seq) : Prop := Ev (x inferInstance ≤ 0)
def v (x : Seq) : Seq := fun i => log (x i)

lemma support (x : Seq) : (P x ∧ N x) ∨ NZ x := by
  by_cases h : Ev (x inferInstance = 0)
  · exact .inl ⟨h.mono fun hi => hi.ge, h.mono fun hi => hi.le⟩
  · exact .inr (ev_not.mpr h)

lemma sign (x : Seq) :
    (NZ x → P x ∨ N x) ∧ (NZ x → P x → N x → False) := by
  constructor
  · intro _
    exact (ev_or.mp (Ev.of_forall (le_total _ _)))
  · intro h p n
    obtain ⟨_, h, p, n⟩ := Ev.exists_point (Ev.and h (Ev.and p n))
    exact h (le_antisymm n p)

local notation "weak " b:arg x:arg y:arg => (NZ x → NZ y ∧ Le b (v x) (v y))
local notation "notweak " b:arg x:arg y:arg => (NZ x ∧ (NZ y → ¬ Le b (v x) (v y)))

lemma tol_iff (b : Budget) (x y : Seq) (hx : NZ x) (hy : NZ y) :
    Le (tol b) (v x) (v y) ↔ @x ≲[b] @y := by
  change (exp (log (x inferInstance)) ≲[b] exp (log (y inferInstance))) ↔ _
  constructor <;> rintro ⟨C, hC, hp, h⟩ <;> refine ⟨C, hC, hp, ?_⟩
  all_goals
    filter_upwards [hx, hy, h] with i hx hy h
    simpa only [exp_log_eq_abs hx, exp_log_eq_abs hy, abs_abs] using h

lemma ofBudget (b : Budget) (x y : Seq) (h : @x ≲[b] @y) : weak (tol b) x y :=
  fun hx => ⟨h.nz hx, (tol_iff b x y hx (h.nz hx)).mpr h⟩

lemma ofNotBudget (b : Budget) (x y : Seq) (h : ¬@x ≲[b] @y) : notweak (tol b) x y :=
  have hx : NZ x := Budget.StrictBound.nz h
  ⟨hx, fun hy => mt (tol_iff b x y hx hy).mp h⟩

lemma ofBound (x y : Seq) (h : @x ≲ @y) : weak (tol Budget.base) x y :=
  ofBudget _ _ _ (Budget.bound_base.mpr h)

lemma ofNotBound (x y : Seq) (h : ¬@x ≲ @y) : notweak (tol Budget.base) x y :=
  ofNotBudget _ _ _ (mt Budget.bound_base.mp h)

-- The rule engine reads conclusions syntactically after instantiating rules.
-- In particular "weak" and "equal" here must be notation, not abbrevs.

local notation "equal " x:arg y:arg => Le Tolerance.exact x y ∧ Le Tolerance.exact y x

lemma equal_of {x y : Seq} (h : Ev (x inferInstance = y inferInstance)) : equal x y :=
  ⟨h.mono (fun h => h.le), h.mono (fun h => h.ge)⟩

def one : Seq := fun _ => 1
def times (x y : Seq) : Seq := fun i => x i * y i
def inv (x : Seq) : Seq := fun i => (x i)⁻¹

lemma invRule (x : Seq) :
    (NZ x → NZ (inv x)) ∧ (NZ (inv x) → NZ x) ∧
    equal (plus (v x) (v (inv x))) nil ∧
    (P x → P (inv x)) ∧ (N x → N (inv x)) ∧ (P (inv x) → P x) ∧ (N (inv x) → N x) := by
  have he : equal (plus (v x) (v (inv x))) nil := by
    apply equal_of
    exact Ev.of_forall (by simp [plus, v, inv, log_inv, nil])
  simpa [P, N, NZ, inv] using he

lemma mulRule (x y : Seq) :
    (NZ (times x y) → NZ x ∧ NZ y ∧ equal (v (times x y)) (plus (v x) (v y))) ∧
    (NZ x → NZ y → NZ (times x y)) ∧
    (P x → P y → P (times x y)) ∧ (P x → N y → N (times x y)) ∧
    (N x → P y → N (times x y)) ∧ (N x → N y → P (times x y)) := by
  have iff : NZ (times x y) ↔ NZ x ∧ NZ y := by simp [NZ, times, ev_and]
  refine ⟨fun h => ?_, fun h g => iff.mpr ⟨h, g⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hx, hy⟩ := iff.mp h
    refine ⟨hx, hy, equal_of ?_⟩
    filter_upwards [hx, hy] with _ using log_mul
  · intro h g; filter_upwards [h, g] with _ using mul_nonneg
  · intro h g; filter_upwards [h, g] with _ using mul_nonpos_of_nonneg_of_nonpos
  · intro h g; filter_upwards [h, g] with _ using mul_nonpos_of_nonpos_of_nonneg
  · intro h g; filter_upwards [h, g] with _ using mul_nonneg_of_nonpos_of_nonpos

local notation "either " x:arg y:arg z:arg => (NZ x →
    (NZ y ∧ Le (tol Budget.base) (v x) (v y)) ∨ (NZ z ∧ Le (tol Budget.base) (v x) (v z)))

lemma either_of (x y z : Seq) (h : @x ≲ @y ∨ @x ≲ @z) : either x y z :=
  fun hx => h.imp (fun g => ofBound _ _ g hx) (fun g => ofBound _ _ g hx)

lemma addRule (x y : Seq) :
    (either (plus x y) x y) ∧ (either x (plus x y) y) ∧ (either y (plus x y) x) := by
  let z := plus x y
  refine ⟨either_of _ _ _ ?_, either_of _ _ _ ?_, either_of _ _ _ ?_⟩
  · rcases bound_total @x @y with h | h
    · exact .inr (h.add .rfl)
    · exact .inl (.add .rfl h)
  · have hx : @x ≲ z inferInstance - y inferInstance :=
      .of_ev_eq (Ev.of_forall (add_sub_cancel_right ..).symm)
    rcases bound_total @z @y with h | h
    · exact .inr (hx.trans (h.sub .rfl))
    · exact .inl (hx.trans (.sub .rfl h))
  · have hy : @y ≲ z inferInstance - x inferInstance :=
      .of_ev_eq (Ev.of_forall (add_sub_cancel_left ..).symm)
    rcases bound_total @z @x with h | h
    · exact .inr (hy.trans (h.sub .rfl))
    · exact .inl (hy.trans (.sub .rfl h))

lemma exact_of {x y : Seq} (h : Ev (|x inferInstance| ≤ |y inferInstance|)) :
    weak Tolerance.exact x y := by
  intro g
  refine ⟨?_, ?_⟩
  · filter_upwards [h, g] with i h g
    exact abs_pos.mp ((abs_pos.mpr g).trans_le h)
  · change Ev (log (x inferInstance) ≤ log (y inferInstance))
    filter_upwards [h, g] with i h g
    simpa only [log_abs] using log_le_log (abs_pos.mpr g) h

lemma exact_of_lt {x y : Seq} (h : Ev (|x inferInstance| < |y inferInstance|)) :
    notweak Tolerance.exact y x := by
  refine ⟨?_, fun g => ?_⟩
  · filter_upwards [h] with i h
    exact abs_pos.mp ((abs_nonneg _).trans_lt h)
  · change ¬ Ev (log (y inferInstance) ≤ log (x inferInstance))
    apply ev_not.mp
    filter_upwards [h, g] with i h g
    exact not_le.mpr (by simpa only [log_abs] using log_lt_log (abs_pos.mpr g) h)

local notation "domin " x:arg y:arg z:arg =>
  (NZ x → NZ z ∧ Le Tolerance.exact (v x) (v z) ∧
    (NZ y → ¬ Le Tolerance.exact (v z) (v x)))

local notation "bothPos " A:arg B:arg C:arg x:arg y:arg z:arg =>
  (A x → B y → C z ∧ domin x y z ∧ domin y x z)

lemma dom_plus {x y z : Seq}
    (h : Ev (|x inferInstance| + |y inferInstance| = |z inferInstance|)) : domin x y z := by
  intro hx
  have ⟨hz, g⟩ := exact_of (x := x) (y := z)
    (h.mono fun h => (le_add_of_nonneg_right (abs_nonneg _)).trans h.le) hx
  refine ⟨hz, g, fun hy => (exact_of_lt ?_).2 hx⟩
  filter_upwards [h, hy] with i h hy
  exact (lt_add_of_pos_right _ (abs_pos.mpr hy)).trans_le h.le

lemma pair_plus {x y z : Seq} {c : Prop}
    (h : c ∧ Ev (|x inferInstance| + |y inferInstance| = |z inferInstance|)) :
    c ∧ domin x y z ∧ domin y x z :=
  ⟨h.1, dom_plus h.2, dom_plus (h.2.mono fun g => (add_comm _ _).trans g)⟩

lemma addSigns (x y : Seq) :
    (bothPos P P P x y (plus x y)) ∧
    (bothPos N N N x y (plus x y)) ∧
    (bothPos P N P (plus x y) x y) ∧
    (bothPos N P N (plus x y) x y) ∧
    (bothPos P N P (plus x y) y x) ∧
    (bothPos N P N (plus x y) y x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro h g
    apply pair_plus
    simp only [P, N] at *
    rw [← ev_and]
    filter_upwards [h, g] with i h g
    simp only [plus, Pi.add_apply] at *
    grind [abs_of_nonneg, abs_of_nonpos]

def EL (x y : Seq) : Prop := Ev (x inferInstance ≤ y inferInstance)
def ET (x y : Seq) : Prop := Ev (x inferInstance < y inferInstance)
def EE (x y : Seq) : Prop := Ev (x inferInstance = y inferInstance)
def EN (x y : Seq) : Prop := Ev (x inferInstance ≠ y inferInstance)

lemma notEL (x y : Seq) (h : ¬EL x y) : ET y x :=
  (ev_not.mpr h).mono (fun h => not_le.mp h)

lemma notET (x y : Seq) (h : ¬ET x y) : EL y x :=
  (ev_not.mpr h).mono (fun h => not_lt.mp h)

lemma notEE (x y : Seq) (h : ¬EE x y) : EN x y := ev_not.mpr h
lemma notEN (x y : Seq) (h : ¬EN x y) : EE x y :=
  (ev_not.mpr h).mono (fun h => not_not.mp h)

lemma eqRule (x y : Seq) (h : EE x y) :
    (P x → P y) ∧ (N x → N y) ∧ (P y → P x) ∧ (N y → N x) ∧
    (NZ x → NZ y) ∧ (NZ y → NZ x) ∧ equal (v x) (v y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, equal_of (Ev.mono h fun g => congrArg log g)⟩
  all_goals
    intro g
    filter_upwards [g, h] with i g h
    simpa only [h] using g

lemma neRule (x y : Seq) (h : EN x y) :
    (P x → N x → NZ y) ∧ (P y → N y → NZ x) ∧ (ET x y ∨ ET y x) := by
  refine ⟨?_, ?_, ev_or.mp (Ev.mono h fun g => lt_or_gt_of_ne g)⟩
  · intro p n
    filter_upwards [h, p, n] with i h p n e
    exact h ((le_antisymm n p).trans e.symm)
  · intro p n
    filter_upwards [h, p, n] with i h p n e
    exact h (e.trans (le_antisymm p n))

lemma leRule (x y : Seq) (h : EL x y) :
    (P x → P y ∧ weak Tolerance.exact x y) ∧ (N y → N x ∧ weak Tolerance.exact y x) := by
  constructor
  · intro p
    refine ⟨?_, exact_of ?_⟩
    · filter_upwards [p, h] with i using le_trans
    · filter_upwards [p, h] with i p h
      exact (abs_of_nonneg p).le.trans (h.trans (le_abs_self _))
  · intro n
    refine ⟨?_, exact_of ?_⟩
    · filter_upwards [h, n] with i using le_trans
    · filter_upwards [h, n] with i h n
      exact (abs_of_nonpos n).le.trans ((neg_le_neg h).trans (neg_le_abs _))

lemma ltRule (x y : Seq) (h : ET x y) :
    (P x → P y ∧ notweak Tolerance.exact y x) ∧
    (N y → N x ∧ notweak Tolerance.exact x y) ∧
    ((N x ∧ NZ x) ∨ (P y ∧ NZ y)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    refine ⟨?_, exact_of_lt ?_⟩
    · filter_upwards [p, h] with i p h using le_trans p h.le
    · filter_upwards [p, h] with i p h
      exact (abs_of_nonneg p).le.trans_lt (h.trans_le (le_abs_self _))
  · intro n
    refine ⟨?_, exact_of_lt ?_⟩
    · filter_upwards [h, n] with i h n using le_trans h.le n
    · filter_upwards [h, n] with i h n
      exact (abs_of_nonpos n).le.trans_lt ((neg_lt_neg h).trans_le (neg_le_abs _))
  · unfold N P NZ
    rw [← ev_and, ← ev_and, ← ev_or]
    filter_upwards [h] with i h
    rcases lt_or_ge (x i) 0 with g | g
    · exact .inl ⟨g.le, g.ne⟩
    · exact .inr ⟨(g.trans_lt h).le, (g.trans_lt h).ne'⟩

-- Mapping input formulas into rule form.

variable (p q r s : Prop)
lemma copy : p → p := id
lemma andMap (h : p → r) (g : q → s) : p ∧ q → r ∧ s := And.imp h g
lemma orMap (h : p → r) (g : q → s) : p ∨ q → r ∨ s := Or.imp h g
lemma andNot (h : ¬p → r) (g : ¬q → s) : ¬(p ∧ q) → r ∨ s := by tauto
lemma orNot (h : ¬p → r) (g : ¬q → s) : ¬(p ∨ q) → r ∧ s := by tauto
lemma notNot (h : p → r) : ¬¬p → r := fun g => h (not_not.mp g)

lemma via (e : p ↔ q) (h : q → r) : p → r := fun g => h (e.mp g)
lemma viaNot (e : p ↔ q) (h : ¬q → r) : ¬p → r := fun g => h (mt e.mpr g)

lemma toEv : p ↔ Ev p := ev_const.symm

lemma littleRule (b : Budget) (x y : Seq) (h : @x ≺₀[b] @y) :
    NZ x → NZ y ∧ ¬ Le (tol b) (v y) (v x) := by
  intro hx
  have g := ofNotBudget _ _ _ (h.resolve_left (ev_not.mp hx))
  exact ⟨g.1, g.2 hx⟩

lemma notLittleRule (b : Budget) (x y : Seq) (h : ¬ @x ≺₀[b] @y) :
    NZ x ∧ (NZ y → Le (tol b) (v y) (v x)) := by
  have hb : @y ≲[b] @x := of_not_not (fun g => h (.inr g))
  exact ⟨ev_not.mpr (fun g => h (.inl g)), fun hy => (ofBudget _ _ _ hb hy).2⟩

lemma littleTo (x y : Seq) : @x ≺₀ @y ↔ @x ≺₀[Budget.base] @y := Budget.little_base.symm

lemma okTo (b : Budget) (x : Seq) : b.ok @x ↔ @x ≲[b] 1 := b.bound_one.symm

/-! ### More operations -/

lemma constRule (x : Seq) (c : ℝ) (h : x = fun _ => c) :
    Le (tol Budget.base) (v x) nil ∧ Le (tol Budget.base) nil (v x) := by
  subst x
  change exp (log c) ≲[Budget.base] exp 0 ∧ exp 0 ≲[Budget.base] exp (log c)
  rw [exp_zero, Budget.bound_base, Budget.bound_base]
  exact ⟨.const _, .of_big (Asymptotics.isBigO_const_const _ (exp_pos _).ne' _)⟩

def neg (x : Seq) : Seq := fun i => -x i
def mag (x : Seq) : Seq := fun i => |x i|

local notation "same " x:arg y:arg => ((NZ x → NZ y) ∧ (NZ y → NZ x))

lemma negRule (x : Seq) :
    same x (neg x) ∧ equal (v x) (v (neg x)) ∧
    (P x → N (neg x)) ∧ (N x → P (neg x)) ∧
    (P (neg x) → N x) ∧ (N (neg x) → P x) := by
  have he : equal (v x) (v (neg x)) :=
    equal_of (.of_forall (log_neg_eq_log _).symm)
  simpa [neg, P, N, NZ] using he

lemma magRule (x : Seq) :
    same x (mag x) ∧ P (mag x) ∧ equal (v (mag x)) (v x) :=
  ⟨by simp [mag, NZ], Ev.of_forall (abs_nonneg _), equal_of (.of_forall (log_abs _))⟩

-- Nonnegative rationals as literals; n, d needn't be coprime.

def nat (n : ℕ) : Seq := fun _ => n
def decimal (n : ℕ) (b : Bool) (e : ℕ) : Seq := fun _ => OfScientific.ofScientific n b e
def Lit (x : Seq) (n d : ℕ) : Prop := 0 < d ∧ ∀ i, x i = (n : ℝ) / d

lemma nilLit : Lit nil 0 1 := ⟨by decide, by simp [nil]⟩
lemma oneLit : Lit one 1 1 := ⟨by decide, by simp [one]⟩
lemma natLit (n : ℕ) : Lit (nat n) n 1 := ⟨by decide, by simp [nat]⟩

lemma decimalLit (n e : ℕ) : Lit (decimal n true e) n (Nat.pow 10 e) := by
  change Lit _ _ (10 ^ e)
  exact ⟨pow_pos (by decide) e, by simp [decimal, NNRatCast.ofScientific_eq_ite, NNRat.cast_divNat]⟩

lemma shiftLit (n e : ℕ) : Lit (decimal n false e) (n.mul (Nat.pow 10 e)) 1 := by
  change Lit _ (n * 10 ^ e) 1
  exact ⟨by decide, by simp [decimal, NNRatCast.ofScientific_eq_ite]⟩

lemma litZero (x : Seq) (d : ℕ) (h : Lit x 0 d) : P x ∧ N x :=
  ⟨Ev.of_forall (by simp [h.2]), Ev.of_forall (by simp [h.2])⟩

lemma lit_pos (x : Seq) (n d : ℕ) (h : Lit x (n+1) d) (i : UIdx) : 0 < x i :=
  h.2 i ▸ div_pos (by positivity) (Nat.cast_pos.mpr h.1)

lemma litPos (x : Seq) (n d : ℕ) (h : Lit x n.succ d) : P x ∧ NZ x :=
  ⟨Ev.of_forall (lit_pos _ _ _ h _).le, Ev.of_forall (lit_pos _ _ _ h _).ne'⟩

lemma litEq (x : Seq) (n : ℕ) (h : Lit x n n) : equal (v x) nil :=
  equal_of (.of_forall (by simp [v, nil, h.2, (Nat.cast_pos (α := ℝ)).mpr h.1 |>.ne']))

lemma litLt (x : Seq) (n d : ℕ) (h : Lit x n.succ d) (e : (n.succ.succ).ble d = true) :
    ¬ Le Tolerance.exact nil (v x) := by
  change ¬ Ev (0 ≤ log (x inferInstance))
  rw [Nat.ble_eq] at e
  have hx (i : UIdx) : x i < 1 := by
    rw [h.2, div_lt_one (Nat.cast_pos.mpr h.1)]
    exact Nat.cast_lt.mpr e
  exact ev_not.mp (.of_forall (log_neg (lit_pos _ _ _ h _) (hx _)).not_ge)

lemma litGt (x : Seq) (n d : ℕ) (h : Lit x n d) (e : d.succ.ble n = true) :
    ¬ Le Tolerance.exact (v x) nil := by
  change ¬ Ev (log (x inferInstance) ≤ 0)
  rw [Nat.ble_eq] at e
  have hx (i : UIdx) : 1 < x i := by
    rw [h.2, one_lt_div (Nat.cast_pos.mpr h.1)]
    exact Nat.cast_lt.mpr e
  exact ev_not.mp (.of_forall (log_pos (hx _)).not_ge)

lemma rflTrue : true = true := rfl

def pow (x : Seq) (n : ℕ) : Seq := fun i => x i ^ n

lemma powRule (x : Seq) (n : ℕ) (e : Nat.ble 1 n = true) :
    same x (pow x n) ∧ equal (v (pow x n)) (mul n (v x)) := by
  rw [Nat.ble_eq] at e
  have h : n ≠ 0 := Nat.ne_of_gt e
  exact ⟨by simp [NZ, pow, pow_ne_zero_iff h], equal_of (.of_forall (log_pow ..))⟩

lemma powEven (x : Seq) (n : ℕ) (e : n % 2 = 0) : P (pow x n) :=
  Ev.of_forall ((Nat.even_iff.mpr e).pow_nonneg _)

lemma powOdd (x : Seq) (n : ℕ) (e : n % 2 = 1) :
    (P x → P (pow x n)) ∧ (N x → N (pow x n)) ∧
    (P (pow x n) → P x) ∧ (N (pow x n) → N x) := by
  have h := Nat.odd_iff.mpr e
  simp [P, N, pow, h.pow_nonneg_iff, h.pow_nonpos_iff]

lemma rflNat (n : ℕ) : n = n := rfl

def root (x : Seq) : Seq := fun i => √(x i)

lemma rootRule (x : Seq) :
    P (root x) ∧ (NZ (root x) → P x ∧ NZ x) ∧
    (P x → (NZ x → NZ (root x)) ∧ equal (v x) (plus (v (root x)) (v (root x)))) := by
  refine ⟨Ev.of_forall (sqrt_nonneg _), ?_, ?_⟩
  · intro h
    have g : Ev (0 < x inferInstance) :=
      Ev.mono h (fun h => sqrt_pos.mp (lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm h)))
    exact ⟨g.mono fun h => h.le, g.mono fun h => h.ne'⟩
  · intro h
    refine ⟨?_, equal_of ?_⟩
    · intro hx
      filter_upwards [h, hx] with i h hx
      exact (sqrt_ne_zero h).mpr hx
    · filter_upwards [h] with i h
      simp [v, plus, root, log_sqrt h, add_halves]

def power (x y : Seq) : Seq := fun i => x i ^ y i

lemma powerRule (x y : Seq) :
    P x → P (power x y) ∧ equal (v (power x y)) (times (v x) y) ∧
    (NZ x → NZ (power x y)) ∧ (NZ (power x y) → NZ y → NZ x) ∧
    (P y → N y → NZ (power x y)) := by
  intro h
  refine ⟨Ev.mono h fun h => rpow_nonneg h _, equal_of ?_, ?_, ?_, ?_⟩
  · filter_upwards [h] with i h
    change log (x i ^ y i) = log (x i) * y i
    rcases h.eq_or_lt with e | g
    · rw [← e]
      by_cases z : y i = 0 <;> simp [z]
    · rw [log_rpow g, mul_comm]
  · intro hx
    filter_upwards [h, hx] with i h hx
    exact (rpow_pos_of_pos (h.lt_of_ne (Ne.symm hx)) _).ne'
  · intro hp hy
    filter_upwards [hp, hy] with i hp hy hx
    exact hp (by simp [power, hx, hy])
  · intro hp hn
    filter_upwards [hp, hn] with i hp hn
    simp [power, le_antisymm hn hp]

-- Log times exponent: expand rational-linear dependence on the exponent by
-- pushing scalar factors to the right. Auxiliary products are more LP variables.

lemma expandAdd (z x y : Seq) :
    equal (times z (plus x y)) (plus (times z x) (times z y)) :=
  equal_of (.of_forall (mul_add ..))

lemma expandNeg (z x : Seq) :
    equal (plus (times z (neg x)) (times z x)) nil :=
  equal_of (.of_forall (by simp [plus, times, neg, nil]))

lemma expandRight (z x y : Seq) :
    equal (times z (times x y)) (times (times z x) y) :=
  equal_of (.of_forall (mul_assoc ..).symm)

lemma expandLeft (z x y : Seq) :
    equal (times z (times x y)) (times (times z y) x) :=
  equal_of (.of_forall (by intro; unfold times; rw [mul_assoc, mul_comm (x _)]))

lemma expandInv (z x : Seq) :
    (NZ x → equal (times (times z (inv x)) x) z) ∧
    (P x → N x → equal (times z (inv x)) nil) :=
  ⟨fun h => equal_of (Ev.mono h fun h => inv_mul_cancel_right₀ h _),
    fun p n => equal_of ((Ev.and p n).mono fun h =>
      by simp [times, inv, nil, le_antisymm h.2 h.1])⟩

lemma expandLit (z x : Seq) (n d : ℕ) (h : Lit x n d) :
    equal (mul d (times z x)) (mul n z) := by
  apply equal_of
  apply Ev.of_forall
  intro i
  have hd := (Nat.cast_pos (α := ℝ)).mpr h.1
  rw [mul, times, mul, h.2]
  rw [mul_left_comm, mul_div_cancel₀ _ hd.ne', mul_comm]

lemma constRfl (x : Seq) : x = x := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
