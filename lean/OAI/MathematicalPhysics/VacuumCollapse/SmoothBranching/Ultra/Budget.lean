module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound

/-!
# Error budgets for asymptotic comparisons

`Budget` is a proper convex subring of the hyperreals. Loosening the meaning
of "constant" to include any element of such a ring is useful e.g. when
arbitrary losses polynomial in a parameter are acceptable. We use
`x ≲[b] y` (bound with such a loss), `x ≺[b] y` (strict version),
`x ≐[b] y` (same order) and `x ≺₀[b] y` (strict or both zero).

`b.uniform`, `b.uniform_little`: an external bound for all hyper-inputs
gives *one* constant working uniformly under `Ev`. No saturation or
cofinality hypotheses needed; this relies on properness of the budget.

We give only a small API for the relations; use `ugrow` for arithmetic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section

/-- A budget of acceptable multiplicative losses. -/
structure Budget where
  /-- This magnitude lies in the budget. -/
  ok : Hy ℝ → Prop
  const (c : ℝ) : ok c
  down {x y : Hy ℝ} : Ev (|x| ≤ |y|) → ok y → ok x
  mul {x y : Hy ℝ} : ok x → ok y → ok (x * y)
  proper : ∃ x : Hy ℝ, ¬ ok x

def Budget.Bound (b : Budget) (x y : Hy ℝ) : Prop :=
  ∃ C : Hy ℝ, b.ok C ∧ Ev (0 < C) ∧ Ev (|x| ≤ C * |y|)

scoped notation:50 x:51 " ≲[" b "] " y:51 => Budget.Bound b x y

def Budget.StrictBound (b : Budget) (x y : Hy ℝ) : Prop := ¬y ≲[b] x

scoped notation:50 x:51 " ≺[" b "] " y:51 => Budget.StrictBound b x y

def Budget.Little (b : Budget) (x y : Hy ℝ) : Prop := Ev (x = 0) ∨ x ≺[b] y
def Budget.SameOrder (b : Budget) (x y : Hy ℝ) : Prop := x ≲[b] y ∧ y ≲[b] x

scoped notation:50 x:51 " ≺₀[" b "] " y:51 => Budget.Little b x y
scoped notation:50 x:51 " ≐[" b "] " y:51 => Budget.SameOrder b x y

namespace Budget

variable (b : Budget) {x y z : Hy ℝ}

theorem of_bound (h : x ≲ y) : x ≲[b] y := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, b.const C, .of_forall hC, h⟩

theorem ok_of_bound (h : x ≲[b] y) (g : b.ok y) : b.ok x := by
  obtain ⟨C, hC, hp, h⟩ := h
  refine b.down ?_ (b.mul hC g)
  filter_upwards [hp, h] with i hp h
  simpa only [abs_mul, abs_of_pos hp] using h

theorem max_ok (h : b.ok x) (g : b.ok y) : b.ok (max x y) := by
  rcases ev_or.mp (show Ev (x ≤ y ∨ y ≤ x) from .of_forall (le_total _ _)) with r | r
  · exact b.down (r.mono fun hi => by rw [max_eq_right hi]) g
  · exact b.down (r.mono fun hi => by rw [max_eq_left hi]) h

theorem abs_ok (h : b.ok x) : b.ok |x| := b.down (.of_forall (abs_abs _).le) h

theorem of_at {C : Hy ℝ} (hC : b.ok C)
    (h : Ev (|x| ≤ C * |y|)) : x ≲[b] y := by
  exact ⟨_, b.max_ok hC (b.const 1), .of_forall (lt_max_of_lt_right one_pos),
    h.mono fun hi => hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))⟩

theorem bound_one : x ≲[b] 1 ↔ b.ok x :=
  ⟨fun h => b.ok_of_bound h (b.const 1), fun h => b.of_at (b.abs_ok h) (.of_forall (by simp))⟩

theorem total (x y : Hy ℝ) : x ≲[b] y ∨ y ≲[b] x :=
  (bound_total x y).imp b.of_bound b.of_bound

theorem proper' : ∃ K : Hy ℝ, Ev (0 < K) ∧ ¬b.ok K := by
  obtain ⟨K, hK⟩ := b.proper
  exact ⟨max |K| 1, .of_forall (lt_max_of_lt_right one_pos), fun h =>
    hK (b.down (.of_forall ((le_max_left _ _).trans (le_abs_self _))) h)⟩

variable {b}

@[refl] theorem Bound.refl (x : Hy ℝ) : x ≲[b] x := b.of_bound .rfl

theorem Bound.trans (h : x ≲[b] y) (g : y ≲[b] z) : x ≲[b] z := by
  obtain ⟨C, hC, hp, h⟩ := h
  obtain ⟨D, hD, -, g⟩ := g
  refine b.of_at (b.mul hC hD) ?_
  filter_upwards [hp, h, g] with i hp h g
  exact (h.trans (mul_le_mul_of_nonneg_left g hp.le)).trans (mul_assoc ..).ge

instance : Trans (Bound b) (Bound b) (Bound b) := ⟨Bound.trans⟩

theorem Bound.mul {w : Hy ℝ} (h : x ≲[b] y) (g : z ≲[b] w) : x*z ≲[b] y*w := by
  obtain ⟨C, hC, -, h⟩ := h
  obtain ⟨D, hD, -, g⟩ := g
  refine b.of_at (b.mul hC hD) ?_
  filter_upwards [h, g] with i h g
  rw [abs_mul, abs_mul, mul_mul_mul_comm]
  exact mul_le_mul h g (abs_nonneg _) ((abs_nonneg _).trans h)

theorem Bound.nz (h : x ≲[b] y) (hx : Ev (x ≠ 0)) : Ev (y ≠ 0) := by
  obtain ⟨C, -, -, h⟩ := h
  filter_upwards [hx, h] with i hx h he
  rw [he, abs_zero, mul_zero] at h
  exact hx (abs_nonpos_iff.mp h)

theorem StrictBound.strict (h : x ≺[b] y) : x ≺ y := mt b.of_bound h
theorem StrictBound.bound (h : x ≺[b] y) : x ≲[b] y := b.of_bound h.strict.bound
theorem StrictBound.nz (h : x ≺[b] y) : Ev (y ≠ 0) := h.strict.nz
theorem StrictBound.little (h : x ≺[b] y) : x ≺₀[b] y := .inr h

/-! ### Comparing budgets -/

@[ext]
theorem ext {b c : Budget} (h : ∀ x : Hy ℝ, b.ok x ↔ c.ok x) : b = c := by
  have he : b.ok = c.ok := funext fun x => propext (h x)
  cases b; cases c; cases he; rfl

instance : PartialOrder Budget where
  le b c := ∀ ⦃x : Hy ℝ⦄, b.ok x → c.ok x
  le_refl _ _ := id
  le_trans _ _ _ h g _ hx := g (h hx)
  le_antisymm _ _ h g := ext fun _ => ⟨fun hx => h hx, fun hx => g hx⟩

instance : _root_.Std.Total ((· ≤ ·) : Budget → Budget → Prop) := by
  constructor
  intro b c
  by_cases h : b ≤ c
  · exact .inl h
  · right
    change ¬∀ ⦃x : Hy ℝ⦄, b.ok x → c.ok x at h
    obtain ⟨y, hy⟩ := not_forall.mp h
    obtain ⟨hb, hc⟩ := Classical.not_imp.mp hy
    intro x hx
    rcases bound_total x y with h | h
    · exact b.ok_of_bound (b.of_bound h) hb
    · exact (hc (c.ok_of_bound (c.of_bound h) hx)).elim

theorem Bound.mono {c : Budget} (h : x ≲[b] y) (g : b ≤ c) : x ≲[c] y := by
  obtain ⟨C, hC, hp, h⟩ := h
  exact ⟨C, g hC, hp, h⟩

/-- The smallest budget (standard big O). -/
def base : Budget where
  ok x := x ≲ 1
  const := Ultra.Bound.const
  down h g := (.of_abs_le h : _ ≲ _).trans g
  mul h g := by simpa only [mul_one] using h.mul g
  proper := by
    refine ⟨fun [UIdx] => (UIdx.index : ℝ), fun h => ?_⟩
    obtain ⟨C, h⟩ := bound_one_iff.mp h
    obtain ⟨n, hn⟩ := exists_nat_gt C
    obtain ⟨i, hi, h⟩ := ((ev_index n).and h).exists_point
    exact hn.not_ge ((Nat.cast_le.mpr hi).trans ((le_abs_self _).trans h))

theorem base_le (b : Budget) : base ≤ b := fun _ h => b.bound_one.mp (b.of_bound h)

theorem bound_base : x ≲[base] y ↔ x ≲ y := by
  refine ⟨?_, base.of_bound⟩
  rintro ⟨C, hC, -, h⟩
  obtain ⟨D, g⟩ := bound_one_iff.mp hC
  refine .of_at D ?_
  filter_upwards [h, g] with i h g
  exact h.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans g) (abs_nonneg _))

theorem strict_base : x ≺[base] y ↔ x ≺ y := not_congr bound_base

theorem little_base : x ≺₀[base] y ↔ x ≺₀ y := by
  rw [Little, strict_base]
  refine ⟨fun h => h.elim (fun g => (bound_zero_iff.mpr g).trans_little .zero)
    Ultra.StrictBound.little, fun h => ?_⟩
  by_cases hx : Ev (x = 0)
  · exact .inl hx
  · exact .inr (h.strict (h.bound.nz (ev_not.mpr hx)))

/-! ### Uniformization -/

private theorem ratio (h : x ≺[b] y) (hx : Ev (x ≠ 0)) :
    ∃ C : Hy ℝ, C ≺[b] 1 ∧ Ev (0 < C) ∧ Ev (|x| ≤ C * |y|) := by
  let C : Hy ℝ := |x| / |y|
  have cp : Ev (0 < C) := by
    filter_upwards [hx, h.nz] with i hx hy
    exact div_pos (abs_pos.mpr hx) (abs_pos.mpr hy)
  have ce : Ev (C * |y| = |x|) := h.nz.mono fun hy => div_mul_cancel₀ _ (abs_ne_zero.mpr hy)
  refine ⟨C, ?_, cp, ce.mono fun e => e.ge⟩
  rintro ⟨D, hD, -, g⟩
  apply h
  refine b.of_at hD ?_
  filter_upwards [cp, ce, g] with i cp ce g
  rw [abs_one, abs_of_pos cp] at g
  simpa only [mul_assoc, one_mul, ce] using mul_le_mul_of_nonneg_right g (abs_nonneg y)

theorem exists_eps (b : Budget) : ∃ C : Hy ℝ, C ≺[b] 1 ∧ Ev (0 < C) := by
  obtain ⟨K, hK⟩ := b.proper
  have h : 1 ≺[b] K := mt b.bound_one.mp hK
  obtain ⟨C, hC, hp, -⟩ := ratio h (.of_forall one_ne_zero)
  exact ⟨C, hC, hp⟩

theorem Little.out (h : x ≺₀[b] y) :
    ∃ C : Hy ℝ, C ≺[b] 1 ∧ Ev (0 < C) ∧ Ev (|x| ≤ C * |y|) := by
  by_cases hx : Ev (x = 0)
  · obtain ⟨C, hC, hp⟩ := b.exists_eps
    refine ⟨C, hC, hp, ?_⟩
    filter_upwards [hp, hx] with i hp hx
    rw [hx, abs_zero]
    exact mul_nonneg hp.le (abs_nonneg _)
  · exact ratio (h.resolve_left hx) (ev_not.mpr hx)

/-- Pick a test point where a monotone predicate is almost hardest to satisfy. -/
private theorem test {α : Type*} (p : α → Prop) (q : α → ℝ → Prop)
    (mono : ∀ x, Monotone (q x)) (K : ℝ) (h : ∃ x, p x) :
    ∃ x, p x ∧ ∀ C : ℝ, 0 < C → C ≤ K → q x C → ∀ y, p y → q y (2*C) := by
  by_cases bad : ∃ x, p x ∧ ¬q x K
  · obtain ⟨x, hx, hq⟩ := bad
    exact ⟨x, hx, fun _ _ hK hc => (hq (mono x hK hc)).elim⟩
  let S := {t | 0 < t ∧ ∃ x, p x ∧ ¬q x t}
  have hb : BddAbove S := by
    use K
    rintro t ⟨-, x, hx, hq⟩
    exact le_of_not_ge fun ht => bad ⟨x, hx, fun g => hq (mono x ht g)⟩
  by_cases hs : S.Nonempty
  · obtain ⟨u, hu⟩ := id hs
    have hsup : 0 < sSup S := hu.1.trans_le (le_csSup hb hu)
    obtain ⟨t, ⟨-, x, hx, hq⟩, ht⟩ := exists_lt_of_lt_csSup hs (half_lt_self hsup)
    refine ⟨x, hx, ?_⟩
    intro C hp _ hc y hy
    have hC : sSup S < 2*C := (div_lt_iff₀' zero_lt_two).mp (ht.trans (lt_of_not_ge fun g =>
      hq (mono x g hc)))
    by_contra hn
    exact hC.not_ge (le_csSup hb ⟨mul_pos zero_lt_two hp, y, hy, hn⟩)
  · obtain ⟨x, hx⟩ := h
    refine ⟨x, hx, ?_⟩
    intro C hp _ _ y hy
    by_contra hn
    exact hs ⟨2*C, mul_pos zero_lt_two hp, y, hy, hn⟩

variable {α : Hy (Type*)} [∀ [UIdx], Nonempty α]
variable (b) (p : [UIdx] → α → Prop) (f g : [UIdx] → α → ℝ)

private theorem uniformAux (admissible : Hy ℝ → Prop)
    (exists_pos : ∃ C : Hy ℝ, admissible C ∧ Ev (0 < C))
    (twice : ∀ C : Hy ℝ, admissible C → admissible (2*C))
    (ok : ∀ C : Hy ℝ, admissible C → b.ok C)
    (h : ∀ x : ([UIdx] → α), Ev (p x) → ∃ C : Hy ℝ, admissible C ∧ Ev (0 < C) ∧
      Ev (|f x| ≤ C * |g x|)) :
    ∃ C : Hy ℝ, admissible C ∧ Ev (0 < C) ∧ Ev (∀ y, p y → |f y| ≤ C * |g y|) := by
  by_cases hex : Ev (∃ x, p x)
  swap
  · obtain ⟨C, hC, hp⟩ := exists_pos
    exact ⟨C, hC, hp, (ev_not.mpr hex).mono fun hn y hy => (hn ⟨y, hy⟩).elim⟩
  obtain ⟨K, hk, hK⟩ := b.proper'
  have : Ev (∃ x, p x ∧ ∀ C : ℝ, 0 < C → C ≤ K → |f x| ≤ C * |g x| →
      ∀ y, p y → |f y| ≤ 2*C * |g y|) := by
    filter_upwards [hex] with i hi
    refine test p (fun x C => |f x| ≤ C * |g x|) ?_ K hi
    exact fun x _ _ hle h => h.trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _))
  obtain ⟨x, hx⟩ := ev_exists'.mp this
  obtain ⟨C, hC, hp, h⟩ := h x hx.left
  have hs : C ≺[b] K := fun h => hK (b.ok_of_bound h (ok _ hC))
  refine ⟨2*C, twice C hC, hp.mono (mul_pos zero_lt_two), ?_⟩
  filter_upwards [hx.right, hp, h, hs.strict.lt, hk] with i test hp h hlt hk
  rw [abs_of_pos hp, abs_of_pos hk] at hlt
  exact test C hp hlt.le h

theorem uniform (h : ∀ x : ([UIdx] → α), Ev (p x) → f x ≲[b] g x) :
    ∃ C : Hy ℝ, b.ok C ∧ Ev (0 < C) ∧ Ev (∀ y, p y → |f y| ≤ C * |g y|) :=
  uniformAux b p f g b.ok ⟨1, b.const 1, .of_forall one_pos⟩
    (fun _ h => b.mul (b.const 2) h) (fun _ => id) h

theorem uniform_little (h : ∀ x : ([UIdx] → α), Ev (p x) → f x ≺₀[b] g x) :
    ∃ C : Hy ℝ, C ≺[b] 1 ∧ Ev (0 < C) ∧ Ev (∀ y, p y → |f y| ≤ C * |g y|) :=
  uniformAux b p f g (fun C => C ≺[b] 1) b.exists_eps
    (fun _ h g => h (g.trans (b.of_bound (.const_mul _ .rfl))))
    (fun _ h => b.bound_one.mp h.bound)
    (fun x hx => (h x hx).out)

end Budget

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
