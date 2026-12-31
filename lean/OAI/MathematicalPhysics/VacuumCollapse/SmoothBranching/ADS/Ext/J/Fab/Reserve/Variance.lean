module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.SoloStation

/-!
# Reserve: satellite jig

We use trains on two of the positive principal branches. Most
satellites go on one branch. There is also an internal pair (the
last satellite on each branch), bonded to one another.

This module chooses some constants governing the angles of
the satellites. There are no arithmetic or angular requirements
on them except for some simple inequalities and irrationality.
We also prepare the one-parameter variation of angles we'll use
to open gaps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Reserve

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped DPrice ZoomCalc.ZMove

section
open ZoomCalc Plane Det

abbrev Principal := Fin 5

def left : Principal := 0
def right : Principal := 2
def Owned (i : Principal) : Prop := i = left ∨ i = right

theorem separate : left ≠ right := by decide

/-- Choices for satellite angles. Each satellite has a mark in
[0, 1]. Also increments for making the private mates. -/
structure Jig (N : ℕ) where
  a : Fin N
  b : Fin N
  base : ℝ
  mark : Fin N → ℝ
  extra : Quire N → ℝ

namespace Jig

variable {N : ℕ} (j : Jig N)

def train : Train N := fun i => if i = j.b then right else left

section
variable {F : Type} [Field F]

def lower (x : F) := (x - x⁻¹) / 2
def upper (x : F) := (x + x⁻¹) / 2
def step (x : F) := x / (x + 1)
end

def w₀ (i : Fin N) :=
  if i = j.b then lower j.base else upper j.base + j.mark i

def lead (i : Fin N) := ((j.w₀ i) ^ 2)⁻¹

abbrev Keys (N : ℕ) := Fin N ⊕ Quire N

def price : Keys N → ℝ := Sum.elim j.lead j.extra

structure Good (t : ℝ) : Prop where
  pos : 0 < t
  large : 10 < j.base
  alast (i : Fin N) : i ≠ j.b → i ≤ j.a
  blast (i : Fin N) : i ≤ j.b
  first : j.mark j.a = 0
  last : j.mark j.b = 1
  range (i : Fin N) : 0 ≤ j.mark i ∧ j.mark i ≤ 1
  ratio : j.lead j.b < (1 + t) * j.lead j.a
  extra_pos (k : Quire N) : 0 < j.extra k
  extra_small (k : Quire N) (i : Fin N) : j.extra k < t * j.lead i
  independent (z : Keys N → ℤ) : ∑ k, z k * j.price k = 0 → ∀ k, z k = 0
  interior (i : Fin N) : i ≠ j.a → i ≠ j.b → j.mark i < 1

private theorem avoid {a b : ℝ} {f : ℝ → ℝ} (hab : a < b) (inj : Set.InjOn f (Set.Ioo a b))
    (s : Set ℝ) (hs : s.Countable) : ∃ x ∈ Set.Ioo a b, f x ∉ s := by
  obtain ⟨x, hx, hn⟩ := Solo.Plan.avoid hab (hs.image (Function.invFunOn f (Set.Ioo a b)))
  exact ⟨x, hx, fun hf => hn ⟨_, hf, inj.leftInvOn_invFunOn hx⟩⟩

/-- A finite set of independent reals may be extended with
independence. Each new choice is allowed to have arbitrary
constraints, as long as we can avoid any given countable set. -/
private theorem extend {ι : Type} [Fintype ι] (initial : Finset ι)
    (P : ι → ℝ → Prop) (f : ι → ℝ → ℝ) (x₀ : ι → ℝ)
    (start : ∀ i ∈ initial, P i (x₀ i))
    (basis : ∀ z : ι → ℤ, ∑ i ∈ initial, z i * f i (x₀ i) = 0 → ∀ i ∈ initial, z i = 0)
    (build : ∀ i ∉ initial, ∀ s : Set ℝ, s.Countable → ∃ x, P i x ∧ f i x ∉ s) :
    ∃ x : ι → ℝ, (∀ i, P i (x i)) ∧
      ∀ z : ι → ℤ, ∑ i, z i * f i (x i) = 0 → ∀ i, z i = 0 := by
  classical
  suffices ∀ w : Finset ι, ∃ x : ι → ℝ, (∀ i ∈ w ∪ initial, P i (x i)) ∧
      ∀ z : ι → ℤ, ∑ i ∈ w ∪ initial, z i * f i (x i) = 0 →
        ∀ i ∈ w ∪ initial, z i = 0 by
    simpa [show Finset.univ ∪ initial = Finset.univ by ext; simp] using this Finset.univ
  intro w
  induction w using Finset.induction_on with
  | empty =>
      rw [Finset.empty_union]
      exact ⟨_, start, basis⟩
  | insert i w hi ih =>
      rw [Finset.insert_union]
      by_cases him : i ∈ w ∪ initial
      · rwa [Finset.insert_eq_of_mem him]
      obtain ⟨x, p, ind⟩ := ih
      let v (z : ι → ℤ) := ∑ k ∈ w ∪ initial, z k * f k (x k)
      obtain ⟨y, py, nb⟩ := build i (fun h => him (Finset.mem_union_right _ h)) _
        (Set.countable_range (fun z => - v z / z i))
      have other (k) (hk : k ∈ w ∪ initial) : Function.update x i y k = x k :=
        Function.update_of_ne (fun (h : k = i) => him (h ▸ hk)) _ _
      refine ⟨Function.update x i y, ?_, ?_⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | h
        · rwa [Function.update_self]
        · rw [other k h]; exact p _ h
      intro z eq k hk
      rw [Finset.sum_insert him, Function.update_self, Finset.sum_congr rfl
        (g := fun k => z k * f k (x k)) (fun k h => by rw [other k h])] at eq
      change z i * f i y + v z = 0 at eq
      have h : z i = 0 := by
        by_contra hn
        exact nb ⟨z, (div_eq_iff (Int.cast_ne_zero.mpr hn)).mpr (by linarith)⟩
      simp only [h, Int.cast_zero, zero_mul, zero_add] at eq
      rcases Finset.mem_insert.mp hk with rfl | h
      · exact h
      · exact ind z eq _ h

section
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {x y : F}

theorem spread (hx : 10 < x) :
    1 < lower x ∧ lower x < upper x ∧ (1 : F) / 2 < step x := by
  have p : 0 < x := by linarith
  have q := inv_pos.mpr p
  have r : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  unfold lower upper step
  exact ⟨by linarith, by linarith, (lt_div_iff₀ (by linarith : 0 < x + 1)).mpr (by linarith)⟩

theorem lower_pos (hx : 10 < x) : 0 < lower x := zero_lt_one.trans (spread hx).1

theorem upper_pos (hx : 10 < x) : 0 < upper x := (lower_pos hx).trans (spread hx).2.1

theorem square_diff (hx : x ≠ 0) : upper x ^ 2 - lower x ^ 2 = 1 := by
  unfold lower upper
  field_simp
  ring

theorem difference (x : F) : upper x - lower x = x⁻¹ := by
  unfold lower upper; ring

private theorem inverse_lower (hx : 10 < x) (hlt : x < y) :
    (lower y ^ 2)⁻¹ < (lower x ^ 2)⁻¹ := by
  have a : lower x < lower y := by
    have := one_div_lt_one_div_of_lt (show 0 < x by linarith) hlt
    simp only [one_div] at this
    unfold lower
    linarith
  exact (inv_lt_inv₀ (sq_pos_of_pos ((lower_pos hx).trans a)) (sq_pos_of_pos (lower_pos hx))).mpr
    (pow_lt_pow_left₀ a (lower_pos hx).le (by decide))

end

open Filter Topology

private theorem choose_base (t : ℝ) (ht : 0 < t) :
    ∃ x : ℝ, 10 < x ∧
      (lower x ^ 2)⁻¹ < (1 + t) * (upper x ^ 2)⁻¹ ∧
      (∀ k l : ℤ, k * (lower x ^ 2)⁻¹ + l * (upper x ^ 2)⁻¹ = 0 → k = 0 ∧ l = 0) := by
  have lim : Tendsto lower atTop (atTop (α := ℝ)) :=
    (tendsto_id.atTop_add tendsto_inv_atTop_zero.neg).atTop_div_const (by norm_num : (0 : ℝ)<2)
  have lim' := ((tendsto_pow_atTop (n := 2) (by decide)).comp lim).inv_tendsto_atTop
  obtain ⟨y, hy, hy'⟩ :=
    ((eventually_gt_atTop (10 : ℝ)).and (lim'.eventually (gt_mem_nhds ht))).exists
  let f (x : ℝ) := (lower x ^ 2)⁻¹
  change f y < t at hy'
  have inj : StrictAntiOn f (Set.Ioo y (y + 1)) :=
    fun _ a _ _ => inverse_lower (hy.trans a.1)
  obtain ⟨x, ⟨yx, -⟩, hn⟩ := avoid (by linarith) inj.injOn _
    (Set.countable_range (fun z : ℤ × ℤ => -(z.1 + (z.2 : ℝ)) / z.1))
  have h := hy.trans yx
  have small : f x < t := (inverse_lower hy yx).trans hy'
  have lo := (lower_pos h).ne'
  have up : 0 < upper x ^ 2 := sq_pos_of_pos (upper_pos h)
  have eq : (lower x ^ 2)⁻¹ = (1 + f x) * (upper x ^ 2)⁻¹ := by
    have hi := (upper_pos h).ne'
    unfold f
    field_simp
    linarith [square_diff (show x ≠ 0 by linarith)]
  refine ⟨x, h, eq.trans_lt (mul_lt_mul_of_pos_right (by linarith) (by positivity)), ?_⟩
  intro k l e
  rw [eq, ← mul_assoc, ← add_mul] at e
  have e := (mul_eq_zero.mp e).resolve_right (by positivity)
  have hz : k = 0 := by
    by_contra ne
    exact hn ⟨(k, l), (div_eq_iff (Int.cast_ne_zero.mpr ne)).mpr (by dsimp; linarith)⟩
  exact ⟨hz, by simpa [hz] using e⟩

private def minLead (x : ℝ) := ((upper x + 1) ^ 2)⁻¹

private def amount (x : ℝ) (b : Fin N) : Keys N → ℝ → ℝ :=
  Sum.elim
    (fun i y => ((if i = b then lower x else upper x + y) ^ 2)⁻¹)
    (fun _ => id)

private def request (t x : ℝ) (a b : Fin N) : Keys N → ℝ → Prop :=
  Sum.elim
    (fun i y => if i = a then y = 0 else if i = b then y = 1 else y ∈ Set.Ioo 0 1)
    (fun _ y => y ∈ Set.Ioo 0 (t * minLead x))

private theorem choose_marks {t x : ℝ} (ht : 0 < t) (hx : 10 < x) {a b : Fin N}
    (ne : a ≠ b)
    (ind : ∀ k l : ℤ, k * (lower x ^ 2)⁻¹ + l * (upper x ^ 2)⁻¹ = 0 → k = 0 ∧ l = 0) :
    ∃ y : Keys N → ℝ, (∀ i, request t x a b i (y i)) ∧
      ∀ z : Keys N → ℤ, ∑ i, z i * amount x b i (y i) = 0 → ∀ i, z i = 0 := by
  let w (i : Keys N) : ℝ := if i = .inl a then 0 else 1
  refine extend {.inl b, .inl a} _ _ w ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [request, w, ne.symm]
  · intro z e
    simp [amount, w, ne, ne.symm] at e
    simpa using ind _ _ e
  · have p := upper_pos hx
    rintro (i | k) hi s hs
    · simp at hi
      simp only [request, Sum.elim_inl, ite_eq_right hi.1, ite_eq_right hi.2, amount]
      refine avoid zero_lt_one ?_ s hs
      intro u hu v hv e
      rw [inv_inj, sq_eq_sq₀ (by linarith [hu.1]) (by linarith [hv.1])] at e
      exact add_left_cancel e
    · obtain ⟨y, r, n⟩ := Solo.Plan.avoid
        (show 0 < t * minLead x by unfold minLead; positivity) hs
      exact ⟨y, r, n⟩

theorem exists_good (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) : ∃ j : Jig N, j.Good t := by
  obtain ⟨x, hx, r, ind⟩ := choose_base _ ht
  let a : Fin N := ⟨N - 2, by omega⟩
  let b : Fin N := ⟨N - 1, by omega⟩
  have aval : a.val = N - 2 := rfl
  have bval : b.val = N - 1 := rfl
  have ne : a ≠ b := by omega
  obtain ⟨y, req, h⟩ := choose_marks ht hx ne ind
  let j : Jig N := ⟨a, b, x, y ∘ Sum.inl, y ∘ Sum.inr⟩
  have f : j.mark a = 0 := by simpa [j, request] using req (.inl a)
  have l : j.mark b = 1 := by simpa [j, request, ne.symm] using req (.inl b)
  have marks (i) (ha : i ≠ a) (hb : i ≠ b) : j.mark i ∈ Set.Ioo 0 1 := by
    simpa [j, request, ha, hb] using req (.inl i)
  have rg (i) : 0 ≤ j.mark i ∧ j.mark i ≤ 1 := by
    by_cases ha : i = a
    · rw [ha, f]; norm_num
    by_cases hb : i = b
    · rw [hb, l]; norm_num
    exact ⟨(marks i ha hb).1.le, (marks i ha hb).2.le⟩
  have ex (k) : 0 < j.extra k ∧ j.extra k < t * minLead x := req (.inr k)
  refine ⟨j, ht, hx, ?_, ?_, f, l, rg, ?_, fun k => (ex k).1, ?_, ?_,
    fun i ha hb => (marks i ha hb).2⟩
  · change ∀ i, i ≠ b → i ≤ a
    omega
  · change ∀ i, i ≤ b
    omega
  · change j.lead b < _ * j.lead a
    simpa only [lead, w₀, show j.b = b from rfl, ↓reduceIte, ite_eq_right ne,
      f, add_zero, show j.base = x from rfl] using r
  · intro k i
    have h : 0 < j.w₀ i ∧ j.w₀ i ≤ upper x + 1 := by
      rw [w₀, show j.base = x from rfl]; split
      · exact ⟨lower_pos hx, by linarith [(spread hx).2.1]⟩
      · constructor <;> linarith [(rg i).1, (rg i).2, upper_pos hx]
    refine (ex k).2.trans_le (mul_le_mul_of_nonneg_left ?_ ht.le)
    exact inv_anti₀ (sq_pos_of_pos h.1) (pow_le_pow_left₀ h.1.le h.2 _)
  · intro z e
    refine h z ?_
    rw [← e]
    exact Finset.sum_congr rfl (by rintro (_ | _) _ <;> rfl)

namespace Good

variable {j} {t : ℝ} (g : j.Good t)
include g

theorem ne : j.a ≠ j.b := fun e => zero_ne_one
  (g.first.symm.trans ((congrArg j.mark e).trans g.last))

theorem prices_injective : Function.Injective j.price := by
  intro i k e
  have h := g.independent (fun x => (if x = i then 1 else 0) - (if x = k then 1 else 0))
    (by simp [sub_mul, Finset.sum_sub_distrib, e]) i
  by_contra ne
  simp [ne] at h

theorem lt (i) (hi : i ≠ j.b) : j.mark i < j.mark j.b := by
  rw [g.last]
  by_cases ha : i = j.a
  · rw [ha, g.first]; norm_num
  · exact g.interior _ ha hi

theorem mark_injective : Function.Injective j.mark := by
  intro i k e
  by_contra ne
  by_cases hi : i = j.b
  · subst i; exact (g.lt _ (Ne.symm ne)).ne' e
  by_cases hk : k = j.b
  · subst k; exact (g.lt _ ne).ne e
  have eq : j.price (.inl i) = j.price (.inl k) := by simp [price, lead, w₀, hi, hk, e]
  exact ne (Sum.inl.inj (g.prices_injective eq))

theorem w₀_large (i) : 2 < j.w₀ i := by
  have p : 1 < j.base := by linarith [g.large]
  have b : 2 < lower j.base := by
    unfold lower
    linarith [g.large, inv_lt_one_of_one_lt₀ p]
  rw [w₀]
  split
  · exact b
  · linarith [(g.range i).1, (spread g.large).2.1]

theorem w₀_pos (i) : 0 < j.w₀ i := by linarith [g.w₀_large i]
theorem lead_pos (i) : 0 < j.lead i := inv_pos.mpr <| sq_pos_of_pos (g.w₀_pos i)
theorem lead_lt : j.lead j.a < j.lead j.b := by
  unfold lead
  rw [inv_lt_inv₀ (sq_pos_of_pos (g.w₀_pos _)) (sq_pos_of_pos (g.w₀_pos _))]
  refine pow_lt_pow_left₀ ?_ (g.w₀_pos _).le (by decide)
  rw [w₀, w₀, ite_eq_left rfl, ite_eq_right g.ne, g.first, add_zero]
  exact (spread g.large).2.1

end Good

variable [Zoom]

def w (u : K) (i : Fin N) :=
  if i = j.b then lower u else upper u + K.real (j.mark i)

end Jig

/-! ## Signed price calculations -/

variable [Zoom]

structure Plus (a : ℝ) (x : K) : Prop extends ExactPrice a x where
  pos : 0 < x

namespace Plus

variable {a b : ℝ} {x y : K}

theorem ne (h : Plus a x) : x ≠ 0 := h.pos.ne'

theorem real (h : 0 < a) : Plus 0 (K.real a) :=
  ⟨.real h.ne', (Shadows.real _).pos h⟩

theorem of_shadow (h : Shadows x a) (ha : 0 < a) : Plus 0 x :=
  ⟨h.exactPrice ha.ne', h.pos ha⟩

theorem of_app (h : Appreciable x) (hx : 0 < x) : Plus 0 x :=
  ⟨h.exactPrice, hx⟩

theorem one : Plus 0 (1 : K) := .of_shadow .one zero_lt_one

theorem two : Plus 0 (2 : K) := .of_shadow (.ofNat 2) (by norm_num)

theorem mon (a : ℝ) : Plus a (mon a) := ⟨.mon _, mon_pos _⟩

theorem of_le (h : Plus a x) (p : Price a y) (le : x ≤ y) : Plus a y :=
  ⟨⟨p, h.low.of_abs_le (by simpa [abs_of_pos h.pos] using le.trans (le_abs_self y))⟩,
    h.pos.trans_le le⟩

theorem add (h : Plus a x) (k : Plus a y) : Plus a (x + y) :=
  h.of_le (h.price.add k.price) (le_add_of_nonneg_right k.pos.le)

theorem near (h : Plus a x) (d : High a (y - x)) : Plus a y := by
  refine ⟨by zprice [h.toExactPrice, d], ?_⟩
  have := d.abs_lt h.low
  rw [abs_of_pos h.pos, abs_lt] at this
  linarith [this.1]

theorem mul (h : Plus a x) (k : Plus b y) : Plus (a + b) (x * y) :=
  ⟨h.toExactPrice.mul k.toExactPrice, mul_pos h.pos k.pos⟩

theorem inv (h : Plus a x) : Plus (-a) x⁻¹ :=
  ⟨h.toExactPrice.inv, inv_pos.mpr h.pos⟩

theorem div (h : Plus a x) (k : Plus b y) : Plus (a - b) (x / y) :=
  ⟨h.toExactPrice.div k.toExactPrice, div_pos h.pos k.pos⟩

theorem sq (h : ExactPrice a x) : Plus (a + a) (x ^ 2) :=
  ⟨by rw [pow_two]; exact h.mul h, sq_pos_of_ne_zero h.ne_zero⟩

theorem right (h : Plus a x) (k : Plus 0 y) : Plus a (x * y) :=
  add_zero a ▸ h.mul k

theorem left (h : Plus a x) (k : Plus 0 y) : Plus a (y * x) :=
  zero_add a ▸ k.mul h

theorem inv₀ (h : Plus 0 x) : Plus 0 x⁻¹ := by simpa using h.inv

theorem div₀ (h : Plus a x) (k : Plus 0 y) : Plus a (x / y) :=
  sub_zero a ▸ h.div k

theorem sq₀ (h : Plus 0 x) : Plus 0 (x ^ 2) :=
  by simpa using sq h.toExactPrice

theorem sq_sub (h : Plus a (y - x)) (hx : Plus 0 x) (hy : Plus 0 y) : Plus a (y ^ 2 - x ^ 2) := by
  rw [sq_sub_sq]
  exact h.left (hy.add hx)

theorem inv_sub (h : Plus a (y - x)) (hx : Plus 0 x) (hy : Plus 0 y) : Plus a (x⁻¹ - y⁻¹) := by
  rw [show x⁻¹ - y⁻¹ = (y - x) / (x * y) by field_simp [hx.ne, hy.ne]]
  exact h.div₀ (hx.right hy)

theorem mul_sub {u v : K} (h : Plus a (y - x)) (k : Plus a (v - u))
    (hx : Plus 0 x) (hv : Plus 0 v) : Plus a (y * v - x * u) := by
  rw [show y * v - x * u = (y - x) * v + x * (v - u) by ring]
  exact (h.right hv).add (k.left hx)

theorem sum_some {ι : Type} {f : ι → K} {w : Finset ι} (p : ∀ i ∈ w, Price a (f i))
    (h : ∀ i ∈ w, 0 ≤ f i) (k : ∃ i ∈ w, Plus a (f i)) : Plus a (∑ i ∈ w, f i) := by
  obtain ⟨_, m, g⟩ := k
  exact g.of_le (Price.sum p) (Finset.single_le_sum h m)

theorem sum {ι : Type} {f : ι → K} {w : Finset ι} (hw : w.Nonempty)
    (p : ∀ i ∈ w, Plus a (f i)) : Plus a (∑ i ∈ w, f i) := by
  obtain ⟨i, m⟩ := hw
  exact sum_some (fun j n => (p j n).price) (fun j n => (p j n).pos.le) ⟨i, m, p i m⟩

end Plus

/-! ## Varying opening -/

namespace Jig

variable {N : ℕ}

/-- A choice of the angle parameter near the base one. -/
structure SetUp (j : Jig N) (t : ℝ) (u : K) : Prop extends j.Good t where
  shadow : Shadows u j.base

namespace SetUp

variable {j : Jig N} {t : ℝ} {u v : K} (h : j.SetUp t u)
include h

theorem base_pos : 0 < j.base := by linarith [h.large]

theorem plus : Plus 0 u := .of_shadow h.shadow h.base_pos

theorem app : Appreciable u := ⟨_, h.shadow, h.base_pos.ne'⟩

theorem step_shadow : Shadows (step u) (step j.base) :=
  h.shadow.div (h.shadow.add .one) (add_pos h.base_pos zero_lt_one).ne'

theorem step_pos : 0 < step j.base := lt_trans (by norm_num) (spread h.large).2.2

theorem step_app : Appreciable (step u) := ⟨_, h.step_shadow, h.step_pos.ne'⟩

theorem step_plus : Plus 0 (step u) := .of_shadow h.step_shadow h.step_pos

theorem w_shadow (i) : Shadows (j.w u i) (j.w₀ i) := by
  have p := h.shadow.inv h.base_pos.ne'
  rw [w, w₀]
  split
  · exact (h.shadow.sub p).div (.ofNat _) (by norm_num)
  · exact ((h.shadow.add p).div (.ofNat _) (by norm_num)).add (.real _)

theorem w_app (i) : Appreciable (j.w u i) := ⟨_, h.w_shadow i, (h.w₀_pos i).ne'⟩

theorem w_plus (i) : Plus 0 (j.w u i) := .of_shadow (h.w_shadow i) (h.w₀_pos i)

/-- Scaled reciprocal offset too small to cancel 1. -/
theorem recoil (i) : Plus 0 (1 - (step u * j.w u i)⁻¹) := by
  have lt : 1 < step j.base * j.w₀ i :=
    calc
      1 = (1 : ℝ) / 2 * 2 := by norm_num
      _ < _ := mul_lt_mul'' (spread h.large).2.2 (h.w₀_large i) (by norm_num) (by norm_num)
  exact .of_shadow (.sub .one
    ((h.step_shadow.mul (h.w_shadow i)).inv (zero_lt_one.trans lt).ne'))
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ lt))

theorem step_rule : step u * (1 + u⁻¹) = 1 := by
  have hu := h.plus.ne
  have up := (h.plus.add .one).ne
  unfold step
  field_simp

theorem w_a : j.w u j.a = upper u := by
  rw [w, ite_eq_right h.ne, h.first, map_zero, add_zero]

omit h in
theorem w_b (j : Jig N) (u : K) : j.w u j.b = lower u := by rw [w, ite_eq_left rfl]

variable (g : j.SetUp t v) {p : ℝ} (d : Plus p (v - u))
include g d

theorem step_sub : Plus p (step v - step u) := by
  have a := h.plus.add .one
  have b := g.plus.add .one
  have e : step v - step u = (v - u) / ((v + 1) * (u + 1)) := by
    unfold step
    field_simp [a.ne, b.ne]
    ring
  rw [e]
  exact d.div₀ (b.right a)

theorem lower_sub : Plus p (lower v - lower u) := by
  rw [show lower v - lower u = (v - u + (u⁻¹ - v⁻¹)) / 2 by unfold lower; ring]
  exact (d.add (d.inv_sub h.plus g.plus)).div₀ .two

theorem upper_sub : Plus p (upper v - upper u) := by
  rw [show upper v - upper u = (v - u) * (u * v - 1) / (u * v * 2) by
    unfold upper; field_simp [h.plus.ne, g.plus.ne]; ring]
  have a := h.large
  have pos := sub_pos.mpr (one_lt_mul_of_lt_of_le (show 1 < j.base by linarith)
    (show 1 ≤ j.base by linarith))
  exact (d.right (.of_shadow ((h.shadow.mul g.shadow).sub .one) pos)).div₀
    ((h.plus.right g.plus).right .two)

theorem w_sub (i) : Plus p (j.w v i - j.w u i) := by
  rw [w, w]
  split
  · exact h.lower_sub g d
  · rw [add_sub_add_right_eq_sub]
    exact h.upper_sub g d

theorem recoil_sub (i) :
    Plus p ((step u * j.w u i)⁻¹ - (step v * j.w v i)⁻¹) :=
  ((h.step_sub g d).mul_sub (h.w_sub g d i) h.step_plus (g.w_plus i)).inv_sub
    (h.step_plus.right (h.w_plus i)) (g.step_plus.right (g.w_plus i))

end SetUp
end Jig

/-! ## Split construction -/

abbrev Hub := Principal → Coord

variable [Request] [Design] [Forecast] {N : ℕ}

def χ (s : Stage) := Couple.radius s (prefixGap s)
def ζ (s : Stage) := Couple.radius s (Couple.fee s)

/-- Input at the hub. Two-leg charge separation suffices in this file.
The caller will ensure stronger genericity. -/
structure Sound (s : Stage) (X : Hub) : Prop where
  charge (i) : ExactPrice (-s.bandN) (X i).q
  positive (i) : Owned i → 0 < (X i).q
  pair (i k) : i ≠ k → ExactPrice (-s.bandN) ((X i).q + (X k).q)
  pitch (i) : Price 0 (X i).pitch
  sep (i k) : i ≠ k → Appreciable ((X i).pitch - (X k).pitch)

/-- Setup parameters: principal data at the hub, and
opening choice. -/
structure Split (s : Stage) (j : Jig N) where
  X : Hub
  u : K

variable {s : Stage} {j : Jig N}

namespace Split

variable (c : Split s j)

structure OK (t : ℝ) : Prop extends Sound s c.X where
  good : j.SetUp t c.u
  bounds : Bounds s.toPlane

/-- Step in pitch across the satellite template. -/
def d := ((c.X right).pitch - (c.X left).pitch) * Jig.step c.u

/-- Scale for satellite charges. -/
def R := χ s / c.d ^ 2

/-- Small correction so the internal pair has the required gap. -/
def twist := c.u / 2 *
  (χ s / ζ s - 1 - c.R * ((c.X left).q⁻¹ - (c.X right).q⁻¹))

def target (i : Fin N) :=
  (c.X (j.train i)).pitch + c.d * (j.w c.u i + c.twist)

def cost (x : Coord) (i : Fin N) :=
  (c.target i - x.pitch) ^ 2 + χ s / x.q

/-- Satellite to separate off, if x is the given
momentum through i on that branch. -/
def split (x : Coord) (i : Fin N) : Coord :=
  let r := χ s / c.cost x i
  (c.target i * r, r)

/-- Recursive construction of a train, from the hub
to the leaves. -/
def chain (k : Principal) : Fin (N + 1) → Coord :=
  Fin.reverseInduction (c.X k)
    (fun i x => if j.train i = k then x - c.split x i else x)

def through (i : Fin N) := c.chain (j.train i) i.succ
def before (i : Fin N) := c.chain (j.train i) i.castSucc
def sat (i : Fin N) := c.split (c.through i) i
def leaf (k : Principal) := c.chain k 0

def legs : Quire N → Coord := Sum.elim c.leaf c.sat

theorem last (k : Principal) : c.chain k (Fin.last N) = c.X k := by
  rw [chain, Fin.reverseInduction_last]

theorem castSucc (k : Principal) (i : Fin N) :
    c.chain k i.castSucc =
      if j.train i = k then c.chain k i.succ - c.split (c.chain k i.succ) i
      else c.chain k i.succ := by
  unfold chain
  rw [Fin.reverseInduction_castSucc]

theorem join (i) : c.before i + c.sat i = c.through i := by
  rw [before, sat, through, castSucc, ite_eq_left rfl, sub_add_cancel]

omit [Zoom] [Request] [Design] [Forecast] in
theorem owner (j : Jig N) (i) : Owned (j.train i) := by
  unfold Owned Jig.train
  split <;> simp

namespace OK

variable {c} {t : ℝ} (h : c.OK t)
include h

theorem d_app : Appreciable c.d :=
  (h.sep right left separate.symm).mul h.good.step_app

theorem χ_app : Appreciable (χ s) :=
  Couple.radius_app h.bounds (by eprice [s.weight_pos])

theorem χ_pos : 0 < χ s :=
  Couple.positive h.bounds (by eprice [s.weight_pos])

theorem ζ_app : Appreciable (ζ s) :=
  Couple.radius_app h.bounds (by eprice [s.weight_pos])

theorem R_app : Appreciable c.R := by
  rw [R, div_eq_mul_inv]
  exact h.χ_app.mul (h.d_app.pow 2).inv

theorem R_pos : 0 < c.R :=
  div_pos h.χ_pos (sq_pos_of_ne_zero h.d_app.ne)

theorem price_twist : Price s.bandN c.twist := by
  have e : Price s.bandN (χ s / ζ s - 1) := by
    rw [div_sub' h.ζ_app.ne, mul_one]
    have f : Price s.bandN (χ s - ζ s) := by
      rw [χ, ζ, Couple.radius, Couple.radius, ← sub_div, sub_sub_sub_cancel_right]
      dprice s.weight_pos [h.bounds.c.exactPrice]
    dprice s.weight_pos [f, h.ζ_app.exactPrice]
  rw [twist]
  dprice s.weight_pos [e, h.good.plus.price, h.R_app.price, h.charge left, h.charge right]

theorem price_target (i) : Price 0 (c.target i) := by
  rw [target]
  dprice s.weight_pos [h.pitch (j.train i), h.d_app.price, (h.good.w_plus i).price, h.price_twist]

theorem target_mark (i) :
    c.target i = c.target j.a + c.d * K.real (j.mark i) := by
  rw [target, target, h.good.w_a]
  by_cases e : i = j.b
  · rw [e, Jig.SetUp.w_b, Jig.train, ite_eq_left rfl, Jig.train, ite_eq_right h.good.ne, h.good.last, map_one]
    have eq : (c.X right).pitch - (c.X left).pitch = c.d * (1 + c.u⁻¹) := by
      rw [d, mul_assoc, h.good.step_rule, mul_one]
    linear_combination eq - c.d * (Jig.difference c.u)
  rw [Jig.train, ite_eq_right e, Jig.train, ite_eq_right h.good.ne, Jig.w, ite_eq_right e]
  ring

theorem target_sep {i k} (hne : i ≠ k) :
    Appreciable (c.target i - c.target k) := by
  rw [h.target_mark i, h.target_mark k, add_sub_add_left_eq_sub, ← mul_sub, ← map_sub]
  exact h.d_app.mul ⟨_, .real _, sub_ne_zero.mpr (h.good.mark_injective.ne hne)⟩

end OK

end Split

/-! ## Estimates along a branch -/

structure Large (s : Stage) (x : Coord) : Prop where
  charge : ExactPrice (-s.bandN) x.q
  pitch : Price 0 x.pitch

theorem Sound.large {X : Hub} (h : Sound s X) (k) : Large s (X k) := ⟨h.charge k, h.pitch k⟩

namespace Large

variable {x y : Coord}

theorem ne (h : Large s x) : x.q ≠ 0 := h.charge.ne_zero

theorem b (h : Large s x) : Price (-s.bandN) x.b := by
  rw [← Coord.pitch_mul h.ne]
  simpa only [zero_add] using h.pitch.mul h.charge.price

theorem price (h : Large s x) : Price (-s.bandN) x := ⟨h.b, h.charge.price⟩

theorem near (h : Large s x) (e : Price 0 (y - x)) : Large s y := by
  have eb : Price 0 (y.b - x.b) := e.fst
  have eq : Price 0 (y.q - x.q) := e.snd
  have u : ExactPrice (-s.bandN) y.q := by
    dprice s.weight_pos [eq, h.charge]
  exact ⟨u, by dprice s.weight_pos [u, eb, h.b]⟩

theorem shift (h : Large s x) (e : Price 0 (y - x)) :
    Price s.bandN (y.pitch - x.pitch) := by
  have eb : Price 0 (y.b - x.b) := e.fst
  have eq : Price 0 (y.q - x.q) := e.snd
  dprice s.weight_pos [eb, eq, h.b, h.charge]

end Large

namespace Split.OK

variable {c : Split s j} {t : ℝ} (h : c.OK t)
include h

theorem positive_near {x : Coord} {k} (hk : Owned k) (e : Price 0 (x - c.X k)) : 0 < x.q :=
  (Plus.near ⟨h.charge k, h.positive _ hk⟩
    ((show Price 0 (x.q - (c.X k).q) from e.snd).high (by eprice [s.weight_pos]))).pos

section

variable {x : Coord} {i : Fin N} (e : Price 0 (x - c.X (j.train i)))
include e

theorem gap_approx :
    Price s.bandN ((c.target i - x.pitch) - c.d * j.w c.u i) := by
  rw [target, mul_add]
  have v := (h.large _).shift e
  simpa only [show ∀ a b m n : K, a + (m + n) - b - m = -(b - a) + n by intros; ring] using
    v.neg.add (by simpa using h.d_app.price.mul h.price_twist : Price s.bandN (c.d * c.twist))

theorem side : Plus 0 ((c.target i - x.pitch) / c.d) := by
  refine (h.good.w_plus i).near ?_
  rw [div_sub' h.d_app.ne]
  dprice s.weight_pos [h.gap_approx e, h.d_app.exactPrice]

theorem cost_approx :
    Price s.bandN (c.cost x i - (c.d * j.w c.u i) ^ 2) := by
  rw [cost, add_sub_right_comm]
  dprice s.weight_pos [h.gap_approx e, h.d_app.price, (h.good.w_plus i).price, h.χ_app.price,
    ((h.large _).near e).charge]

theorem cost_pos : Plus 0 (c.cost x i) := by
  have a : ExactPrice 0 (c.d * j.w c.u i) :=
    by simpa using h.d_app.exactPrice.mul (h.good.w_app i).exactPrice
  have sq : Plus 0 ((c.d * j.w c.u i) ^ 2) := by simpa using Plus.sq a
  exact sq.near ((h.cost_approx e).high (by eprice [s.weight_pos]))

theorem split_plus : Plus 0 (c.split x i).q :=
  (Plus.of_app h.χ_app h.χ_pos).div₀ (h.cost_pos e)

theorem split_price : Price 0 (c.split x i) := by
  have q := (h.split_plus e).price
  exact ⟨show Price 0 (c.target i * (c.split x i).q) from by simpa using (h.price_target i).mul q,
    q⟩

theorem split_approx :
    Price s.bandN ((c.split x i).q - c.R / (j.w c.u i) ^ 2) := by
  rw [R, div_div, ← mul_pow]
  change Price _ (χ s / c.cost x i - _)
  dprice s.weight_pos [h.χ_app.price, h.d_app.exactPrice,
    (h.good.w_app i).exactPrice, h.cost_approx e]
end

theorem chain (k) (v) : Price 0 (c.chain k v - c.X k) := by
  induction v using Fin.reverseInduction with
  | last => rw [c.last, sub_self]; exact .zero
  | cast i ih =>
      rw [c.castSucc]
      split
      · rename_i eq
        subst k
        rw [sub_right_comm]
        exact ih.sub (h.split_price ih)
      exact ih

theorem through (i) : Price 0 (c.through i - c.X (j.train i)) := h.chain _ _
theorem before (i) : Price 0 (c.before i - c.X (j.train i)) := h.chain _ _
theorem leaf (k) : Price 0 (c.leaf k - c.X k) := h.chain _ _
theorem sat_plus (i) : Plus 0 (c.sat i).q := h.split_plus (h.through i)
theorem sat_price (i) : Price 0 (c.sat i) := h.split_price (h.through i)
theorem sat_pitch (i) : (c.sat i).pitch = c.target i :=
  mul_div_cancel_right₀ _ (h.sat_plus i).ne
theorem sat_approx (i) :
    Price s.bandN ((c.sat i).q - c.R / (j.w c.u i) ^ 2) := h.split_approx (h.through i)

theorem sat_shadow (i) : Shadows ((c.sat i).q / c.R) (j.lead i) := by
  have v := ((h.good.w_shadow i).pow 2).inv (pow_ne_zero _ (h.good.w₀_pos _).ne')
  have eq : High 0 ((c.sat i).q / c.R - ((j.w c.u i) ^ 2)⁻¹) := by
    rw [div_sub' h.R_app.ne, ← div_eq_mul_inv]
    dprice s.weight_pos [h.sat_approx i, h.R_app.exactPrice]
  simpa only [sub_add_cancel, zero_add, Jig.lead] using eq.shadows.add v

theorem sat_app (i) : Appreciable (c.sat i).q := by
  have v : Appreciable ((c.sat i).q / c.R) := ⟨_, h.sat_shadow i, (h.good.lead_pos i).ne'⟩
  simpa only [div_mul_cancel₀ _ h.R_app.ne] using v.mul h.R_app

theorem attach (i) :
    (c.before i).cone + (c.sat i).cone - (c.through i).cone = χ s := by
  have n := ((h.large _).near (h.through i)).ne
  have eq : ((c.target i - (c.through i).pitch) ^ 2 + χ s / (c.through i).q)
      * (c.sat i).q = χ s :=
    mul_div_cancel₀ _ (h.cost_pos (h.through i)).ne
  have sub : c.through i - c.sat i = c.before i := sub_eq_of_eq_add (c.join i).symm
  have nb : (c.through i).q - (c.sat i).q ≠ 0 := by
    change (c.through i - c.sat i).q ≠ 0
    rw [sub]
    exact ((h.large _).near (h.before i)).ne
  rw [← sub, add_sub_right_comm]
  change (c.sat i).offset (c.through i) = _
  rw [Coord.offset_eq (h.sat_plus i).ne n nb, h.sat_pitch, ← mul_div_right_comm,
      div_eq_iff nb]
  generalize (c.through i).pitch = y at *
  field_simp at eq
  linear_combination eq

end Split.OK

/-! ## The other setting: bond between final satellites -/

namespace Split
variable (c : Split s j)

theorem max_chain (k : Principal) (v) (last : ∀ i, j.train i = k → i.val < v.val) :
    c.chain k v = c.X k := by
  induction v using Fin.reverseInduction with
  | last => exact c.last _
  | cast i ih =>
      rw [c.castSucc, ite_eq_right (fun e => lt_irrefl i.val (last i e))]
      exact ih fun l e => Nat.lt_succ_of_lt (last l e)

theorem other {k} (hk : ¬ Owned k) : c.leaf k = c.X k :=
  c.max_chain _ _ (fun i e => (hk (e ▸ owner j i)).elim)

namespace OK
variable {c} {t : ℝ} (h : c.OK t)
include h

theorem final_a : c.through j.a = c.X left := by
  rw [Split.through, Jig.train, ite_eq_right h.good.ne]
  apply c.max_chain
  intro i e
  have ne : i ≠ j.b := by
    rintro rfl
    rw [Jig.train, ite_eq_left rfl] at e
    exact separate e.symm
  exact Nat.lt_succ_of_le (h.good.alast _ ne)

theorem final_b : c.through j.b = c.X right := by
  rw [Split.through, Jig.train, ite_eq_left rfl]
  exact c.max_chain _ _ (fun i _ => Nat.lt_succ_of_le (h.good.blast i))

/-- Difference in inverse charges multiplied by χ. -/
private theorem gap_shift :
    c.cost (c.through j.a) j.a - c.cost (c.through j.b) j.b =
      χ s / ζ s * c.d ^ 2 := by
  rw [cost, cost, h.final_a, h.final_b, target, target, Jig.train, ite_eq_right h.good.ne, Jig.train,
    ite_eq_left rfl, add_sub_cancel_left, add_sub_cancel_left, h.good.w_a, Jig.SetUp.w_b]
  rw [mul_pow, mul_pow]
  have x : (Jig.upper c.u + c.twist) ^ 2 - (Jig.lower c.u + c.twist) ^ 2 =
      1 + c.u⁻¹ * 2 * c.twist := by
    linear_combination Jig.square_diff h.good.plus.ne + 2 * c.twist * Jig.difference c.u
  have e : c.u⁻¹ * 2 * c.twist =
      χ s / ζ s - 1 - c.R * ((c.X left).q⁻¹ - (c.X right).q⁻¹) := by
    rw [twist, ← mul_assoc, mul_assoc c.u⁻¹, mul_div_cancel₀ _ (by norm_num : (2 : K) ≠ 0),
       inv_mul_cancel₀ h.good.plus.ne, one_mul]
  have r : c.d ^ 2 * c.R = χ s := mul_div_cancel₀ _ (pow_ne_zero _ h.d_app.ne)
  rw [e] at x
  linear_combination c.d ^ 2 * x - ((c.X left).q⁻¹ - (c.X right).q⁻¹) * r

theorem internal_lt : (c.sat j.a).q < (c.sat j.b).q :=
  (div_lt_div_iff_of_pos_right h.R_pos).mp
    ((h.sat_shadow _).lt (h.sat_shadow _) h.good.lead_lt)

theorem internal_ratio :
    ((c.sat j.b).q - (c.sat j.a).q) / (c.sat j.a).q < K.real t := by
  have lt : j.lead j.b - j.lead j.a < t * j.lead j.a :=
    by linarith [h.good.ratio]
  have p := ((h.sat_shadow _).sub (h.sat_shadow _)).lt
    ((Shadows.real t).mul (h.sat_shadow _)) lt
  rw [← sub_div, ← mul_div_assoc, div_lt_div_iff_of_pos_right h.R_pos] at p
  exact (div_lt_iff₀ (h.sat_plus _).pos).mpr p

theorem internal_app : Appreciable ((c.sat j.b).q - (c.sat j.a).q) := by
  have v := (h.sat_shadow j.b).sub (h.sat_shadow j.a)
  rw [← sub_div] at v
  simpa only [div_mul_cancel₀ _ h.R_app.ne] using
    Appreciable.mul ⟨_, v, sub_ne_zero.mpr h.good.lead_lt.ne'⟩ h.R_app

theorem internal_width :
    ((c.sat j.b).pitch - (c.sat j.a).pitch) ^ 2 =
      Couple.width s (c.sat j.a).q (c.sat j.b).q := by
  have qa (i) : c.cost (c.through i) i = χ s / (c.sat i).q :=
    (eq_div_iff (h.sat_plus _).ne).mpr (mul_div_cancel₀ _ (h.cost_pos (h.through i)).ne)
  have v := h.gap_shift
  rw [qa, qa] at v
  rw [h.sat_pitch, h.sat_pitch, h.target_mark j.b, h.good.last,
    map_one, mul_one, add_sub_cancel_left]
  change _ = ζ s * _ / _
  have na := (h.sat_plus j.a).ne
  have nb := (h.sat_plus j.b).ne
  have nz := h.ζ_app.ne
  have nx := h.χ_app.ne
  field_simp at v ⊢
  linear_combination -v
end OK
end Split

/-! ## Liftability -/

namespace Split

variable {A R : Type} [Reps A R]

/-- A certified family. -/
structure Family (t : ℝ) (c : A → Split s j) : Prop where
  ok (a) : (c a).OK t
  X : Lifts (fun a => (c a).X)
  u : Lifts (fun a => (c a).u)

namespace Family

variable {t : ℝ} {c : A → Split s j} (h : Family t c)
include h

theorem opening : Lifts (fun a => Jig.step (c a).u) := by
  unfold Jig.step
  zmove [h.u]
  intro a _
  exact ((h.ok a).good.plus.add .one).ne

theorem pitch (k : Principal) : Lifts (fun a => ((c a).X k).pitch) := by
  zmove [Coord.lifts_pitch, h.X]
  exact fun a _ => (h.ok a).toSound.large k |>.ne

theorem distance : Lifts (fun a => (c a).d) := by
  unfold d
  zmove [h.pitch, h.opening]

theorem scale : Lifts (fun a => (c a).R) := by
  unfold Split.R
  zmove [h.distance]
  exact fun a _ => pow_ne_zero _ (h.ok a).d_app.ne

theorem twist : Lifts (fun a => (c a).twist) := by
  have q (k) : Lifts (fun a => ((c a).X k).q⁻¹) := by
    unfold Coord.q
    zmove [h.X]
    exact fun a _ => ((h.ok a).large k).ne
  unfold Split.twist
  zmove [h.scale, h.u, q]

theorem target (i) : Lifts (fun a => (c a).target i) := by
  have inv : Lifts (fun a => (c a).u⁻¹) := by
    zmove [h.u]
    exact fun a _ => (h.ok a).good.plus.ne
  have w : Lifts (fun a => j.w (c a).u i) := by
    by_cases hi : i = j.b
    · simp only [Jig.w, ite_eq_left hi, Jig.lower]
      zmove [inv, h.u]
    · simp only [Jig.w, ite_eq_right hi, Jig.upper]
      zmove [inv, h.u]
  unfold Split.target
  zmove [h.pitch, h.distance, h.twist, w]

theorem split (i) {x : A → Coord} (hx : Lifts x)
    (p : ∀ a, Price 0 (x a - (c a).X (j.train i))) :
    Lifts (fun a => (c a).split (x a) i) := by
  have ne (a) : (x a).q ≠ 0 := (((h.ok a).large _).near (p a)).ne
  have cost : Lifts (fun a => (c a).cost (x a) i) := by
    unfold Split.cost Coord.q
    zmove [Coord.lifts_pitch, hx, h.target] <;> exact fun a _ => ne a
  have r : Lifts (fun a => χ s / (c a).cost (x a) i) := by
    zmove [cost]
    exact fun a _ => ((h.ok a).cost_pos (p a)).ne
  exact .pair (.mul (h.target _) r) r

theorem chain (k) (v) : Lifts (fun a => (c a).chain k v) := by
  induction v using Fin.reverseInduction with
  | last =>
      simp only [last]
      zmove [h.X]
  | cast i ih =>
      by_cases he : j.train i = k
      · subst k
        simp only [Split.castSucc, ↓reduceIte]
        exact .sub ih (h.split i ih fun a => (h.ok a).chain _ _)
      · simpa only [Split.castSucc, ite_eq_right he] using ih

theorem sat (i) : Lifts (fun a => (c a).sat i) :=
  h.split _ (h.chain _ _) fun a => (h.ok a).chain _ _

theorem legs : Lifts (fun a => (c a).legs) :=
  .pi (Sum.rec (fun k => h.chain k 0) h.sat)

end Family
end Split

end

/-!
# Conic variance and the prefix test

We use the conic defect (`variance`) of subsets of the reserve payload.
Only the small side — with at most two principal legs — is needed.
Here:

* subset totals;
* computations on the prefix subsets;
* strict separation for nonprefix subsets on a single train branch;
* chord estimates for some of the other subsets, using a variation
  of the jig parameter.
-/

open ZoomCalc Plane Det

open Finset

variable {N : ℕ}

/-- A group of legs with one principal leg k. -/
def singletonAt (k : Principal) (T : Finset (Fin N)) : Finset (Quire N) :=
  disjSum {k} T

@[simp] theorem sum_singletonAt {A : Type} [AddCommMonoid A]
    (k : Principal) (T : Finset (Fin N)) (f : Quire N → A) :
    ∑ i ∈ singletonAt k T, f i = f (.inl k) + ∑ i ∈ T, f (.inr i) := by
  rw [singletonAt, sum_disjSum, sum_singleton]

def Minority (I : Finset (Quire N)) : Prop :=
  2 ≤ I.card ∧ Quire.count I ≤ 2

theorem Minority.cases {I : Finset (Quire N)} (h : Minority I) :
    ∃ T,
      (I = disjSum ∅ T ∧ 2 ≤ T.card) ∨
      (∃ k, I = singletonAt k T ∧ T.Nonempty) ∨
      (∃ k l, I = disjSum {k, l} T ∧ k ≠ l) := by
  obtain ⟨A, T, rfl⟩ : ∃ A T, I = disjSum A T :=
    ⟨I.toLeft, I.toRight, toLeft_disjSum_toRight.symm⟩
  have ⟨hsize, hcount⟩ := h
  have ha : A.card ≤ 2 := by simpa [Quire.count] using hcount
  rw [card_disjSum] at hsize
  use T
  rcases show A.card = 0 ∨ A.card = 1 ∨ A.card = 2 by omega with z | o | t
  · exact .inl ⟨by rw [card_eq_zero.mp z], by omega⟩
  · obtain ⟨k, rfl⟩ := card_eq_one.mp o
    exact .inr (.inl ⟨k, rfl, card_pos.mp (by omega)⟩)
  · obtain ⟨k, l, hne, rfl⟩ := card_eq_two.mp t
    exact .inr (.inr ⟨k, l, rfl, hne⟩)

/-- On one chain. -/
def Single (j : Jig N) (I : Finset (Quire N)) : Prop :=
  ∃ k T, I = singletonAt k T ∧ T.Nonempty ∧ (∀ i ∈ T, j.train i = k)

/-- Satellite numbers among the first n which are assigned to k. -/
def row (j : Jig N) (k : Principal) (n : ℕ) : Finset (Fin N) :=
  univ.filter fun i => j.train i = k ∧ i.val < n

variable {j : Jig N} {k : Principal}

@[simp] theorem mem_row {i : Fin N} {n : ℕ} :
    i ∈ row j k n ↔ j.train i = k ∧ i.val < n := by simp [row]

theorem chain_eq (j : Jig N) (k) (n) :
    j.train.chain k n = singletonAt k (row j k n) := by
  ext (k | i) <;> simp [singletonAt]

@[simp] theorem row_zero (j : Jig N) (k) : row j k 0 = ∅ := by ext; simp

theorem row_next (j : Jig N) (i : Fin N) :
    row j (j.train i) (i.val + 1) = insert i (row j (j.train i) i.val) := by
  ext v
  by_cases h : v = i
  · subst v; simp
  · simp only [mem_row, mem_insert, h, false_or, show v.val < i.val + 1 ↔ v.val < i.val by omega]

theorem row_skip {i : Fin N} (hi : j.train i ≠ k) :
    row j k (i.val + 1) = row j k i.val := by
  ext v
  by_cases h : v = i
  · subst v; simp [hi]
  · simp [show v.val < i.val + 1 ↔ v.val < i.val by omega]

theorem sum_full {A : Type} [AddCommMonoid A] (j : Jig N) (f : Quire N → A) :
    ∑ k, ∑ i ∈ j.train.full k, f i = ∑ i, f i := by
  simp [Train.full, chain_eq, row, sum_add_distrib, Fintype.sum_sum_type, sum_filter]

  rw [sum_comm]
  simp

variable [Zoom]

theorem transfer {p : ℝ} {x y : K} (h : ExactPrice p x) (hy : High p (y - x)) :
    ExactPrice p y := by simpa using h.add hy

def variance {A : Type} (x : A → Coord) (I : Finset A) :=
  ∑ i ∈ I, (x i).cone - (∑ i ∈ I, x i).cone

theorem variance_center {A : Type} (x : A → Coord) (I : Finset A) (z : K) :
    variance x I = ∑ i ∈ I, (x i).ray z - (∑ i ∈ I, x i).ray z := by
  simp only [variance, Coord.ray, Coord.b, Coord.q, Prod.fst_sum, Prod.snd_sum,
    mul_sum, sum_add_distrib, sum_sub_distrib]; abel

variable [Request] [Design] [Forecast] {s : Stage}

namespace Split

variable (c : Split s j)

/-- Total and variance on any group of legs. -/
def total (I : Finset (Quire N)) : Coord := ∑ i ∈ I, c.legs i
def V (I) := variance c.legs I
def swarm (T : Finset (Fin N)) : Coord := ∑ i ∈ T, c.sat i

/-- Total on a singleton plus satellites. -/
def load (k : Principal) (T) := c.leaf k + c.swarm T

@[simp] theorem legs_inl (k) : c.legs (.inl k) = c.leaf k := rfl
@[simp] theorem legs_inr (i) : c.legs (.inr i) = c.sat i := rfl

theorem total_parts (U T) : c.total (disjSum U T) =
    ∑ k ∈ U, c.leaf k + c.swarm T := by rw [total, sum_disjSum]; rfl

theorem total_sat (T) : c.total (disjSum ∅ T) = c.swarm T := by
  rw [c.total_parts, sum_empty, zero_add]

theorem total_one (k T) : c.total (singletonAt k T) = c.load k T := by
  rw [total, sum_singletonAt]; rfl

theorem total_two {k l : Principal} (hne : k ≠ l) (T) :
    c.total (disjSum {k, l} T) = c.leaf k + c.load l T := by
  rw [total_parts, sum_pair hne, add_assoc]; rfl

theorem load_insert (k) {T : Finset (Fin N)} {i} (hi : i ∉ T) :
    c.load k (insert i T) = c.load k T + c.sat i := by
  unfold load swarm; rw [sum_insert hi]; abel

@[simp] theorem load_empty (k) : c.load k ∅ = c.leaf k := by simp [load, swarm]

theorem load_row (k) (v : Fin (N + 1)) :
    c.load k (row j k v.val) = c.chain k v := by
  induction v using Fin.induction with
  | zero => rw [Fin.val_zero, row_zero, load_empty]; rfl
  | succ i ih =>
    rw [Fin.val_succ]
    by_cases hi : j.train i = k
    · subst k
      rw [row_next, load_insert _ _ (by simp)]
      exact (congrArg (· + c.sat i) ih).trans (c.join i)
    · rw [row_skip hi]
      exact ih.trans ((c.castSucc k i).trans (ite_eq_right hi))

theorem leaf_eq (k) : c.leaf k = c.X k - c.swarm (row j k N) :=
  eq_sub_of_add_eq ((c.load_row k (Fin.last N)).trans (c.last k))

theorem total_chain (k) (v : Fin (N + 1)) :
    c.total (j.train.chain k v.val) = c.chain k v := by
  rw [chain_eq, total_one, load_row]

theorem total_before (i) : c.total (j.train.before i) = c.before i :=
  c.total_chain _ i.castSucc
theorem total_through (i) : c.total (j.train.through i) = c.through i :=
  c.total_chain _ i.succ
theorem total_full (k) : c.total (j.train.full k) = c.X k :=
  (c.total_chain _ (Fin.last N)).trans (c.last k)
theorem total_all : ∑ i, c.legs i = ∑ k, c.X k :=
  (sum_full _ _).symm.trans (sum_congr rfl fun k _ => c.total_full k)

theorem V_eq (I) : c.V I = ∑ i ∈ I, (c.legs i).cone - (c.total I).cone := rfl

theorem V_sat (T) : c.V (disjSum ∅ T) = variance c.sat T := by
  rw [V_eq, sum_disjSum, sum_empty, zero_add, total_sat]; rfl

theorem V_one (k T) : c.V (singletonAt k T) =
    (c.leaf k).cone + ∑ i ∈ T, (c.sat i).cone - (c.load k T).cone := by
  rw [V_eq, total_one, sum_singletonAt]; rfl

/-- Excess over an exact χ per satellite. -/
def excess (k T) := c.V (singletonAt k T) - (T.card : K) * χ s

theorem excess_empty (k) : c.excess k ∅ = 0 := by simp [excess, V_one]

theorem excess_add (k) {T : Finset (Fin N)} {i} (hi : i ∉ T) :
    c.excess k (insert i T) = c.excess k T +
      ((c.load k T).cone + (c.sat i).cone - (c.load k (insert i T)).cone - χ s) := by
  rw [excess, excess, V_one, V_one, sum_insert hi, card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  abel

namespace OK

variable {c} {t : ℝ} (h : c.OK t)
include h

theorem excess_row (k) (v : Fin (N + 1)) : c.excess k (row j k v.val) = 0 := by
  induction v using Fin.induction with
  | zero => rw [Fin.val_zero, row_zero, excess_empty]
  | succ i ih =>
    rw [Fin.val_succ]
    by_cases hi : j.train i = k
    · subst k
      rw [row_next, excess_add _ _ (by simp), ← row_next]
      change c.excess _ (row _ _ i.castSucc.val) + ((c.load _ (row _ _ i.castSucc.val)).cone
        + _ - (c.load _ (row _ _ i.succ.val)).cone - _) = _
      rw [ih, zero_add, load_row, load_row]
      exact sub_eq_zero.mpr (h.attach i)
    · rw [row_skip hi]; exact ih

theorem V_row (k) (v : Fin (N + 1)) :
    c.V (singletonAt k (row j k v.val)) = (row j k v.val).card * χ s :=
  sub_eq_zero.mp (h.excess_row _ _)

/-- Full energy. -/
theorem sum_cone :
    ∑ i, (c.legs i).cone = ∑ k, (c.X k).cone + N * χ s := by
  have count := sum_full j (Sum.elim (fun _ => 0) (fun _ => (1 : K)))
  simp [Fintype.sum_sum_type, Train.full, chain_eq] at count
  rw [← sum_full j, ← count, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have eq := h.V_row k (Fin.last N)
  rw [Fin.val_last, ← chain_eq, ← Train.full, V_eq, total_full] at eq
  exact eq_add_of_sub_eq' eq

theorem leaf_large (k) : Large s (c.leaf k) := (h.large k).near (h.leaf k)

theorem swarm (T) : Price 0 (c.swarm T) := Price.sum fun i _ => h.sat_price i

theorem swarm_plus {T} (hT : T.Nonempty) : Plus 0 (c.swarm T).q := by
  rw [Split.swarm, Coord.q, Prod.snd_sum]
  exact Plus.sum hT fun i _ => h.sat_plus i

theorem swarm_pitch {T} (hT : T.Nonempty) : Price 0 (c.swarm T).pitch :=
  by simpa using (h.swarm T).fst.div (h.swarm_plus hT).low

theorem load (k T) : Price 0 (c.load k T - c.X k) := by
  rw [Split.load, add_sub_right_comm]
  exact (h.leaf k).add (h.swarm T)

theorem load_large (k T) : Large s (c.load k T) := (h.large k).near (h.load k T)
theorem load_plus {k} (hk : Owned k) (T) : Plus (-s.bandN) (c.load k T).q :=
  ⟨(h.load_large _ _).charge, h.positive_near hk (h.load _ _)⟩

theorem pair_large {k l} (hne : k ≠ l) : Large s (c.X k + c.X l) := by
  have ub : Price (-s.bandN) (c.X k + c.X l).b := (h.large k).b.add (h.large l).b
  refine ⟨h.pair _ _ hne, ?_⟩
  simpa only [sub_self] using! ub.div (h.pair _ _ hne).low

theorem two_large {k l} (hne : k ≠ l) (T) : Large s (c.leaf k + c.load l T) := by
  refine (h.pair_large hne).near ?_
  rw [add_sub_add_comm]
  exact (h.leaf k).add (h.load l T)

theorem total_low {I} (hi : Minority I) : Low 0 (c.total I).q := by
  have l : -s.bandN ≤ 0 := by eprice [s.weight_pos]
  obtain ⟨T, ⟨rfl, hT⟩ | ⟨k, rfl, _⟩ | ⟨k, d, rfl, hne⟩⟩ := hi.cases
  · rw [total_sat]
    exact (h.swarm_plus (card_pos.mp (by omega))).low
  · rw [total_one]; exact (h.load_large _ _).charge.low.mono l
  · rw [total_two _ hne]; exact (h.two_large hne _).charge.low.mono l

theorem leg_low (i) : Low 0 (c.legs i).q := by
  cases i with
  | inl k => exact (h.leaf_large k).charge.low.mono (by eprice [s.weight_pos])
  | inr v => exact (h.sat_plus v).low

theorem leg_price (i) : Price (-s.bandN) (c.legs i) := by
  cases i with
  | inl k => exact (h.leaf_large k).price
  | inr v => exact (h.sat_price v).mono (by eprice [s.weight_pos])

end OK

variable {A R : Type} [Reps A R]

theorem Family.var {t : ℝ} {c : A → Split s j} (h : Family t c) {I} (hi : Minority I) :
    Lifts (fun a => (c a).V I) := by
  unfold V variance
  zmove [Coord.lifts_cone, h.legs]
  · intro i _ a _
    exact ((h.ok a).leg_low i).ne_zero
  · exact fun a _ => ((h.ok a).total_low hi).ne_zero

end Split

/-! ## Omitting an attachment on a single chain

If some earlier attachments are left out, the variance gained by a
later attachment is *strictly larger*. Indeed the centroid moves
back by order 1/n. This dominates the effects of changing the
large through-charge at that attachment.
-/

namespace Split.OK

variable {c : Split s j} {t : ℝ} (h : c.OK t)
include h

private theorem back {k : Principal} (hk : Owned k) {T U : Finset (Fin N)}
    (sub : T ⊂ U) (own : ∀ i ∈ U, j.train i = k) :
    Plus s.bandN (((c.load k U).pitch - (c.load k T).pitch) / c.d) := by
  let x := c.load k T
  let y := c.load k U
  have hy : Plus (-s.bandN) y.q := h.load_plus hk U
  have hx : x.q ≠ 0 := (h.load_plus hk T).ne
  let W := U \ T
  have hw : W.Nonempty := sdiff_nonempty.mpr sub.2
  have diff : ∑ i ∈ W, c.sat i = y - x := by
    rw [show y - x = c.swarm U - c.swarm T from add_sub_add_left_eq_sub ..]
    exact eq_sub_of_add_eq (sum_sdiff sub.1)
  have r : Plus 0 (∑ i ∈ W, ((c.sat i).b - x.pitch * (c.sat i).q) / c.d) := by
    apply Plus.sum hw
    intro i hi
    rw [← Coord.pitch_mul (h.sat_plus i).ne, ← sub_mul, mul_div_right_comm, h.sat_pitch]
    refine Plus.right (h.side ?_) (h.sat_plus i)
    rw [own i (mem_sdiff.mp hi).1]
    exact h.load _ _
  rw [← sum_div, sum_sub_distrib, ← mul_sum] at r

  unfold Coord.b Coord.q at r
  rw [← Prod.fst_sum, ← Prod.snd_sum, diff] at r
  change Plus 0 (((y.b - x.b) - x.pitch * (y.q - x.q)) / c.d) at r
  rw [mul_sub, Coord.pitch_mul hx, sub_sub_sub_cancel_right,
    ← Coord.pitch_mul hy.ne, ← sub_mul, mul_div_right_comm] at r
  simpa only [mul_div_cancel_right₀ _ hy.ne, zero_sub, neg_neg] using r.div hy

private theorem cost_gain {i} {x : Coord}
    (hx : Price 0 (x - c.X (j.train i)))
    (b : Plus s.bandN (((c.through i).pitch - x.pitch) / c.d)) :
    Plus s.bandN (c.cost x i - c.cost (c.through i) i) := by
  let y := c.through i
  have gap : Plus s.bandN ((c.target i - x.pitch) ^ 2 - (c.target i - y.pitch) ^ 2) := by
    have shift : Plus s.bandN ((c.target i - x.pitch) / c.d - (c.target i - y.pitch) / c.d) :=
      by rwa [← sub_div, sub_sub_sub_cancel_left]
    have dsq : Plus 0 (c.d ^ 2) := by simpa using Plus.sq h.d_app.exactPrice
    have z := (shift.sq_sub (h.side (h.through i)) (h.side hx)).right dsq
    rwa [div_pow, div_pow, ← sub_div, div_mul_cancel₀ _ dsq.ne] at z
  apply gap.near
  rw [Split.cost, Split.cost, add_sub_add_comm, add_sub_cancel_left]
  have dq : Price 0 (x.q - (c.through i).q) := by
    suffices Price 0 (x - c.through i) from this.snd
    simpa using hx.sub (h.through i)
  dprice s.weight_pos [h.χ_app.price, dq, ((h.large _).near hx).charge]

private theorem fee_eq {i} {x : Coord} (nx : x.q ≠ 0) (d : x.q - (c.sat i).q ≠ 0) :
    (x - c.sat i).cone + (c.sat i).cone - x.cone - χ s =
      ((c.sat i).q * x.q / (x.q - (c.sat i).q)) * (c.cost x i - c.cost (c.through i) i) := by
  have e : (c.sat i).q * c.cost (c.through i) i = χ s :=
    div_mul_cancel₀ _ (h.cost_pos (h.through i)).ne
  rw [add_sub_right_comm]
  change (c.sat i).offset x - _ = _
  rw [Coord.offset_eq (h.sat_plus i).ne nx d, h.sat_pitch, Split.cost, ← e]
  field_simp
  ring

private theorem more {i} {T : Finset (Fin N)} (hi : i ∉ T)
    (sub : insert i T ⊂ row j (j.train i) (i.val + 1)) :
    Plus s.bandN (c.excess (j.train i) (insert i T) - c.excess (j.train i) T) := by
  have b := h.back (owner _ _) sub (fun _ hu => (mem_row.mp hu).1)
  rw [show i.val + 1 = i.succ.val from rfl, load_row] at b
  have f := h.cost_gain (h.load _ _) b
  let x := c.load (j.train i) (insert i T)
  have hx : Plus (-s.bandN) x.q := h.load_plus (owner _ _) _
  have bef : c.load (j.train i) T = x - c.sat i :=
    eq_sub_of_add_eq (c.load_insert _ hi).symm
  have d : Plus (-s.bandN) (x.q - (c.sat i).q) := by
    change Plus _ (x - c.sat i).q
    rw [← bef]
    exact h.load_plus (owner _ _) _
  rw [excess_add _ _ hi, add_sub_cancel_left, bef, h.fee_eq hx.ne d.ne]
  exact f.left (by simpa using (hx.left (h.sat_plus i)).div d)

private theorem split_excess (T : Finset (Fin N)) (own : ∀ i ∈ T, j.train i = k) :
    (c.excess k T = 0 ∧ (T.Nonempty → j.train.IsPrefix (singletonAt k T))) ∨
    Plus s.bandN (c.excess k T) := by
  induction T using Finset.induction_on_max with
  | empty => exact .inl ⟨c.excess_empty _, by simp⟩
  | insert i T hi ih =>
    obtain rfl := (own i (mem_insert_self _ _)).symm
    have sub : insert i T ⊆ row j (j.train i) (i.val + 1) := by
      intro v hv
      refine mem_row.mpr ⟨own _ hv, ?_⟩
      rcases mem_insert.mp hv with rfl | hv
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hi v hv)
    rcases sub.eq_or_ssubset with eq | lt
    · rw [eq]
      exact .inl ⟨h.excess_row _ i.succ, fun _ => ⟨i, (chain_eq _ _ _).symm⟩⟩
    right
    have p := h.more (fun hi' => lt_irrefl i (hi i hi')) lt
    rcases ih (fun v hv => own v (mem_insert_of_mem hv)) with ⟨e, _⟩ | a
    · simpa [e] using p
    · simpa using p.add a

theorem excess_plus {T : Finset (Fin N)} (ht : T.Nonempty)
    (own : ∀ i ∈ T, j.train i = k)
    (np : ¬ j.train.IsPrefix (singletonAt k T)) : Plus s.bandN (c.excess k T) :=
  (h.split_excess T own).resolve_left fun bad => np (bad.2 ht)

end Split.OK

/-! ## Variance chords for the jig parameter: satellite sets

For satellite-only variance one can even use chords between
*different* hubs, thanks to normalization. Shrinking the
normalized masses shrinks the variance by a definite amount, by
the positive minimum formula.
-/

omit [Request] [Design] [Forecast] in
theorem Plus.replace_diff {x y x' y' : K} {p : ℝ} (h : Plus p (x - y))
    (hx : High p (x' - x)) (hy : High p (y' - y)) :
    Plus p (x' - y') := by
  apply h.near
  rw [sub_sub_sub_comm]
  exact hx.sub hy

omit [Request] [Design] [Forecast] in
theorem Plus.between {x y z : K} {p : ℝ} (hx : Plus p x) (hz : Plus p z)
    (l : x ≤ y) (r : y ≤ z) : Plus p y :=
  hx.of_le (hz.price.of_le (hx.pos.le.trans l) r) l

namespace Split

variable (c : Split s j)

def mass (i) := (c.sat i).q * c.d ^ 2

def openCost (T : Finset (Fin N)) (z : K) :=
  ∑ i ∈ T, c.mass i * (K.real (j.mark i) - z) ^ 2

namespace OK

variable {c} {t : ℝ} (h : c.OK t)
include h

private theorem mass_approx (i) :
    Price s.bandN (c.mass i - χ s * ((j.w c.u i) ^ 2)⁻¹) := by
  have eq : c.mass i - χ s * ((j.w c.u i) ^ 2)⁻¹ =
      ((c.sat i).q - c.R / (j.w c.u i) ^ 2) * c.d ^ 2 := by
    rw [mass, sub_mul, div_mul_eq_mul_div, R,
      div_mul_cancel₀ _ (pow_ne_zero _ h.d_app.ne), div_eq_mul_inv]
  rw [eq]
  dprice s.weight_pos [h.sat_approx i, h.d_app.price]

private theorem open_min {T} (hT : T.Nonempty) :
    (∀ z, c.V (disjSum ∅ T) ≤ c.openCost T z) ∧
      (∃ z, Price 0 z ∧ c.V (disjSum ∅ T) = c.openCost T z) := by
  have hp := h.swarm_plus hT
  have eq (z) : c.V (disjSum ∅ T) = c.openCost T z -
      (c.swarm T).q * ((c.swarm T).pitch - (c.target j.a + c.d * z)) ^ 2 := by
    rw [V_sat, variance_center _ _ (c.target j.a + c.d * z)]
    change _ - (c.swarm T).ray _ = _
    rw [Coord.ray_eq hp.ne]
    congr 1
    unfold openCost
    refine sum_congr rfl fun i _ => ?_
    rw [Coord.ray_eq (h.sat_plus i).ne, h.sat_pitch, h.target_mark i,
        add_sub_add_left_eq_sub, ← mul_sub, mul_pow, mass, mul_assoc]
  refine ⟨fun z => (eq z).trans_le (sub_le_self _ (mul_nonneg hp.pos.le (sq_nonneg _))),
    ((c.swarm T).pitch - c.target j.a) / c.d, ?_, ?_⟩
  · simpa using ((h.swarm_pitch hT).sub (h.price_target j.a)).div h.d_app.exactPrice.low
  · rw [eq (((c.swarm T).pitch - c.target j.a) / c.d), mul_div_cancel₀ _ h.d_app.ne]
    simp

variable {c' : Split s j} (h' : c'.OK t) {p : ℝ} (lt : p < s.bandN)
  (shift : Plus p (c'.u - c.u))
include h' lt shift

private theorem mass_sub (i) : Plus p (c.mass i - c'.mass i) := by
  refine Plus.replace_diff ?_ ((h.mass_approx i).high lt) ((h'.mass_approx i).high lt)
  rw [← mul_sub]
  have a := h.good.w_plus i
  have b := h'.good.w_plus i
  exact (((h.good.w_sub h'.good shift i).sq_sub a b).inv_sub a.sq₀ b.sq₀).left
    (.of_app h.χ_app h.χ_pos)

private theorem openCost_sub {T : Finset (Fin N)} (ht : 2 ≤ T.card) {z : K} (hz : Price 0 z) :
    Plus p (c.openCost T z - c'.openCost T z) := by
  unfold openCost
  simp only [← sum_sub_distrib, ← sub_mul]
  have gap : ∃ i ∈ T, Low 0 (K.real (j.mark i) - z) := by
    by_contra! bad
    obtain ⟨i, hi, l, hl, hne⟩ := one_lt_card.mp ht
    have sm (k) (hk : k ∈ T) : High 0 (K.real (j.mark k) - z) := not_not.mp (bad k hk)
    have e := (sm i hi).sub (sm l hl)
    rw [sub_sub_sub_cancel_right, ← map_sub] at e
    exact (ExactPrice.real (sub_ne_zero.mpr (h.good.mark_injective.ne hne))).low e

  obtain ⟨i, hi, g⟩ := gap
  have m := h.mass_sub h' lt shift
  have q (k) : Price 0 (K.real (j.mark k) - z) := (Price.real _).sub hz
  have sg := Plus.sq (show ExactPrice 0 _ from ⟨q i, g⟩)
  rw [zero_add] at sg
  refine Plus.sum_some ?_ (fun k _ => mul_nonneg (m k).pos.le (sq_nonneg _)) ⟨i, hi, (m i).right sg⟩
  intro k _
  rw [sq]
  simpa using (m k).price.mul ((q k).mul (q k))

theorem sat_chord {T : Finset (Fin N)} (ht : 2 ≤ T.card) :
    ExactPrice p (c.V (disjSum ∅ T) - c'.V (disjSum ∅ T)) := by
  have nt : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, z, hz, e⟩ := h.open_min nt
  obtain ⟨a', z', hz', e'⟩ := h'.open_min nt
  exact ((h.openCost_sub h' lt shift ht hz).between (h.openCost_sub h' lt shift ht hz')
    (sub_le_sub e.ge (a' z)) (sub_le_sub (a z') e'.ge)).toExactPrice

end OK

/-! ## Variance chords for the jig parameter: off-chain

With one principal leg, variance is, up to order 1/n, the conic
energy of the satellites in that principal frame. If some satellite
should be on the other chain, this leading term changes monotonically
through a range large compared to 1/n.
-/

def tail (i) := (Jig.step c.u * j.w c.u i)⁻¹

def factor (k : Principal) (i) :=
  if j.train i = k then 1 else if k = left then 1 + c.tail i else 1 - c.tail i

def baseCost (k) (T : Finset (Fin N)) := ∑ i ∈ T, χ s * (c.factor k i) ^ 2

namespace OK

variable {c} {t : ℝ} (h : c.OK t)
include h

theorem factor_plus (k i) : Plus 0 (c.factor k i) := by
  unfold factor
  split_ifs
  · exact .one
  · exact Plus.one.add (h.good.step_plus.right (h.good.w_plus i)).inv₀
  · exact h.good.recoil i

private theorem tail_id (i) : c.d * j.w c.u i * c.tail i =
    (c.X right).pitch - (c.X left).pitch := by
  rw [tail, d, mul_assoc ((c.X right).pitch - _) (Jig.step _) _, mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero h.good.step_plus.ne (h.good.w_plus i).ne), mul_one]

private theorem target_shift (hk : Owned k) (i) :
    Price s.bandN ((c.target i - (c.X k).pitch) - c.d * j.w c.u i * c.factor k i) := by
  have e : Price s.bandN (c.d * c.twist) := by simpa using h.d_app.price.mul h.price_twist
  convert e using 1
  rw [target, mul_add, factor]
  split
  · rename_i hi
    rw [hi, mul_one]; abel
  · rename_i hi
    rcases hk with rfl | rfl
    · rw [ite_eq_left rfl, mul_add, mul_one, h.tail_id, (owner j i).resolve_left hi]; abel
    · rw [ite_eq_right separate.symm, mul_sub, mul_one, h.tail_id, (owner j i).resolve_right hi]; abel

private theorem cost_one (hk : Owned k) (i) :
    Price s.bandN ((c.sat i).ray (c.X k).pitch - χ s * (c.factor k i) ^ 2) := by
  have eq : χ s * (c.factor k i) ^ 2 =
      c.R / (j.w c.u i) ^ 2 * (c.d * j.w c.u i * c.factor k i) ^ 2 := by
    rw [R, div_div, ← mul_pow, mul_pow (c.d * j.w c.u i), ← mul_assoc, div_mul_cancel₀]
    exact pow_ne_zero _ (mul_ne_zero h.d_app.ne (h.good.w_plus i).ne)
  rw [Coord.ray_eq (h.sat_plus i).ne, h.sat_pitch, eq]
  dprice s.weight_pos [h.target_shift hk i, h.sat_approx i, h.R_app.price, h.d_app.price,
    (h.good.w_app i).exactPrice, (h.factor_plus k i).price]

private theorem ray_hub {y : Coord} (e : Price 0 (y - c.X k)) :
    Price s.bandN (y.ray (c.X k).pitch) := by
  rw [Coord.ray_eq ((h.large _).near e).ne]
  dprice s.weight_pos [((h.large _).near e).charge, (h.large k).shift e]

theorem cost_approx' (hk : Owned k) (T) :
    Price s.bandN (c.V (singletonAt k T) - c.baseCost k T) := by
  have eq := variance_center c.legs (singletonAt k T) (c.X k).pitch
  change c.V _ = _ - (c.total _).ray _ at eq
  rw [eq, sum_singletonAt, total_one, baseCost, sub_right_comm, add_sub_assoc, ← sum_sub_distrib]
  exact ((h.ray_hub (h.leaf _)).add (Price.sum fun i _ => h.cost_one hk i)).sub
    (h.ray_hub (h.load _ _))

variable {c' : Split s j} (h' : c'.OK t) {p : ℝ} {T : Finset (Fin N)}
include h'

private theorem strict (off : ∃ i ∈ T, j.train i ≠ k)
    (step : ∀ i, j.train i ≠ k → Plus p (c.factor k i - c'.factor k i)) :
    Plus p (c.baseCost k T - c'.baseCost k T) := by
  rw [baseCost, baseCost, ← sum_sub_distrib]
  simp only [← mul_sub, ← mul_sum]
  have pos (i) (hi : j.train i ≠ k) :=
    (step i hi).sq_sub (h'.factor_plus k i) (h.factor_plus k i)
  obtain ⟨i, hi, neq⟩ := off
  refine Plus.left (Plus.sum_some ?_ ?_ ⟨i, hi, pos i neq⟩) (Plus.of_app h.χ_app h.χ_pos)
  · intro v _
    by_cases hv : j.train v = k
    · simp only [factor, ite_eq_left hv, sub_self]; exact .zero
    · exact (pos v hv).price
  · intro v _
    by_cases hv : j.train v = k
    · simp [factor, hv]
    · exact (pos v hv).pos.le

variable (lt : p < s.bandN) (shift : Plus p (c'.u - c.u))
include shift

private theorem cost_chord (off : ∃ i ∈ T, j.train i ≠ k) :
    ExactPrice p (c.baseCost k T - c'.baseCost k T) := by
  have f (i) : Plus p (c.tail i - c'.tail i) := h.good.recoil_sub h'.good shift i
  by_cases hk : k = left
  · refine (h.strict h' off ?_).toExactPrice
    intro i hi
    simpa only [factor, ite_eq_right hi, ite_eq_left hk, add_sub_add_left_eq_sub] using f i
  · rw [← neg_sub]
    refine (h'.strict h off ?_).toExactPrice.neg
    intro i hi
    simpa only [factor, ite_eq_right hi, ite_eq_right hk, sub_sub_sub_cancel_left] using f i

include lt

theorem off_chord (hk : Owned k) (off : ∃ i ∈ T, j.train i ≠ k) :
    ExactPrice p (c.V (singletonAt k T) - c'.V (singletonAt k T)) := by
  refine transfer (h.cost_chord h' shift off) ?_
  rw [sub_sub_sub_comm]
  exact ((h.cost_approx' hk T).sub (h'.cost_approx' hk T)).high lt

end OK
end Split

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Reserve
