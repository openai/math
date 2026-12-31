module

public import OAI.Analysis.NormEstimates.ScopedInstances

/-!
# Forks: pricing secants

The local experiment for §§11–12. In a triple of runs `x` we track

* both changes away from base (`chg`), and
* change to the first tip minus `t` times change to the second (`bend`).

`Sec` fixes `t` and prices the two changes and the bend.
Use `P.Bill M x` to bill each at its price times `M`.

The first pair may be arbitrarily close even at a fixed design
scale. The second can probe at larger amplitude in order
to let us work with *additive* errors (such as one-radius Taylor
errors in asymptotic spaces) **on that pair**.
-/

open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open scoped Analysis.NormEstimates.FastNormed

/-! ## The experiment -/

section

inductive Prong where
  | fst
  | snd

inductive Fork where
  | base
  | tip (l : Prong)

variable {E : Type*}

def chg [Sub E] (l : Prong) (x : Fork → E) : E := x (.tip l) - x .base

def bend [Sub E] [SMul ℝ E] (t : ℝ) (x : Fork → E) : E :=
  chg .fst x - t • chg .snd x

/-- Secant price, allowing quadratic errors into the defect. -/
@[ext]
structure Sec where
  t : ℝ
  cost : Prong → ℝ
  d : ℝ
  t_pos : 0 < t
  t_le : t ≤ 1
  cost_pos (l) : 0 < cost l
  sq_fst : cost .fst ^ 2 ≤ d
  sq_snd : t * cost .snd ^ 2 ≤ d

namespace Sec

variable (P : Sec)

theorem d_pos : 0 < P.d :=
  (pow_pos (P.cost_pos _) _).trans_le P.sq_fst

/-- Uniformly rescale prices (bend price quadratically). -/
def scale (M : ℝ) (h : 0 < M) : Sec where
  t := P.t
  cost l := P.cost l * M
  d := P.d * M ^ 2
  t_pos := P.t_pos
  t_le := P.t_le
  cost_pos l := mul_pos (P.cost_pos _) h
  sq_fst := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right P.sq_fst (sq_nonneg _)
  sq_snd := by
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right P.sq_snd (sq_nonneg _)

/-- All prices at most `R`. -/
structure Small (R : ℝ) : Prop where
  cost (l) : P.cost l ≤ R
  d : P.d ≤ R

/-- Basic bill in one norm. -/
structure Bill [SeminormedAddCommGroup E] [SMul ℝ E] (M : ℝ) (x : Fork → E) : Prop where
  diff (l) : ‖chg l x‖ ≤ P.cost l * M
  defect : ‖bend P.t x‖ ≤ P.d * M

end Sec

end

/-!
## Grades: testing all columns at once

For linear estimates we often want one proof to work at three different
orders (base, differences and defect). Use `Grade` to read from all three
and to choose the appropriate order and budget. Statements may still
spell out the three estimates for readability.
-/

inductive Grade where
  | base
  | diff (l : Prong)
  | defect

namespace Grade

variable (g : Grade) {α : Type*}

/-- Select by grade (base / either difference / bend).
Use `g.pick kb kd k` to choose an order, `g.pick A₀ A A` to
choose an absolute allowance (after normalizing the reads). -/
def pick : Grade → α → α → α → α
  | base, a, _, _ => a
  | diff _, _, b, _ => b
  | defect, _, _, c => c

theorem pick_cases {a b c : α} {p : α → Prop}
    (ha : p a) (hb : p b) (hc : p c) : p (g.pick a b c) := by
  cases g <;> assumption

theorem pick_self (a : α) : g.pick a a a = a := by cases g <;> rfl

theorem pick_of_ne_base {g : Grade} {a b : α} (h : g ≠ base) : g.pick a b b = b := by
  cases g
  · contradiction
  all_goals rfl

theorem pick_le [LE α] {a b c d : α} (ha : a ≤ d) (hb : b ≤ d) (hc : c ≤ d) :
    g.pick a b c ≤ d :=
  g.pick_cases (p := (· ≤ d)) ha hb hc

theorem le_pick [LE α] {a b c d : α} (ha : d ≤ a) (hb : d ≤ b) (hc : d ≤ c) :
    d ≤ g.pick a b c :=
  g.pick_cases (p := (d ≤ ·)) ha hb hc

theorem pick_add (a b c d e f : ℝ) :
    g.pick (a + d) (b + e) (c + f) = g.pick a b c + g.pick d e f := by cases g <;> rfl

theorem pick_mul (a b c d : ℝ) :
    g.pick (a * b) (a * c) (a * d) = a * g.pick b c d := by cases g <;> rfl

/-! ### Diamond order (differences incomparable) -/

def height (g : Grade) : ℕ := g.pick 0 1 2

instance : PartialOrder Grade := partialOrderOfSO (Grade.height ⁻¹'o (· < ·))

theorem base_le : base ≤ g := by
  cases g
  · exact le_rfl
  · exact Or.inr Nat.zero_lt_one
  · exact Or.inr (Nat.zero_lt_succ 1)

theorem le_defect : g ≤ defect := by
  cases g
  · exact base_le _
  · exact Or.inr (Nat.lt_succ_self 1)
  · exact le_rfl

theorem pick_antitone {a b c : ℕ} (hab : b ≤ a) (hbc : c ≤ b) :
    Antitone (fun g : Grade => g.pick a b c) := by
  rintro x y (rfl | h)
  · exact le_rfl
  change x.height < y.height at h
  cases x <;> cases y <;> simp only [height, pick] at * <;> omega

/-! ### Normalized slices -/

variable (P : Sec)

/-- Read at this grade: base value, or **normalized** change or bend.
Also called a slice. -/
def read {E : Type*} [Sub E] [SMul ℝ E] (g : Grade) (P : Sec) (x : Fork → E) : E :=
  match g with
  | base => x .base
  | diff l => (P.cost l)⁻¹ • chg l x
  | defect => P.d⁻¹ • bend P.t x

section

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem read_diff (l) (x : Fork → E) :
    P.cost l • (diff l).read P x = chg l x :=
  smul_inv_smul₀ (P.cost_pos l).ne' _

theorem read_defect (x : Fork → E) :
    P.d • defect.read P x = bend P.t x :=
  smul_inv_smul₀ P.d_pos.ne' _

/-- Pass a linear operation through all grades. -/
theorem read_map (L : E →ₗ[ℝ] F) (x : Fork → E) :
    g.read P (fun b => L (x b)) = L (g.read P x) := by
  cases g <;> simp [read, chg, bend]

@[simp] theorem read_zero : g.read P (0 : Fork → E) = 0 := by
  cases g <;> simp [read, chg, bend]

theorem read_neg (x : Fork → E) :
    g.read P (fun b => -x b) = -g.read P x :=
  g.read_map P (-LinearMap.id) x

theorem read_add (x y : Fork → E) :
    g.read P (fun b => x b + y b) = g.read P x + g.read P y := by
  cases g <;> simp only [read, chg, bend, add_sub_add_comm, smul_add]

theorem read_sub (x y : Fork → E) :
    g.read P (fun b => x b - y b) = g.read P x - g.read P y := by
  simp only [sub_eq_add_neg, read_add, read_neg]

theorem read_smul (r : ℝ) (x : Fork → E) :
    g.read P (fun b => r • x b) = r • g.read P x :=
  g.read_map P (r • LinearMap.id) x

theorem read_sum {ι : Type*} {s : Finset ι} (x : ι → Fork → E) :
    g.read P (fun b => ∑ i ∈ s, x i b) = ∑ i ∈ s, g.read P (x i) := by
  cases g <;> simp [read, chg, bend, Finset.sum_sub_distrib, ← Finset.smul_sum]

end

variable {E F : Type*} [Sub E] [SMul ℝ E] [Sub F] [SMul ℝ F]

theorem read_apply {ι : Type*} (x : Fork → ι → E) (i : ι) :
    g.read P x i = g.read P (fun b => x b i) := by
  cases g <;> rfl

/-- Pass a linear relation through all grades. For example use the
graph of a partially linear map (such as integration on integrable
functions). -/
theorem read_rel (R : E → F → Prop)
    (sub : ∀ ⦃x y x' y'⦄, R x y → R x' y' → R (x - x') (y - y'))
    (smul : ∀ (r : ℝ) ⦃x y⦄, R x y → R (r • x) (r • y))
    {f : Fork → E} {f' : Fork → F}
    (h : ∀ b, R (f b) (f' b)) :
    R (g.read P f) (g.read P f') := by
  have d (l) : R (chg l f) (chg l f') := sub (h _) (h _)
  cases g with
  | base => exact h .base
  | diff l => exact smul _ (d l)
  | defect => exact smul _ (sub (d .fst) (smul _ (d .snd)))

/-- In particular the graph of a partially defined map. -/
theorem read_on (D : E → Prop) (f : E → F)
    (sub : ∀ ⦃x y⦄, D x → D y → D (x - y) ∧ f (x - y) = f x - f y)
    (smul : ∀ (r : ℝ) ⦃x⦄, D x → D (r • x) ∧ f (r • x) = r • f x)
    {x : Fork → E} (h : ∀ b, D (x b)) :
    D (g.read P x) ∧ f (g.read P x) = g.read P (fun b => f (x b)) := by
  refine g.read_rel P (fun x y => D x ∧ f x = y) ?_ ?_ (fun b => ⟨h b, rfl⟩)
  · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact sub a b
  · rintro r _ _ ⟨a, rfl⟩
    exact smul r a

end Grade

/-!
## Relaxing secant prices

Use `P.Relax M Q N` to pass from a secant bill (or many bills)
at `P` with multiplier `M`, to one at `Q` with multiplier `N`.
-/

namespace Sec

structure Relax (P : Sec) (M : ℝ) (Q : Sec) (N : ℝ) : Prop where
  same : P.t = Q.t
  cost (l) : P.cost l * M ≤ Q.cost l * N
  d : P.d * M ≤ Q.d * N

variable {P Q : Sec} {M N : ℝ}

namespace Relax

theorem trans {R : Sec} {K} (h : P.Relax M Q N) (g : Q.Relax N R K) :
    P.Relax M R K :=
  ⟨h.same.trans g.same, fun l => (h.cost l).trans (g.cost l), h.d.trans g.d⟩

theorem mono (h : M ≤ N) : P.Relax M P N :=
  ⟨rfl, fun _ => mul_le_mul_of_nonneg_left h (P.cost_pos _).le,
   mul_le_mul_of_nonneg_left h P.d_pos.le⟩

theorem factor (r : P.Relax 1 Q 1) (hm : 0 ≤ M) :
    P.Relax M Q M := by
  rcases r with ⟨t, c, d⟩
  simp only [mul_one] at c d
  exact ⟨t, fun l => mul_le_mul_of_nonneg_right (c l) hm, mul_le_mul_of_nonneg_right d hm⟩

variable {r s : ℝ} {hr : 0 < r} {hs : 0 < s}

theorem into (h : M ≤ r * N) (h' : M ≤ r ^ 2 * N) : P.Relax M (P.scale r hr) N :=
  ⟨rfl, fun _ => (mul_le_mul_of_nonneg_left h (P.cost_pos _).le).trans_eq (mul_assoc ..).symm,
   (mul_le_mul_of_nonneg_left h' P.d_pos.le).trans_eq (mul_assoc ..).symm⟩

theorem out (h : r * M ≤ N) (h' : r ^ 2 * M ≤ N) : (P.scale r hr).Relax M P N :=
  ⟨rfl, fun _ => (mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left h (P.cost_pos _).le),
   (mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left h' P.d_pos.le)⟩

theorem both (h : r * M ≤ s * N) (h' : r ^ 2 * M ≤ s ^ 2 * N) :
    (P.scale r hr).Relax M (P.scale s hs) N := by
  constructor
  · rfl
  · intro l
    simpa only [scale, mul_assoc] using mul_le_mul_of_nonneg_left h (P.cost_pos l).le
  · simpa only [scale, mul_assoc] using mul_le_mul_of_nonneg_left h' P.d_pos.le

end Relax

theorem Bill.relax {E : Type*} [SeminormedAddCommGroup E] [SMul ℝ E] {x : Fork → E}
    (h : P.Bill M x) (r : P.Relax M Q N) : Q.Bill N x :=
  ⟨fun l => (h.diff l).trans (r.cost l), by rw [← r.same]; exact h.defect.trans r.d⟩

end Sec

/-!
## Secant bills under linear operations

Arithmetic in `P.Bill`, including a test via normalized slices.
-/

theorem norm_inv_smul_le_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (x : E) (A) :
    ‖r⁻¹ • x‖ ≤ A ↔ ‖x‖ ≤ r * A := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]

namespace Sec.Bill

variable {P : Sec} {A B : ℝ}
variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
variable {f g : Fork → E}

section

variable [SMul ℝ E]

theorem weaken (hf : P.Bill A f) (h : A ≤ B) : P.Bill B f :=
  hf.relax (.mono h)

theorem nonneg (hf : P.Bill A f) : 0 ≤ A :=
  nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf.defect) P.d_pos

theorem congr (hf : P.Bill A f) (h : ∀ b, g b = f b) : P.Bill A g :=
  funext h ▸ hf

variable [SMul ℝ F] {p : Fork → E × F}

theorem fst (h : P.Bill A p) : P.Bill A (fun b => (p b).1) :=
  ⟨fun l => (max_le_iff.mp (h.diff l)).1, (max_le_iff.mp h.defect).1⟩

theorem snd (h : P.Bill A p) : P.Bill A (fun b => (p b).2) :=
  ⟨fun l => (max_le_iff.mp (h.diff l)).2, (max_le_iff.mp h.defect).2⟩

theorem prod {g : Fork → F} (hf : P.Bill A f) (hg : P.Bill A g) :
    P.Bill A (fun b => (f b, g b)) :=
  ⟨fun l => max_le (hf.diff l) (hg.diff l), max_le hf.defect hg.defect⟩

end

theorem const [Module ℝ E] (x : E) : P.Bill 0 (fun _ => x) := by
  constructor <;> simp [bend, chg]

variable [NormedSpace ℝ E]

theorem read (hf : P.Bill A f) {a : Grade} (ha : a ≠ .base) :
    ‖a.read P f‖ ≤ A := by
  cases a with
  | base => contradiction
  | diff l => exact (norm_inv_smul_le_iff (P.cost_pos l) ..).mpr (hf.diff l)
  | defect => exact (norm_inv_smul_le_iff P.d_pos ..).mpr hf.defect

theorem of_read (h : ∀ a : Grade, a ≠ .base → ‖a.read P f‖ ≤ A) :
    P.Bill A f :=
  ⟨fun l => (norm_inv_smul_le_iff (P.cost_pos l) ..).mp (h (.diff l) (by nofun)),
    (norm_inv_smul_le_iff P.d_pos ..).mp (h .defect (by nofun))⟩

theorem read_all (hf : P.Bill A f) (h : ‖f .base‖ ≤ B) (a : Grade) :
    ‖a.read P f‖ ≤ a.pick B A A := by
  by_cases ha : a = .base
  · subst a; exact h
  rw [Grade.pick_of_ne_base ha]
  exact hf.read ha

theorem neg (hf : P.Bill A f) : P.Bill A (fun b => -f b) := by
  refine of_read fun a ha => ?_
  rw [a.read_neg, norm_neg]
  exact hf.read ha

theorem add (hf : P.Bill A f) (hg : P.Bill B g) :
    P.Bill (A + B) (fun b => f b + g b) := by
  refine of_read fun a ha => ?_
  rw [a.read_add]
  exact (norm_add_le ..).trans (add_le_add (hf.read ha) (hg.read ha))

theorem sub (hf : P.Bill A f) (hg : P.Bill B g) :
    P.Bill (A + B) (fun b => f b - g b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem add_const (hf : P.Bill A f) (x : E) : P.Bill A (fun b => f b + x) :=
  (hf.add (.const x)).weaken (add_zero A).le

theorem const_add (hf : P.Bill A f) (x : E) : P.Bill A (fun b => x + f b) :=
  ((const x).add hf).weaken (zero_add A).le

theorem sub_const (hf : P.Bill A f) (x : E) : P.Bill A (fun b => f b - x) :=
  (hf.sub (.const x)).weaken (add_zero A).le

theorem sum {ι : Type*} {s : Finset ι} {A : ι → ℝ} {x : ι → Fork → E}
    (h : ∀ i ∈ s, P.Bill (A i) (x i)) :
    P.Bill (∑ i ∈ s, A i) (fun b => ∑ i ∈ s, x i b) := by
  refine of_read fun a ha => ?_
  rw [a.read_sum]
  exact norm_sum_le_of_le _ fun i hi => (h i hi).read ha

theorem linear [NormedSpace ℝ F] (hf : P.Bill A f) (L : E →ₗ[ℝ] F)
    (h₀ : 0 ≤ B) (hL : ∀ x, ‖L x‖ ≤ B * ‖x‖) :
    P.Bill (B * A) (fun b => L (f b)) := by
  refine of_read fun a ha => ?_
  rw [a.read_map]
  exact (hL _).trans (mul_le_mul_of_nonneg_left (hf.read ha) h₀)

theorem map [NormedSpace ℝ F] (hf : P.Bill A f) (L : E →L[ℝ] F) :
    P.Bill (‖L‖ * A) (fun b => L (f b)) :=
  hf.linear L.toLinearMap (norm_nonneg _) L.le_opNorm

theorem const_smul (hf : P.Bill A f) (r : ℝ) :
    P.Bill (‖r‖ * A) (fun b => r • f b) :=
  hf.linear (r • LinearMap.id) (norm_nonneg _) (norm_smul_le r)

theorem smul_const {r : Fork → ℝ} (hr : P.Bill A r) (x : E) :
    P.Bill (‖x‖ * A) (fun b => r b • x) :=
  hr.linear (LinearMap.id.smulRight x) (norm_nonneg _)
    (fun r => (norm_smul_le r x).trans_eq (mul_comm ..))

end Sec.Bill

/-! ## Carrying a bound as well as a bill -/

namespace Sec

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Carry absolute bounds on **all** values, as well as billing variation.
Convenient for nested polynomial operations. -/
structure Load (P : Sec) (A₀ A : ℝ) (x : Fork → E) : Prop where
  bound (b) : ‖x b‖ ≤ A₀
  bill : P.Bill A x

namespace Load

variable {P : Sec} {A₀ A B₀ B : ℝ} {x : Fork → E}

theorem const {v : E} (h : ‖v‖ ≤ A₀) : P.Load A₀ 0 (fun _ => v) :=
  ⟨fun _ => h, .const v⟩

theorem fst {p : Fork → E × F} (h : P.Load A₀ A p) :
    P.Load A₀ A (fun b => (p b).1) :=
  ⟨fun b => (max_le_iff.mp (h.bound b)).1, h.bill.fst⟩

theorem snd {p : Fork → E × F} (h : P.Load A₀ A p) :
    P.Load A₀ A (fun b => (p b).2) :=
  ⟨fun b => (max_le_iff.mp (h.bound b)).2, h.bill.snd⟩

variable (hx : P.Load A₀ A x)
include hx

theorem relax {Q : Sec} (h₀ : A₀ ≤ B₀) (r : P.Relax A Q B) : Q.Load B₀ B x :=
  ⟨fun b => (hx.bound b).trans h₀, hx.bill.relax r⟩

theorem weaken (h₀ : A₀ ≤ B₀) (h : A ≤ B) : P.Load B₀ B x :=
  hx.relax h₀ (.mono h)

theorem nonneg : 0 ≤ A₀ ∧ 0 ≤ A :=
  ⟨(norm_nonneg _).trans (hx.bound .base), hx.bill.nonneg⟩

theorem neg : P.Load A₀ A (fun b => -x b) :=
  ⟨fun b => (norm_neg _).trans_le (hx.bound b), hx.bill.neg⟩

theorem add {y : Fork → E} (hy : P.Load B₀ B y) :
    P.Load (A₀ + B₀) (A + B) (fun b => x b + y b) :=
  ⟨fun b => (norm_add_le ..).trans (add_le_add (hx.bound b) (hy.bound b)), hx.bill.add hy.bill⟩

theorem prod {y : Fork → F} (hy : P.Load A₀ A y) :
    P.Load A₀ A (fun b => (x b, y b)) :=
  ⟨fun b => max_le (hx.bound b) (hy.bound b), hx.bill.prod hy.bill⟩

theorem linear (L : E →ₗ[ℝ] F) (h₀ : 0 ≤ B) (hL : ∀ x, ‖L x‖ ≤ B * ‖x‖) :
    P.Load (B * A₀) (B * A) (fun b => L (x b)) :=
  ⟨fun b => (hL _).trans (mul_le_mul_of_nonneg_left (hx.bound b) h₀),
    hx.bill.linear L h₀ hL⟩

theorem map (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) : P.Load A₀ A (fun b => L (x b)) := by
  simpa only [one_mul] using! hx.linear L.toLinearMap zero_le_one (L.le_of_opNorm_le hL)

end Load

end Sec

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
