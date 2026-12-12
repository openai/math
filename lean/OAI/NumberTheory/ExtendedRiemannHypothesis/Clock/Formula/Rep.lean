module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Expr
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.API

/-!
# Representability calculus for the correction formula

We shall use Newton doubling to compute window coefficients by small formulas.
Here `Rep n c x` means representability by a formula meeting a certain budget.
Values `x` are matrices depending on letter inputs; the formula must work uniformly
over any ring in `Type` and any assignment of letter matrices with the given cell indices.

The budget includes a proxy `n` for number of rounds and charges `c` including degree `d`.
In the application `n` will be polylogarithmic in the multiplicity `m`. We arrange that

* one round can pay for any of: a sum (in positive degree; #terms within a fixed
  quasi-polynomial bound), an integer coefficient (of a size according to degree),
  or masking (in positive degree);
* **products are free** — charges add, but it costs no extra rounds.

Key to this last property is that both our bounds are extensive in the degree.
For `v = D^n` where `D` is that quasi-polynomial bound, we require
`leaves ≤ v*d` and `mass ≤ v^d`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula

/-- An instance of the formula construction. -/
structure Setup extends Params where
  C : Type
  [finite : Fintype C]
  [dec : DecidableEq C]
  t : C → ℝ
  cells : (Fintype.card C : ℝ) ≤ Real.exp ((B : ℝ) ^ 4)
  span (i j : C) : t i - t j ≤ 4 / q

attribute [instance] Setup.finite Setup.dec

/-- Base of the quasi-polynomial bounds. Covers `100`, the number of blocks,
and `(2k+1)^(number of letters)` for the number of submultisets that can
participate in a single convolution coefficient. -/
def Setup.base (p : Setup) : ℕ :=
  max (max 100 (Fintype.card p.C ^ 2)) ((2 * p.k + 1) ^ (2 * p.B + 4))

lemma Setup.base_ge (p : Setup) : 100 ≤ p.base :=
  le_trans (le_max_left ..) (le_max_left ..)

lemma Setup.base_pos (p : Setup) : 0 < p.base := by
  have := p.base_ge
  omega

lemma Setup.blocks_le_base (p : Setup) : Fintype.card p.C ^ 2 ≤ p.base :=
  le_trans (le_max_right ..) (le_max_left ..)

/-- An assignment of letter matrices. -/
structure Input (p : Setup) where
  R : Type
  [ring : Ring R]
  T : Letter p.B → Matrix p.C p.C R

attribute [instance] Input.ring

/-- Families of matrices on inputs. -/
abbrev Val (p : Setup) := ∀ τ : Input p, Matrix p.C p.C τ.R

/-- Certification predicate for blocks. -/
def Mark {p : Setup} (i j : p.C) (l : Letter p.B) : Prop :=
  l.isPad ∧ p.a ≤ p.t i - p.t j

/-- Charges that add under multiplication. The last component indicates
a force *requirement*, the others are for sizes. -/
@[ext]
structure Charge where
  deg : ℕ
  low : ℕ
  scaled : ℕ
  force : Prop

namespace Charge

instance : Zero Charge := ⟨⟨0, 0, 0, False⟩⟩

instance : Add Charge := ⟨fun x y =>
  ⟨x.deg + y.deg, x.low + y.low, x.scaled + y.scaled, x.force ∨ y.force⟩⟩

@[simp] lemma zero_deg : (0 : Charge).deg = 0 := rfl
@[simp] lemma zero_low : (0 : Charge).low = 0 := rfl
@[simp] lemma zero_scaled : (0 : Charge).scaled = 0 := rfl
@[simp] lemma zero_force : ¬ (0 : Charge).force := not_false

@[simp] lemma add_deg (x y : Charge) : (x + y).deg = x.deg + y.deg := rfl
@[simp] lemma add_low (x y : Charge) : (x + y).low = x.low + y.low := rfl
@[simp] lemma add_scaled (x y : Charge) : (x + y).scaled = x.scaled + y.scaled := rfl
@[simp] lemma add_force (x y : Charge) : (x + y).force ↔ x.force ∨ y.force := .rfl

instance : AddCommMonoid Charge where
  nsmul := nsmulRec
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_assoc _ _ _ := by ext <;> simp [add_assoc, or_assoc]
  add_comm _ _ := by ext <;> simp [add_comm, or_comm]

end Charge

variable {p : Setup}

/-- Certificate of representability, using an arbitrary capacity `v`
for convenience with adding formulas. -/
structure Cert (v : ℕ) (c : Charge) (x : Val p) (f : Expr p.C (Letter p.B)) : Prop where
  deg : f.deg (fun _ => 1) ≤ c.deg
  cost : f.deg Letter.cost ≤ c.low
  homogeneous : f.Homogeneous Letter.scaled c.scaled
  forces : c.force → f.Forces Mark
  leaves : f.leaves ≤ v * c.deg
  mass : f.mass ≤ v ^ c.deg
  eq (τ : Input p) : f.eval τ.T = x τ

/-- Representability in `n` rounds. -/
def Rep (n : ℕ) (c : Charge) (x : Val p) : Prop :=
  ∃ f, Cert (p.base ^ n) c x f

namespace Rep

variable {n : ℕ} {c d : Charge} {x y : Val p}

lemma weaken (h : Rep n c x) (hdeg : c.deg ≤ d.deg) (hlow : c.low ≤ d.low)
    (hscaled : c.scaled = d.scaled) (hforce : d.force → c.force) : Rep n d x := by
  have hp : 1 ≤ p.base ^ n := one_le_pow₀ p.base_pos
  obtain ⟨f, hf⟩ := h
  exact ⟨f, {
    deg := hf.deg.trans hdeg
    cost := hf.cost.trans hlow
    homogeneous := hscaled ▸ hf.homogeneous
    forces := fun hd => hf.forces (hforce hd)
    leaves := hf.leaves.trans (Nat.mul_le_mul_left _ hdeg)
    mass := hf.mass.trans (pow_le_pow_right₀ hp hdeg)
    eq := hf.eq
  }⟩

private lemma increase {v w : ℕ} {f : Expr p.C (Letter p.B)}
    (h : Cert v c x f) (hle : v ≤ w) : Cert w c x f :=
  { h with
    leaves := h.leaves.trans (Nat.mul_le_mul_right _ hle)
    mass := h.mass.trans (Nat.pow_le_pow_left hle _) }

lemma mono {n' : ℕ} (h : Rep n c x) (hle : n ≤ n') : Rep n' c x := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, increase hf (pow_le_pow_right₀ p.base_pos hle)⟩

lemma zero : Rep n c (0 : Val p) := by
  refine ⟨.diag 0 (fun _ => false), ?_⟩
  constructor
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Or.inl rfl
  · exact fun _ => rfl
  · exact Nat.zero_le _
  · exact one_le_pow₀ (one_le_pow₀ p.base_pos)
  · simp [Expr.eval]

private lemma add_cert {v w : ℕ} {f g : Expr p.C (Letter p.B)}
    (hf : Cert v c x f) (hg : Cert w c y g) (hc : 0 < c.deg) :
    Cert (v + w) c (x + y) (f.add g) where
  deg := max_le hf.deg hg.deg
  cost := max_le hf.cost hg.cost
  homogeneous := And.intro hf.homogeneous hg.homogeneous
  forces h := And.intro (hf.forces h) (hg.forces h)
  leaves := by
    rw [add_mul]
    exact add_le_add hf.leaves hg.leaves
  mass := (add_le_add hf.mass hg.mass).trans (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hc.ne')
  eq τ := by rw [Pi.add_apply, Expr.eval, hf.eq, hg.eq]

/-- One round can pay for a sum in positive degree. -/
lemma sum {ι : Type*} {s : Finset ι} {u : ι → Val p}
    (hc : 0 < c.deg) (hs : s.card ≤ p.base)
    (hu : ∀ i ∈ s, Rep n c (u i)) :
    Rep (n + 1) c (∑ i ∈ s, u i) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty]
    exact zero
  have h : ∃ f, Cert (p.base ^ n * s.card) c (∑ i ∈ s, u i) f := by
    clear hs
    induction hne using Finset.Nonempty.cons_induction with
    | singleton i => simpa [Rep] using hu i (Finset.mem_singleton_self i)
    | cons i s hi _ ih =>
        obtain ⟨f, hf⟩ := hu i (by simp)
        obtain ⟨g, hg⟩ := ih (fun j hj => hu j (by simp [hj]))
        rw [Finset.sum_cons, Finset.card_cons, mul_add, mul_one, add_comm _ (p.base ^ n)]
        exact ⟨_, add_cert hf hg hc⟩
  obtain ⟨f, hf⟩ := h
  refine ⟨f, increase hf ?_⟩
  rw [pow_succ]
  exact Nat.mul_le_mul_left _ hs

lemma add (hc : 0 < c.deg) (hx : Rep n c x) (hy : Rep n c y) :
    Rep (n + 1) c (x + y) := by
  obtain ⟨f, hf⟩ := hx
  obtain ⟨g, hg⟩ := hy
  refine ⟨_, increase (add_cert hf hg hc) ?_⟩
  rw [← mul_two, pow_succ]
  exact Nat.mul_le_mul_left _ (by have := p.base_ge; omega)

open Expr

/-- Products are free; both budgets scale by degree as required. -/
lemma mul (hx : Rep n c x) (hy : Rep n d y) :
    Rep n (c + d) (x * y) := by
  obtain ⟨f, hf⟩ := hx
  obtain ⟨g, hg⟩ := hy
  refine ⟨f.mul g, ?_⟩
  constructor
  · exact add_le_add hf.deg hg.deg
  · exact add_le_add hf.cost hg.cost
  · exact ⟨_, _, rfl, hf.homogeneous, hg.homogeneous⟩
  · exact Or.imp hf.forces hg.forces
  · rw [Charge.add_deg, mul_add]
    exact add_le_add hf.leaves hg.leaves
  · rw [Charge.add_deg, pow_add]
    exact Nat.mul_le_mul hf.mass hg.mass
  · intro τ
    rw [Pi.mul_apply, eval, hf.eq, hg.eq]

lemma diag (z : ℤ) (hz : z.natAbs ≤ 1) (b : p.C → Bool) :
    Rep (p := p) n 0 (fun τ => Matrix.diagonal fun i => if b i then (z : τ.R) else 0) := by
  refine ⟨.diag z b, ?_⟩
  constructor
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Or.inr rfl
  · exact False.elim
  · exact Nat.zero_le _
  · simpa [mass] using hz
  · intro τ
    simp [eval]

lemma one : Rep n 0 (1 : Val p) := by
  convert diag (p := p) (n := n) 1 le_rfl (fun _ => true) using 1
  funext τ
  simp

lemma neg (hx : Rep n c x) : Rep n c (-x) := by
  have h : Rep n 0 (-1 : Val p) := by
    convert diag (p := p) (n := n) (-1) le_rfl (fun _ => true) using 1
    funext τ
    ext i j
    by_cases h : i = j <;> simp [h]
  simpa using h.mul hx

/-- Pay a round for an integer coefficient, with allowance according to degree. -/
lemma zsmul (hx : Rep n c x) (z : ℤ) (hz : z.natAbs ≤ p.base ^ c.deg) :
    Rep (n + 1) c (z • x) := by
  let a : Expr p.C (Letter p.B) := .diag z (fun _ => true)
  have ha : a.mass ≤ p.base ^ c.deg := max_le (one_le_pow₀ p.base_pos) hz
  obtain ⟨f, hf⟩ := hx
  refine ⟨a.mul f, ?_⟩
  constructor
  · simpa [Expr.deg, a] using hf.deg
  · simpa [Expr.deg, a] using hf.cost
  · exact ⟨0, _, zero_add _, Or.inr rfl, hf.homogeneous⟩
  · exact fun h => Or.inr (hf.forces h)
  · simpa [Expr.leaves, a] using
      hf.leaves.trans (Nat.mul_le_mul_right _ (pow_le_pow_right₀ p.base_pos (Nat.le_succ n)))
  · rw [pow_succ', mul_pow]
    exact Nat.mul_le_mul ha hf.mass
  · intro τ
    have hae : a.eval τ.T = z • 1 := by
      ext i j
      by_cases h : i = j <;> simp [a, eval, h]
    rw [Pi.smul_apply, Expr.eval, hae, smul_mul_assoc, one_mul, hf.eq]

lemma nsmul (hx : Rep n c x) (k : ℕ) (hk : k ≤ p.base ^ c.deg) :
    Rep (n + 1) c (k • x) := by
  simpa using hx.zsmul k hk

private lemma of_blocks (hc : 0 < c.deg)
    (h : ∀ i j, Rep n c (fun τ => Matrix.single i j (x τ i j))) :
    Rep (n + 1) c x := by
  have he : x = ∑ ij : p.C × p.C, fun τ => Matrix.single ij.1 ij.2 (x τ ij.1 ij.2) := by
    funext τ
    rw [Finset.sum_apply, Fintype.sum_prod_type]
    exact Matrix.matrix_eq_sum_single _
  rw [he]
  exact sum hc (by simpa [pow_two] using p.blocks_le_base) (fun _ _ => h _ _)

private lemma mask_of_blocks (hc : 0 < c.deg)
    (P : p.C → p.C → Prop)
    (h : ∀ i j, P i j → Rep n c (fun τ => Matrix.single i j (x τ i j))) :
    Rep (n + 1) c (fun τ => mask P (x τ)) := by
  apply of_blocks hc
  intro i j
  simp only [mask_apply]
  by_cases hp : P i j
  · simpa [hp] using h i j hp
  · simp only [hp, ↓reduceIte, Matrix.single_zero]
    exact zero

/-- Arbitrary masking at a cost of one round. Sum only the selected blocks;
first project input then project output by diagonal selectors. -/
lemma masked (hx : Rep n c x) (hc : 0 < c.deg) (P : p.C → p.C → Prop) :
    Rep (n + 1) c (fun τ => mask P (x τ)) := by
  have e (i : p.C) : Rep (p := p) n 0 (fun _ => Matrix.single i i 1) := by
    convert diag (p := p) (n := n) 1 le_rfl (fun j => decide (i = j)) using 1
    funext τ
    ext r s
    simp [Matrix.single_apply, Matrix.diagonal_apply]
    grind
  apply mask_of_blocks hc
  intro i j _
  convert ((e i).mul hx).mul (e j) using 1
  · simp
  · funext τ
    simp

private lemma block (i j : p.C) (l : Letter p.B) (P : Prop) (h : P → Mark i j l) :
    Rep (p := p) 0 ⟨1, l.cost, l.scaled, P⟩
      (fun τ => Matrix.single i j (τ.T l i j)) := by
  refine ⟨.block i j l, ?_⟩
  constructor
  · exact le_rfl
  · exact le_rfl
  · rfl
  · exact h
  · simp [Expr.leaves]
  · simp [mass]
  · simp [Expr.eval]

lemma letter (l : Letter p.B) : Rep (p := p) 1 ⟨1, l.cost, l.scaled, False⟩ (fun τ => τ.T l) :=
  of_blocks Nat.zero_lt_one fun i j => block i j l False False.elim

/-- Crucial starting point for Peel: retain just pad blocks with displacement at least `a`.
This is when we gain a forcing witness. -/
lemma masked_pad (j : Fin p.B) :
    Rep (p := p) 1 ⟨1, 0, 1, True⟩
      (fun τ => mask (fun i j => p.a ≤ p.t i - p.t j) (τ.T (.pad j))) :=
  mask_of_blocks (x := fun τ : Input p => τ.T (.pad j)) Nat.zero_lt_one _
    fun i i' hi => block i i' (.pad j) True fun _ => ⟨⟨j, rfl⟩, hi⟩

end Rep

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
