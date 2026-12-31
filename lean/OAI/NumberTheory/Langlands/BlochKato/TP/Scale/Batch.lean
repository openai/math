module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Growth
public import Mathlib.Data.Matrix.Basic

/-!
# Batches for hyperfinite sampling
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Filter


namespace QP'

theorem add {c d : ℕ → ℝ} (h : QP' c) (k : QP' d) : QP' (fun n => c n + d n) :=
  by
    unfold QP'
    rw [show uf.cls _ = uf.cls c + uf.cls d from rfl]
    exact QP.add h k

theorem mul {c d : ℕ → ℝ} (h : QP' c) (k : QP' d) : QP' (fun n => c n * d n) :=
  by
    unfold QP'
    rw [show uf.cls _ = uf.cls c * uf.cls d from rfl]
    exact QP.mul h k

end QP'

/-- Index families of controlled (quasi-polynomial) size.
A distinguished index makes it convenient to represent single-index vectors. -/
structure Batch where
  idx : ℕ → Type
  [fin : ∀ n, Fintype (idx n)]
  [decEq : ∀ n, DecidableEq (idx n)]
  first : ∀ n, idx n
  small : QP' (fun n => Fintype.card (idx n))

attribute [instance] Batch.fin Batch.decEq

namespace Batch

variable (I : Batch)

instance : CoeFun Batch fun _ => ℕ → Type := ⟨idx⟩

instance (n : ℕ) : Nonempty (I n) := ⟨I.first n⟩

/-- Matrices of quasi-polynomial height. Actual arrays, not germs.
We only require a bound almost everywhere. -/
def Mix : Subring (∀ n, Matrix (I n) (I n) ℤ) where
  carrier := {f | ∃ c, QP' c ∧ ∀ᶠ n in uf.f, ∀ i j, |(f n i j : ℝ)| ≤ c n}
  zero_mem' := ⟨fun _ => 0, qp_zero, by simp⟩
  one_mem' := ⟨fun _ => 1, qp_one, Eventually.of_forall fun n i j => by
    simp only [Pi.one_apply, Matrix.one_apply]; split <;> simp⟩
  neg_mem' := by
    rintro f ⟨c, h, H⟩
    exact ⟨c, h, H.mono fun n hn i j => by simpa using hn i j⟩
  add_mem' := by
    rintro f g ⟨c, h, H⟩ ⟨d, k, K⟩
    refine ⟨fun n => c n + d n, QP'.add h k, ?_⟩
    filter_upwards [H, K] with n hc hd
    intro i j
    simp only [Pi.add_apply, Matrix.add_apply, Int.cast_add]
    exact (abs_add_le ..).trans (add_le_add (hc i j) (hd i j))
  mul_mem' := by
    rintro f g ⟨c, h, H⟩ ⟨d, k, K⟩
    refine ⟨fun n => Fintype.card (I n) * (c n * d n), QP'.mul I.small (QP'.mul h k), ?_⟩
    filter_upwards [H, K] with n hc hd
    intro i j
    simp only [Pi.mul_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _ : I n, c n * d n := Finset.sum_le_sum fun x _ => by
            rw [abs_mul]
            exact mul_le_mul (hc i x) (hd x j) (abs_nonneg _) ((abs_nonneg _).trans (hc i x))
      _ = _ := by simp

theorem mem_mix {f} : f ∈ I.Mix ↔ ∃ c, QP' c ∧ ∀ᶠ n in uf.f, ∀ i j, |(f n i j : ℝ)| ≤ c n := Iff.rfl

def diag (z : ∀ n, I n → ℤ) (h : ∃ c, QP' c ∧ ∀ᶠ n in uf.f, ∀ i, |(z n i : ℝ)| ≤ c n) : I.Mix :=
  ⟨fun n => Matrix.diagonal (z n), by
    obtain ⟨c, hc, h⟩ := h
    refine ⟨c, hc, h.mono fun n hn i j => ?_⟩
    simp only [Matrix.diagonal_apply]
    split
    · exact hn i
    · simpa using (abs_nonneg _).trans (hn i)⟩

@[simp] theorem diag_val (z h) (n : ℕ) : (I.diag z h).val n = Matrix.diagonal (z n) := rfl

open scoped Classical in
def cut (p : ∀ n, I n → Prop) : I.Mix :=
  I.diag (fun n i => if p n i then 1 else 0)
    ⟨fun _ => 1, qp_one, Eventually.of_forall fun _ _ => by split <;> simp⟩

open scoped Classical in
@[simp] theorem cut_val (p) (n : ℕ) : (I.cut p).val n =
    Matrix.diagonal (fun i => if p n i then 1 else 0) := rfl

/-- Projector onto distinguished row. -/
def e : I.Mix := I.cut (fun n i => i = I.first n)

@[simp] theorem e_val (n : ℕ) : I.e.val n =
    Matrix.diagonal (fun i => if i = I.first n then 1 else 0) := by
  simp only [e, cut_val]
  congr
  funext i
  by_cases i = I.first n <;> simp [*]

@[simp] theorem e_mul : I.e * I.e = I.e := by
  refine Subtype.ext ?_
  funext n
  change I.e.val n * _ = _
  simp [Matrix.diagonal_mul_diagonal]

/-- Sum and copy. -/
def all : I.Mix :=
  ⟨fun _ => Matrix.of fun _ _ => 1, fun _ => 1, qp_one, by simp⟩

@[simp] theorem all_val (n : ℕ) (i j) : I.all.val n i j = 1 := rfl

/-- Sum into distinguished row. -/
def τ : I.Mix := I.e * I.all

@[simp] theorem e_τ : I.e * I.τ = I.τ := by simp [τ, ← mul_assoc]

@[simp] theorem τ_e : I.τ * I.e = I.e := by
  refine Subtype.ext ?_
  funext n
  change I.e.val n * I.all.val n * I.e.val n = _
  ext i j
  rw [e_val]
  simp [Matrix.diagonal_apply]
  split_ifs <;> grind

@[simp] theorem all_τ : I.all * I.τ = I.all := by
  refine Subtype.ext ?_
  funext n
  change I.all.val n * (I.e.val n * I.all.val n) = _
  ext i j
  rw [e_val, Matrix.mul_apply]
  simp

/-- A partition via idempotent self-map. -/
structure Blocks where
  pick : ∀ n, I n → I n
  idem : ∀ n i, pick n (pick n i) = pick n i

namespace Blocks

variable {I} (p : I.Blocks)

/-- Sum and copy within blocks. -/
def ν : I.Mix :=
  ⟨fun n => Matrix.of fun i j => if p.pick n i = p.pick n j then 1 else 0,
    fun _ => 1, qp_one, Eventually.of_forall fun n i j => by
      simp only [Matrix.of_apply]; split <;> simp⟩

@[simp] theorem ν_val (n : ℕ) (i j) : p.ν.val n i j =
    if p.pick n i = p.pick n j then 1 else 0 := rfl

def μ : I.Mix := I.cut fun n i => i = p.pick n i

theorem τ_factor : I.τ * p.μ * p.ν = I.τ := by
  unfold Batch.τ
  simp only [mul_assoc]
  apply congrArg (I.e * ·)
  refine Subtype.ext ?_
  funext n
  change I.all.val n * (p.μ.val n * p.ν.val n) = _
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (p.pick n j)]
  · simp [μ, p.idem]
  · intro b _ h
    simp [μ]; grind
  · simp

theorem e_ν_e : I.e * p.ν * I.e = I.e := by
  refine Subtype.ext ?_
  funext n
  change I.e.val n * p.ν.val n * I.e.val n = _
  ext i j
  simp [Matrix.diagonal_apply]
  grind

end Blocks

/-- Single block. -/
def oneBlock : I.Blocks := ⟨fun n _ => I.first n, fun _ _ => rfl⟩

@[simp] theorem oneBlock_ν : I.oneBlock.ν = I.all := by
  apply Subtype.ext
  funext n
  ext i j
  simp [oneBlock]

def prod (J : Batch) : Batch where
  idx := fun n => I n × J n
  first n := (I.first n, J.first n)
  small := by simpa using QP'.mul I.small J.small

/-- Column slices as blocks in a product batch. -/
def rowsOf (J : Batch) : (I.prod J).Blocks :=
  ⟨fun n ij => (ij.1, J.first n), fun _ _ => rfl⟩

variable {I} {α : Type}

/-- Rows labeled by `x` have constant label along every nonzero matrix entry. Almost everywhere.
Controls preservation of row-dependent twist parameters. -/
def Flat (f : I.Mix) (x : uf.Germ fun n => I n → α) : Prop :=
  ∀ᶠ n in uf.f, ∀ i j, f.val n i j ≠ 0 → x.rep n i = x.rep n j

@[ultra_rule] theorem flat_cls (f : I.Mix) (x : ∀ n, I n → α) :
    Flat f (uf.cls x) ↔ ∀ᶠ n in uf.f, ∀ i j, f.val n i j ≠ 0 → x n i = x n j := by
  refine eventually_congr ?_
  filter_upwards [uf.cls_eq.mp (uf.cls x).cls_rep] with n h
  rw [h]

namespace Flat

variable {f g : I.Mix} {x : uf.Germ fun n => I n → α}

theorem mul (h : Flat f x) (k : Flat g x) : Flat (f*g) x := by
  filter_upwards [h, k] with n hf hg
  intro i j hij
  contrapose! hij
  rw [Subring.coe_mul, Pi.mul_apply, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_contra he
  have s := mul_ne_zero_iff.mp he
  exact hij ((hf _ _ s.1).trans (hg _ _ s.2))

theorem diag (z hz) : Flat (I.diag z hz) x :=
  Eventually.of_forall fun _ i j hij => congrArg _ (by
    by_contra h; exact hij (by simp [h]))

theorem cut (p) : Flat (I.cut p) x := by unfold Batch.cut; exact diag ..

theorem e : Flat I.e x := cut _

theorem μ (p : I.Blocks) : Flat p.μ x := cut _

theorem of_all (h : Flat I.all x) (g : I.Mix) : Flat g x :=
  h.mono fun n hn i j _ => hn i j (by simp)

theorem const (f : I.Mix) (y : ℕ → α) :
    Flat f (uf.cls fun n (_ : I n) => y n) := by
  ultra
  simp

variable [AddGroup α]

theorem zero (f : I.Mix) : Flat (α := α) f 0 := by
  ultra
  simp

theorem plus {y} (hx : Flat f x) (hy : Flat f y) : Flat f (x+y) := by
  ultra [hx, hy] with n hx hy
  intro i j h
  simp only [Pi.add_apply, hx _ _ h, hy _ _ h]

theorem minus (hx : Flat f x) : Flat f (-x) := by
  ultra [hx] with n hx
  intro i j h
  simp only [Pi.neg_apply, hx _ _ h]

end Flat

end Batch
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
