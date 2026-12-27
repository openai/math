module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Past

/-!
# Insert the inverse columns
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat Real Filter
open scoped ENNReal

namespace Insert

variable {i j d A B : Type} [Fintype i] [Fintype j]

section
variable [Ring A]

/-- Evaluate on columns tensored with the projector: first insertion. -/
def test (e : Matrix i j A) (f : Matrix i d A) (s : Matrix j j A) :
    Matrix d j A :=
  Matrix.of fun k y => ∑ a, ∑ b, e a b * (f a k * s b y)

/-- Evaluate on the projector tensored with columns: second insertion. -/
def read (e : Matrix i j A) (t : Matrix i i A) (r : Matrix j d A) :
    Matrix d i A :=
  Matrix.of fun k x => ∑ a, ∑ b, e a b * (t a x * r b k)

variable {e : Matrix i j A} {s : Matrix j j A} {t : Matrix i i A}
  {r : Matrix j d A} {c : Matrix d i A} {f : Matrix i d A}

lemma read_eq (hc : e * r = c.transpose) (ht : c * t = c)
    (h : ∀ a x b k, Commute (t a x) (r b k)) :
    read e t r = c := by
  refine Eq.trans ?_ ht
  ext k x
  rw [read, Matrix.of_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [(h a x _ k).eq, ← mul_assoc, ← Finset.sum_mul]
  rw [← Matrix.mul_apply, hc, Matrix.transpose_apply]

lemma test_mul {l : Type} (r : Matrix j l A) (k z) :
    (test e f s * r) k z =
      ∑ a, ∑ b, e a b * (f a k * (s * r) b z) := by
  rw [Matrix.mul_apply, test]
  simp only [Matrix.of_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, Matrix.mul_apply]

lemma test_inv [Fintype d] [DecidableEq d] (hc : e * r = c.transpose)
    (hf : c * f = 1) (sr : s * r = r) (s' : ∃ q : Matrix d j A, r * q = s)
    (h : ∀ a k b l, Commute (f a k) (r b l)) :
    test e f s * r = 1 ∧ r * test e f s = s := by
  obtain ⟨q, rfl⟩ := s'
  have g : test e f (r * q) * r = 1 := by
    ext k l
    rw [test_mul, sr]
    suffices ∑ a, ∑ b, e a b * (f a k * r b l) = (c * f) l k by
      rw [this, hf]
      simp [Matrix.one_apply, eq_comm]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [(h a k _ l).eq, ← mul_assoc, ← Finset.sum_mul]
    rw [← Matrix.mul_apply, hc, Matrix.transpose_apply]
  refine ⟨g, ?_⟩
  have proj : test e f (r * q) * (r * q) = test e f (r * q) := by
    ext k y
    rw [test_mul, ← Matrix.mul_assoc _ r q, sr]
    rfl
  rw [← proj, ← Matrix.mul_assoc _ r q, g, Matrix.one_mul]

lemma map_test [Ring B] (φ : A →+* B) :
    (test e f s).map φ = test (e.map φ) (f.map φ) (s.map φ) := by
  ext
  simp [test]

end

variable {R : Realization} [R.World] {p : Nat.Primes}
  [Fintype d] [DecidableEq d]
  {c : Matrix d i (R.F p)}

/-- Columns already lift. Reach the rows.

`t`, `s` are projectors on the respective legs; `e` the evaluation form.
`r`: dual columns (at this finite prime only). -/
theorem returns_rows
    (f : Matrix i d R.AQ)
    (t : Matrix i i R.AQ) (s : Matrix j j R.AQ)
    (e : Matrix i j R.AQ) (r : Matrix j d (R.F p))
    (hc : e.map (R.af p) * r = c.transpose)
    (ht : c * t.map (R.af p) = c)
    (hf : c * f.map (R.af p) = 1)
    (sr : s.map (R.af p) * r = r)
    (s' : ∃ q : Matrix d j (R.F p), r * q = s.map (R.af p))
    (fr : ∀ a k b l, Commute (R.af p (f a k)) (r b l))
    (tr : ∀ a x b l, Commute (R.af p (t a x)) (r b l))
    (mob : Mobile (domain r)) :
    Returns c := by
  obtain ⟨right, left⟩ := test_inv hc hf sr s' fr
  rw [← map_test] at right left
  have inv := inverse_past right left mob
  rw [← read_eq hc ht tr, returns_entries]
  refine fun k x => sends_of_past ?_
  rw [read, Matrix.of_apply]
  exact (past R p).sum_mem fun a _ =>
    (past R p).sum_mem fun b _ =>
    (past R p).mul_mem (af_past ⟨_, rfl⟩) ((past R p).mul_mem (af_past ⟨_, rfl⟩) (inv b k))

end Insert
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
