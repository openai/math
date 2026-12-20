module

public import OAI.NumberTheory.BSD.RADCOM.QMat.Tactic.Support
public import OAI.NumberTheory.BSD.RADCOM.QMat.Algebra

/-! Matrix-specific lemmas used in proofs built by `qmat`. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.QMatTac.Prf

variable (i j k l : Type)

def mat : Space := { R := QMat i j }

def mm : Bi (mat i j) (mat j k) (mat i k) where
  f := QMat.mul
  addL := QMat.add_mul
  scaleL := QMat.smul_mul
  addR := QMat.mul_add
  scaleR r x y := QMat.mul_smul x r y

def sm : Bi real (mat i j) (mat i j) where
  f (x : ℝ) (y : QMat i j) := x • y
  addL (x y : ℝ) (z : QMat i j) := add_smul x y z
  scaleL c (x : ℝ) (y : QMat i j) := mul_smul c x y
  addR (x : ℝ) (y z : QMat i j) := smul_add x y z
  scaleR c (x : ℝ) (y : QMat i j) := smul_comm x c y

def adj : Un (mat i j) (mat j i) where
  f := QMat.adj
  add := QMat.adj_add
  scale := QMat.adj_smul

def tr : Un (mat i i) real where
  f := QMat.tr
  add := QMat.tr_add
  scale := QMat.tr_smul

def scale (x : ℝ) (y : QMat i j) := x • y

def ident [Finite i] : QMat i i := 1

theorem matrixAtom (x : QMat i j) :
    x = cons (mat i j) (rat 1 0 0) (scale i j rone x) (z (mat i j)) := by
  rw [rat_one]
  change x = (1:ℝ) • ((1:ℝ) • x) + (0:QMat i j)
  simp

theorem mmStep (s t u : ℝ) (x : QMat i j) (y : QMat j k) (w : QMat i k)
    (hs : rr.f s t = u) (hx : QMat.mul x y = w) :
    (mm i j k).f (scale i j s x) (scale j k t y) = scale i k u w := by
  subst u w
  change (s • x) * (t • y) = (s*t) • (x*y)
  rw [QMat.smul_mul, QMat.mul_smul, smul_smul]

theorem smStep (s t u : ℝ) (x : QMat i j) (hs : rr.f s t = u) :
    (sm i j).f s (scale i j t x) = scale i j u x := by
  subst u
  exact smul_smul s t x

theorem adjStep (s : ℝ) (x : QMat i j) (w : QMat j i) (hx : x.adj = w) :
    (adj i j).f (scale i j s x) = scale j i s w := by
  subst w; exact QMat.adj_smul _ _

theorem trStep (s t u : ℝ) (x : QMat i i) (h : x.tr = t)
    (hs : rr.f s (rmul t rone) = u) :
    (tr i).f (scale i i s x) = u := by
  subst u t
  change (s • x).tr = s * (x.tr * 1)
  rw [mul_one, QMat.tr_smul]

-- Word multiplication
theorem mulL [Finite i] (x : QMat i j) : (ident i).mul x = x := QMat.one_mul _

theorem mulR [Finite j] (x : QMat i j) : x.mul (ident j) = x := QMat.mul_one _

theorem mulStep (x : QMat i j) (y : QMat j k) (z : QMat k l) (w : QMat j l)
    (h : y.mul z = w) : (x.mul y).mul z = x.mul w := by
  subst w; exact QMat.mul_assoc ..

-- Word adjoint via an accumulated suffix
theorem adjId [Finite i] : (ident i).adj = ident i := QMat.adj_one

theorem adjStart (x : QMat i j) (x' : QMat j i) (y : QMat j k) (w : QMat k i)
    (hx : x.adj = x') (h : y.adj.mul x' = w) :
    (x.mul y).adj = w := by
  subst w x'; exact QMat.adj_mul ..

theorem adjCont (x : QMat i j) (x' : QMat j i) (y : QMat j k) (z : QMat i l) (w : QMat k l)
    (hx : x.adj = x') (h : y.adj.mul (x'.mul z) = w) :
    (x.mul y).adj.mul z = w := by
  subst w x'
  change (x*y).adj * z = y.adj * (x.adj * z)
  rw [QMat.adj_mul, QMat.mul_assoc]

theorem adjEnd (x : QMat i j) (x' : QMat j i) (z : QMat i k) (h : x.adj = x') :
    x.adj.mul z = x'.mul z := by subst x'; rfl

-- Necklace canonicalization
theorem trFlip (x y : QMat i i) (r : ℝ) (hx : x.adj = y) (hy : y.tr = r) :
    x.tr = r := by subst r y; exact (QMat.tr_adj _).symm

theorem trRotate (x : QMat i j) (y : QMat j i) (z : QMat i i) (w : QMat j j)
    (hx : x.mul y = z) (hy : y.mul x = w) :
    z.tr = w.tr := by subst z w; exact QMat.tr_mul_comm ..

-- Small powers and literals
section
variable [Finite i]

def mpow (x : QMat i i) (n : ℕ) := x ^ n

theorem mpowZ (x : QMat i i) :
    x^(0:ℕ) = cons (mat i i) (rat 1 0 0) (scale i i rone (ident i)) (z (mat i i)) := by
  rw [pow_zero]
  exact matrixAtom i i 1

theorem mpowOne (x p : QMat i i) (h : x = p) : x^(1:ℕ) = p := by rwa [pow_one]

theorem mpowStep (x : QMat i i) (n : ℕ) (p : QMat i i) (h : x^n * x = p) :
    x^(n+1) = p := by rw [pow_succ]; exact h

theorem mpowDouble (x : QMat i i) (n : ℕ) (p : QMat i i) (h : x^n * x^n = p) :
    x^(n+n) = p := by rw [pow_add]; exact h

theorem matNat (n : ℕ) :
    (n:QMat i i) =
      cons (mat i i) (rat n 0 0) (scale i i rone (ident i)) (z (mat i i)) := by
  rw [rat_nat]
  change (n:QMat i i) = (n:ℝ) • ((1:ℝ) • (1:QMat i i)) + (0:QMat i i)
  rw [one_smul, add_zero, Nat.cast_smul_eq_nsmul, nsmul_one]

end

theorem nsmul (S : Space) (n : ℕ) (x p : S.R) (h : (n:ℝ) • x = p) :
    n • x = p := by
  simpa only [Nat.cast_smul_eq_nsmul] using h
