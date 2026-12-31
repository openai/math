module

public import OAI.NumberTheory.Langlands.ED.Code.Defs

/-!
# Basic conventions: integral matrices acting on the torsion plane
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

variable {m n t : Type}

/-- Cast an integral vector to Gaussian rationals, entrywise. -/
def vp (p : n → ℤ) : n → P := fun i => p i

/-- Cast an integral matrix to Gaussian rationals, entrywise. -/
def mp (B : Matrix m n ℤ) : Matrix m n P := B.map Int.cast

@[simp] lemma vp_apply (p : n → ℤ) (i) : vp p i = p i := rfl
@[simp] lemma mp_apply (B : Matrix m n ℤ) (i j) : mp B i j = B i j := rfl

@[simp] lemma vp_zero : vp (0 : n → ℤ) = 0 := by ext i : 1; simp
@[simp] lemma vp_add (p q : n → ℤ) : vp (p+q) = vp p + vp q := by ext i : 1; simp
@[simp] lemma vp_neg (p : n → ℤ) : vp (-p) = -vp p := by ext i : 1; simp
@[simp] lemma vp_sub (p q : n → ℤ) : vp (p-q) = vp p - vp q := by ext i : 1; simp

lemma vp_smul (k : ℤ) (p : n → ℤ) : vp (k • p) = k • vp p := by
  ext i : 1
  simp [zsmul_eq_mul]

@[simp] lemma vp_single [DecidableEq n] (i : n) (k : ℤ) :
    vp (Pi.single i k) = Pi.single i k := by
  ext j : 1
  by_cases h : j = i <;> simp [h]

@[simp] lemma mp_zero : mp (0 : Matrix m n ℤ) = 0 := by ext i j : 1; simp

@[simp] lemma mp_add (B C : Matrix m n ℤ) : mp (B+C) = mp B + mp C := by
  ext i j : 1
  simp

@[simp] lemma mp_neg (B : Matrix m n ℤ) : mp (-B) = -mp B := by
  ext i j : 1
  simp

@[simp] lemma mp_sub (B C : Matrix m n ℤ) : mp (B-C) = mp B - mp C := by
  ext i j : 1
  simp

@[simp] lemma mp_transpose (B : Matrix m n ℤ) : mp Bᵀ = (mp B)ᵀ := rfl

@[simp] lemma mp_one [DecidableEq m] : mp (1 : Matrix m m ℤ) = 1 := by
  ext i j : 1
  by_cases h : i = j <;> simp [one_apply, h]

lemma mp_symm {B : Matrix n n ℤ} (h : B.IsSymm) : (mp B).IsSymm := by
  rw [Matrix.IsSymm, ← mp_transpose, h.eq]

@[simp] lemma mp_vecMulVec (p : m → ℤ) (q : n → ℤ) :
    mp (vecMulVec p q) = vecMulVec (vp p) (vp q) := by
  ext i j : 1
  simp [vecMulVec]

section
variable [Fintype n]

lemma vp_mulVec (B : Matrix m n ℤ) (p) : vp (B *ᵥ p) = mp B *ᵥ vp p :=
  funext ((Int.castRingHom P).map_mulVec B p)

lemma cast_dot (p q : n → ℤ) : (↑(p ⬝ᵥ q) : P) = vp p ⬝ᵥ vp q :=
  (Int.castRingHom P).map_dotProduct p q

lemma mp_mul (B : Matrix m n ℤ) (C : Matrix n t ℤ) :
    mp (B*C) = mp B * mp C :=
  Matrix.map_mul (f := Int.castRingHom P)

end

/-- Width on a direction. -/
def deg [Fintype n] (B : Matrix n n ℤ) (p : n → ℤ) : ℤ := p ⬝ᵥ B *ᵥ p

/-- Affine parametrization of a curve. -/
def along (p : n → ℤ) (a : n → P) (s : P) : n → P := a + s • vp p

/-- Twist on a curve. -/
def twist [Fintype n] (B : Matrix n n ℤ) (u : n → P)
    (p : n → ℤ) (a : n → P) : P :=
  vp p ⬝ᵥ (mp B *ᵥ a + u)

/-- A vector of periods. -/
def Periods (l : n → P) : Prop := ∀ i, Period (l i)

namespace Periods

@[simp] lemma zero : Periods (0 : n → P) := fun _ => period_zero

lemma add {l k : n → P} (hl : Periods l) (hk : Periods k) : Periods (l+k) :=
  fun i => (hl i).add (hk i)

lemma neg {l : n → P} (hl : Periods l) : Periods (-l) :=
  fun i => (hl i).neg

lemma sub {l k : n → P} (hl : Periods l) (hk : Periods k) : Periods (l-k) :=
  fun i => (hl i).sub (hk i)

lemma smul {l : n → P} (hl : Periods l) {r} (hr : Period r) : Periods (r • l) :=
  fun i => hr.mul (hl i)

lemma dot [Fintype n] {l k : n → P} (hl : Periods l) (hk : Periods k) :
    Period (l ⬝ᵥ k) :=
  Period.sum fun i _ => (hl i).mul (hk i)

lemma mulVec [Fintype n] {l : n → P} (hl : Periods l) (B : Matrix m n ℤ) :
    Periods (mp B *ᵥ l) :=
  fun i => dot (fun j => period_intCast (B i j)) hl

lemma single [DecidableEq n] (i : n) {x} (hx : Period x) :
    Periods (Pi.single i x) := by
  intro j
  by_cases h : j = i <;> simp [h,hx]

@[simp] lemma of_vp (p : n → ℤ) : Periods (vp p) :=
  fun _ => period_intCast _

end Periods

lemma along_add (p : n → ℤ) (a : n → P) (s t : P) :
    along p a (s+t) = along p (along p a s) t := by
  simp [along, add_smul, add_assoc]

lemma along_zero (p : n → ℤ) (a : n → P) :
    along p a 0 = a := by simp [along]

section
variable [Fintype n]

@[simp] lemma deg_add (B C : Matrix n n ℤ) (p) : deg (B+C) p = deg B p + deg C p := by
  simp [deg, add_mulVec, dotProduct_add]

@[simp] lemma deg_neg (B : Matrix n n ℤ) (p) : deg (-B) p = -deg B p := by
  simp [deg, neg_mulVec]

lemma deg_cast (B : Matrix n n ℤ) (p) :
    (↑(deg B p) : P) = vp p ⬝ᵥ mp B *ᵥ vp p := by rw [deg, cast_dot, vp_mulVec]

lemma twist_along (B : Matrix n n ℤ) (u p a s) :
    twist B u p (along p a s) = twist B u p a + deg B p * s := by
  rw [twist, along, mulVec_add, mulVec_smul, add_right_comm, dotProduct_add, dotProduct_smul,
    deg_cast, smul_eq_mul, mul_comm s, twist]

lemma twist_add (B C : Matrix n n ℤ) (u v p a) :
    twist (B+C) (u+v) p a = twist B u p a + twist C v p a := by
  rw [twist, mp_add, add_mulVec, add_add_add_comm, dotProduct_add]
  rfl

lemma twist_neg (B : Matrix n n ℤ) (u p a) :
    twist (-B) (-u) p a = -twist B u p a := by
  rw [twist, mp_neg, neg_mulVec, ← neg_add, dotProduct_neg]
  rfl

lemma along_pull (S : Matrix m n ℤ) (p a s) :
    mp S *ᵥ along p a s = along (S *ᵥ p) (mp S *ᵥ a) s := by
  rw [along, mulVec_add, mulVec_smul, along, vp_mulVec]

variable [Fintype m]

lemma deg_pull (B : Matrix m m ℤ) (S : Matrix m n ℤ) (p) :
    deg (Sᵀ * B * S) p = deg B (S *ᵥ p) := by
  rw [deg, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, deg]

lemma twist_pull (B : Matrix m m ℤ) (S : Matrix m n ℤ) (u p a) :
    twist (Sᵀ * B * S) ((mp S)ᵀ *ᵥ u) p a = twist B u (S *ᵥ p) (mp S *ᵥ a) := by
  simp_rw [twist, mp_mul, mp_transpose, vp_mulVec]
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_add, dotProduct_mulVec, vecMul_transpose]

end

end OAI.NumberTheory.Langlands.ED.Code
