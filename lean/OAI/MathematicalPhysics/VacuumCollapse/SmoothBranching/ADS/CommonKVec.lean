module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic

/-!
# Cartesian spacetime primitives over the zoom field

Mirrors the real conventions `V`, `Mat`, `tx`, `sp`, `eta`:
time (single negative sign) index 0 followed by spatial coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

variable [Zoom] {n : ℕ}

abbrev KV (n : ℕ) := Fin n → K
abbrev KMat (m n : ℕ) := Matrix (Fin m) (Fin n) K

def ktx (t : K) (x : KV n) : KV (n + 1) := Fin.cons t x
def ksp (p : KV (n + 1)) : KV n := fun i => p i.succ
def keta (n : ℕ) : KMat n n :=
  Matrix.diagonal fun i => if i.val = 0 then -1 else 1

@[simp] lemma ktx_zero (t : K) (x : KV n) : ktx t x 0 = t := rfl
@[simp] lemma ktx_succ (t : K) (x : KV n) (i : Fin n) : ktx t x i.succ = x i :=
  Fin.cons_succ ..
@[simp] lemma ksp_ktx (t : K) (x : KV n) : ksp (ktx t x) = x := funext (ktx_succ t x)
lemma ksp_apply (p : KV (n + 1)) (i : Fin n) : ksp p i = p i.succ := rfl
@[simp] lemma ktx_ksp (p : KV (n + 1)) : ktx (p 0) (ksp p) = p := by
  funext i
  cases i using Fin.cases <;> simp [ksp_apply]

lemma ktx_ext {p q : KV (n + 1)} (h : p 0 = q 0) (e : ksp p = ksp q) : p = q :=
  calc
    _ = ktx (p 0) (ksp p) := (ktx_ksp p).symm
    _ = q := by rw [h, e, ktx_ksp]

lemma ktx_dotProduct (t s : K) (x y : KV n) :
    ktx t x ⬝ᵥ ktx s y = t * s + x ⬝ᵥ y := by
  simp only [dotProduct, Fin.sum_univ_succ, ktx_zero, ktx_succ]

lemma ktx_add (t s : K) (x y : KV n) : ktx (t+s) (x+y) = ktx t x + ktx s y := by
  funext i
  cases i using Fin.cases <;> simp

lemma ktx_neg (t : K) (x : KV n) : ktx (-t) (-x) = -ktx t x := by
  funext i
  cases i using Fin.cases <;> simp

lemma ktx_sub (t s : K) (x y : KV n) : ktx (t-s) (x-y) = ktx t x - ktx s y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, ktx_add, ktx_neg]

lemma ktx_smul (a t : K) (x : KV n) : ktx (a*t) (a • x) = a • ktx t x := by
  funext i
  cases i using Fin.cases <;> simp

@[simp] lemma ktx_zero_zero : ktx (n := n) 0 0 = 0 :=
  ktx_ksp 0

lemma ksp_add (p q : KV (n + 1)) : ksp (p+q) = ksp p + ksp q := rfl
lemma ksp_neg (p : KV (n + 1)) : ksp (-p) = -ksp p := rfl
lemma ksp_sub (p q : KV (n + 1)) : ksp (p-q) = ksp p - ksp q := rfl
lemma ksp_smul (a : K) (p : KV (n + 1)) : ksp (a • p) = a • ksp p := rfl
@[simp] lemma ksp_zero : ksp (n := n) 0 = 0 := rfl

namespace ZoomCalc

variable {w : ℝ} {t : K} {x : KV n} {p : KV (n+1)}

lemma Price.ktx (h : Price w t) (g : Price w x) : Price w (ktx t x) := by
  rw [price_pi_iff]
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ i =>
    rw [ktx_succ]
    exact g.apply i

lemma Price.ksp (h : Price w p) : Price w (ksp p) := fun i => h.apply i.succ

lemma High.ktx (h : High w t) (g : High w x) : High w (ktx t x) := by
  obtain ⟨_,hh,h⟩ := h
  obtain ⟨_,gg,g⟩ := g
  exact ⟨_, lt_min hh gg, (h.mono (min_le_left ..)).ktx (g.mono (min_le_right ..))⟩

lemma High.ksp (h : High w p) : High w (ksp p) :=
  let ⟨_,hh,h⟩ := h
  ⟨_,hh,h.ksp⟩

lemma Arc.ktx {t : K → K} {x : K → KV n} (h : Arc t) (g : Arc x) :
    Arc (fun s => ktx (t s) (x s)) := by
  rw [arc_pi_iff]
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ i =>
    simp only [ktx_succ]
    exact g.apply i

lemma Arc.ksp {p : K → KV (n+1)} (h : Arc p) : Arc (fun s => ksp (p s)) :=
  fun i => h.apply i.succ

lemma Reads.ktx {s : Hy ℝ} {y : Hy (Fin n → ℝ)} (h : Reads t s) (g : Reads x y) :
    Reads (ktx t x) (tx s y) := by
  rw [reads_pi_iff]
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ i =>
    simp only [ktx_succ, tx_succ]
    exact g.apply i

lemma Reads.ksp {q : Hy (Fin (n+1) → ℝ)} (h : Reads p q) : Reads (ksp p) (sp q) :=
  fun i => h.apply i.succ

end ZoomCalc

@[simp] lemma price_ktx {w : ℝ} {t : K} {x : KV n} :
    Price w (ktx t x) ↔ Price w t ∧ Price w x :=
  ⟨fun h => ⟨h.apply 0, ksp_ktx t x ▸ h.ksp⟩, fun h => h.1.ktx h.2⟩

@[simp] lemma high_ktx {w : ℝ} {t : K} {x : KV n} :
    High w (ktx t x) ↔ High w t ∧ High w x :=
  ⟨fun h => ⟨h.apply 0, ksp_ktx t x ▸ h.ksp⟩, fun h => h.1.ktx h.2⟩

open scoped Matrix

@[simp] lemma transpose_keta (n : ℕ) : (keta n)ᵀ = keta n := by simp [keta]

@[simp] lemma keta_mul_self (n : ℕ) : keta n * keta n = 1 := by
  rw [keta, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr
  ext i
  split <;> simp

@[simp] lemma keta_mulVec_ktx (t : K) (x : KV n) :
    keta (n+1) *ᵥ ktx t x = ktx (-t) x := by
  funext i
  cases i using Fin.cases <;> simp [keta, Matrix.mulVec_diagonal]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
