module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPULowWordComp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Transposed null test and Neumann right inversion

Core finite linear algebra for row programming. We will invert a table of word
columns. The strictly positive-depth part is small with a gain in powers; the
matrix of identity-monomial coefficients has full row rank in residue. This
lets us use that matrix's canonical Gram right inverse to build the program by
a fixed number of Neumann steps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Gram

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped FilterAll Ultra.Grow

open Ultra

/-! ## Gram argument

Index sets are small finite sets, not necessarily constant. We use scalar
entries for the null test, so none of the analytic conditions need dependent
arguments.
-/

section

section
variable {I J : Type} (s : Finset I) (t : Finset J) (M : I → J → ℝ)

/-- Row combination. -/
def mix (x : I → ℝ) (j : J) := ∑ i ∈ s, x i * M i j

/-- Ambient Gram array. -/
def gram (i k : I) := ∑ j ∈ t, M i j * M k j

/-- Active Gram matrix. -/
def mat : Matrix s s ℝ := Matrix.of fun i k => gram t M i k

variable [DecidableEq I]

/-- Inverse Gram matrix, extended by zero. -/
def back (i k : I) :=
  if hi : i ∈ s then
    if hk : k ∈ s then
      (mat s t M)⁻¹ ⟨i,hi⟩ ⟨k,hk⟩
    else 0
  else 0

/-- Right inverse. -/
def polar (j : J) (i : I) := ∑ k ∈ s, M k j * back s t M k i

lemma back_in {i k : I} (hi : i ∈ s) (hk : k ∈ s) :
    back s t M i k = (mat s t M)⁻¹ ⟨i,hi⟩ ⟨k,hk⟩ := by simp [back,hi,hk]

lemma mix_back (h : (mat s t M).det ≠ 0) {i k : I} (hi : i ∈ s) (hk : k ∈ s) :
    mix s (gram t M) (back s t M i) k = if i=k then 1 else 0 := by
  have e := Matrix.ext_iff.mpr (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h))
    ⟨i,hi⟩ ⟨k,hk⟩
  simp only [Matrix.mul_apply, Matrix.one_apply, Subtype.mk.injEq] at e
  rw [mix, ← Finset.sum_attach, ← e]
  exact Finset.sum_congr rfl fun j _ => by rw [back_in _ _ _ hi j.2]; rfl

lemma mul_polar (h : (mat s t M).det ≠ 0) {i k : I} (hi : i ∈ s) (hk : k ∈ s) :
    ∑ j ∈ t, M i j * polar s t M j k = if i=k then 1 else 0 := by
  have e := Matrix.ext_iff.mpr (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h))
    ⟨i,hi⟩ ⟨k,hk⟩
  simp only [Matrix.mul_apply, Matrix.one_apply, Subtype.mk.injEq] at e
  simp only [polar,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  rw [← Finset.sum_attach,← e]
  exact Finset.sum_congr rfl fun j _ => by rw [back_in _ _ _ j.2 hk]; rfl

private lemma exists_null (h : (mat s t M).det = 0) :
    ∃ x, (∃ i ∈ s, x i ≠ 0) ∧ ∀ k ∈ s, mix s (gram t M) x k = 0 := by
  obtain ⟨v,hv,h0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  let x (i : I) := if hi : i ∈ s then v ⟨i,hi⟩ else 0
  have ex (i : s) : x i = v i := dite_eq_left i.2
  refine ⟨x,?_,fun k hk => ?_⟩
  · by_contra! hx
    exact hv (funext fun i => (ex i).symm.trans (hx i i.2))
  · have hz : ∑ i : s, v i * gram t M i k = 0 := congrFun h0 ⟨k,hk⟩
    rw [mix, ← Finset.sum_attach]
    simpa only [ex]

omit [DecidableEq I]

lemma mix_gram (x : I → ℝ) (k : I) :
    mix s (gram t M) x k = ∑ j ∈ t, mix s M x j * M k j := by
  simp only [gram, mix, Finset.mul_sum, ← mul_assoc, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma quad (x : I → ℝ) :
    ∑ k ∈ s, mix s (gram t M) x k * x k = ∑ j ∈ t, (mix s M x j)^2 := by
  simp only [mix_gram, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [sq]
  nth_rw 3 [mix]
  rw [Finset.mul_sum]
  simp only [mul_assoc, mul_comm (M _ _)]

end

variable {I J : Type}

structure Onto (b : Budget) (s : Hy (Finset I)) (t : Hy (Finset J))
    (M : Hy (I → J → ℝ)) : Prop where
  rows : Nat.cast s.card ≲[b] 1
  entries : ∀ (i : Hy I) (j : Hy J), Ev (i ∈ s) → Ev (j ∈ t) → M i j ≲[b] 1
  test : ∀ x : Hy (I → ℝ), (∀ i : Hy I, Ev (i ∈ s) → x i ≲[b] 1) →
    (∀ j : Hy J, Ev (j ∈ t) → mix s M x j ≺[b] 1) →
    ∀ i : Hy I, Ev (i ∈ s) → x i ≺[b] 1

namespace Onto

variable {b : Budget} {s : Hy (Finset I)} {t : Hy (Finset J)} {M : Hy (I → J → ℝ)}
    (h : Onto b s t M)

include h

private lemma gram_test (x : Hy (I → ℝ))
    (hx : ∀ i : Hy I, Ev (i ∈ s) → x i ≲[b] 1)
    (hg : ∀ k : Hy I, Ev (k ∈ s) → mix s (gram t M) x k ≺[b] 1) :
    ∀ i : Hy I, Ev (i ∈ s) → x i ≺[b] 1 := by
  have hh : ∑ k ∈ s, mix s (gram t M) x k * x k ≺[b] 1 :=
    strict_sum h.rows (fun k hk => by ugrow [hg k hk, hx k hk])
  refine h.test x hx (fun j hj => ?_)
  have e : Ev ((mix s M x j)^2 ≤ ∑ k ∈ s, mix s (gram t M) x k * x k) :=
    filter_all _ => by rw [quad]; exact Finset.single_le_sum (fun i _ => sq_nonneg _) ¡hj
  ugrow [e,hh]

private lemma transfer (x : Hy (I → ℝ)) (a : Hy ℝ)
    (hx : ∀ i : Hy I, Ev (i ∈ s) → mix s (gram t M) x i ≲[b] a) :
    ∀ i : Hy I, Ev (i ∈ s) → x i ≲[b] a := by
  intro i hi
  obtain ⟨k,hk⟩ := ev_exists.mp
    (show Ev (∃ k ∈ s, ∀ j ∈ s, |x j| ≤ |x k|) from
      filter_all _ => s.exists_max_image _ ⟨i,¡hi⟩)
  obtain ⟨hks,hm⟩ := ev_and.mp hk
  replace hm : ∀ j : Hy I, Ev (j ∈ s) → Ev (|x j| ≤ |x k|) :=
    fun j hj => filter_all _ => (¡hm) j ¡hj
  suffices x k ≲[b] a by ugrow [this,hm i hi]
  by_contra ha
  change a ≺[b] x k at ha
  let y : Hy (I → ℝ) := fun j => x j / x k
  have hy := h.gram_test y (fun j hj => by dsimp [y]; ugrow [hm j hj]) (fun j hj => by
    have e : Ev (mix s (gram t M) y j = mix s (gram t M) x j / x k) :=
      .of_forall (by simp [mix, y, div_mul_eq_mul_div, Finset.sum_div])
    ugrow [e,ha,hx j hj]) k hks
  dsimp [y] at hy
  exact ha (by ugrow [hy,ha])

variable [DecidableEq I]

lemma nonsingular : Ev ((mat s t M).det ≠ 0) := by
  apply ev_not.mpr
  intro hh
  obtain ⟨x,hx⟩ := ev_exists.mp
    (show Ev (∃ x, (∃ i ∈ s, x i ≠ 0) ∧ ∀ k ∈ s, mix s (gram t M) x k = 0) from
      filter_all _ => exists_null s t M ¡hh)
  obtain ⟨hne,hz⟩ := ev_and.mp hx
  obtain ⟨i,hi⟩ := ev_exists.mp hne
  obtain ⟨his,hix⟩ := ev_and.mp hi
  have := h.transfer x 0 (fun j hj => by
    have e : Ev (mix s (gram t M) x j = 0) := filter_all _ => (¡hz) j ¡hj
    ugrow [e]) i his
  exact ev_const.mp (this.nz hix) rfl

lemma bound_back {i k : Hy I} (hi : Ev (i ∈ s)) (hk : Ev (k ∈ s)) :
    back s t M i k ≲[b] 1 :=
  h.transfer (back s t M i) 1 (fun j hj => by
    have e : Ev (|mix s (gram t M) (back s t M i) j| ≤ 1) := filter_all _ => by
      rw [mix_back _ _ _ ¡(h.nonsingular) ¡hi ¡hj]
      split <;> simp
    ugrow [e]) k hk

lemma bound_polar {i : Hy I} {j : Hy J} (hi : Ev (i ∈ s)) (hj : Ev (j ∈ t)) :
    polar s t M j i ≲[b] 1 := by
  unfold polar
  exact bound_sum h.rows (fun k hk => by ugrow [h.entries k j hk hj, h.bound_back hk hi])

end Onto

end

/-! ### Two-axis test -/

section
open Matrix

/-- Ambient matrix organized by output slots. -/
def fan {I J H : Type} (A : Matrix H H ℝ) (q : J → H) (z : I → J → ℝ)
    (i : I × H) (j : J) := A i.2 (q j) * z i.1 j

section
variable {I J H : Type} [Fintype H]

private lemma mix_fan (s : Finset I) (A : Matrix H H ℝ) (q : J → H) (z : I → J → ℝ)
    (x : I × H → ℝ) (j : J) :
    mix (s ×ˢ Finset.univ) (fan A q z) x j =
      mix s z (fun i => ((fun h => x (i,h)) ᵥ* A) (q j)) j := by
  simp [mix, fan, Finset.sum_product, vecMul, dotProduct, Finset.sum_mul, mul_assoc]

end

section
variable {I J : Type} {b : Budget} {s : Hy (Finset I)} {t : Hy (Finset J)}
    {M N : Hy (I → J → ℝ)}

/-- Tiny entrywise perturbations. -/
lemma Onto.perturb (h : Onto b s t M)
    (e : ∀ (i : Hy I) (j : Hy J), Ev (i ∈ s) → Ev (j ∈ t) → N i j - M i j ≺[b] 1) :
    Onto b s t N where
  rows := h.rows
  entries i j hi hj := by ugrow [h.entries i j hi hj, e i j hi hj]
  test x hx g := h.test x hx (fun j hj => by
    have z : ∑ i ∈ s, x i * (N i j - M i j) ≺[b] 1 :=
      strict_sum h.rows fun i hi => by ugrow [hx i hi, e i j hi hj]
    have e' : Ev ((mix s N x j - mix s M x j) = ∑ i ∈ s, x i * (N i j - M i j)) :=
      .of_forall (by simp [mix,mul_sub,Finset.sum_sub_distrib])
    ugrow [e',z,g j hj])

variable {H : Type} [Fintype H] [DecidableEq H]
  {A : Hy (Matrix H H ℝ)} {q : Hy (J → H)} {z : Hy (I → J → ℝ)}

/-- Compare against the separated-axis template. -/
lemma fan_test (hs : Nat.cast s.card ≲[b] 1)
    (ha : ∀ d l : Hy H, A d l ≲[b] 1)
    (inv : ∃ B : Hy (Matrix H H ℝ), Ev (A * B = 1) ∧ ∀ d l : Hy H, B d l ≲[b] 1)
    (hz : ∀ (i : Hy I) (j : Hy J), Ev (i ∈ s) → Ev (j ∈ t) → z i j ≲[b] 1)
    (test : ∀ (d : Hy H) (x : Hy (I → ℝ)), (∀ i : Hy I, Ev (i ∈ s) → x i ≲[b] 1) →
      (∀ j : Hy J, Ev (j ∈ t) → Ev (q j = d) → mix s z x j ≺[b] 1) →
      ∀ i : Hy I, Ev (i ∈ s) → x i ≺[b] 1) :
    Onto b (s ×ˢ Finset.univ) t (fan A q z) := by
  have hu : Nat.cast (Finset.univ (α := H)).card ≲[b] 1 := by ugrow []
  have first (p : Hy (I × H)) (hp : Ev (p ∈ s ×ˢ Finset.univ)) : Ev (p.1 ∈ s) :=
    filter_all _ => (Finset.mem_product.mp ¡hp).1
  constructor
  · simp only [Finset.card_product,Nat.cast_mul]
    ugrow [hs, hu]
  · intro p j hp hj
    unfold fan
    ugrow [hz p.1 j (first p hp) hj, ha p.2 (q j)]
  intro x hx g p hp
  let X : Hy (I → H → ℝ) := fun i h => x (i,h)
  let Y : Hy (I → H → ℝ) := fun i => X i ᵥ* A
  have hY (d : Hy H) : Y p.1 d ≺[b] 1 := by
    refine test d (fun i => Y i d) ?_ ?_ p.1 (first p hp)
    · intro i hi
      change ∑ h, x (i,h) * A h d ≲[b] 1
      refine bound_sum hu fun h _ => ?_
      have := hx (i,h) (filter_all _ => Finset.mem_product.mpr ⟨¡hi,Finset.mem_univ _⟩)
      ugrow [this, ha h d]
    · intro j hj hjd
      have e : Ev (mix s z (fun i => Y i d) j = mix (s ×ˢ Finset.univ) (fan A q z) x j) :=
        filter_all _ => by rw [mix_fan,¡hjd]
      ugrow [e, g j hj]
  obtain ⟨B,he,hb⟩ := inv
  have e : Ev (x p = ∑ d, Y p.1 d * B d p.2) :=
    filter_all _ => by
      change x p = ((X p.1 ᵥ* A) ᵥ* B) p.2
      rw [vecMul_vecMul, ¡he, vecMul_one]
  have z : ∑ d, Y p.1 d * B d p.2 ≺[b] 1 :=
    strict_sum hu (fun d _ => by ugrow [hY d,hb d p.2])
  ugrow [z,e]

end

end

/-! ## Neumann algorithms contract

Two algorithms at word level: the Gram algorithm, solving for
the rows (prior to final lane rescaling), and the simple Neumann
inverse, to invert a TT factor.
-/

open Weyl Param Feas

/-- Input array of equations indexed by s. -/
structure Problem (I : Type) where
  coef : I → Lane → WOp TT Unit
  rhs : I → EndW

variable {I : Type}

/-- Identity-monomial array flattened over TT. -/
def Problem.entries (D : Problem I) (p : I × TT) (l : Lane) := (D.coef p.1 l).coeff 0 p.2 ()

@[upar_def] def boxIn : Hy ℕ := giant 1260
@[upar_def] def boxOut : Hy ℕ := giant 1263

structure Good [Scale] (s : Hy (Finset I)) (D : Hy (Problem I)) : Prop where
  rank : Onto (Budget.level YY) (s ×ˢ Finset.univ) active D.entries
  depth (i : Hy I) (l : Hy Lane) : Ev (i ∈ s) → Ev (l ∈ active) → Ev ((D.coef i l).depth ≤ boxIn)
  positive (i : Hy I) (l : Hy Lane) : Ev (i ∈ s) → Ev (l ∈ active) →
    ‖D.coef i l - WOp.C ((D.coef i l).coeff 0)‖ ≲[sub] hh ^ (q0/2)
  size (i : Hy I) : Ev (i ∈ s) → Ev ((D.rhs i).depth ≤ boxIn)
  cost (i : Hy I) : Ev (i ∈ s) → ‖D.rhs i‖ ≲[sub] hh ^ (-5 : ℝ)

structure Solves [Scale] (s : Hy (Finset I)) (D : Hy (Problem I))
    (x : Hy (Lane → WOp Unit TT)) : Prop where
  depth (l : Hy Lane) : Ev (l ∈ active) → Ev ((x l).depth ≤ boxOut)
  cost (l : Hy Lane) : Ev (l ∈ active) → ‖x l‖ ≲[sub] hh ^ (-5 : ℝ)
  error (i : Hy I) : Ev (i ∈ s) →
    ‖(∑ l ∈ active, D.coef i l * x l) - D.rhs i‖ ≲[sub] hh ^ (10000 * (A : ℝ))

structure Inverts [Scale] (x y : Hy EndW) : Prop where
  depth : Ev (y.depth ≤ boxOut)
  cost : ‖y‖ ≲[sub] 1
  error : ‖x * y - 1‖ ≲[sub] hh ^ (10000 * (A : ℝ))

/-- Execution setting; s provided as precision-standard. -/
structure Ready [Session] (w : Work) (s : Hy (Finset I)) (D : Var (Problem I)) : Prop where
  good : ∀ [Point], Active w → Good s D
  coef (i : Hy I) (l : Hy Lane) : Ev (i ∈ s) → Ev (l ∈ active) →
    CompW (plan .low) w (D.coef i l)
  rhs (i : Hy I) : Ev (i ∈ s) → CompW (plan .low) w (D.rhs i)

class Solver where
  solve : ∀ {I : Type}, Hy (Finset I → Problem I → Lane → WOp Unit TT)
  invert : Hy (EndW → EndW)

class SolverOk [Solver] : Prop where
  solve [Scale] (ok : Scale.Ok) {I : Type} {s : Hy (Finset I)} {D : Hy (Problem I)} :
    Std ReaderLvl s → Good s D → Solves s D (Solver.solve s D)
  invert [Scale] (ok : Scale.Ok) {x : Hy EndW} :
    Ev (x.depth ≤ boxIn) → ‖x - 1‖ ≲[sub] hh ^ (4 * q0) →
      Inverts x (Solver.invert x)
  run [Session] {I : Type} {w : Work} {s : Hy (Finset I)} {D : Var (Problem I)} :
    Std ReaderLvl s → Ready w s D →
      ∀ l : Hy Lane, Ev (l ∈ active) → CompW (plan .low) w (Solver.solve s D l)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Gram
