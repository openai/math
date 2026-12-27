module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.LinearCombination

/-!
# Pairs of trace-zero matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Matrix

namespace BSD.Modular.Switch

namespace Two

abbrev M (K : Type*) := Matrix (Fin 2) (Fin 2) K

variable {K : Type*} [Field K]

/-- Trace-zero, determinant-one matrix. -/
structure Half (x : M K) : Prop where
  tr : x.trace = 0
  det : x.det = 1

/-- Pair of trace-zero, determinant-one matrices with regular product. -/
structure Twins (x y : M K) : Prop where
  left : Half x
  right : Half y
  regular : (x*y).trace ^ 2 ≠ 4

variable {x y z : M K}

lemma cayley (x : M K) : x*x = x.trace • x - x.det • (1 : M K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply,Fin.sum_univ_two,trace_fin_two,det_fin_two] <;> ring

lemma Half.sq (hx : Half x) : x*x = -1 := by
  simp [cayley,hx.tr,hx.det]

lemma polar (x y : M K) :
    x*y + y*x = x.trace • y + y.trace • x + ((x*y).trace - x.trace * y.trace) • (1 : M K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [trace_fin_two,mul_apply,Fin.sum_univ_two] <;> ring

lemma polar_zero (hx : x.trace = 0) (hy : y.trace = 0) :
    x*y + y*x = (x*y).trace • (1 : M K) := by simp [polar,hx,hy]

lemma left_of_det_ne (h : x.det ≠ 0) (e : y*x = 0) : y = 0 := by
  have := congrArg (· * x.adjugate) e
  rw [mul_assoc,mul_adjugate,mul_smul_comm,mul_one,zero_mul] at this
  rw [← inv_smul_smul₀ h y, this, smul_zero]

lemma det_double_sub (x : M K) :
    (x+x - x.trace • (1 : M K)).det = 4*x.det - x.trace^2 := by
  simp [trace_fin_two,det_fin_two]
  ring

namespace Twins

lemma sum (p : Twins x y) : x*y + y*x = (x*y).trace • (1 : M K) :=
  polar_zero p.left.tr p.right.tr

lemma big (p : Twins x y) : (x*y - y*x).det ≠ 0 := by
  have e : x*y - y*x = x*y + x*y - (x*y).trace • (1 : M K) := by
    rw [← p.sum]; abel
  rw [e,det_double_sub,det_mul,p.left.det,p.right.det,mul_one,mul_one]
  exact sub_ne_zero.mpr p.regular.symm

lemma detect (p : Twins x y) (hz : z.trace = 0)
    (hx : (x*z).trace = 0) (hy : (y*z).trace = 0) (hxy : (x*y*z).trace = 0) : z = 0 := by
  have a : x*z = -(z*x) := by
    rw [eq_neg_iff_add_eq_zero, polar_zero p.left.tr hz, hx, zero_smul]
  have b : y*z = -(z*y) := by
    rw [eq_neg_iff_add_eq_zero, polar_zero p.right.tr hz, hy, zero_smul]
  have e : x*y*z = z*(x*y) := by
    rw [mul_assoc, b, mul_neg, ← mul_assoc, a, neg_mul,neg_neg,mul_assoc]
  have c : z*(x*y) + z*(x*y) = z*(x*y) + z*(y*x) :=
    calc z*(x*y) + z*(x*y)
      _ = (x*y).trace • z := by
        nth_rw 1 [← e]
        simp [polar,hz,hxy]
      _ = _ := by rw [← mul_add,p.sum,mul_smul_comm,mul_one]
  apply left_of_det_ne p.big
  rw [mul_sub, add_left_cancel c, sub_self]

lemma fixed (p : Twins x y) (ht : (2:K) ≠ 0) (hz : z.trace = 0)
    (hx : x*z = z*x) (hy : y*z = z*y) : z = 0 := by
  have s : z*x = ((2:K)⁻¹ * (x*z).trace) • (1 : M K) := by
    have a := polar_zero p.left.tr hz
    nth_rw 1 [hx] at a
    rw [mul_smul, ← a, ← two_smul K (z*x), inv_smul_smul₀ ht]
  apply left_of_det_ne p.big
  rw [mul_sub,← mul_assoc,← mul_assoc,← hy,mul_assoc y,s,
    smul_mul_assoc,mul_smul_comm,one_mul,mul_one,sub_self]

end Twins

def c (K : Type*) [Field K] : M K := !![1,0; 0,-1]

@[simp] lemma det_c : (c K).det = -1 := by simp [c, det_fin_two]

/-- A matrix group with sign. Only need a few closure properties. -/
structure Image (K : Type*) [Field K] where
  has : M K → Prop
  mul : ∀ {x y}, has x → has y → has (x*y)
  sign : has (c K)
  adj : ∀ {x}, has x → x.det = 1 → has x.adjugate
  nz : ∀ {x}, has x → x.det ≠ 0

def Both (x : M K) : Prop := x 0 1 ≠ 0 ∧ x 1 0 ≠ 0
def Dense (x : M K) : Prop := Both x ∧ x 0 0 ≠ 0 ∧ x 1 1 ≠ 0

def Mono (x : M K) : Prop := (x 0 1 = 0 ∧ x 1 0 = 0) ∨ (x 0 0 = 0 ∧ x 1 1 = 0)

lemma nz_diag (hn : x.det ≠ 0) (hb : ¬Both x) : x 0 0 ≠ 0 ∧ x 1 1 ≠ 0 := by
  rw [det_fin_two] at hn
  have : x 0 1 * x 1 0 = 0 := not_not.mp (fun h => hb (mul_ne_zero_iff.mp h))
  rwa [this, sub_zero, mul_ne_zero_iff] at hn

namespace Image

variable (G : Image K)

def H (x : M K) : Prop := G.has x ∧ x.det = 1
def D (x : M K) : Prop := G.has x ∧ (x.det = 1 ∨ x.det = -1)

def Tri : Prop :=
  (∀ x, G.D x → x 0 1 = 0) ∨
  (∀ x, G.D x → x 1 0 = 0)

def Big : Prop :=
  ∃ x y, G.H x ∧ G.H y ∧ (x*y - y*x).det ≠ 0

variable {G}

theorem H.d (h : G.H x) : G.D x := ⟨h.1,.inl h.2⟩

theorem D.mul (hx : G.D x) (hy : G.D y) : G.D (x*y) := by
  refine ⟨G.mul hx.1 hy.1,?_⟩
  rcases hx.2 with h|h <;> rcases hy.2 with k|k <;> simp [h,k]

theorem Big.not_tri (h : G.Big) : ¬G.Tri := by
  obtain ⟨x,y,hx,hy,d⟩ := h
  rintro (e|e) <;> apply d <;>
    simp [det_fin_two,mul_apply,Fin.sum_univ_two,e x hx.d,e y hy.d,mul_comm]

lemma both (h : ¬ G.Tri) : ∃ x, G.D x ∧ Both x := by
  unfold Tri at h
  push Not at h
  obtain ⟨⟨x,hx,b⟩,⟨y,hy,d⟩⟩ := h
  by_cases bx : Both x
  · exact ⟨_,hx,bx⟩
  by_cases by' : Both y
  · exact ⟨_,hy,by'⟩
  have dx := (nz_diag (G.nz hx.1) bx).2
  have dy := (nz_diag (G.nz hy.1) by').2
  refine ⟨_,hx.mul hy,?_⟩
  simp [Both,b] at bx
  simp [Both,d] at by'
  simp [Both,mul_apply, Fin.sum_univ_two,bx,by',b,d,dx,dy]

lemma self_products (ht : (2:K) ≠ 0) (b : Both x)
    (h : ¬Dense x) (h₁ : ¬Dense (x*x)) (h₂ : ¬Dense (x*c K*x)) :
    x 0 0 = 0 ∧ x 1 1 = 0 := by
  have hn := mul_ne_zero b.1 b.2
  have hn' := mul_ne_zero b.2 b.1
  simp only [Dense, b, true_and, not_and_or, not_not] at h
  rcases h with a|a
  · refine ⟨a, ?_⟩
    by_contra n
    simp [Dense,Both,mul_apply,Fin.sum_univ_two,a,c,b.1,b.2,n] at h₁ h₂
    apply mul_ne_zero ht hn'
    linear_combination h₁ + h₂
  · refine ⟨?_,a⟩
    by_contra n
    simp [Dense,Both,mul_apply,Fin.sum_univ_two,a,c,b.1,b.2,n] at h₁ h₂
    apply mul_ne_zero ht hn
    linear_combination h₁ - h₂

lemma mono (ht : (2:K) ≠ 0) (h : ¬ G.Tri) (h' : ∀ x, G.D x → ¬Dense x) (hx : G.D x) :
    Mono x := by
  have a (y : M K) (hy : G.D y) (b : Both y) :
      y 0 0 = 0 ∧ y 1 1 = 0 :=
    self_products ht b (h' _ hy) (h' _ (hy.mul hy))
      (h' _ ((hy.mul ⟨G.sign,.inr det_c⟩).mul hy))
  by_cases b : Both x
  · exact .inr (a _ hx b)
  have d := nz_diag (G.nz hx.1) b
  obtain ⟨y,hy,e⟩ := both h
  have m := a _ hy e
  have := a _ (hx.mul hy)
  left
  simpa [Both,mul_apply,Fin.sum_univ_two,m.1,m.2,d.1,d.2,e.1,e.2] using this

lemma to_H (hx : G.D x) (b : Both x) :
    ∃ y, G.H y ∧ Both y ∧ (Dense x → Dense y) := by
  obtain ⟨m,d|d⟩ := hx
  · exact ⟨x,⟨m,d⟩,b,id⟩
  · refine ⟨c K*x, ⟨G.mul G.sign m, by simp [d]⟩, ?_⟩
    simp [Dense,Both,mul_apply,c,Fin.sum_univ_two,b.1,b.2]

lemma balance (ht : (2:K) ≠ 0) (h : ¬ G.Tri) :
    ∃ y, G.H y ∧ Both y ∧ y 0 0 = y 1 1 := by
  by_cases hd : ∃ x, G.D x ∧ Dense x
  · obtain ⟨x,hx,d⟩ := hd
    obtain ⟨y,⟨hy,h1⟩,b,w⟩ := to_H hx d.1
    have hm := G.mul (G.mul (G.mul hy G.sign) (G.adj hy h1)) G.sign
    refine ⟨_,⟨hm, ?_⟩, ?_⟩
    · simp [h1,Matrix.det_adjugate]
    · have a := (w d).2
      simp [Both,mul_apply,c,Fin.sum_univ_two,adjugate_fin_two]
      simp [mul_comm, ← two_mul,ht,b.1,b.2,a.1,a.2]
  · obtain ⟨x,hx,b⟩ := both h
    obtain ⟨y,hy,e,_⟩ := to_H hx b
    push Not at hd
    rcases mono ht h hd hy.d with m|m
    · exact (e.1 m.1).elim
    · exact ⟨_,hy,e,m.1.trans m.2.symm⟩

/-- If a scalar square root of −1 is present, produce twins. -/
lemma of_scalar (ht : (2:K) ≠ 0) (h : ¬ G.Tri) (a : K) (e : a^2 = -1)
    (m : G.has (a • (1 : M K))) : ∃ x y, G.has x ∧ G.has y ∧ Twins x y := by
  obtain ⟨z,⟨hz,d⟩,b,w⟩ := balance ht h
  let x := a • c K
  have hx : G.has x := by simpa [smul_mul_assoc] using G.mul m G.sign
  have s : Half x := ⟨by simp [x,c,trace_fin_two], by simp [x,e]⟩
  refine ⟨x,x*z,hx,G.mul hx hz, s, ⟨?_,by simp [s.det,d]⟩, ?_⟩
  · simp only [trace_fin_two,mul_apply,Fin.sum_univ_two]
    simp [x,c,w]
  · rw [← mul_assoc,s.sq,neg_mul,one_mul,trace_neg,neg_sq,trace_fin_two,w]
    rw [det_fin_two,w] at d
    intro c
    apply mul_ne_zero (pow_ne_zero 2 ht) (mul_ne_zero b.1 b.2)
    linear_combination c - 4*d

end Image

end Two

end BSD.Modular.Switch

end OAI.NumberTheory.BirchSwinnertonDyer
