module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.InertiaLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Matrix
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Quasi-unipotent trace selectors via Chebyshev echoes

At q ≠ p when residual inertia abelian, the lifted eigenvalues
of inertia are roots of unity with bounded exponent. Hence any
one integral trace can be selected polynomially.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Polynomial

@[expose] def voice {R : Type*} [CommRing R] (z : Rˣ) := z.val + (z⁻¹).val

lemma Mat.trace_pow {R : Type*} [CommRing R] {A : Mat R} (hd : A.det = 1)
    (n : ℕ) : (A ^ n).trace = (Chebyshev.C R n).eval A.trace := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    have he : A ^ (n+2) = A.trace • A ^ (n+1) - A ^ n := by
      rw [pow_add,sq,hd,one_smul,mul_sub,mul_smul_comm,mul_one,pow_succ]
    rw [he,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,h₀,h₁]
    push_cast
    rw [Chebyshev.C_add_two,eval_sub,eval_mul,eval_X]

section
variable {R : Type*} [CommRing R]

lemma voice_one : voice (1 : Rˣ) = 2 := by simp [voice]; norm_num
lemma voice_inv (z : Rˣ) : voice z⁻¹ = voice z := by simp [voice,add_comm]

lemma voice_sub (z w : Rˣ) :
    z.val * (voice z - voice w) = (z.val - w.val) * (z.val - (w⁻¹).val) := by
  unfold voice
  linear_combination z.mul_inv - w.mul_inv

lemma voice_pow (z : Rˣ) (n : ℕ) :
    voice (z ^ n) = (Chebyshev.C R n).eval (voice z) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [voice_one]
  | one => simp
  | more n h₀ h₁ =>
    push_cast at h₁ ⊢
    rw [Chebyshev.C_add_two,eval_sub,eval_mul,eval_X,← h₀,← h₁]
    simp only [voice,pow_succ,mul_inv,Units.val_mul]
    linear_combination (-(z ^ n).val - ((z ^ n)⁻¹).val) * z.mul_inv

lemma voice_eq [NoZeroDivisors R] {z w : Rˣ} :
    voice z = voice w ↔ z = w ∨ z = w⁻¹ := by
  refine ⟨fun h => ?_, fun h => h.elim (congrArg _) (fun he => he ▸ voice_inv _)⟩
  have hh := voice_sub z w
  rw [h,sub_self,mul_zero,eq_comm,mul_eq_zero,sub_eq_zero,sub_eq_zero] at hh
  exact hh.imp Units.ext Units.ext

end

lemma exists_voice {R : Type*} [Field R] [IsAlgClosed R] (t : R) :
    ∃ z : Rˣ, voice z = t := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (X ^ 2 - C t * X + 1) (by
    rw [show (X ^ 2 - C t * X + 1 : R[X]).degree = 2 by compute_degree!]; decide)
  simp only [IsRoot.def,eval_add,eval_sub,eval_pow,eval_mul,eval_X,eval_C,eval_one] at hx
  have h : x * (t-x) = 1 := by linear_combination -hx
  exact ⟨⟨x,t-x,h,(mul_comm ..).trans h⟩, by change x + (t-x) = t; abel⟩

lemma finite_of_voice_eq {R : Type*} [CommRing R] [NoZeroDivisors R]
    {z : Rˣ} {m n : ℕ} (hmn : m < n) (he : voice (z ^ n) = voice (z ^ m)) :
    IsOfFinOrder z := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rcases voice_eq.mp he with h|h
  · exact ⟨n-m,Nat.sub_pos_of_lt hmn,by rw [pow_sub _ hmn.le,h]; group⟩
  · exact ⟨n+m,by omega,by rw [pow_add,h,inv_mul_cancel]⟩

variable {p q : Nat.Primes} {r : GRep (Gq q) (ZMod p)}
variable {ρ : GRep (Gq q) (Cp p)}

private lemma echo_ne_zero (p : Nat.Primes) {m n : ℕ} (hmn : m < n) :
    Chebyshev.C ℤ_[p] n - Chebyshev.C ℤ_[p] m ≠ 0 := by
  rw [sub_ne_zero]
  intro he
  let z : (Cp p)ˣ := Units.mk0 2 (by norm_num)
  have hf : IsOfFinOrder z := by
    apply finite_of_voice_eq hmn
    have hh := congrArg (aeval (voice z)) he
    rwa [Chebyshev.aeval_C,Chebyshev.aeval_C,← voice_pow,← voice_pow] at hh
  obtain ⟨k,hk,h⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  have : (2 : ℕ) ^ k = 1 := by
    have hh : (2 : Cp p) ^ k = 1 := congrArg Units.val h
    exact_mod_cast hh
  exact (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hk.ne').ne this.symm

lemma LocalLift.echo (h : LocalLift r ρ) (hne : q ≠ p) (hr : r.AbelianInertia)
    {d : ℕ} (hd : ∀ w ∈ Wq q, r w ^ d = 1) {τ : Gq q} (ht : τ ∈ Iq q) :
    (Chebyshev.C (Cp p) (q.val * d : ℕ)).eval (ρ.tr τ) =
    (Chebyshev.C (Cp p) d).eval (ρ.tr τ) := by
  unfold GRep.tr
  rw [← Mat.trace_pow (h.cyclo.Iq hne ht),← Mat.trace_pow (h.cyclo.Iq hne ht),
    ← h.tame_conj_pow hne hr hd ht,← map_pow]
  exact ρ.tr_conj' _ _

lemma LocalLift.finite_voice (h : LocalLift r ρ) (hne : q ≠ p) (hr : r.AbelianInertia)
    {τ : Gq q} (ht : τ ∈ Iq q) {z : (Cp p)ˣ} (hz : voice z = ρ.tr τ) :
    IsOfFinOrder z := by
  obtain ⟨d,hd,hw⟩ := exists_wild_exponent r
  apply finite_of_voice_eq (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hd) q.2.one_lt)
  rw [voice_pow, voice_pow,hz,h.echo hne hr hw ht]

/-- An integral selector for the inertia trace t, uniform in lifts. -/
theorem exists_selector (hne : q ≠ p) (hr : r.AbelianInertia) {τ : Gq q}
    (ht : τ ∈ Iq q) (t : ℤ_[p]) :
    ∃ P : ℤ_[p][X], P.eval t ≠ 0 ∧
      ∀ ρ, LocalLift r ρ → aeval (ρ.tr τ) P ≠ 0 →
        ρ.tr τ = algebraMap ℤ_[p] (Cp p) t := by
  obtain ⟨d,hd,hw⟩ := exists_wild_exponent r
  obtain ⟨P,he,hP⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _
    (echo_ne_zero p (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hd) q.2.one_lt)) t
  refine ⟨P,fun h => hP (dvd_iff_isRoot.mpr h),fun ρ h hs => ?_⟩
  have hh := congrArg (aeval (ρ.tr τ)) he
  rw [map_sub,Chebyshev.aeval_C,Chebyshev.aeval_C,h.echo hne hr hw ht,sub_self,
    map_mul,map_pow,map_sub,aeval_X,aeval_C] at hh
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hh.symm).resolve_right hs))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
