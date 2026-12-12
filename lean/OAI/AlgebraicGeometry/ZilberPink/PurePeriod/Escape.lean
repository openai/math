module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PeriodQuotient
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Radius
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Every lift escapes
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG _root_.AlgebraicGeometry.PSpace
variable {s : PureDomain} {V : PeriodQuotient s}

open Groups
open scoped nonZeroDivisors

private lemma kernel {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) (M : Mat ι) (r : A.map (algebraMap ℚ ℂ) = M)
    (h : ∃ v, v ≠ 0 ∧ M *ᵥ v = 0) :
    ∃ v, v ≠ 0 ∧ (∀ i, v i ∈ (algebraMap ℤ ℂ).range) ∧ M *ᵥ v = 0 := by
  subst M
  rw [exists_mulVec_eq_zero_iff] at h
  change ((algebraMap ℚ ℂ).mapMatrix A).det = 0 at h
  rw [← RingHom.map_det,map_eq_zero,← exists_mulVec_eq_zero_iff] at h
  obtain ⟨v,n,t⟩ := h
  obtain ⟨b,h⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ v
  refine ⟨(algebraMap ℚ ℂ) ∘ (b.val • v),?_,fun i => ?_,?_⟩
  · intro e
    have z : b.val • v = 0 := funext fun i =>
      (map_eq_zero (algebraMap ℚ ℂ)).mp (congrFun e i)
    exact smul_ne_zero (nonZeroDivisors.ne_zero b.property) n z
  · obtain ⟨a,ha⟩ := h i
    exact ⟨a,(IsScalarTower.algebraMap_apply ℤ ℚ ℂ a).trans (congrArg _ ha)⟩
  · ext i
    rw [← RingHom.map_mulVec,mulVec_smul,t,smul_zero,Pi.zero_apply,map_zero]
    rfl

variable {g : s.G} {q : ℚ}

private lemma eigen (hg : g ∈ s.H)
    (h : ∃ v, v ≠ 0 ∧ s.r g *ᵥ v = (q : ℂ) • v) :
    ∃ v, v ≠ 0 ∧ (∀ i, v i ∈ (algebraMap ℤ ℂ).range) ∧ s.r g *ᵥ v = (q : ℂ) • v := by
  obtain ⟨A,r⟩ := isRationalPoint_matrix_iff_range.mp (s.r_rat _ hg)
  have k := kernel (A - q • 1) (s.r g - (q : ℂ) • 1) (by rw [← r]; ext i j; by_cases h : i = j <;> simp [one_apply,h])
  simp only [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at k
  exact k h

lemma PeriodQuotient.min_len {γ} (hg : γ ∈ V.Γ) {v : s.n → ℂ}
    (nv : v ≠ 0) (h : ∀ i, v i ∈ (algebraMap ℤ ℂ).range) :
    1 ≤ ‖s.r γ *ᵥ v‖ := by
  obtain ⟨i,n⟩ := Function.ne_iff.mp (show s.r γ *ᵥ v ≠ 0 by
    rw [← mulVec_zero (s.r γ)]
    exact (mulVec_injective_of_isUnit (s.runit γ)).ne nv)
  have m : (s.r γ *ᵥ v) i ∈ (algebraMap ℤ ℂ).range :=
    sum_mem fun j _ => mul_mem (V.integral _ hg i j) (h j)
  apply le_trans _ (norm_le_pi_norm _ i)
  obtain ⟨a,ha⟩ := m
  have na : a ≠ 0 := fun t => n (by rw [← ha,t,map_zero]; rfl)
  change (a : ℂ) = _ at ha
  rw [← ha,Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs na

lemma PeriodQuotient.escape (V : PeriodQuotient s) (hg : g ∈ s.H)
    (h : ∃ v, v ≠ 0 ∧ s.r g *ᵥ v = (q : ℂ) • v) (d) :
    ∃ B : ℝ, ∀ n : ℕ, ∀ y, V.p (g^n • d) = V.p y →
      ‖(q : ℂ)‖ ^ n ≤ B * s.radius y := by
  obtain ⟨v,nv,m,r⟩ := eigen hg h
  obtain ⟨C,c⟩ := s.bound_size_smul
  refine ⟨(C * s.radius d) * ‖v‖,fun n y e => ?_⟩
  obtain ⟨γ,u,rfl⟩ := (V.fiber _ _).mp e
  clear e
  have a (k : ℕ) : s.r (g^k) *ᵥ v = ((q : ℂ)^k) • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',map_mul,← mulVec_mulVec, ih,mulVec_smul,r,← mul_smul,pow_succ]
  have t := (linfty_opNorm_mulVec (s.r (γ * g^n)) v).trans
    (mul_le_mul_of_nonneg_right ((s.norm_le_size _).trans (c _ d)) (norm_nonneg _))
  rw [map_mul, ← mulVec_mulVec,a,mulVec_smul,norm_smul,norm_pow,mul_smul,
      mul_assoc,mul_comm (s.radius _)] at t
  exact (le_mul_of_one_le_right (by positivity) (PeriodQuotient.min_len u nv m)).trans t

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
