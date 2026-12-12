module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.GroupExponential
import OAI.NumberTheory.Transcendence.Groups.Representation.Weight
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Exponentials in the Zariski closure of powers
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set NormedSpace OAI.NumberTheory.Transcendence.Exponential.Flow.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ExponentialClosure

open Multiplicative

private abbrev R := Multiplicative ℝ

private def wave (a : ℝ) : R →* ℂˣ where
  toFun t := Units.mk0 (Real.exp (t.toAdd * a) : ℂ) (by exact_mod_cast Real.exp_ne_zero _)
  map_one' := Units.ext (by simp)
  map_mul' x y := Units.ext (by simp [add_mul,Real.exp_add])

private def waves : R →* (R →* ℂˣ) where
  toFun a := wave a.toAdd
  map_one' := MonoidHom.ext fun x => Units.ext (by simp [wave])
  map_mul' a b := MonoidHom.ext fun x => Units.ext (by simp [wave,mul_add,Real.exp_add])

private abbrev pre : Preaffine R := ⟨charAlg waves.range⟩
attribute [local instance] pre

private def integer : Multiplicative ℕ →* R where
  toFun x := ofAdd x.toAdd
  map_one' := by simp
  map_mul' _ _ := by simp

private lemma dense (t : R) : t ∈ zClosure (range integer) := by
  let L : (R → ℂ) →ₗ[ℂ] Multiplicative ℕ → ℂ := ⟨⟨fun f => f ∘ integer,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have h : LinearIndependent ℂ (L ∘ (charFn ∘ waves)) := by
    refine linearIndependent_charFn.comp (fun a : R => (waves a).comp integer) (fun a b e => ?_)
    have e' : (Real.exp ((1 : ℕ) * a.toAdd) : ℂ) = Real.exp ((1 : ℕ) * b.toAdd) :=
      congrArg Units.val (DFunLike.congr_fun e (ofAdd 1))
    exact toAdd.injective (by simpa using Real.exp_injective (Complex.ofReal_injective e'))
  refine mem_zClosure_iff.mpr fun f hf => ?_
  have hf₁ : f.val ∈ Submodule.span ℂ (range (charFn ∘ waves)) := by
    rw [range_comp]
    exact (charAlg_span waves.range).le f.property
  exact congrFun (Submodule.disjoint_def.mp (Submodule.range_ker_disjoint h) _ hf₁
    (funext fun n => hf _ ⟨n,rfl⟩)) t

variable {n : Type} [Fintype n] [DecidableEq n]

private lemma reg_diag (v : n → ℝ) :
    Regular (fun t : R => exp (t.toAdd • diagonal (Complex.ofReal ∘ v))) := by
  simp_rw [← diagonal_smul, exp_diagonal,Pi.exp_def]
  refine regular_matrix_iff.mpr fun i j => ?_
  rcases eq_or_ne i j with rfl|e
  · have h : Regular (charFn (wave (v i))) :=
      regular_iff.mpr (charFn_mem_charAlg.mpr (show _ ∈ waves.range from ⟨ofAdd _,rfl⟩))
    refine h.congr fun t => ?_
    rw [diagonal_apply_eq]
    change (Real.exp (t.toAdd * v i) : ℂ) = exp (t.toAdd • (v i : ℂ))
    rw [Complex.ofReal_exp,Complex.ofReal_mul,Complex.exp_eq_exp_ℂ,Complex.real_smul]
  · simp only [diagonal_apply_ne _ e]; exact regular_const

private lemma reg_mat {X : Matrix n n ℂ} (h : X.IsHermitian) :
    Regular (fun t : R => exp (t.toAdd • X)) := by
  let u : GL n ℂ := Unitary.toUnits h.eigenvectorUnitary
  rw [show X = u.val * diagonal (Complex.ofReal ∘ h.eigenvalues) * (u⁻¹).val from h.spectral_theorem]
  exact (((regular_const (y := u.val)).mul (reg_diag h.eigenvalues)).mul (regular_const (y := (u⁻¹).val))).congr fun t => by
    rw [← smul_mul_assoc, ← mul_smul_comm,Matrix.exp_units_conj]

private lemma reg {X : Matrix n n ℂ} (h : X.IsHermitian) :
    Regular (fun t : R => cexp (t.toAdd • X)) :=
  regular_units_iff.mpr ⟨reg_mat h,(reg_mat h.neg).congr fun t => by
    rw [smul_neg,Matrix.exp_neg,coe_units_inv]; rfl⟩

private lemma herm {X : Matrix n n ℂ} (h : X.IsHermitian) (t : ℝ) :
    (exp (t • X)).IsHermitian :=
  (IsSelfAdjoint.exp ((IsSelfAdjoint.all t).smul h))

private lemma reg_cc {X : Matrix n n ℂ} (h : X.IsHermitian) :
    Regular (fun t : R => twist cc (cexp (t.toAdd • X))) := by
  have e {A : Matrix n n ℂ} (hA : A.IsHermitian) :
      Aᵀ = twist cc A := (congrArg transpose hA.symm)
  exact regular_units_iff.mpr
    ⟨(reg_mat h).matrix_transpose.congr (fun t => e (herm h _)),
     ((regular_units_iff.mp (reg h)).2).matrix_transpose.congr (fun t => e (by
       rw [coe_units_inv]; exact (herm h _).inv))⟩

lemma arc {X : Matrix n n ℂ} (h : X.IsHermitian)
    {Z : Set (GL n ℂ × GL n ℂ)} (z : ZClosed Z)
    (hz : ∀ k : ℕ, (cexp X ^ k, twist cc (cexp X ^ k)) ∈ Z)
    (t : ℝ) : (cexp (t • X), twist cc (cexp (t • X))) ∈ Z := by
  refine zClosure_minimal ?_ (z.preimage ((reg h).prodMk (reg_cc h))) (dense (ofAdd t))
  rintro _ ⟨k,rfl⟩
  have e : cexp ((integer k).toAdd • X) = cexp X ^ k.toAdd :=
    Units.ext (by
      change exp ((k.toAdd : ℝ) • X) = _
      rw [Units.val_pow_eq_pow_val,Nat.cast_smul_eq_nsmul,Matrix.exp_nsmul]; rfl)
  rw [mem_preimage,e]; exact hz _
