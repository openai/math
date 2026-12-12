module

public import OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.Minimum
import OAI.NumberTheory.Transcendence.Groups.Structure.JordanGroup
import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
import OAI.NumberTheory.Transcendence.Groups.RSys.SubGroup
import OAI.NumberTheory.Transcendence.Groups.Hodge.Growth

/-!
# Feasibility of the instability program

If a line stabilizer acts on the line by an infinite group, one
of its cocharacters acts nontrivially (by the Lie-spanning result
with additive and multiplicative one-parameter groups).
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.U

open Matrix
open OAI.NumberTheory.Transcendence Groups
open ClassNumber

variable {n : Type} [DecidableEq n] [Fintype n]
variable {G : Subgroup (GL n ℂ)} {v : n → ℂ}

private lemma ga_fixed (f : Multiplicative ℂ →* GL n ℂ) (reg : Regular f)
    (sc : ∀ t, ∃ a : ℂ, a • v = (f t).val *ᵥ v)
    (t : Multiplicative ℂ) : (f t).val *ᵥ v = v := by
  funext i
  by_cases h : v i = 0
  · obtain ⟨a, ha⟩ := sc t
    rw [← ha, Pi.smul_apply, h, smul_zero]
  have reg' : Regular (fun t => ((f (Multiplicative.ofAdd t)).val *ᵥ v) i) :=
    ((reg.comp regular_ofAdd).units_val.matrix_mulVec regular_const).apply i
  have nz (s) : ((f s).val *ᵥ v) i ≠ 0 := by
    obtain ⟨a, ha⟩ := sc s
    rw [← ha, Pi.smul_apply]
    refine mul_ne_zero (fun e => ?_) h
    rw [e, zero_smul] at ha
    have z := congrArg (fun x => (f s)⁻¹.val *ᵥ x) ha
    simp [mulVec_mulVec] at z
    exact h (congrFun z.symm i)
  simpa using reg'.const_of_ne_zero (fun _ => nz _) t.toAdd 0

attribute [local instance] TangentTheory.assemblyStep

private lemma moves (cl : ZClosed (G : Set (GL n ℂ))) (hv : v ≠ 0)
    (g : G) {a : ℂ} (na : ¬ IsOfFinOrder a)
    (hg : g.val.val *ᵥ v = a • v) :
    ∃ f : ℂˣ →* GL n ℂ, Regular f ∧ (∀ t, f t ∈ G) ∧
      (∀ t, ∃ b : ℂ, b • v = (f t).val *ᵥ v) ∧
      ∃ t, (f t).val *ᵥ v ≠ v := by
  let H := G ⊓ glSubStabilizer (ℂ ∙ v)
  have hcl : ZClosed (H : Set (GL n ℂ)) := cl.inter (zClosed_glSubStabilizer _)
  have mem (s) : s ∈ H ↔ s ∈ G ∧ ∃ b : ℂ, b • v = s.val *ᵥ v := by
    unfold H
    rw [Subgroup.mem_inf, mem_glSubStabilizer,
      matStable_span_singleton_iff, Submodule.mem_span_singleton]
  by_contra! fix
  have le : zIdentityComponent H ≤ MulAction.stabilizer (GL n ℂ) v := by
    apply (hcl.lieAPI.lieOf_le_iff (zClosed_stabilizer_vec v)).mp
    apply lie_span hcl
    · intro f reg hm
      refine cocharDeriv_mem f reg (fun t => ?_)
      exact fix f reg (fun t => (hm t).1) (fun t => ((mem _).mp (hm t)).2) t
    · intro f reg hm
      exact additiveDeriv_mem f reg (fun t => ga_fixed f reg (fun t => ((mem _).mp (hm t)).2) t)
  let N := ((zIdentityComponent H).relIndex H).factorial
  have gm : g.val ∈ H := (mem _).mpr ⟨g.property, a, hg.symm⟩
  have fixed : (g.val ^ N).val *ᵥ v = v :=
    le (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd
      (zIdentityComponent_relIndex_ne_zero H) gm
      (fun _ pos bound => Nat.dvd_factorial pos bound)).1
  have pow (n : ℕ) : (g.val ^ n).val *ᵥ v = a ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' g.val, Units.val_mul, ← mulVec_mulVec, ih, mulVec_smul, hg,
        smul_smul, pow_succ]
  exact na (isOfFinOrder_iff_pow_eq_one.mpr ⟨N, Nat.factorial_pos _,
    smul_left_injective ℂ hv (by dsimp only; rw [← pow, fixed, one_smul])⟩)

lemma coord_ne (hv : v ≠ 0) (q : GL n ℂ) : ∃ i, (q.val *ᵥ v) i ≠ 0 := by
  by_contra! z
  have eq : q.val *ᵥ v = 0 := funext z
  exact hv (by simpa [mulVec_mulVec] using congrArg (fun x => q⁻¹.val *ᵥ x) eq)

private lemma diagonalize (f : ℂˣ →* GL n ℂ) (reg : Regular f) :
    ∃ d q, ∀ t, f t = q⁻¹ * weightDiag d t * q := by
  obtain ⟨b, d, h⟩ := glCols_of_iSup _ reg.coeff_toRep.iSup_cocharWeight
  refine ⟨d, b⁻¹, fun t => ?_⟩
  rw [inv_inv, ← weightedBasisHom_apply, eq_weightedBasisHom_iff]
  intro i
  rw [Units.val_zpow_eq_zpow_val]
  exact mem_cocharWeight.mp (h i) t

lemma initial (cl : ZClosed (G : Set (GL n ℂ))) (hv : v ≠ 0)
    (g : G) {a : ℂ} (na : ¬ IsOfFinOrder a)
    (hg : g.val.val *ᵥ v = a • v) (P : OrbitPresentation G) :
    ∃ d q, Good P v 1 d q := by
  obtain ⟨f, reg, mem, sc, t₀, ne⟩ := moves cl hv g na hg
  obtain ⟨d, q, diag⟩ := diagonalize f reg
  have grade : TrueGrade G d q := fun t => diag t ▸ mem t
  choose b hb using sc
  have wt (i) (hi : (q.val *ᵥ v) i ≠ 0) (t : ℂˣ) : (t ^ d i).val = b t := by
    apply mul_right_cancel₀ hi
    have eq : (weightDiag d t).val *ᵥ (q.val *ᵥ v) = b t • (q.val *ᵥ v) := by
      rw [← mulVec_smul, hb, diag, mulVec_mulVec, mulVec_mulVec,
        ← Units.val_mul, ← Units.val_mul, ← mul_assoc, mul_inv_cancel_left]
    simpa only [weightDiag_val, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using congrFun eq i
  obtain ⟨i, hi⟩ := coord_ne hv q
  have same (j) (hj : (q.val *ᵥ v) j ≠ 0) : d j = d i :=
    zpowGroupHom_injective (k := ℂ) (MonoidHom.ext fun t =>
      Units.ext ((wt j hj t).trans (wt i hi t).symm))
  rcases lt_trichotomy 0 (d i) with pos|z|neg
  · refine ⟨d, q, grade.clean P rfl, inFlag.mpr (fun j lt => ?_)⟩
    by_contra hj
    have := same j hj
    omega
  · exact (ne (by rw [← hb, ← wt i hi, ← z, zpow_zero, Units.val_one, one_smul])).elim
  · have grade' : TrueGrade G (-d) q := by
      intro t
      rw [show weightDiag (-d) t = weightDiag d t⁻¹ by
        apply Units.ext
        simp only [weightDiag_val, Pi.neg_apply, _root_.zpow_neg, _root_.inv_zpow]]
      exact grade t⁻¹
    refine ⟨-d, q, grade'.clean P rfl, inFlag.mpr (fun j lt => ?_)⟩
    by_contra hj
    rw [Pi.neg_apply, same j hj] at lt
    omega

end OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.U
