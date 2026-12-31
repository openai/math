module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SoundProfile
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading.Word
import OAI.ArithmeticGeometry.Langlands.MatchingDepthBounds
import OAI.ArithmeticGeometry.Langlands.AinfPhysicalLetter

/-!
# Scalar facts for branch and physical readings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

namespace Reading

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]
variable {X : Type} [Finite X]
local notation "R" => AinfC p
local notation "U" => unitBall (Cp p)
local notation "θ" => Ainf.theta p (Cp p)

private lemma word_xi (p : ℕ) [Fact p.Prime] : BoxWord p (xi p) 1 := by
  rw [xi_def]
  exact (boxLetter_p_sub p (by decide)).word

lemma lift_theta_eq (x : U) : θ (lift p x) = x :=
  (liftData p x).property (Ainf.theta_surjective p (Cp p) x)

private lemma theta_combine (y : X → U) (z : X → R) :
    θ (combine p (lift p ∘ y) z) = ∑ᶠ i, θ (z i) * y i := by
  let _ := Fintype.ofFinite X
  simp [combine_apply, finsum_eq_sum_of_fintype, lift_theta_eq]

/-- Scalar value-group input. -/
def HaveValues : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {x : Cp p}, x ≠ 0 → ∃ q : ℚ, ‖x‖ = pRad p q

private lemma pRad_eq (r : ℝ) : pRad p r = Real.exp (-(r * Real.log p)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [pRad, Real.rpow_def_of_pos hp, mul_neg, mul_comm]

private lemma grade_iff_rat (V : HaveValues) (x : Cp p) (d : ℝ) :
    Grade x d ↔ ∃ r : ℚ, d ≤ r * Real.log p ∧ ‖x‖ ≤ pRad p r := by
  rw [Grade]
  constructor
  · intro h
    by_cases hx : x = 0
    · obtain ⟨r,hr,-⟩ := exists_depth_btwn p (lt_add_one d)
      exact ⟨r,hr.le,by rw [hx,norm_zero]; exact pRad_nonneg ..⟩
    obtain ⟨r,hr⟩ := V hx
    refine ⟨r,?_,hr.le⟩
    rwa [hr,pRad_eq,Real.exp_le_exp,neg_le_neg_iff] at h
  rintro ⟨r,hr,h⟩
  rw [pRad_eq] at h
  exact h.trans (Real.exp_le_exp.mpr (neg_le_neg hr))

private lemma phys (V : HaveValues) (y : X → U) (z : X → R) (d : ℝ) :
    z ∈ (physical y).ball d ↔ Grade ((∑ᶠ i, θ (z i) * y i : U) : Cp p) d := by
  change combine p (lift p ∘ y) z ∈ slice p (xi p) d ↔ _
  simp_rw [mem_slice, xi_def, boxSlice_theta, theta_combine, grade_iff_rat V]
  rfl

variable [BoxBranchAPI] {K : Type} [Field K] [NumberField K] (σ : K →+* Cp p)

private lemma word_branch (m : ℕ) : BoxWord p ((AinfOrder.branch p σ 0)^m) m := by
  simpa only [one_mul] using (BoxBranchAPI.branch σ 0).letter.word.pow m

private lemma one (V : HaveValues) (y : X → AinfOrder p K) (u : X → U)
    (h : ∀ i, AinfOrder.eval p σ 0 (y i) = u i) :
    branch σ 1 y = physical u := by
  apply Reading.ext
  · funext d; ext z
    have e : AinfOrder.eval p σ 0 (combine p y z) =
        ((∑ᶠ i, θ (z i) * u i : U) : Cp p) := by
      let _ := Fintype.ofFinite X
      simp [combine_apply, Algebra.smul_def, finsum_eq_sum_of_fintype, AinfOrder.eval_left,h]
    change combine p y z ∈ slice p ((AinfOrder.branch p σ 0)^1) d ↔ _
    rw [pow_one,mem_slice,phys V,grade_iff_rat V]
    simp [(BoxBranchAPI.branch σ 0).mem_slice,e]
  simp [branch,physical]

theorem branchBase : BranchBase where
  theta_lift _ _ x := lift_theta_eq x
  xi_torsion p _ r := torsion_word (word_xi p) r
  branch_torsion σ m r := torsion_word (word_branch σ m) r

theorem branchLaws (V : HaveValues) : BranchLaws where
  valid_physical y := by
    have h := valid_word (word_xi _) (lift _ ∘ y)
    rw [Nat.cast_one] at h
    exact h
  mem_physical := phys V
  valid_branch σ m y := valid_word (word_branch σ m) y
  branch_one σ := one σ V

end Reading
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
