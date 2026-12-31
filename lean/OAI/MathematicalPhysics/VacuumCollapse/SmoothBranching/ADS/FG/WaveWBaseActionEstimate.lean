module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionStrip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Real
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyStrip

/-!
# Uniform strip estimates

Controlling the stripped quantity in pointwise jet norms across a time slice
costs one derivative per factor. These are the FG versions of `exists_jnorm_strip`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG

set_option autoImplicit false
public section

open scoped Extensions.Matrix

open Filter Collar Cal
open scoped Matrix.Norms.Elementwise

sb_fix_matrix

private theorem jnorm_quotient (p k : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C : ℝ, 0 < C ∧ ∀ (f g : V4 ℝ → E),
    (∀ x, 0 ≤ z x → SmoothNear g x) →
    (∀ x, 0 ≤ z x → f =ᶠ[hood x] fun q => z q ^ p • g q) →
    ∀ {x}, 0 ≤ z x → ∀ {a}, (∀ y, 0 ≤ z y → y 0 = x 0 → jnorm (k+p) f y ≤ a) →
      jnorm k g x ≤ C * a := by
  obtain ⟨C,hC,h⟩ := exists_jnorm_strip p k E
  refine ⟨C,hC,?_⟩
  intro f g hg he x hx a h₁
  have hd (y) (hy : y ∈ tube) : ContDiffAt ℝ (k+p : ℕ) g y :=
    (hg y (Strip.tube_iff.mp hy)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hz (y : V4 ℝ) : ContDiffAt ℝ (k+p : ℕ) z y := by
    unfold z factor tail dotProduct
    fun_prop (disch := exact (sph.one_add_dot_pos _).ne')
  exact h f g (fun y hy =>
    (((hz y).pow p).smul (hd y hy)).congr_of_eventuallyEq (he y (Strip.tube_iff.mp hy))) hd
    (fun y hy => (hood_self (he y (Strip.tube_iff.mp hy))).symm)
    x (Strip.tube_iff.mpr hx) a (fun y hy => h₁ y (Strip.tube_iff.mp hy))

theorem jnorm_strip (p k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : V4 ℝ → ℂ}, (∀ x, 0 ≤ z x → Order p f x) →
    ∀ {x}, 0 ≤ z x → ∀ {a}, (∀ y, 0 ≤ z y → y 0 = x 0 → jnorm (k+p) f y ≤ a) →
      jnorm k (strip p f) x ≤ C * a := by
  obtain ⟨C,hC,h⟩ := jnorm_quotient p k ℂ
  exact ⟨C,hC,fun {f} hf => h f _ (fun x hx => nice_real.mp (hf x hx).strip)
    (fun x hx => (hf x hx).eqn)⟩

theorem jnorm_stripV (p k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : V4 ℝ → V4 ℂ}, (∀ x, 0 ≤ z x → OrderV p f x) →
    ∀ {x}, 0 ≤ z x → ∀ {a}, (∀ y, 0 ≤ z y → y 0 = x 0 → jnorm (k+p) f y ≤ a) →
      jnorm k (stripV p f) x ≤ C * a := by
  obtain ⟨C,hC,h⟩ := jnorm_quotient p k (V4 ℂ)
  exact ⟨C,hC,fun {f} hf => h f _ (fun x hx => niceV_real.mp (hf x hx).strip)
    (fun x hx => (hf x hx).eqn)⟩

theorem jnorm_stripM (p k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : V4 ℝ → M4 ℂ}, (∀ x, 0 ≤ z x → OrderM p f x) →
    ∀ {x}, 0 ≤ z x → ∀ {a}, (∀ y, 0 ≤ z y → y 0 = x 0 → jnorm (k+p) f y ≤ a) →
      jnorm k (stripM p f) x ≤ C * a := by
  obtain ⟨C,hC,h⟩ := jnorm_quotient p k (M4 ℂ)
  exact ⟨C,hC,fun {f} hf => h f _ (fun x hx => niceM_real.mp (hf x hx).strip)
    (fun x hx => (hf x hx).eqn)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG
