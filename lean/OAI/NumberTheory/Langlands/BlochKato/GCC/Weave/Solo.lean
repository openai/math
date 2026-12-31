module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Circle

/-!
# Character of a stable line
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open Function

variable {L : Type} [Group L] [TopologicalSpace L] [CompactSpace L]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem solo (ρ : L →* (V ≃ₗ[ℂ] V)) (v : V) (nz : v ≠ 0)
    (c : Continuous fun t => ρ t v)
    (stable : ∀ t, ∃ z : ℂ, ρ t v = z • v) :
    ∃ θ : L →ₜ* Circle, ∀ t, ρ t v = (θ t : ℂ) • v := by
  choose f h using stable
  have one : f 1 = 1 := by
    apply smul_left_injective ℂ nz
    change _ • v = _ • v
    rw [← h,one_smul,map_one]
    rfl
  have mul (t u) : f (t*u) = f t * f u := by
    apply smul_left_injective ℂ nz
    change _ • v = _ • v
    rw [← h,map_mul,LinearEquiv.mul_apply,h,map_smul,h,smul_smul,mul_comm]
  have cf : Continuous f := by
    let j := LinearMap.toSpanSingleton ℂ V v
    have inj : Injective j := smul_left_injective ℂ nz
    apply (j.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr inj)).isEmbedding.continuous_iff.mpr
    exact c.congr h
  obtain ⟨x,_,mx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cf.norm.continuousOn
  have nr (t) : ‖f t‖ = 1 := by
    have le (u) : ‖f u‖ ≤ ‖f x‖ := mx (Set.mem_univ u)
    have pos : 0 < ‖f x‖ := zero_lt_one.trans_le (by simpa [one] using le 1)
    have val' := le (t⁻¹*x)
    have vv := le (t*x)
    rw [mul,norm_mul] at vv
    have ub := (mul_le_mul_of_nonneg_left val' (norm_nonneg (f t)))
    rw [← norm_mul,← mul, mul_inv_cancel_left] at ub
    exact (mul_left_inj' pos.ne').mp (by rw [one_mul]; exact le_antisymm vv ub)
  have hp (t) : f t ∈ Submonoid.unitSphere ℂ := by change dist (f t) 0 = 1; simp [nr]
  exact ⟨{
    toFun := fun t => ⟨f t,hp t⟩
    map_one' := Circle.ext one
    map_mul' := fun t u => Circle.ext (mul t u)
    continuous_toFun := cf.subtype_mk hp
  },h⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
