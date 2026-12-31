module

public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import OAI.NumberTheory.Langlands.HilbRepDefs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Active modes for TP

A single unitary matrix action `U` in complex coordinates, with sufficiently
many real copies in the harmonic space.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Matrix

variable {K D : Type} [Group K] [TopologicalSpace K] [Fintype D] [DecidableEq D]
    (H : HilbRep (TimeGroup K)) (U : K → Matrix D D ℂ)

structure Lit : Prop where
  one : U 1 = 1
  mul (g h : K) : U (g*h) = U g * U h
  continuous : Continuous U
  unitary (g : K) : (U g)ᴴ * U g = 1
  span : Submodule.span ℂ (Set.range U) = ⊤

structure Bright (m : ℕ) : Prop extends Lit U where
  multiplicity : ∃ F : ((Fin m → ℂ) × (Fin m → ℂ)) →ₗ[ℝ] EuclideanSpace ℂ D →ₗ[ℝ] H,
    Function.Injective F ∧
    ∀ a (z : TimeGroup K) x, F a ((U z.2).toEuclideanLin x) = H.ρ z (F a x)

variable {H U} {m : ℕ}

theorem Lit.inv (h : Lit U) (g : K) : U g⁻¹ = (U g)ᴴ :=
  calc
    _ = ((U g)ᴴ * U g) * U g⁻¹ := by rw [h.unitary, one_mul]
    _ = _ := by rw [mul_assoc, ← h.mul, mul_inv_cancel, h.one, mul_one]

/-- It suffices to give ordinary and antilinear copies. -/
theorem Lit.bright (h : Lit U)
    (F : (Fin m → ℂ) →ₗ[ℂ] EuclideanSpace ℂ D →ₗ[ℂ] H)
    (fi : Function.Injective F)
    (fh : ∀ a (z : TimeGroup K) x, F a ((U z.2).toEuclideanLin x) = H.ρ z (F a x))
    (G : (Fin m → ℂ) →ₗ[ℝ] EuclideanSpace ℂ D →ₗ[ℝ] H)
    (gi : Function.Injective G)
    (gh : ∀ a (z : TimeGroup K) x, G a ((U z.2).toEuclideanLin x) = H.ρ z (G a x))
    (ga : ∀ a x, G a (Complex.I • x) = -(Complex.I • G a x)) :
    Bright H U m := by
  let f : (Fin m → ℂ) →ₗ[ℝ] EuclideanSpace ℂ D →ₗ[ℝ] H :=
    (LinearMap.restrictScalarsₗ ℝ ℂ _ _ ℝ).comp (F.restrictScalars ℝ)
  refine ⟨h,f.coprod G,?_,fun a z x => ?_⟩
  · refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨a,b⟩ he
    have t (x) : F a x + G b x = 0 := LinearMap.congr_fun he x
    have zero (x) : F a x = 0 := by
      have s := t (Complex.I • x)
      rw [map_smul, ga, ← smul_neg, ← smul_add, ← sub_eq_add_neg, smul_eq_zero] at s
      have eq : F a x = G b x :=
        sub_eq_zero.mp (s.resolve_left Complex.I_ne_zero)
      have : (2:ℂ) • F a x = 0 := by rw [two_smul]; simpa only [← eq] using t x
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    refine Prod.ext (fi ?_) (gi ?_)
    · rw [Prod.fst_zero, map_zero]
      exact LinearMap.ext zero
    · rw [Prod.snd_zero, map_zero]
      refine LinearMap.ext fun x => ?_
      simpa only [zero, zero_add, LinearMap.zero_apply] using t x
  · change F a.1 _ + G a.2 _ = H.ρ z (F a.1 x + G a.2 x)
    rw [fh, gh, map_add]

end OAI.NumberTheory.Langlands.BlochKato.TP
