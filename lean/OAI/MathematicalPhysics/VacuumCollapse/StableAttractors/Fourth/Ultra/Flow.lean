module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthUltraBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthUltraAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Coeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierDist

-- internal

/-!
# Smooth torus Cauchy problem; low-pass projector

Stable API for the operations underlying the very high frequency estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Slab
variable {ι : Type} [Fintype ι]

-- begin internal

private theorem exists_solve (G : Medium ι) (t : ℝ) :
    ∃ L : (Datum ι × Fld ι) →ₗ[ℝ] Fld ι, IsWave G →
      ((data t).prod (applyOp G)).comp L = LinearMap.id := by
  by_cases h : IsWave G
  · simp only [h, true_implies]
    apply LinearMap.exists_rightInverse_of_surjective
    apply LinearMap.range_eq_top.mpr
    rintro ⟨⟨d, v⟩, f⟩
    obtain ⟨u, hu, hp, heq, hd, hv⟩ :=
      Wave.LinearEq.exists_smooth_global G.smooth (fun s => (slice s G).per) h
        f.smooth (fun s => (slice s f).per) d.smooth v.smooth d.per v.per t
    let w : Fld ι := ⟨u, hu, fun x k => by
      rw [← X.cons_tail x, stepT, ← X.cons_add, add_zero]
      exact hp _ _ _⟩
    exact ⟨w, Prod.ext (Prod.ext (SM.val_injective hd) (SM.val_injective hv))
      (op_eq_iff.mp (funext fun x => sub_eq_iff_eq_add'.mpr (heq x)))⟩
  · exact ⟨0, fun h' => (h h').elim⟩

-- Keep the bundled operator folded in solve_spec unification.

attribute [local irreducible] applyOp

-- end internal

/-- Global Cauchy solution from initial data at `t` and forcing; specification when `IsWave`. -/
def solve (G : Medium ι) (t : ℝ) :
    (Datum ι × Fld ι) →ₗ[ℝ] Fld ι := /-impl-/
  (exists_solve G t).choose

theorem solve_spec {G : Medium ι} (h : IsWave G) (t : ℝ) (p : Datum ι) (f : Fld ι) :
    data t (solve G t (p, f)) = p ∧ op G (solve G t (p, f)) = f.val := /-impl-/ by
  rw [op_eq_iff]
  exact Prod.mk.inj (LinearMap.congr_fun ((exists_solve G t).choose_spec h) (p, f))

/-- Homogeneous field. -/
@[expose] def carry (G : Medium ι) (t : ℝ) : Datum ι →ₗ[ℝ] Fld ι :=
  (solve G t).comp (LinearMap.inl ..)

/-- True homogeneous propagation from t to r. -/
@[expose] def U (G : Medium ι) (t r : ℝ) : Datum ι →ₗ[ℝ] Datum ι :=
  (data r).comp (carry G t)

theorem carry_spec {G : Medium ι} (h : IsWave G) (t : ℝ) (p : Datum ι) :
    data t (carry G t p) = p ∧ op G (carry G t p) = 0 :=
  solve_spec h t p 0

open Torus

-- begin internal

private def mask (R : ℝ) : (ι → D 3) →ₗ[ℂ] ι → D 3 where
  toFun u i k := if wt k ≤ R then u i k else 0
  map_add' u v := by
    funext i k
    simp only [Pi.add_apply, ite_add_ite, add_zero]
  map_smul' c u := by
    funext i k
    simp only [Pi.smul_apply, RingHom.id_apply, smul_ite, smul_zero]

-- end internal

/-- Sharp Fourier low-pass projector. -/
def lp (R : ℝ) : Sp (ι → ℂ) →ₗ[ℝ] Sp (ι → ℂ) := /-impl-/
  LinearMap.restrictScalars ℝ (synth.comp ((mask R).comp coeff))

theorem lp_spec (R : ℝ) (u : Sp (ι → ℂ)) (i : ι) (k : Z 3) :
    fc (fun x => lp R u x i) k = if wt k ≤ R then fc (fun x => u x i) k else 0 := /-impl-/ by
  have hf (j : ι) : Fast (mask R (coeff u) j) := by
    refine (fast_coeff u j).mono (fun q => ?_)
    change ‖if wt q ≤ R then coeff u j q else 0‖ ≤ _
    split
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  rw [← coeff_apply, ← coeff_apply]
  exact congrFun (congrFun (coeff_synth hf) i) k

/-- Low-pass projector on data. -/
@[expose] def low (R : ℝ) : Datum ι →ₗ[ℝ] Datum ι :=
  (lp R).prodMap (lp R)

/-- High-pass projector on data. -/
@[expose] def high (R : ℝ) : Datum ι →ₗ[ℝ] Datum ι :=
  LinearMap.id - low R

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra
