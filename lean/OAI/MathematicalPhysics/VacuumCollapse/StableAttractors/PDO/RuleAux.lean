module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi

-- internal

/-!
# Auxiliary lemmas for algebra rules
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.RuleAux

set_option autoImplicit false

@[expose] public section
noncomputable section

open Extensions

open scoped Matrix.Norms.Elementwise

variable {d : ℕ}

/-! ## Matrix entries -/

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Read a matrix entry. -/
def getM (i : ι) (j : κ) : Matrix ι κ ℂ →L[ℝ] ℂ :=
  (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap

/-- Write one entry (elsewhere zero). -/
def putM (i : ι) (j : κ) : ℂ →L[ℝ] Matrix ι κ ℂ := by
  classical
  exact (Matrix.singleLinearMap ℝ i j).toContinuousLinearMap

lemma sum_putM (x : Matrix ι κ ℂ) : ∑ i, ∑ j, putM i j (x i j) = x := by
  classical
  exact (Matrix.matrix_eq_sum_single x).symm

/-- Rectangular matrix multiplication. -/
def mulM {ν : Type} [Fintype ν] :
    Matrix ι κ ℂ →L[ℝ] Matrix κ ν ℂ →L[ℝ] Matrix ι ν ℂ :=
  (mulLinearMap ℝ).toContinuousBilinearMap

/-! ## Miscellaneous -/

-- Short alias for finite quantification (see also Ev.forall_finite).

lemma ev_all {α : Type} [Finite α] {p : ℋ (α → Prop)} :
    Ev (∀ i, p i) ↔ ∀ i, Ev (p i) :=
  Filter.eventually_all

open Torus Gauge

lemma dom_pow_mono {G : Gauge} {m n : ℝ} {L : ℋ ℝ} (hL : Ev (1 ≤ L)) (hm : m ≤ n) :
    G.Dom (L ^ m) (L ^ n) := /-impl-/ by
  apply Dom.of_le
  evt [hL] with h
  have hp : 0 ≤ L := zero_le_one.trans h
  rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le h hm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma per_pds {a : Symb d E} (ha : ∀ ξ, Per fun x => a (x, ξ)) (w : List (Letter d)) :
    ∀ ξ, Per fun x => pds w a (x, ξ) := /-impl-/ by
  intro ξ x k
  have hp : Function.Periodic a (step k, 0) := by
    rintro ⟨x, ξ⟩
    simpa only [Prod.mk_add_mk, add_zero] using! ha ξ x k
  simpa only [Prod.mk_add_mk, add_zero] using hp.pds w (x, ξ)

lemma cAt_succ_of_pd {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [Fintype ι] [Axes D ι] {a : D → E} (ha : Differentiable ℝ a)
    {k : ℕ∞} (h : ∀ i z, CAt k (pd i a) z) :
    ∀ z, CAt (k + 1) a z := /-impl-/
  fun _ => .succ_of_pd (Filter.Eventually.of_forall ha) (fun i => h i _)

lemma dom_L {G : Gauge} {P Q : Plan d} (h : G.Dom P.R Q.R) (ξ : ℋ (X d)) :
    G.Dom (P.L ξ) (Q.L ξ) := /-impl-/ by
  have h₁ : G.Dom |P.R| (Q.L ξ) :=
    h.abs_left.trans (Dom.of_le (Ev.all ((abs_le_brR _ _).trans (le_abs_self _))))
  have h₂ : G.Dom (len ξ) (Q.L ξ) := Dom.of_le (Ev.all (by
    intro
    rw [Real.norm_of_nonneg (show 0 ≤ len ξ from Real.sqrt_nonneg _)]
    exact (len_le_brR _ _).trans (le_abs_self _)))
  exact (h₁.add h₂).mono_left (Ev.all (by
    intro
    rw [Plan.L, Real.norm_of_nonneg (brR_nonneg ..)]
    exact (brR_le _ _).trans (le_abs_self _)))

variable {P : Plan d} {G : Gauge} {ξ η : ℋ (X d)}

lemma dom_L_triangle {s : ℋ ℝ} (h : G.Dom (P.L ξ) s) (g : G.Dom (η - ξ) s) :
    G.Dom (P.L η) s := /-impl-/ by
  apply (h.add g.len).mono_left
  evt []
  rw [Plan.L, Real.norm_of_nonneg (brR_nonneg ..)]
  have h := brR_add_le P.R ξ (η - ξ)
  rw [add_sub_cancel] at h
  exact h.trans (le_abs_self _)

lemma dom_L_or {s : ℋ ℝ} (P : Plan d) (g : G.Dom (η - ξ) s) :
    G.Dom (P.L η) (P.L ξ) ∨ G.Dom (P.L η) s := /-impl-/ by
  rcases Dom.total s (P.L ξ) (G := G) with h | h
  · exact .inl (dom_L_triangle Dom.refl (g.trans h))
  · exact .inr (dom_L_triangle h g)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.RuleAux
