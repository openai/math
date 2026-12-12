module

public import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VChart
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.HorizontalComparison
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoordinateDerivations
public import OAI.NumberTheory.Transcendence.MumfordTate.H.FiltrationTrivialization

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Differentiating along coordinates

Application of MarkedSystems.Glass (and Fits) on Plains.
-/
open Matrix _root_.Topology Filter
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open KaehlerDifferential

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
variable (P : Plain E ι)

/-- Traveling at speed v along axis i. -/
structure CoordinateMotion (y : ℂ → P.H.Mark) (t : ℂ) (i : ι) (v : ℂ) : Prop extends Glass y t where
  here : HasDerivAt (fun s => P.H.eval (y s) (P.X i)) v t
  there (j) : i ≠ j → HasDerivAt (fun s => P.H.eval (y s) (P.X j)) 0 t

variable {P} {y : ℂ → P.H.Mark} {t : ℂ} {i : ι} {v : ℂ}

lemma CoordinateMotion.hit (h : CoordinateMotion P y t i v) (ω : Ω[P.A⁄ℚ]) :
    (h.toGlass.slice 1).hit ω = v * P.H.eval (y t) (P.dx.coord i ω) := by
  classical
  let D' : Tang (y t) :=
    { toFun := fun w => v * P.H.eval (y t) (P.dx.coord i w)
      map_add' := by intros; rw [map_add,map_add,mul_add]
      map_smul' := by intros; simp only [map_smul,smul_eq_mul,map_mul]; ring }
  have e : h.toGlass.tangentAt rfl 1 = D' := by
    apply P.dx.ext; intro j
    change _ = v * P.H.eval (y t) (P.dx.coord i (P.dx j))
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      P.dx_apply, Glass.tangentAt_D, fderiv_apply_one_eq_deriv]
    split
    · subst j; rw [map_one,mul_one]; exact h.here.deriv
    · rename_i n; rw [map_zero,mul_zero]; exact (h.there _ (Ne.symm n)).deriv
  rw [← h.toGlass.tangentAt_apply rfl, e]; rfl

lemma CoordinateMotion.der (h : CoordinateMotion P y t i v) (a) :
    HasDerivAt (fun s => P.H.eval (y s) a) (v * P.H.eval (y t) (P.partialD i a)) t := by
  have e := h.hit (D ℚ P.A a)
  rw [Glass.slice_hit] at e
  exact (h.hol a).differentiableAt.hasDerivAt.congr_deriv e

open scoped Matrix.Norms.Operator

variable {n : Type} [DecidableEq n] [Fintype n]

lemma glass_P {H : Hall} {V : Coefficients.Coeff H n} (k : V.Sound)
    {g : ℂ → H.Mark} (h : Glass g t) :
    HasDerivAt (fun s => (V.P (g s)).val)
      ((V.P (g t)).val * V.omega.map (h.slice 1).hit) t := by
  have a := (k.aux_fits.analyticAt h).differentiableAt
  refine a.hasDerivAt.congr_deriv ?_
  have e := (h.slice_deriv 1 (k := fun s => (V.P s).val) a).unique (k.hasDerivAt _)
  exact e.trans (congrArg (fun p => (V.P p).val * V.omega.map (h.slice 1).hit) (h.slice_zero _))

lemma CoordinateMotion.period {V : Coefficients.Coeff P.H n} (h : CoordinateMotion P y t i v) (k : V.Sound) :
    HasDerivAt (fun s => (V.P (y s)).val)
      (v • ((V.P (y t)).val * (V.omega.map (P.dx.coord i)).map (P.H.eval (y t)))) t := by
  rw [← Matrix.mul_smul]
  exact (glass_P k h.toGlass).congr_deriv (congrArg (_ * ·) (Matrix.ext fun _ _ => h.hit _))

section
variable {a b : Type} [Fintype a] [Fintype b]
  {A : ℂ → Matrix a b ℂ} {B : Matrix a b ℂ}
  {x : ℂ → b → ℂ} {w : b → ℂ}

lemma analytic_mulVec (h : AnalyticAt ℂ A t) (hx : AnalyticAt ℂ x t) :
    AnalyticAt ℂ (fun s => A s *ᵥ x s) t :=
  analyticAt_pi_iff.mpr fun i => Finset.analyticAt_fun_sum _ fun j _ =>
    (h.op_apply i j).fun_mul (analyticAt_pi_iff.mp hx j)

omit [Fintype a] in
lemma der_mat : HasDerivAt A B t ↔ ∀ i j, HasDerivAt (fun s => A s i j) (B i j) t :=
  hasDerivAt_pi.trans (forall_congr' fun _ => hasDerivAt_pi)

omit [Fintype a] in
lemma der_mulVec (h : HasDerivAt A B t) (hx : HasDerivAt x w t) :
    HasDerivAt (fun s => A s *ᵥ x s) (B *ᵥ x t + A t *ᵥ w) t := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [Pi.add_apply, mulVec, dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (der_mat.mp h i j).mul (hasDerivAt_pi.mp hx j)
end

open OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
variable {H : Hall} {W : Coefficients.Coeff H n} {g : ℂ → H.Mark}

/-- With the pattern also in HodgeSystem.Horizontal in MarkedSystems.Drapery. -/
lemma horizontal (k : W.Good) (h : Glass g t) : Horizontal (W.flag ∘ g) t where
  rank p := Eventually.of_forall fun _ =>
    le_of_eq ((finrank_push (Units.isUnit _) _ _).trans (finrank_push (Units.isUnit _) _ _).symm)
  lift p x hx := by
    obtain ⟨u,hu,rfl⟩ := hx
    refine ⟨fun s => (W.P (g s)).val *ᵥ u,
      ⟨analytic_mulVec (k.aux_fits.analyticAt h) analyticAt_const,
        Eventually.of_forall fun _ => ⟨u,hu,rfl⟩⟩, rfl, fun v => ?_⟩
    rw [fderiv_eq_smul_deriv,
      (der_mulVec (glass_P k.sound h) (hasDerivAt_const t u)).deriv, mulVec_zero,
      add_zero, ← mulVec_mulVec]
    refine Submodule.smul_mem _ _ ⟨_, ?_, rfl⟩
    intro i hi
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : W.grade j < p
    · rw [hu j hj, mul_zero]
    · change (h.slice 1).hit (W.omega i j) * _ = _
      rw [k.griff i j (by omega), map_zero, zero_mul]

lemma transverse (k : W.Good) (h : Glass g t) {p} {f : ℂ → n → ℂ} {v}
    (d : HasDerivAt f v t) (m : ∀ᶠ s in 𝓝 t, f s ∈ W.flag (g s) p) :
    v ∈ W.flag (g t) (p-1) := by
  rw [← d.deriv, ← fderiv_apply_one_eq_deriv]
  exact OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal.fderiv_mem (horizontal k h) (k.anti _).1.anti _ _ d.differentiableAt m 1
