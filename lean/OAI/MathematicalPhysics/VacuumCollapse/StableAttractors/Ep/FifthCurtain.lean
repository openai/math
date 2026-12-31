module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthIncidentPullTen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

/-!
# Slow Jacobian action on complex symmetric forms

For example, use `jac_sym` for the component change
between Eulerian and aligned coordinates: it's slow since the chart
Jacobian is. The proof tests on constant
vectors (`clm_sym`) and takes real and imaginary parts; thus it suffices
to use symbol calculus for pulling a real form back by a slow matrix.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Filter

namespace Line.Flight.Casting

abbrev C := Ten ℂ

/-- The linear action of a change of coordinates on covariant symmetric two-tensors. -/
def jacPull (A : Mat 4) : C →L[ℂ] C :=
  { pullSymℂ A with map_smul' := fun _ _ => pullSymℂ_smul _ _ _ }

section
variable {x : ℋ (X 4)} {cap : ℋ (Fin 4 → ℝ)}

private theorem unvia {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E →ₗ[ℝ] F) (iL : Function.Injective L) {f : ℋ (X 4 → E)}
    (hf : K.g.Sym ⊤ (fun y => L (f y)) x cap 1) : K.g.Sym ⊤ f x cap 1 := by
  obtain ⟨R, h⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr iL)
  apply (hf.clm R.toContinuousLinearMap).congr
  exact Ev.all (Eventually.of_forall fun y => (LinearMap.congr_fun h (f y)).symm)

private theorem clm_sym {A : ℋ (X 4 → C →L[ℂ] C)}
    (h : ∀ v : C, K.g.Sym ⊤ (fun y => A y v) x cap 1) : K.g.Sym ⊤ A x cap 1 := by
  let B := Module.finBasis ℂ C
  let L : (C →L[ℂ] C) →ₗ[ℝ] (_ → C) := ⟨⟨fun a i => a (B i), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine unvia L ?_ (.pi fun i => h (B i))
  intro a b he
  have e : a.toLinearMap = b.toLinearMap := B.ext (fun i => congrFun he i)
  exact ContinuousLinearMap.ext (LinearMap.congr_fun e)

def Re : C →L[ℝ] Ten ℝ := .piMap fun _ => Complex.reCLM

def Im : C →L[ℝ] Ten ℝ := .piMap fun _ => Complex.imCLM

theorem Re_jac (A : Mat 4) (v : C) :
    Re (jacPull A v) = pullSym A (Re v) :=
  funext (pullSymℂ_re A v)

theorem Im_jac (A : Mat 4) (v : C) :
    Im (jacPull A v) = pullSym A (Im v) :=
  funext (pullSymℂ_im A v)

theorem pair_ext {v w : C} (hr : Re v = Re w) (hi : Im v = Im w) : v = w :=
  funext fun i => Complex.ext (congrFun hr i) (congrFun hi i)

theorem jac_test {A : ℋ (X 4 → Mat 4)} (h : K.g.Sym ⊤ A x cap 1) (w : Ten ℝ) :
    K.g.Sym ⊤ (fun y => pullSym (A y) w) x cap 1 := by
  simpa only [pullSym_apply, packCLM_apply, one_mul] using
    ((Gauge.Sym.const (.const (unpack w))).pull h).clm packCLM

/-- Slow action (complex-linear). -/
theorem jac_sym {A : ℋ (X 4 → Mat 4)} (h : K.g.Sym ⊤ A x cap 1) :
    K.g.Sym ⊤ (fun y => jacPull (A y)) x cap 1 := by
  apply clm_sym
  intro v
  apply unvia (Re.prod Im).toLinearMap
  · intro a b e; exact pair_ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  · change K.g.Sym ⊤ (fun y => (Re (jacPull (A y) v), Im (jacPull (A y) v))) x cap 1
    simp only [Re_jac, Im_jac]
    exact (jac_test h _).prodMk (jac_test h _)

end

end Line.Flight.Casting

open Line.Flight.Casting

/-- Slow action (real-linear). -/
theorem curtain {d : ℝ} {A : ℋ (X 4 → Mat 4)} {x : ℋ (X 4)}
    (h : K.Sym d 0 A x) : K.Sym d 0 (fun y => pullSymℂ (A y)) x := by
  simp only [Scale.Sym, Real.rpow_zero] at h ⊢
  exact (jac_sym h).clm (ContinuousLinearMap.restrictScalarsL ℂ C C ℝ ℝ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
