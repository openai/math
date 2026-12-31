module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.ChartBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierLPDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks

/-!
# Physical dyadic bands

`tLP` on a torus, and `cLP` on a cylinder using the spot frame.
Scale parameter `p` denotes dyadic frequency (`p = 2 ^ i`
for a block `i`, starting at frequency one for the low block).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro Cyl

variable {E F X Y : Type} [AddCommGroup E] [AddCommGroup F]

section

variable {K : Type} [Field K] [Module K E] [Module K F]
  [FiniteDimensional K E] [FiniteDimensional K F]

/-- Extend a scalar operator to vector fields via reflexivity. -/
def liftFinite (T : (X → K) →ₗ[K] (Y → K)) : (X → E) →ₗ[K] (Y → E) :=
  LinearMap.pi fun y =>
    (Module.evalEquiv K E).symm.toLinearMap ∘ₗ
      LinearMap.flip {
        toFun := fun L => LinearMap.proj y ∘ₗ T ∘ₗ L.compLeft X
        map_add' := fun _ _ => LinearMap.ext fun _ => congrFun (T.map_add _ _) y
        map_smul' := fun _ _ => LinearMap.ext fun _ => congrFun (T.map_smul _ _) y
      }

theorem liftFinite_dual (T : (X → K) →ₗ[K] (Y → K)) (f : X → E) (L : E →ₗ[K] K) (y : Y) :
    L (liftFinite T f y) = T (L ∘ f) y := by
  change Module.evalEquiv K E (liftFinite T f y) L = _
  simp only [liftFinite, LinearMap.pi_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

theorem liftFinite_map (T : (X → K) →ₗ[K] (Y → K)) (L : E →ₗ[K] F) (f : X → E) :
    liftFinite T (L ∘ f) = L ∘ liftFinite T f := by
  funext y
  refine (Module.evalEquiv K F).injective (LinearMap.ext fun M => ?_)
  change M (liftFinite T (L ∘ f) y) = (M ∘ₗ L) (liftFinite T f y)
  rw [liftFinite_dual, liftFinite_dual]
  rfl

attribute [irreducible] liftFinite

end

variable [Module ℝ E] [Module ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {n : ℕ}

/-- Lift an operator preserving real signals. -/
def liftReal (T : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) : (X → E) →ₗ[ℝ] (Y → E) :=
  liftFinite (Complex.reLm.compLeft Y ∘ₗ T.restrictScalars ℝ ∘ₗ
    Complex.ofRealLI.toLinearMap.compLeft X)

theorem liftReal_map (T : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (L : E →ₗ[ℝ] F) (f : X → E) :
    liftReal T (L ∘ f) = L ∘ liftReal T f :=
  liftFinite_map _ _ _

open scoped ComplexConjugate in
theorem liftReal_complex (T : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (f : X → ℂ)
    (h : ∀ g, T (star g) = star (T g)) :
    liftReal T f = T f := by
  funext y
  have e : f = (fun x => (↑(f x).re : ℂ)) + Complex.I • (fun x => (↑(f x).im : ℂ)) := by
    funext x
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Complex.re_add_im]
  have hv (v : X → ℝ) : (T (fun x => ↑(v x)) y).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    change star (T (fun x => ↑(v x))) y = _
    rw [← h]
    exact congrFun (congrArg T (funext fun _ => Complex.conj_ofReal _)) y
  have hR := hv (fun x => (f x).re)
  have hI := hv (fun x => (f x).im)
  refine Eq.trans ?_ (congrFun (congrArg T e.symm) y)
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply Complex.ext
  · rw [Complex.add_re, Complex.I_mul_re, hI, neg_zero, add_zero]
    exact liftFinite_dual _ f Complex.reLm y
  · rw [Complex.add_im, Complex.I_mul_im, hR, zero_add]
    exact liftFinite_dual _ f Complex.imLm y

/-- Physical torus band. -/
def tLP (p : ℝ) : (V n → E) →ₗ[ℝ] (V n → E) :=
  liftReal (synth ∘ₗ lpBandC p ∘ₗ analyze)

/-- Physical cylinder band. -/
def cLP (p : ℝ) : (V n → E) →ₗ[ℝ] (V n → E) :=
  putSpots ∘ₗ LinearMap.pi fun j => tLP p ∘ₗ spot j

theorem cLP_def (p : ℝ) (f : V n → E) :
    cLP p f = putSpots (fun j => tLP p (spot j f)) := rfl

theorem tLP_map (p : ℝ) (L : E →ₗ[ℝ] F) (f : V n → E) :
    tLP p (L ∘ f) = L ∘ tLP p f :=
  liftReal_map _ _ _

theorem cLP_map (p : ℝ) (L : E →ₗ[ℝ] F) (f : V n → E) :
    cLP p (L ∘ f) = L ∘ cLP p f := by
  simp only [cLP_def, spot, look_map, tLP_map]
  exact patchSum_map _ _ _

theorem cLP_recenter (p : ℝ) (i : ℤ) (f : V n → E) :
    cLP p (recenter i f) = recenter i (cLP p f) := by
  simp only [cLP_def, spot_recenter, recenter_putSpots]

@[simp] theorem cLP_at_zero (p : ℝ) (f : V n → E) : cLP p f 0 = 0 := by
  rw [cLP_def, putSpots_at_zero]

theorem cLP_smul {K : Type} [DistribSMul K E] [SMulCommClass K ℝ E]
    (p : ℝ) (c : K) (f : V n → E) : cLP p (c • f) = c • cLP p f :=
  cLP_map p { toFun := (c • ·), map_add' := smul_add c, map_smul' := smul_comm c } f

theorem tLP_smul {K : Type} [DistribSMul K E] [SMulCommClass K ℝ E]
    (p : ℝ) (c : K) (f : V n → E) : tLP p (c • f) = c • tLP p f :=
  tLP_map p { toFun := (c • ·), map_add' := smul_add c, map_smul' := smul_comm c } f

theorem tLP_def (p : ℝ) :
    tLP (n := n) (E := E) p = liftReal (synth ∘ₗ lpBandC p ∘ₗ analyze) := rfl

attribute [irreducible] tLP cLP

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
