module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWallDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneBasic

/-!
# Wall modes and wall primitives

See ADS qpackwall, qecho.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

/-- A Fourier coefficient, taken entry-wise (without doubling). -/
def signalCoeff (ν : Phase) (p : WallTen) : Pack.WallFn :=
  fun x => Matrix.of fun i j => Phase.coeff (fun θ => (p θ x i j : KC)) ν

/-- Time primitive (against an anti-periodic field). -/
def wPrim (p : WallTen) : WallTen :=
  fun θ x => (-1 / 2 : K) • ∫ᶻ t in x.1..(x.1 + K.pi), p θ (t, x.2)

lemma wPrim_congr {p q : WallTen} {θ φ : Phase} (h : p θ = q φ) : wPrim p θ = wPrim q φ := by
  unfold wPrim
  rw [h]

lemma signalCoeff_apply (ν : Phase) (p : WallTen) (x : KCyl) :
    signalCoeff ν p x = Phase.coeff (fun θ => (p θ x).map KC.ofK) ν := by
  apply Matrix.ext
  intro i j
  let e : Matrix (Fin 3) (Fin 3) KC →ₗ[KC] KC :=
    { toFun := fun m => m i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (Phase.map_coeff (fun θ => (p θ x).map KC.ofK) ν e).symm

lemma signalCoeff_add (ν) (p q : WallTen) :
    signalCoeff ν (p + q) = signalCoeff ν p + signalCoeff ν q := by
  funext x
  apply Matrix.ext
  intro i j
  simp only [signalCoeff, Matrix.of_apply, Pi.add_apply, Matrix.add_apply, KC.ofK_add,
    Phase.coeff_add]

lemma signalCoeff_smul (ν) (a : K) (p : WallTen) :
    signalCoeff ν (a • p) = a • signalCoeff ν p := by
  funext x
  apply Matrix.ext
  intro i j
  simp only [signalCoeff, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    KC.ofK_mul, KC.smul_def]
  exact Phase.coeff_smul (a : KC) (fun θ => (p θ x i j : KC)) ν

def signalCoeffLinear (ν : Phase) : WallTen →ₗ[K] Pack.WallFn where
  toFun := signalCoeff ν
  map_add' := signalCoeff_add ν
  map_smul' := signalCoeff_smul ν

@[simp] lemma signalCoeff_zero (ν) : signalCoeff ν 0 = 0 := map_zero (signalCoeffLinear ν)

lemma signalCoeff_neg (ν) (p : WallTen) : signalCoeff ν (-p) = -(signalCoeff ν p) :=
  map_neg (signalCoeffLinear ν) p

lemma signalCoeff_sub (ν) (p q : WallTen) :
    signalCoeff ν (p - q) = signalCoeff ν p - signalCoeff ν q :=
  map_sub (signalCoeffLinear ν) p q

def wPrimLinear : WallTen →ₗ[K] WallTen where
  toFun := wPrim
  map_add' p q := by
    funext θ x
    simp only [wPrim, Pi.add_apply, integralZ_add, smul_add]
  map_smul' a p := by
    funext θ x
    simp only [wPrim, Pi.smul_apply, RingHom.id_apply, integralZ_smul]
    exact smul_comm _ _ _

lemma wPrim_zero : wPrim 0 = 0 := map_zero wPrimLinear

lemma wPrim_add (p q) : wPrim (p + q) = wPrim p + wPrim q := map_add wPrimLinear p q

lemma wPrim_sub (p q) : wPrim (p - q) = wPrim p - wPrim q := map_sub wPrimLinear p q

lemma wPrim_neg (p) : wPrim (-p) = -(wPrim p) := map_neg wPrimLinear p

lemma wPrim_smul (a : K) (p) : wPrim (a • p) = a • wPrim p := map_smul wPrimLinear a p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab
