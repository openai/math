module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomPhysical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomIcon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsStationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIPullPack

/-!
# Exterior differentiation on the cylinder

The derivatives used alongside the retarded homotopies of `xlocal`.

The background Cartan exterior system (`connDiff` etc.) has differential
square zero; the projected one (`highDiff` etc.) has differential square an
operator of order zero. We work with both physical derivatives and cylinder
matrices, and in particular the interpretation of the latter even on
piecewise smooth fields subject to matching tangential traces.

`ExtOpAPI`: facts for each operator individually, then relations between them.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open CEFE Action Reflection
open Set Micro Ultra
open scoped ContDiff FastInstances FastInstances.Normed

/-! ## First-order operators -/

variable {E F I J : Type}

/-- Zeroth-order part of a constant-coefficient operator `U`. -/
def cold (U : (ESU → E) → ESU → F) (x : E) : F :=
  U (fun _ => x) (0, 1)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Frozen-coefficient divergence form in the frame. `z` is the family
of matrices used in the principal symbol (wedge). -/
def coldOp [Period] (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ))
    (U : (ESU → E) → ESU → F) (z : (Fin 4 → ℂ) → Matrix J I ℂ) : COp I J :=
  matrixOp (fun _ => Pack.matrix d e (cold U)) +
    ∑ i, frameOp i ⊚ matrixOp (fun _ => z (Icon.cx (ESU.leg i)))

attribute [irreducible] coldOp

/-- Laws for a first-order derivative `U`. -/
structure FirstOp [Fintype I] [Fintype J]
    (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ))
    (A : S3 → E → E) (B : S3 → F → F)
    (matchTrace : (ESU → E) → Prop)
    (w : V 4 → E → F) (z : (Fin 4 → ℂ) → Matrix J I ℂ)
    (U : (ESU → E) → ESU → F) (D : PerOp I J) : Prop where
  cold_lin : IsLinearMap ℝ (cold U)
  wedge_bil : IsBilinearMap ℝ w
  expand (f p) :
    U f p = cold U (f p) + ∑ i, w (ESU.leg i) (Ederiv i f p)

  congr {f g p} (h : Filter.EventuallyEq (nhds p) f g) : U f p = U g p
  add {f g p} (hf : CmAt ESU 1 f p) (hg : CmAt ESU 1 g p) :
    U (f + g) p = U f p + U g p
  sub {f g p} (hf : CmAt ESU 1 f p) (hg : CmAt ESU 1 g p) :
    U (f - g) p = U f p - U g p
  smul {φ : ESU → ℝ} {f p} (hφ : CmAt ESU 1 φ p) (hf : CmAt ESU 1 f p) :
    U (fun q => φ q • f q) p = φ p • U f p + w (Ed φ p) (f p)
  cmAt {f p} (h : CmAt ESU ∞ f p) : CmAt ESU ∞ (U f) p
  smooth {f} (h : Cm ESU ∞ f) : Cm ESU ∞ (U f)
  pw {f} (h : PW univ f) : PW univ (U f)
  per [Period] {f} (h : Per f) : Per (U f)

  station : Station 1 D
  principal [HPeriod] :
    Principal .base 1 1 D (fun _ ξ => Complex.I • z (Icon.cx ξ))
  bar [Period] : barMat D = D
  reflect [Period] (r : Reflection) : D ⊚ turnOp d A r = turnOp e B r ⊚ D
  cf [Period] {f} (hp : Per f) (hm : matchTrace f) :
    D (Pack.cf d f) = Pack.cf e (U f)
  cf_smooth [Period] {f} (hp : Per f) (hf : Cm ESU ∞ f) :
    D (Pack.cf d f) = Pack.cf e (U f)

/-! ## Operators -/

def connDiff₀Op [Period] : COp Ix.Alg Ix.a :=
  coldOp Pack.alg (Pack.one Pack.alg) connDiff₀ wedge₀

def connDiffOp [Period] : COp Ix.a Ix.b :=
  coldOp (Pack.one Pack.alg) (Pack.two Pack.alg) connDiff wedge₁

def connDiff₂Op [Period] : COp Ix.b Ix.a :=
  coldOp (Pack.two Pack.alg) (Pack.one Pack.alg) connDiff₂ wedge₂

def highDiff₀Op [Period] : COp Ix.Lor Ix.c :=
  coldOp Pack.lor (Pack.one Pack.lor) highDiff₀ wedge₀

def highDiffOp [Period] : COp Ix.c Ix.F :=
  coldOp (Pack.one Pack.lor) (Pack.two Pack.lor) highDiff wedge₁

def highDiff₂Op [Period] : COp Ix.F Ix.c :=
  coldOp (Pack.two Pack.lor) (Pack.one Pack.lor) highDiff₂ wedge₂

def connGradOp [Period] : COp Ix.a (Ix.one Ix.a) :=
  coldOp (Pack.one Pack.alg) (Pack.one (Pack.one Pack.alg)) connGrad wedge₀

def highCurv₀ : LorAlg → Two LorAlg := cold (highDiff ∘ highDiff₀)
def highCurv₁ : Frm LorAlg → Tri LorAlg := cold (highDiff₂ ∘ highDiff)

/-- Stabilizer projections. -/
abbrev project₀ := projectAlg
abbrev project₁ (p : ESU) (x : Frm TAlg) : Frm TAlg := projectAlg p ∘ x
abbrev project₂ (p : ESU) (x : Two TAlg) : Two TAlg := map₂ (projectAlg p) x

abbrev project₀Op [Period] : COp Ix.Alg Ix.Alg :=
  matrixOp (fun p => Pack.matrix Pack.alg Pack.alg (project₀ p))

abbrev project₁Op [Period] : COp Ix.a Ix.a :=
  matrixOp (fun p => Pack.matrix (Pack.one Pack.alg) (Pack.one Pack.alg) (project₁ p))

abbrev project₂Op [Period] : COp Ix.b Ix.b :=
  matrixOp (fun p => Pack.matrix (Pack.two Pack.alg) (Pack.two Pack.alg) (project₂ p))

/-- Dualizing a three-form to pair with the connection. -/
def driveTri (b : Tri TAlg) : Frm TAlg := fun i => bias • algWeight (b i)

/-! ## Contract -/

class ExtOpAPI : Prop where
  first_connDiff₀ :
    FirstOp Pack.alg (Pack.one Pack.alg)
      turnAlg (turnOne turnAlg)
      (Mends₀ univ) Icon.w₀ wedge₀ connDiff₀ connDiff₀Op
  first_connDiff :
    FirstOp (Pack.one Pack.alg) (Pack.two Pack.alg)
      (turnOne turnAlg) (turnTwo turnAlg)
      (Mends₁ univ) Icon.w₁ wedge₁ connDiff connDiffOp
  first_connDiff₂ :
    FirstOp (Pack.two Pack.alg) (Pack.one Pack.alg)
      (turnTwo turnAlg) (turnTri turnAlg)
      (Mends₂ univ) Icon.w₂ wedge₂ connDiff₂ connDiff₂Op
  first_highDiff₀ :
    FirstOp Pack.lor (Pack.one Pack.lor)
      turnLor (turnOne turnLor)
      (Mends₀ univ) Icon.w₀ wedge₀ highDiff₀ highDiff₀Op
  first_highDiff :
    FirstOp (Pack.one Pack.lor) (Pack.two Pack.lor)
      (turnOne turnLor) (turnTwo turnLor)
      (Mends₁ univ) Icon.w₁ wedge₁ highDiff highDiffOp
  first_highDiff₂ :
    FirstOp (Pack.two Pack.lor) (Pack.one Pack.lor)
      (turnTwo turnLor) (turnTri turnLor)
      (Mends₂ univ) Icon.w₂ wedge₂ highDiff₂ highDiff₂Op
  first_connGrad :
    FirstOp (Pack.one Pack.alg) (Pack.one (Pack.one Pack.alg))
      (turnOne turnAlg) (turnOne (turnOne turnAlg))
      (Mends₀ univ) Icon.w₀ wedge₀ connGrad connGradOp

  connDiff_sq₀ [Period] : connDiffOp ⊚ connDiff₀Op = 0
  connDiff_sq₁ [Period] : connDiff₂Op ⊚ connDiffOp = 0

  highCurv₀_lin : IsLinearMap ℝ highCurv₀
  highCurv₁_lin : IsLinearMap ℝ highCurv₁
  highDiff_highDiff₀ {f p} (hf : CmAt ESU 2 f p) :
    highDiff (highDiff₀ f) p = highCurv₀ (f p)
  highDiff₂_highDiff {f p} (hf : CmAt ESU 2 f p) :
    highDiff₂ (highDiff f) p = highCurv₁ (f p)
  highDiff_sq₀ [Period] :
    highDiffOp ⊚ highDiff₀Op =
      matrixOp (fun _ => Pack.matrix Pack.lor (Pack.two Pack.lor) highCurv₀)
  highDiff_sq₁ [Period] :
    highDiff₂Op ⊚ highDiffOp =
      matrixOp (fun _ => Pack.matrix (Pack.one Pack.lor) (Pack.one Pack.lor) highCurv₁)

  connDiff₀_project₀ {f p} (hf : CmAt ESU 1 f p) :
    connDiff₀ (fun q => project₀ q (f q)) p = project₁ p (connDiff₀ f p)
  connDiff_project₁ {f p} (hf : CmAt ESU 1 f p) :
    connDiff (fun q => project₁ q (f q)) p = project₂ p (connDiff f p)
  connDiff₀_project₀_op [Period] :
    connDiff₀Op ⊚ project₀Op = project₁Op ⊚ connDiff₀Op
  connDiff_project₁_op [Period] :
    connDiffOp ⊚ project₁Op = project₂Op ⊚ connDiffOp

class DriveAdjointAPI : Prop where
  driveTri_linear : IsLinearMap ℝ driveTri
  dot_driveTri (a) (b) :
    Pack.one Pack.alg a ⬝ᵥ Pack.one Pack.alg (driveTri b) = bias * w13 algPair a b
  /-- Adjoint identity for integration by parts in the raw Hessian. -/
  connDiffOp_dag_drive [Period] :
    connDiffOp† ⊚
      MatOp.mmul (fun _ => Pack.matrix (Pack.two Pack.alg) (Pack.two Pack.alg) pushB) =
    MatOp.mmul (fun _ => Pack.matrix (Pack.one Pack.alg) (Pack.one Pack.alg) driveTri) ⊚
      connDiff₂Op

export ExtOpAPI
  (first_connDiff₀ first_connDiff first_connDiff₂ first_connGrad
   first_highDiff₀ first_highDiff first_highDiff₂
   connDiff_sq₀ connDiff_sq₁ highCurv₀_lin highCurv₁_lin
   highDiff_highDiff₀ highDiff₂_highDiff highDiff_sq₀ highDiff_sq₁
   connDiff₀_project₀ connDiff_project₁ connDiff₀_project₀_op connDiff_project₁_op)

export DriveAdjointAPI (driveTri_linear dot_driveTri connDiffOp_dag_drive)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
