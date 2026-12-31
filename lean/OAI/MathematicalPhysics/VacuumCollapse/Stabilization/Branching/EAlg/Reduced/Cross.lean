module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CVec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced

/-!
# Principal interaction

Cd3–4. The mixed second-variation amplitude `cross` in wave variables,
off resonance, at phase the sum of two phases. The inputs are a wave state,
two momenta and two single amplitudes.
Also the complex-bilinear version `crossC`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.EAlg

open SmoothBranching.WJ _root_.Matrix
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "H" => Ten ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {n : ℕ∞ω}

/-- TT components in the screen for the body metric. -/
def face (u : G) (e : Fin 2 → X) : Mat 2 10 :=
  screen e * lift u

lemma face_cd {u : E → G} {e : E → Fin 2 → X}
    (hu : ContDiffAt ℝ n u x) (he : ContDiffAt ℝ n e x) :
    ContDiffAt ℝ n (fun v => face (u v) (e v)) x :=
  (screen_cd he).matrix_mul (lift_cd hu)

def crossNum (u : G) (ξ η : X) (k l : G) : G :=
  (2 : ℝ) • quad u (modGrad ξ k) (modGrad η l) -
    bil (fderiv ℝ psym u k) η η • l - bil (fderiv ℝ psym u l) ξ ξ • k

def cross (u : G) (ξ η : X) (k l : G) : G :=
  (bil (psym u) (ξ + η) (ξ + η))⁻¹ • crossNum u ξ η k l

section
variable {u : E → G} {ξ η : E → X} {k l : E → G}
open scoped SmoothBranching.FastInstances.Normed

lemma crossNum_cd (hu : ContDiffAt ℝ n u x)
    (hξ : ContDiffAt ℝ n ξ x) (hη : ContDiffAt ℝ n η x)
    (hk : ContDiffAt ℝ n k x) (hl : ContDiffAt ℝ n l x)
    (h : Good (u x)) :
    ContDiffAt ℝ n (fun y => crossNum (u y) (ξ y) (η y) (k y) (l y)) x := by
  have D : ContDiffAt ℝ n (fderiv ℝ psym) (u x) :=
    (psym_cd contDiffAt_id h).fderiv_right le_rfl
  have d := D.fun_comp x hu
  have q := (((quad_cd h).fun_comp x hu).clm_apply (cd_modGrad hξ hk)).clm_apply
    (cd_modGrad hη hl)
  exact ((q.const_smul (2 : ℝ)).sub (((d.clm_apply hk).bil hη hη).smul hl)).sub
    (((d.clm_apply hl).bil hξ hξ).smul hk)

lemma cross_cd (hu : ContDiffAt ℝ n u x)
    (hξ : ContDiffAt ℝ n ξ x) (hη : ContDiffAt ℝ n η x)
    (hk : ContDiffAt ℝ n k x) (hl : ContDiffAt ℝ n l x)
    (h : Good (u x)) (ne : bil (psym (u x)) (ξ x + η x) (ξ x + η x) ≠ 0) :
    ContDiffAt ℝ n (fun y => cross (u y) (ξ y) (η y) (k y) (l y)) x :=
  (((psym_cd hu h).bil (hξ.add hη) (hξ.add hη)).inv ne).smul
    (crossNum_cd hu hξ hη hk hl h)

end

section

variable (u : G) (ξ η : X)

lemma cross_comm [ReducedAPI] (k l) :
    cross u ξ η k l = cross u η ξ l k := by
  rw [cross, cross, add_comm ξ, crossNum, crossNum, quad_sym, sub_right_comm]

private lemma gadd (k l : G) : modGrad ξ (k + l) = modGrad ξ k + modGrad ξ l :=
  funext fun _ => smul_add ..

private lemma gsmul (r : ℝ) (k : G) : modGrad ξ (r • k) = r • modGrad ξ k :=
  funext fun _ => smul_comm ..

lemma cross_add_left (k k' l) :
    cross u ξ η (k + k') l = cross u ξ η k l + cross u ξ η k' l := by
  simp only [cross, crossNum, bil, gadd, map_add, _root_.add_apply,
    add_mulVec, dotProduct_add, smul_add, add_smul, add_sub_add_comm]

lemma cross_add_right (k l l') :
    cross u ξ η k (l + l') = cross u ξ η k l + cross u ξ η k l' := by
  simp only [cross, crossNum, bil, gadd, map_add,
    add_mulVec, dotProduct_add, smul_add, add_smul, add_sub_add_comm]

lemma cross_smul_left (r : ℝ) (k l) :
    cross u ξ η (r • k) l = r • cross u ξ η k l := by
  simp only [cross, crossNum, bil, gsmul, map_smul, _root_.smul_apply,
    smul_mulVec, dotProduct_smul]
  rw [smul_comm r]
  congr 1
  rw [smul_sub, smul_sub, smul_comm (2 : ℝ) r, smul_assoc, smul_comm _ r]

lemma cross_smul_right (r : ℝ) (k l) :
    cross u ξ η k (r • l) = r • cross u ξ η k l := by
  simp only [cross, crossNum, bil, gsmul, map_smul, smul_mulVec, dotProduct_smul]
  rw [smul_comm r]
  congr 1
  rw [smul_sub, smul_sub, smul_comm (2 : ℝ) r, smul_comm _ r, smul_assoc]

def crossL : G →ₗ[ℝ] G →ₗ[ℝ] G :=
  LinearMap.mk₂ ℝ (cross u ξ η)
    (cross_add_left u ξ η) (cross_smul_left u ξ η)
    (cross_add_right u ξ η) (cross_smul_right u ξ η)

lemma crossL_apply (k l) : crossL u ξ η k l = cross u ξ η k l := rfl

end

open SmoothBranching.CVec

section
variable (u : G) (ξ η : X)

/-- Complex version of the principal interaction. -/
def crossC : H →ₗ[ℂ] H →ₗ[ℂ] H :=
  extendB (crossL u ξ η)

lemma reV_crossC (k l) :
    reV (crossC u ξ η k l) =
      cross u ξ η (reV k) (reV l) - cross u ξ η (imV k) (imV l) := rfl

lemma imV_crossC (k l) :
    imV (crossC u ξ η k l) =
      cross u ξ η (reV k) (imV l) + cross u ξ η (imV k) (reV l) := rfl

lemma crossC_ofRealV (k l) :
    crossC u ξ η (ofRealV k) (ofRealV l) = ofRealV (cross u ξ η k l) :=
  extendB_ofRealV (crossL u ξ η) ..

lemma crossC_star (k l) :
    crossC u ξ η (star k) (star l) = star (crossC u ξ η k l) :=
  extendB_star (crossL u ξ η) ..

lemma crossC_comm [ReducedAPI] (k l) :
    crossC u ξ η k l = crossC u η ξ l k := by
  apply CVec.ext
  · simp only [reV_crossC, cross_comm u ξ η]
  · simp only [imV_crossC, cross_comm u ξ η]
    exact add_comm ..

end

lemma crossC_cd {u : E → G} {ξ η : E → X} {k l : E → H}
    (hu : ContDiffAt ℝ n u x)
    (hξ : ContDiffAt ℝ n ξ x) (hη : ContDiffAt ℝ n η x)
    (hk : ContDiffAt ℝ n k x) (hl : ContDiffAt ℝ n l x)
    (h : Good (u x)) (ne : bil (psym (u x)) (ξ x + η x) (ξ x + η x) ≠ 0) :
    ContDiffAt ℝ n (fun y => crossC (u y) (ξ y) (η y) (k y) (l y)) x :=
  mkV_cd
    ((cross_cd hu hξ hη (reV_cd hk) (reV_cd hl) h ne).sub
      (cross_cd hu hξ hη (imV_cd hk) (imV_cd hl) h ne))
    ((cross_cd hu hξ hη (reV_cd hk) (imV_cd hl) h ne).add
      (cross_cd hu hξ hη (imV_cd hk) (reV_cd hl) h ne))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced
