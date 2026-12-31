module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic

/-!
# Complex vectors

Working with `ι → ℂ` as a complexification of `ι → ℝ`.

* Parts (`reV imV`), constructors (`mkV ofRealV`), real linear maps.
* Extending linear and bilinear maps from real to complex vectors.

See also `Cx` for complexifying arbitrary real vector spaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CVec

set_option autoImplicit false

@[expose] public section

noncomputable section

variable {ι κ ν : Type*}

def reV (z : ι → ℂ) : ι → ℝ := fun i => (z i).re

def imV (z : ι → ℂ) : ι → ℝ := fun i => (z i).im

def mkV (a b : ι → ℝ) : ι → ℂ := fun i => ⟨a i, b i⟩

def ofRealV (a : ι → ℝ) : ι → ℂ := fun i => a i

lemma ext {z w : ι → ℂ} (hr : reV z = reV w) (hi : imV z = imV w) : z = w :=
  funext fun i => Complex.ext (congrFun hr i) (congrFun hi i)

section
variable (z w : ι → ℂ) (a b : ι → ℝ)

@[simp] lemma reV_mkV : reV (mkV a b) = a := rfl
@[simp] lemma reV_ofRealV : reV (ofRealV a) = a := rfl
@[simp] lemma reV_zero : reV (0 : ι → ℂ) = 0 := rfl
@[simp] lemma reV_add : reV (z + w) = reV z + reV w := rfl
@[simp] lemma reV_neg : reV (-z) = -reV z := rfl
@[simp] lemma reV_sub : reV (z - w) = reV z - reV w := rfl
@[simp] lemma reV_real_smul (r : ℝ) : reV (r • z) = r • reV z :=
  funext fun _ => map_smul Complex.reCLM ..
@[simp] lemma reV_star : reV (star z) = reV z := rfl
lemma reV_smul (c : ℂ) : reV (c • z) = c.re • reV z - c.im • imV z :=
  funext fun _ => Complex.mul_re ..
@[simp] lemma reV_I_smul : reV (Complex.I • z) = -imV z := by simp [reV_smul]

@[simp] lemma imV_mkV : imV (mkV a b) = b := rfl
@[simp] lemma imV_ofRealV : imV (ofRealV a) = 0 := rfl
@[simp] lemma imV_zero : imV (0 : ι → ℂ) = 0 := rfl
@[simp] lemma imV_add : imV (z + w) = imV z + imV w := rfl
@[simp] lemma imV_neg : imV (-z) = -imV z := rfl
@[simp] lemma imV_sub : imV (z - w) = imV z - imV w := rfl
@[simp] lemma imV_real_smul (r : ℝ) : imV (r • z) = r • imV z :=
  funext fun _ => map_smul Complex.imCLM ..
@[simp] lemma imV_star : imV (star z) = -imV z := rfl
lemma imV_smul (c : ℂ) : imV (c • z) = c.re • imV z + c.im • reV z :=
  funext fun _ => Complex.mul_im ..
@[simp] lemma imV_I_smul : imV (Complex.I • z) = reV z := by simp [imV_smul]

@[simp] lemma mkV_reV_imV : mkV (reV z) (imV z) = z := rfl
@[simp] lemma mkV_zero : mkV a 0 = ofRealV a := rfl
@[simp] lemma ofRealV_zero : ofRealV (0 : ι → ℝ) = 0 := rfl
@[simp] lemma ofRealV_add : ofRealV (a + b) = ofRealV a + ofRealV b := by apply ext <;> simp
@[simp] lemma ofRealV_neg : ofRealV (-a) = -ofRealV a := by apply ext <;> simp
@[simp] lemma ofRealV_sub : ofRealV (a - b) = ofRealV a - ofRealV b := by apply ext <;> simp
@[simp] lemma ofRealV_real_smul (r : ℝ) : ofRealV (r • a) = r • ofRealV a := by
  apply ext <;> simp
@[simp] lemma star_ofRealV : star (ofRealV a) = ofRealV a := by apply ext <;> simp

lemma mkV_eq : mkV a b = ofRealV a + Complex.I • ofRealV b := by apply ext <;> simp

lemma reV_add_imV : ofRealV (reV z) + Complex.I • ofRealV (imV z) = z := (mkV_eq ..).symm

end

variable (ι) in
def reVL : (ι → ℂ) →ₗ[ℝ] (ι → ℝ) :=
  ⟨⟨reV, reV_add⟩, fun r z => reV_real_smul z r⟩

variable (ι) in
def imVL : (ι → ℂ) →ₗ[ℝ] (ι → ℝ) :=
  ⟨⟨imV, imV_add⟩, fun r z => imV_real_smul z r⟩

variable (ι) in
def ofRealVL : (ι → ℝ) →ₗ[ℝ] (ι → ℂ) :=
  ⟨⟨ofRealV, ofRealV_add⟩, fun r z => ofRealV_real_smul z r⟩

variable (ι) in
def parts : (ι → ℂ) ≃ₗ[ℝ] (ι → ℝ) × (ι → ℝ) where
  __ := (reVL ι).prod (imVL ι)
  invFun p := mkV p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma parts_apply (z) : parts ι z = (reV z, imV z) := rfl

@[simp] lemma parts_symm (p) : (parts ι).symm p = mkV p.1 p.2 := rfl

section
variable [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {x : E} {z : E → ι → ℂ} {a b : E → ι → ℝ}

lemma reV_cd (hz : ContDiffAt ℝ n z x) :
    ContDiffAt ℝ n (fun y => reV (z y)) x :=
  contDiffAt_pi.mpr fun i =>
    Complex.reCLM.contDiff.contDiffAt.fun_comp x (contDiffAt_pi.mp hz i)

lemma imV_cd (hz : ContDiffAt ℝ n z x) :
    ContDiffAt ℝ n (fun y => imV (z y)) x :=
  contDiffAt_pi.mpr fun i =>
    Complex.imCLM.contDiff.contDiffAt.fun_comp x (contDiffAt_pi.mp hz i)

lemma ofRealV_cd (ha : ContDiffAt ℝ n a x) :
    ContDiffAt ℝ n (fun y => ofRealV (a y)) x :=
  contDiffAt_pi.mpr fun i =>
    Complex.ofRealCLM.contDiff.contDiffAt.fun_comp x (contDiffAt_pi.mp ha i)

lemma mkV_cd (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) :
    ContDiffAt ℝ n (fun y => mkV (a y) (b y)) x := by
  simp only [mkV_eq]
  exact (ofRealV_cd ha).add ((ofRealV_cd hb).const_smul _)

end

/-! ## Linear and bilinear extensions -/

section
variable (f : (ι → ℝ) →ₗ[ℝ] (κ → ℝ))

/-- Complex extension by linearity. -/
def extendL : (ι → ℂ) →ₗ[ℂ] (κ → ℂ) where
  toFun z := mkV (f (reV z)) (f (imV z))
  map_add' _ _ := by apply ext <;> simp
  map_smul' _ _ := by apply ext <;> simp [reV_smul, imV_smul]

@[simp] lemma reV_extendL (z) : reV (extendL f z) = f (reV z) := rfl

@[simp] lemma imV_extendL (z) : imV (extendL f z) = f (imV z) := rfl

@[simp] lemma extendL_ofRealV (a) : extendL f (ofRealV a) = ofRealV (f a) := by
  apply ext <;> simp

lemma extendL_star (z) : extendL f (star z) = star (extendL f z) := by
  apply ext <;> simp

end

section
variable (f : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) →ₗ[ℝ] (ν → ℝ))

def extendPair (z : ι → ℂ) (w : κ → ℂ) : ν → ℂ :=
  mkV (f (reV z) (reV w) - f (imV z) (imV w))
      (f (reV z) (imV w) + f (imV z) (reV w))

private lemma extendPair_right (z) :
    extendPair f z = ⇑(extendL (f (reV z)) + Complex.I • extendL (f (imV z))) := by
  funext w
  apply ext <;> simp [extendPair, sub_eq_add_neg]

private lemma extendPair_flip (z w) : extendPair f z w = extendPair f.flip w z := by
  simp [extendPair, add_comm]

/-- Complex extension by bilinearity. -/
def extendB : (ι → ℂ) →ₗ[ℂ] (κ → ℂ) →ₗ[ℂ] (ν → ℂ) :=
  LinearMap.mk₂ ℂ (extendPair f)
    (by
      intros
      rw [extendPair_flip f, extendPair_flip f, extendPair_flip f, extendPair_right, map_add])
    (by intros; rw [extendPair_flip f, extendPair_flip f, extendPair_right, map_smul])
    (by intros; rw [extendPair_right, map_add])
    (by intros; rw [extendPair_right, map_smul])

@[simp] lemma reV_extendB (z w) :
    reV (extendB f z w) = f (reV z) (reV w) - f (imV z) (imV w) := rfl

@[simp] lemma imV_extendB (z w) :
    imV (extendB f z w) = f (reV z) (imV w) + f (imV z) (reV w) := rfl

@[simp] lemma extendB_ofRealV (a b) :
    extendB f (ofRealV a) (ofRealV b) = ofRealV (f a b) := by
  apply ext <;> simp

lemma extendB_star (z w) : extendB f (star z) (star w) = star (extendB f z w) := by
  apply ext <;> simp [add_comm]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CVec
