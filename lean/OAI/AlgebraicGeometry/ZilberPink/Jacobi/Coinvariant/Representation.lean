module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coinvariant.Unipotent
public import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# The pair representation on Hom

`boat (a,b)` uses a in the numerator (left), b downstairs (right);
in tensor conventions b-dual comes first, to match Matrix.vec.
On top of Mathlib and prior tensor operations. Similar calculus is
used e.g. `OAI.Analysis.FlatConnection`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Groups Matrix Set Filter _root_.Topology
open scoped Matrix.Norms.Operator

variable {n : Type} [Fintype n] [DecidableEq n]
variable {R S : Type} [CommRing R] [CommRing S]
open scoped Kronecker

/-- GL pair, acts by x ↦ axb⁻¹. -/
def boat : GL n R × GL n R →* GL (n × n) R :=
  glTens.comp ((glDual.comp (MonoidHom.snd ..)).prod (MonoidHom.fst ..))

lemma boat_val (ab : GL n R × GL n R) :
    (boat ab).val = ab.2⁻¹.valᵀ ⊗ₖ ab.1.val := rfl

lemma boat_map (σ : R →+* S) (a b : GL n R) :
    GeneralLinearGroup.map σ (boat (a,b)) =
      boat (GeneralLinearGroup.map σ a,GeneralLinearGroup.map σ b) :=
  map_glTens ..

lemma regular_boat : Regular (boat (n:=n) (R:=ℂ)) :=
  regular_glTens.comp ((regular_glDual.comp regular_snd).prodMk regular_fst)

lemma boat_twist (σ : GalC) (a b : GL n ℂ) :
    twist σ (boat (a,b)) = boat (twist σ a,twist σ b) :=
  boat_map σ.toRingHom ..

lemma boat_vec (a b : GL n R) (x) :
    (boat (a,b)).val *ᵥ x.vec = (a.val * x * b⁻¹.val).vec := by
  rw [boat_val,kronecker_mulVec_vec,transpose_transpose]

/-- Infinitesimal version. -/
def paddle (A B : Matrix n n R) : Matrix (n × n) (n × n) R :=
  (1 : Matrix n n R) ⊗ₖ A - Bᵀ ⊗ₖ (1 : Matrix n n R)

lemma paddle_vec (A B x : Matrix n n R) :
    paddle A B *ᵥ x.vec = (A * x - x * B).vec := by
  rw [paddle,sub_mulVec,kronecker_mulVec_vec,kronecker_mulVec_vec,
    transpose_one,transpose_transpose,mul_one,one_mul]
  rfl

omit [Fintype n] in
lemma paddle_smul (c : R) (A B : Matrix n n R) :
    paddle (c • A) (c • B) = c • paddle A B := by
  rw [paddle,paddle,transpose_smul,smul_kronecker,kronecker_smul,smul_sub]

lemma paddle_boat (a b : GL n R) (A B C D : Matrix n n R)
    (h : A * a.val = a.val * C) (j : B * b.val = b.val * D) :
    paddle A B * (boat (a,b)).val = (boat (a,b)).val * paddle C D := by
  have hi : b⁻¹.val * B = D * b⁻¹.val := by
    apply (Units.mul_left_inj b).mp
    rw [mul_assoc,j,← mul_assoc,Units.inv_mul,one_mul,mul_assoc,Units.inv_mul,mul_one]
  rw [paddle,paddle,boat_val]
  simp only [sub_mul,mul_sub,← mul_kronecker_mul,one_mul,mul_one,
    ← transpose_mul,hi,h]

omit [Fintype n] in
lemma map_paddle (σ : R →+* S) (A B : Matrix n n R) :
    (paddle A B).map σ = paddle (A.map σ) (B.map σ) := by
  ext
  simp [paddle,kroneckerMap_apply,Matrix.one_apply,apply_ite σ]

section
variable {b : ℂ → GL n ℂ} {B : Matrix n n ℂ} {t : ℂ}

-- Compare One/M/RH/Matrix.deriv_GL_inv.
lemma deriv_boat_inv
    (h : HasDerivAt (fun z => (b z).val) ((b t).val * B) t) :
    HasDerivAt (fun z => (b z)⁻¹.val) (-(B * (b t)⁻¹.val)) t := by
  simpa [Function.comp_def,Ring.inverse_unit,← mul_assoc] using!
    (hasFDerivAt_ringInverse (b t)).comp_hasDerivAt t h

lemma deriv_boat {a : ℂ → GL n ℂ} {A : Matrix n n ℂ}
    (h : HasDerivAt (fun z => (a z).val) ((a t).val * A) t)
    (j : HasDerivAt (fun z => (b z).val) ((b t).val * B) t) :
    HasDerivAt (fun z => (boat (a z,b z)).val)
      ((boat (a t,b t)).val * paddle A B) t := by
  have g : HasDerivAt (fun z => (b z)⁻¹.valᵀ) ((-(B * (b t)⁻¹.val))ᵀ) t :=
    ((transposeLinearEquiv n n ℂ ℂ).toLinearMap.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t
      (deriv_boat_inv j)

  have neg (P Q : Matrix n n ℂ) : (-P) ⊗ₖ Q = -(P ⊗ₖ Q) := by
    ext; exact neg_mul ..
  rw [paddle,boat_val,mul_sub,← mul_kronecker_mul,← mul_kronecker_mul,mul_one,mul_one,
    ← transpose_mul, sub_eq_add_neg,← neg,← transpose_neg]

  let K : Matrix n n ℂ →L[ℂ] Matrix n n ℂ →L[ℂ] Matrix (n×n) (n×n) ℂ :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp kroneckerBilinear)
  exact ContinuousLinearMap.hasDerivAt_of_bilinear (B:=K) (fun _ => g) (fun _ => h)
end
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
