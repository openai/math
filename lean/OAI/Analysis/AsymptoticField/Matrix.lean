module

public import OAI.Analysis.AsymptoticField.MatrixNorm
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.Regular

/-!
# Matrix operations in nearly-internal calculus

* Throughout, vectors are families `ι → 𝓡` (typically `AsymptoticVector d`, with
  `ι := Fin d`). Matrix norm: sup of entries; open scoped
  `Matrix.Norms.Elementwise`. See `MatrixNorm` for estimates.
* Here: regularity of pointwise operations (parallel
  `RegularOn` / `RegularAt` / `NearlyInternalOn` APIs including
  `entry` / `of_entry` reducing to scalars), and basic calculus of
  Jacobian matrices `cjac`. In `cjac S f x`, column j is the
  directional derivative within `S` along basis vector j.
* `MatrixCD`: derivatives of matrix operations; more on Jacobians
  (dilation, translation, with parameters, …).
* `MatrixJet`: quantitative jet bounds and inversion results
  such as `unit_fill_det`.
* `Piola`: 3D algebra (axial vectors, cross products;
  see also `LinearAlgebra.CrossProduct.Adjugate`) and
  naturality of exterior derivative (curl and divergence).
  Also `Vacuum`: reading symmetric trace-free strains.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Set
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

variable {m n l : Type} [Fintype m] [Fintype n] [Fintype l]

section
variable [Scale] {d : ℕ}

omit [Fintype m] in
lemma mulVec_asymptoticUnitVec (M : Matrix m (Fin d) 𝓡) (j) :
    M *ᵥ asymptoticUnitVec j = Mᵀ j :=
  Matrix.mulVec_single_one ..

lemma norm_matrix_le_iff_asymptoticUnitVec [NeZero d] {M : Matrix m (Fin d) 𝓡} {A : ℝ} :
    ‖M‖ ≤ A ↔ ∀ j, ‖M *ᵥ asymptoticUnitVec j‖ ≤ A := by
  rw [← Matrix.norm_transpose]
  simp only [mulVec_asymptoticUnitVec]
  exact pi_norm_le_iff_of_nonempty (fun j => Mᵀ j)

end

instance {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] :
    IsUltrametricDist (Matrix m n E) :=
  inferInstanceAs (IsUltrametricDist (m → n → E))

-- In particular works through the normed-space path to UniformSpace.
instance [Scale] {d e : ℕ} : CompleteSpace (AsymptoticMatrix d e) :=
  inferInstanceAs (CompleteSpace (Fin d → Fin e → 𝓡))

section Model

variable [Scale] {E : Type} {E₀ : ℕ → Type}
variable [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

instance [∀ i, SeminormedAddCommGroup (E₀ i)] [∀ i, NormedSpace ℝ (E₀ i)] [ModelNorm E E₀] :
    ModelNorm (Matrix m n E) (fun i => Matrix m n (E₀ i)) :=
  inferInstanceAs (ModelNorm (m → n → E) (fun i => m → n → E₀ i))

instance [ModelVectorSpace E E₀] : ModelVectorSpace (Matrix m n E) (fun i => Matrix m n (E₀ i)) :=
  inferInstanceAs (ModelVectorSpace (m → n → E) (fun i => m → n → E₀ i))

end Model

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]

/-! ## Regularity -/

namespace RegularOn

variable [Scale] [NormedAddCommGroup X] [NormedSpace 𝓡 X] {S : Set X}

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {A : X → Matrix m n E}

theorem rowApply (h : RegularOn A S) (i : m) : RegularOn (fun x => A x i) S :=
  (show RegularOn (fun x i => A x i) S from h).apply i

theorem entry (h : RegularOn A S) (i : m) (j : n) : RegularOn (fun x => A x i j) S :=
  (h.rowApply i).apply j

@[fun_prop] theorem matrix_of {f : X → m → n → E} (h : RegularOn f S) :
    RegularOn (fun x => Matrix.of (f x)) S :=
  h

theorem of_entry (h : ∀ i j, RegularOn (fun x => A x i j) S) : RegularOn A S :=
  matrix_of (f := fun x i => A x i) <| pi fun i => pi fun j => h i j

@[fun_prop] theorem transpose (h : RegularOn A S) : RegularOn (fun x => (A x)ᵀ) S :=
  of_entry fun i j => h.entry j i

@[fun_prop] theorem col (h : RegularOn A S) (j : n) : RegularOn (fun x => (A x).col j) S :=
  pi fun i => h.entry i j

@[fun_prop] theorem row (h : RegularOn A S) (i : m) : RegularOn (fun x => (A x).row i) S :=
  h.rowApply i

end

variable {𝕜 : Type} [RCLike 𝕜]

@[fun_prop] theorem matMul {A : X → Matrix l m (Col 𝕜)} {B : X → Matrix m n (Col 𝕜)}
    (h : RegularOn A S) (k : RegularOn B S) : RegularOn (fun x => A x * B x) S :=
  of_entry fun i j => sum fun r _ => (h.entry i r).mul (k.entry r j)

@[fun_prop] theorem mulVec {A : X → Matrix m n (Col 𝕜)} {v : X → n → Col 𝕜}
    (h : RegularOn A S) (k : RegularOn v S) : RegularOn (fun x => A x *ᵥ v x) S :=
  pi fun i => sum fun j _ => (h.entry i j).mul (k.apply j)

@[fun_prop] theorem vecMul {A : X → Matrix m n (Col 𝕜)} {v : X → m → Col 𝕜}
    (k : RegularOn v S) (h : RegularOn A S) : RegularOn (fun x => v x ᵥ* A x) S :=
  pi fun j => sum fun i _ => (k.apply i).mul (h.entry i j)

@[fun_prop] theorem vecMulVec {v : X → m → Col 𝕜} {w : X → n → Col 𝕜}
    (h : RegularOn v S) (k : RegularOn w S) :
    RegularOn (fun x => Matrix.vecMulVec (v x) (w x)) S :=
  of_entry fun i j => (h.apply i).mul (k.apply j)

variable {A : X → Matrix m m (Col 𝕜)}

@[fun_prop] theorem trace (h : RegularOn A S) : RegularOn (fun x => (A x).trace) S :=
  sum fun i _ => h.entry i i

variable [DecidableEq m]

@[fun_prop] theorem det (h : RegularOn A S) : RegularOn (fun x => (A x).det) S := by
  exact det_price_rule (fun f _ => RegularOn f S) (.const _) mul neg (fun _ => sum)
    zero_le_one h.entry

@[fun_prop] theorem adjugate (h : RegularOn A S) : RegularOn (fun x => (A x).adjugate) S := by
  refine of_entry fun i j => ?_
  simp only [Matrix.adjugate_apply]
  refine det (of_entry fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases he : k = j
  · simp only [ite_eq_left he]
    exact .const _
  · simp only [ite_eq_right he]
    exact h.entry k l

@[fun_prop] theorem matInv (h : RegularOn A S) (hn : ∀ x ∈ S, (A x).det ≠ 0) :
    RegularOn (fun x => (A x)⁻¹) S := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact of_entry fun i j => (h.det.inv hn).mul (h.adjugate.entry i j)

end RegularOn

namespace RegularAt

variable [Scale] [NormedAddCommGroup X] [NormedSpace 𝓡 X] {p : X}

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {A : X → Matrix m n E}

theorem rowApply (h : RegularAt A p) (i : m) : RegularAt (fun x => A x i) p :=
  h.localize fun _ _ r => r.rowApply i

theorem entry (h : RegularAt A p) (i : m) (j : n) : RegularAt (fun x => A x i j) p :=
  h.localize fun _ _ r => r.entry i j

@[fun_prop] theorem matrix_of {f : X → m → n → E} (h : RegularAt f p) :
    RegularAt (fun x => Matrix.of (f x)) p :=
  h.localize fun _ _ r => r.matrix_of

theorem of_entry (h : ∀ i j, RegularAt (fun x => A x i j) p) : RegularAt A p :=
  matrix_of (f := fun x i => A x i) <| pi fun i => pi fun j => h i j

@[fun_prop] theorem transpose (h : RegularAt A p) : RegularAt (fun x => (A x)ᵀ) p :=
  h.localize fun _ _ r => r.transpose

@[fun_prop] theorem col (h : RegularAt A p) (j : n) : RegularAt (fun x => (A x).col j) p :=
  h.localize fun _ _ r => r.col j

@[fun_prop] theorem row (h : RegularAt A p) (i : m) : RegularAt (fun x => (A x).row i) p :=
  h.localize fun _ _ r => r.row i

end

variable {𝕜 : Type} [RCLike 𝕜]

@[fun_prop] theorem matMul {A : X → Matrix l m (Col 𝕜)} {B : X → Matrix m n (Col 𝕜)}
    (h : RegularAt A p) (k : RegularAt B p) : RegularAt (fun x => A x * B x) p :=
  h.localize₂ k fun _ _ r s => r.matMul s

@[fun_prop] theorem mulVec {A : X → Matrix m n (Col 𝕜)} {v : X → n → Col 𝕜}
    (h : RegularAt A p) (k : RegularAt v p) : RegularAt (fun x => A x *ᵥ v x) p :=
  h.localize₂ k fun _ _ r s => r.mulVec s

@[fun_prop] theorem vecMul {A : X → Matrix m n (Col 𝕜)} {v : X → m → Col 𝕜}
    (k : RegularAt v p) (h : RegularAt A p) : RegularAt (fun x => v x ᵥ* A x) p :=
  k.localize₂ h fun _ _ r s => r.vecMul s

@[fun_prop] theorem vecMulVec {v : X → m → Col 𝕜} {w : X → n → Col 𝕜}
    (h : RegularAt v p) (k : RegularAt w p) :
    RegularAt (fun x => Matrix.vecMulVec (v x) (w x)) p :=
  h.localize₂ k fun _ _ r s => r.vecMulVec s

variable {A : X → Matrix m m (Col 𝕜)}

@[fun_prop] theorem trace (h : RegularAt A p) : RegularAt (fun x => (A x).trace) p :=
  h.localize fun _ _ r => r.trace

variable [DecidableEq m]

@[fun_prop] theorem det (h : RegularAt A p) : RegularAt (fun x => (A x).det) p :=
  h.localize fun _ _ r => r.det

@[fun_prop] theorem adjugate (h : RegularAt A p) : RegularAt (fun x => (A x).adjugate) p :=
  h.localize fun _ _ r => r.adjugate

@[fun_prop] theorem matInv (h : RegularAt A p) (hn : (A p).det ≠ 0) :
    RegularAt (fun x => (A x)⁻¹) p := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact of_entry fun i j => (h.det.inv hn).mul (h.adjugate.entry i j)

end RegularAt

namespace NearlyInternalOn

variable {S : Set X}

section
omit [Fintype m] [Fintype n]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
variable {A : X → Matrix m n E}

theorem rowApply (h : NearlyInternalOn A S) (i : m) : NearlyInternalOn (fun x => A x i) S :=
  (show NearlyInternalOn (fun x i => A x i) S from h).apply i

theorem entry (h : NearlyInternalOn A S) (i : m) (j : n) : NearlyInternalOn (fun x => A x i j) S :=
  (h.rowApply i).apply j

@[fun_prop] theorem matrix_of {f : X → m → n → E} (h : NearlyInternalOn f S) :
    NearlyInternalOn (fun x => Matrix.of (f x)) S :=
  h

theorem of_entry (h : ∀ i j, NearlyInternalOn (fun x => A x i j) S) : NearlyInternalOn A S :=
  matrix_of (f := fun x i => A x i) <| pi fun i => pi fun j => h i j

@[fun_prop] theorem transpose (h : NearlyInternalOn A S) : NearlyInternalOn (fun x => (A x)ᵀ) S :=
  of_entry fun i j => h.entry j i

@[fun_prop] theorem col (h : NearlyInternalOn A S)
    (j : n) : NearlyInternalOn (fun x => (A x).col j) S :=
  pi fun i => h.entry i j

@[fun_prop] theorem row (h : NearlyInternalOn A S)
    (i : m) : NearlyInternalOn (fun x => (A x).row i) S :=
  h.rowApply i

end

variable [Scale] {𝕜 : Type} [RCLike 𝕜]

omit [Fintype n] [Fintype l] in
@[fun_prop] theorem matMul {A : X → Matrix l m (Col 𝕜)} {B : X → Matrix m n (Col 𝕜)}
    (h : NearlyInternalOn A S) (k : NearlyInternalOn B S) : NearlyInternalOn (fun x => A x * B x) S :=
  of_entry fun i j => sum fun r _ => (h.entry i r).mul (k.entry r j)

omit [Fintype m] in
@[fun_prop] theorem mulVec {A : X → Matrix m n (Col 𝕜)} {v : X → n → Col 𝕜}
    (h : NearlyInternalOn A S) (k : NearlyInternalOn v S) :
      NearlyInternalOn (fun x => A x *ᵥ v x) S :=
  pi fun i => sum fun j _ => (h.entry i j).mul (k.apply j)

omit [Fintype n] in
@[fun_prop] theorem vecMul {A : X → Matrix m n (Col 𝕜)} {v : X → m → Col 𝕜}
    (k : NearlyInternalOn v S) (h : NearlyInternalOn A S) :
      NearlyInternalOn (fun x => v x ᵥ* A x) S :=
  pi fun j => sum fun i _ => (k.apply i).mul (h.entry i j)

omit [Fintype m] [Fintype n] in
@[fun_prop] theorem vecMulVec {v : X → m → Col 𝕜} {w : X → n → Col 𝕜}
    (h : NearlyInternalOn v S) (k : NearlyInternalOn w S) :
    NearlyInternalOn (fun x => Matrix.vecMulVec (v x) (w x)) S :=
  of_entry fun i j => (h.apply i).mul (k.apply j)

variable {A : X → Matrix m m (Col 𝕜)}

@[fun_prop] theorem trace (h : NearlyInternalOn A S) : NearlyInternalOn (fun x => (A x).trace) S :=
  sum fun i _ => h.entry i i

variable [DecidableEq m]

@[fun_prop] theorem det (h : NearlyInternalOn A S) : NearlyInternalOn (fun x => (A x).det) S :=
  (RegularOn.det .id).ni.after h

@[fun_prop] theorem adjugate (h : NearlyInternalOn A S) :
    NearlyInternalOn (fun x => (A x).adjugate) S :=
  (RegularOn.adjugate .id).ni.after h

@[fun_prop] theorem matInv (h : NearlyInternalOn A S) (hn : ∀ x ∈ S, (A x).det ≠ 0) :
    NearlyInternalOn (fun x => (A x)⁻¹) S := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact of_entry fun i j => (h.det.inv hn).mul (h.adjugate.entry i j)

end NearlyInternalOn

/-! ## Jacobians -/

section Jacobian

variable [Scale] {d e k : ℕ}

section Any
variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]

variable (S : Set (AsymptoticVector d)) (f : AsymptoticVector d → Fin e → E) (x : AsymptoticVector d)

theorem jacobianWithin_apply (i j) : jacobianWithin S f x i j =
    dirDerivWithin S (asymptoticUnitVec j) f x i := rfl

theorem jacobianWithin_col (j) : (jacobianWithin S f x).col j =
    dirDerivWithin S (asymptoticUnitVec j) f x := rfl

variable {S f x} {E₀ : ℕ → Type} [Model E E₀]

theorem RegularOn.cjac (h : RegularOn f S) (hs : UniqueDiffOn 𝓡 S) :
    RegularOn (jacobianWithin S f) S :=
  .of_entry fun i j => (h.cd hs (asymptoticUnitVec j)).apply i

theorem RegularAt.cjac (h : RegularAt f x) : RegularAt (jacobianWithin univ f) x :=
  .of_entry fun i j => (h.cd (asymptoticUnitVec j)).apply i

end Any

section Real

variable (S : Set (AsymptoticVector d))
  (f : AsymptoticVector d → AsymptoticVector e) (x : AsymptoticVector d)

theorem jacobianWithin_eq_toMatrix' :
    jacobianWithin S f x = LinearMap.toMatrix' (fderivWithin 𝓡 f S x).toLinearMap := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  rfl

theorem jacobianWithin_mulVec (v : AsymptoticVector d) :
    jacobianWithin S f x *ᵥ v = dirDerivWithin S v f x := by
  rw [jacobianWithin_eq_toMatrix', LinearMap.toMatrix'_mulVec]
  rfl

variable {f S x}

theorem jacobianWithin_comp {g : AsymptoticVector e → AsymptoticVector k}
    (hg : DifferentiableAt 𝓡 g (f x)) (hf : DifferentiableAt 𝓡 f x) :
    jacobianWithin univ (g ∘ f) x = jacobianWithin univ g (f x) * jacobianWithin univ f x := by
  simp only [jacobianWithin_eq_toMatrix', fderivWithin_univ, fderiv_comp x hg hf]
  exact LinearMap.toMatrix'_comp _ _

theorem jacobianWithin_idWithin (hs : UniqueDiffWithinAt 𝓡 S x) : jacobianWithin S id x = 1 := by
  rw [jacobianWithin_eq_toMatrix', fderivWithin_id hs]
  exact LinearMap.toMatrix'_id

@[simp] theorem jacobianWithin_id (x : AsymptoticVector d) : jacobianWithin univ id x = 1 :=
  jacobianWithin_idWithin uniqueDiffWithinAt_univ

theorem trace_jacobianWithin (S : Set (AsymptoticVector d))
    (f : AsymptoticVector d → AsymptoticVector d) (x : AsymptoticVector d) :
    (jacobianWithin S f x).trace = cdiv S f x :=
  rfl

end Real

section
variable {S : Set (AsymptoticVector d)} {x : AsymptoticVector d}
variable {f : AsymptoticVector d → AsymptoticVector d} {B : ℝ}

theorem inv_jacobianWithin_mulVec_dirDerivWithin (h : (jacobianWithin S f x).det ≠ 0) (v) :
    (jacobianWithin S f x)⁻¹ *ᵥ dirDerivWithin S v f x = v := by
  rw [← jacobianWithin_mulVec, inv_mulVec _ h.isUnit]

theorem dirDerivWithin_inv_jacobianWithin_mulVec (h : (jacobianWithin S f x).det ≠ 0) (v) :
    dirDerivWithin S ((jacobianWithin S f x)⁻¹ *ᵥ v) f x = v := by
  rw [← jacobianWithin_mulVec, mulVec_inv _ h.isUnit]

theorem norm_le_mul_norm_dirDerivWithin (h : (jacobianWithin S f x).det ≠ 0)
    (hi : ‖(jacobianWithin S f x)⁻¹‖ ≤ B) (v) :
    ‖v‖ ≤ B * ‖dirDerivWithin S v f x‖ := by
  nth_rw 1 [← inv_jacobianWithin_mulVec_dirDerivWithin h v]
  exact norm_mulVec_le_of_le hi le_rfl

end

section Any

open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E] {S : Set (AsymptoticVector d)}
variable {f g : AsymptoticVector d → Fin e → E} {x : AsymptoticVector d}

theorem jacobianWithin_of_mem_nhds (h : S ∈ 𝓝 x) :
    jacobianWithin S f x = jacobianWithin univ f x := by
  ext
  simp only [jacobianWithin_apply, dirDerivWithin, fderivWithin_of_mem_nhds h, fderivWithin_univ]

theorem jacobianWithin_congr (h : f =ᶠ[𝓝 x] g) :
    jacobianWithin univ f x = jacobianWithin univ g x := by
  ext
  simp only [jacobianWithin_apply, dirDerivWithin, fderivWithin_univ, h.fderiv_eq]

theorem RegularOn.jacobianWithin_univ {E₀ : ℕ → Type} [Model E E₀]
    (h : RegularOn f S) (hs : IsOpen S) : RegularOn (AsymptoticField.jacobianWithin univ f) S :=
  (h.cjac hs.uniqueDiffOn).congr fun _ hx => (jacobianWithin_of_mem_nhds (hs.mem_nhds hx)).symm

theorem jacobianWithin_add (hf : DifferentiableAt 𝓡 f x) (hg : DifferentiableAt 𝓡 g x) :
    jacobianWithin univ (f + g) x = jacobianWithin univ f x + jacobianWithin univ g x := by
  ext
  simp only [jacobianWithin_apply, dirDerivWithin,
    fderivWithin_univ, Matrix.add_apply, fderiv_add hf hg]
  rfl

theorem jacobianWithin_sub (hf : DifferentiableAt 𝓡 f x) (hg : DifferentiableAt 𝓡 g x) :
    jacobianWithin univ (f - g) x = jacobianWithin univ f x - jacobianWithin univ g x := by
  ext
  simp only [jacobianWithin_apply, dirDerivWithin,
    fderivWithin_univ, Matrix.sub_apply, fderiv_sub hf hg]
  rfl

theorem jacobianWithin_row (hf : DifferentiableAt 𝓡 f x) (i) :
    (jacobianWithin univ f x).row i = cgrad univ (fun y => f y i) x := by
  ext j
  simp only [Matrix.row, jacobianWithin_apply, cgrad,
    dirDerivWithin, fderivWithin_univ, fderiv_apply hf]
  rfl

end Any

end Jacobian

/-! ### Determinants of volume-preserving compositions -/

variable [Scale] {d : ℕ} {f g : AsymptoticVector d → AsymptoticVector d} {x : AsymptoticVector d}

theorem bijective_fderiv_of_det (h : (jacobianWithin univ f x).det ≠ 0) :
    Function.Bijective (fderiv 𝓡 f x) := by
  rw [← fderivWithin_univ]
  exact ⟨Function.LeftInverse.injective (inv_jacobianWithin_mulVec_dirDerivWithin h),
    Function.RightInverse.surjective (dirDerivWithin_inv_jacobianWithin_mulVec h)⟩

theorem differentiableAt_of_det_jacobianWithin_ne_zero (h : (jacobianWithin univ f x).det ≠ 0) :
    DifferentiableAt 𝓡 f x := by
  by_contra nd
  have i := (bijective_fderiv_of_det h).1
  rw [fderiv_zero_of_not_differentiableAt nd] at i
  rw [show f = fun _ => f x from funext fun _ => i rfl] at nd
  exact nd (differentiableAt_const _)

theorem det_jacobianWithin_comp_left (hf : (jacobianWithin univ f (g x)).det = 1)
    (hg : DifferentiableAt 𝓡 g x) :
    (jacobianWithin univ (f ∘ g) x).det = (jacobianWithin univ g x).det := by
  rw [jacobianWithin_comp (differentiableAt_of_det_jacobianWithin_ne_zero (hf.symm ▸ one_ne_zero)) hg,
    Matrix.det_mul, hf, one_mul]

theorem det_jacobianWithin_comp_right (hf : DifferentiableAt 𝓡 f (g x))
    (hg : (jacobianWithin univ g x).det = 1) :
    (jacobianWithin univ (f ∘ g) x).det = (jacobianWithin univ f (g x)).det := by
  rw [jacobianWithin_comp hf (differentiableAt_of_det_jacobianWithin_ne_zero (hg.symm ▸ one_ne_zero)),
    Matrix.det_mul, hg, mul_one]

theorem det_jacobianWithin_comp_one (hf : (jacobianWithin univ f (g x)).det = 1)
    (hg : (jacobianWithin univ g x).det = 1) :
    (jacobianWithin univ (f ∘ g) x).det = 1 :=
  (det_jacobianWithin_comp_left hf
    (differentiableAt_of_det_jacobianWithin_ne_zero (hg.symm ▸ one_ne_zero))).trans hg

end AsymptoticField

end

end OAI.Analysis
