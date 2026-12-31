module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxial

/-!
# The two bundle ranks in the exterior elliptic problems

For a number of arguments on tensors in four-dimensional coordinates, the
covector and symmetric-covariant-tensor problems can be treated together.
This file defines the pointwise fibers, with some algebra of pullbacks,
and common invariance predicates for fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- The tensor ranks used in the elliptic inversions. -/
inductive Rank
  | v
  | m

namespace Rank

/-- Coefficient space in coordinates (ambient: no symmetry requirement here).
`.v` gives vectors (used as covectors); `.m` matrices. -/
abbrev Ten (k : Rank) (𝕜 : Type*) : Type _ :=
  Rank.rec (motive := fun _ => Type _) (Fin 4 → 𝕜) (Matrix (Fin 4) (Fin 4) 𝕜) k

variable {𝕜 : Type*}

section Banach
variable [NormedAddCommGroup 𝕜]

instance (k : Rank) : NormedAddCommGroup (Ten k 𝕜) :=
  Rank.rec (motive := fun k => NormedAddCommGroup (Ten k 𝕜)) inferInstance inferInstance k

variable {K : Type*} [NontriviallyNormedField K] [NormedSpace K 𝕜]

instance (k : Rank) : NormedSpace K (Ten k 𝕜) :=
  Rank.rec (motive := fun k => NormedSpace K (Ten k 𝕜)) inferInstance inferInstance k

instance [FiniteDimensional K 𝕜] (k : Rank) : FiniteDimensional K (Ten k 𝕜) := by
  cases k <;> infer_instance

end Banach

abbrev R (k : Rank) := Ten k ℝ
abbrev C (k : Rank) := Ten k ℂ

local notation "ι" => Fin 4
local notation "M" => Matrix ι ι

variable (k : Rank) [RCLike 𝕜]

def pull (J : M 𝕜) : k.Ten 𝕜 → k.Ten 𝕜 :=
  Rank.rec (motive := fun k => Ten k 𝕜 → Ten k 𝕜)
    (fun t => Jᵀ *ᵥ t)
    (fun t => Jᵀ * t * J) k

lemma pull_v (J : M 𝕜) (t : ι → 𝕜) : v.pull J t = Jᵀ *ᵥ t := rfl

lemma pull_m (J : M 𝕜) (t : M 𝕜) : m.pull J t = Jᵀ * t * J := rfl

@[simp] lemma pull_one (t : k.Ten 𝕜) : k.pull 1 t = t := by
  cases k
  · rw [pull_v, Matrix.transpose_one, Matrix.one_mulVec]
  · rw [pull_m, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

lemma pull_mul (J J' : M 𝕜) (t : k.Ten 𝕜) :
    k.pull (J * J') t = k.pull J' (k.pull J t) := by
  cases k
  · rw [pull_v, pull_v, pull_v, Matrix.transpose_mul, Matrix.mulVec_mulVec]
  · rw [pull_m, pull_m, pull_m, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

lemma pull_add (J : M 𝕜) (s t : k.Ten 𝕜) :
    k.pull J (s + t) = k.pull J s + k.pull J t := by
  cases k
  · exact Matrix.mulVec_add ..
  · rw [pull_m, Matrix.mul_add, Matrix.add_mul]; rfl

lemma pull_smul (J : M 𝕜) (c : 𝕜) (t : k.Ten 𝕜) : k.pull J (c • t) = c • k.pull J t := by
  cases k
  · exact Matrix.mulVec_smul ..
  · rw [pull_m, Matrix.mul_smul, Matrix.smul_mul]; rfl

def pullL (J : M 𝕜) : k.Ten 𝕜 →ₗ[𝕜] k.Ten 𝕜 where
  toFun := k.pull J
  map_add' := k.pull_add J
  map_smul' := k.pull_smul J

@[simp] lemma pull_zero (J : M 𝕜) : k.pull J 0 = 0 := map_zero (k.pullL J)

lemma pull_neg (J : M 𝕜) (t : k.Ten 𝕜) : k.pull J (-t) = -k.pull J t :=
  map_neg (k.pullL J) _

lemma pull_sub (J : M 𝕜) (s t : k.Ten 𝕜) : k.pull J (s - t) = k.pull J s - k.pull J t :=
  map_sub (k.pullL J) _ _

instance : IsScalarTower ℝ 𝕜 (k.Ten 𝕜) := by cases k <;> infer_instance

lemma pull_smul_real (J : M 𝕜) (c : ℝ) (t : k.Ten 𝕜) : k.pull J (c • t) = c • k.pull J t :=
  (k.pullL J).map_smul_of_tower _ _

lemma inv_pull_pull {J : M 𝕜} (h : J.det ≠ 0) (t : k.Ten 𝕜) :
    k.pull J⁻¹ (k.pull J t) = t := by
  rw [← pull_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), pull_one]

lemma pull_inv_pull {J : M 𝕜} (h : J.det ≠ 0) (t : k.Ten 𝕜) :
    k.pull J (k.pull J⁻¹ t) = t := by
  rw [← pull_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), pull_one]

lemma pull_injective {J : M 𝕜} (h : J.det ≠ 0) : Function.Injective (k.pull J) :=
  Function.LeftInverse.injective (k.inv_pull_pull h)

section

variable {n : ℕ∞ω} {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma cd_mat {A : E → M 𝕜} :
    ContDiff 𝕜 n A ↔ ∀ i j, ContDiff 𝕜 n (fun x => A x i j) :=
  (contDiff_pi (Φ := fun x i j => A x i j)).trans
    (forall_congr' fun _ => contDiff_pi)

private lemma cd {J : E → M 𝕜} {t : E → k.Ten 𝕜}
    (hJ : ContDiff 𝕜 n J) (ht : ContDiff 𝕜 n t) :
    ContDiff 𝕜 n (fun x => k.pull (J x) (t x)) := by
  have h := cd_mat.mp hJ
  cases k
  · have f := contDiff_pi.mp ht
    refine contDiff_pi.mpr fun i => ContDiff.sum (s := Finset.univ) fun j _ => (h j i).mul (f j)
  · have f := cd_mat.mp ht
    refine cd_mat.mpr fun i j => ContDiff.sum (s := Finset.univ) fun l _ =>
      (ContDiff.sum (s := Finset.univ) fun r _ => (h r i).mul (f r l)).mul (h l j)

lemma contDiff_pull :
    ContDiff 𝕜 n (Function.uncurry (k.pull (𝕜 := 𝕜))) :=
  k.cd contDiff_fst contDiff_snd

end

lemma contDiffAt_pull {n : ℕ∞ω} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {J : E → M 𝕜} {t : E → k.Ten 𝕜}
    (hJ : ContDiffAt ℝ n J x) (ht : ContDiffAt ℝ n t x) :
    ContDiffAt ℝ n (fun y => k.pull (J y) (t y)) x :=
  (k.contDiff_pull.restrict_scalars ℝ).contDiffAt.comp x (hJ.prodMk ht)

/-- Symmetric fibers. -/
def Symm : k.Ten 𝕜 → Prop :=
  Rank.rec (motive := fun k => Ten k 𝕜 → Prop) (fun _ => True) Matrix.IsSymm k

lemma symm_zero : k.Symm (0 : k.Ten 𝕜) := by
  cases k
  · exact True.intro
  · exact Matrix.isSymm_zero

section
variable {k} {s t : k.Ten 𝕜}

lemma Symm.add (hs : k.Symm s) (ht : k.Symm t) : k.Symm (s + t) := by
  cases k
  · exact True.intro
  · exact Matrix.IsSymm.add hs ht

lemma Symm.smul (ht : k.Symm t) (c : 𝕜) : k.Symm (c • t) := by
  cases k
  · exact True.intro
  · exact Matrix.IsSymm.smul ht c

lemma Symm.smul_real (ht : k.Symm t) (c : ℝ) : k.Symm (c • t) := by
  cases k
  · exact True.intro
  · exact Matrix.IsSymm.smul ht c

lemma Symm.pull (ht : k.Symm t) (J : M 𝕜) : k.Symm (k.pull J t) := by
  cases k
  · exact True.intro
  · change (Jᵀ * t * J)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, ht,
      Matrix.transpose_transpose, ← Matrix.mul_assoc]; rfl

lemma Symm.neg (ht : k.Symm t) : k.Symm (-t) := by
  rw [← neg_one_smul 𝕜]
  exact ht.smul _

lemma Symm.sub (hs : k.Symm s) (ht : k.Symm t) : k.Symm (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg

end

def symSub (𝕜 : Type*) [RCLike 𝕜] : Submodule 𝕜 (k.Ten 𝕜) where
  carrier := Set.ofPred k.Symm
  zero_mem' := k.symm_zero
  add_mem' hs ht := hs.add ht
  smul_mem' c _ ht := ht.smul c

lemma isClosed_symm : IsClosed {t : k.Ten 𝕜 | k.Symm t} :=
  (k.symSub 𝕜).closed_of_finiteDimensional

/-! ### Coefficient changes -/

def map {A B : Type*} (f : A → B) : k.Ten A → k.Ten B :=
  Rank.rec (motive := fun k => Ten k A → Ten k B)
    (fun t i => f (t i)) (fun t => t.map f) k

variable {𝕜' : Type*} [RCLike 𝕜']

omit [RCLike 𝕜] [RCLike 𝕜'] in
lemma map_symm (f : 𝕜 → 𝕜') (t : k.Ten 𝕜) (ht : k.Symm t) :
    k.Symm (k.map f t) := by
  cases k
  · exact True.intro
  · exact Matrix.IsSymm.map ht f

lemma map_pull (f : 𝕜 →+* 𝕜') (J : M 𝕜) (t : k.Ten 𝕜) :
    k.map f (k.pull J t) = k.pull (J.map f) (k.map f t) := by
  cases k
  · funext i
    exact f.map_mulVec Jᵀ t i
  · change (Jᵀ * t * J).map f = _
    rw [Matrix.map_mul, Matrix.map_mul]; rfl

def mapL (f : 𝕜 →ₗ[ℝ] 𝕜') : k.Ten 𝕜 →ₗ[ℝ] k.Ten 𝕜' where
  toFun := k.map f
  map_add' s t := by
    cases k
    · funext i; exact f.map_add (s i) (t i)
    · exact Matrix.ext fun i j => f.map_add (s i j) (t i j)
  map_smul' c t := by
    cases k
    · funext i; exact f.map_smul c (t i)
    · exact Matrix.ext fun i j => f.map_smul c (t i j)

/-- Real tensors as complex tensors. -/
def cast : k.R →L[ℝ] k.C :=
  (k.mapL Complex.ofRealCLM.toLinearMap).toContinuousLinearMap

def re : k.C →L[ℝ] k.R :=
  (k.mapL Complex.reCLM.toLinearMap).toContinuousLinearMap

@[simp] lemma re_cast (t : k.R) : k.re (k.cast t) = t := by cases k <;> rfl

lemma cast_injective : Function.Injective k.cast :=
  Function.LeftInverse.injective (k.re_cast)

lemma cast_pull (J : M ℝ) (t : k.R) :
    k.cast (k.pull J t) = k.pull (J.map Complex.ofReal) (k.cast t) :=
  k.map_pull Complex.ofRealHom ..

lemma cast_symm (t : k.R) (ht : k.Symm t) : k.Symm (k.cast t) :=
  k.map_symm Complex.ofReal t ht

/-! ### Symmetries -/

open Ax

structure Both (f : V 4 → k.R) (p : V 4) : Prop where
  time : StationaryAt f p
  axial (z : ℝ) : k.pull (rotM z) (f (rot z p)) = f p
  reverse : k.pull revM (f (rev p)) = f p

variable {k} {p : V 4} {f g : V 4 → k.R}

lemma both_zero (k : Rank) (p : V 4) : k.Both 0 p :=
  ⟨fun _ => rfl, fun _ => k.pull_zero _, k.pull_zero _⟩

lemma Both.add (hf : k.Both f p) (hg : k.Both g p) : k.Both (f + g) p where
  time t := congrArg₂ (· + ·) (hf.time t) (hg.time t)
  axial z := (k.pull_add _ _ _).trans (congrArg₂ (· + ·) (hf.axial z) (hg.axial z))
  reverse := (k.pull_add _ _ _).trans (congrArg₂ (· + ·) hf.reverse hg.reverse)

lemma Both.smul (hf : k.Both f p) (c : ℝ) : k.Both (c • f) p where
  time t := congrArg (c • ·) (hf.time t)
  axial z := (k.pull_smul _ _ _).trans (congrArg (c • ·) (hf.axial z))
  reverse := (k.pull_smul _ _ _).trans (congrArg (c • ·) hf.reverse)

lemma Both.neg (hf : k.Both f p) : k.Both (-f) p := by
  rw [← neg_one_smul ℝ]; exact hf.smul _

lemma Both.sub (hf : k.Both f p) (hg : k.Both g p) : k.Both (f - g) p := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma both_iff : k.Both f p ↔
    StationaryAt f p ∧ (∀ z, f (rot z p) = k.pull (rotM z)ᵀ (f p)) ∧
    f (rev p) = k.pull revM (f p) := by
  constructor
  · intro h
    refine ⟨h.time, fun z => ?_, ?_⟩
    · conv_rhs => rw [← h.axial z]
      rw [← pull_mul, transpose_rotM, ← rotM_add, add_neg_cancel, rotM_zero, pull_one]
    · conv_rhs => rw [← h.reverse]
      rw [← pull_mul, revM_mul_self, pull_one]
  · rintro ⟨ht, ha, hr⟩
    refine ⟨ht, fun z => ?_, ?_⟩
    · rw [ha, ← pull_mul, transpose_rotM, ← rotM_add, neg_add_cancel, rotM_zero, pull_one]
    · rw [hr, ← pull_mul, revM_mul_self, pull_one]

lemma both_m {g : V 4 → Mat 4 4} :
    m.Both g p ↔ ToricAt g p ∧ ReversibleAt g p := by
  rw [both_iff]
  simp only [pull_m, Matrix.transpose_transpose, transpose_revM]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.time, h.1.axial, h.2⟩⟩

lemma both_v {g : V 4 → V 4} :
    v.Both g p ↔ StationaryAt g p ∧ (∀ z, g (rot z p) = rotM z *ᵥ g p) ∧
    g (rev p) = revM *ᵥ g p := by
  rw [both_iff]
  simp only [pull_v, Matrix.transpose_transpose, transpose_revM]

end Rank

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
