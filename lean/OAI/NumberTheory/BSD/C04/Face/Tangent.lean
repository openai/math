module

public import OAI.NumberTheory.BSD.C04.Face.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Bases of the tangent space of a face

`F.IsTangent T` asserts that the rows of `T` are a basis of the orthogonal
complement of the columns of the walls in `F`. Equivalently `T` is the
quotient map by the normal space, in some coordinates. We use the latter
as the key property. We work over any field of characteristic zero.

All index types here are understood to be finite.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.Face

open Matrix

variable {ι κ σ K L R : Type*} [Zero R] [LE R]

section MatrixFacts
variable [Field K] [Field L]

lemma exists_section [Fintype ι] [Fintype κ] [DecidableEq κ] {T : Matrix κ ι K}
    (h : LinearIndependent K T.row) : ∃ S : Matrix ι κ K, T * S = 1 := by
  classical
  have inj : Function.Injective Tᵀ.toLin' := mulVec_injective_iff.mpr h
  obtain ⟨f,hf⟩ := Tᵀ.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have hm : toLin'.symm f * Tᵀ = 1 := by
    apply toLin'.injective
    rwa [toLin'_mul, LinearEquiv.apply_symm_apply, toLin'_one]
  exact ⟨(toLin'.symm f)ᵀ, by simpa using congrArg Matrix.transpose hm⟩

lemma row_indep_of_section [Fintype ι] [Fintype κ] [DecidableEq κ] {T : Matrix κ ι K}
    {S : Matrix ι κ K} (h : T * S = 1) : LinearIndependent K T.row :=
  vecMul_injective_iff.mp <| Function.LeftInverse.injective
    (g := fun x => x ᵥ* S) (fun _ => by beta_reduce; rw [vecMul_vecMul, h, vecMul_one])

lemma row_indep_iff [Fintype ι] [Finite κ] {T : Matrix κ ι K} :
    LinearIndependent K T.row ↔ Function.Surjective T.mulVec := by
  classical
  let := Fintype.ofFinite κ
  constructor
  · intro h
    obtain ⟨S,hS⟩ := exists_section h
    exact fun x => ⟨S *ᵥ x, by rw [mulVec_mulVec, hS, one_mulVec]⟩
  · intro h
    obtain ⟨f,hf⟩ := T.toLin'.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr h)
    refine row_indep_of_section (S := toLin'.symm f) (toLin'.injective ?_)
    rwa [toLin'_mul, LinearEquiv.apply_symm_apply, toLin'_one]

lemma row_indep_map [Finite ι] [Finite κ] {T : Matrix κ ι K}
    (h : LinearIndependent K T.row) (f : K →+* L) :
    LinearIndependent L (T.map f).row := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  obtain ⟨S,hS⟩ := exists_section h
  refine row_indep_of_section (S := S.map f) ?_
  rw [← Matrix.map_mul, hS, Matrix.map_one _ (map_zero _) (map_one _)]

lemma mulVec_map_col [Fintype ι] (T : Matrix κ ι K) (f : K →+* L) (c : Col ι) :
    T.map f *ᵥ c.vec L = f ∘ (T *ᵥ c.vec K) := by
  have h : f ∘ c.vec K = c.vec L := funext fun _ => map_intCast f _
  ext
  rw [Function.comp_apply, f.map_mulVec, h]
end MatrixFacts

section Normal

/-- Matrix of normals, as rows. -/
def normals (F : Face ι R) (K : Type*) [IntCast K] : Matrix F.support ι K :=
  .of fun w => w.val.col.vec K

variable [Field K] [Field L]

lemma normals_map (F : Face ι R) (f : K →+* L) :
    (F.normals K).map f = F.normals L := Matrix.ext fun _ _ => map_intCast f _

/-- Span of the normals in coefficients `K`. -/
def normal (F : Face ι R) (K : Type*) [Field K] : Submodule K (ι → K) :=
  Submodule.span K ((fun w => w.col.vec K) '' (F.support : Set (Wall ι)))

@[simp] lemma normal_rat (F : Face ι R) : F.normal ℚ = F.span := rfl

lemma normal_eq (F : Face ι R) :
    F.normal K = Submodule.span K (Set.range (F.normals K).row) := by
  rw [normal, Set.image_eq_range]
  rfl

lemma normal_mono {F G : Face ι R} (h : F.support ⊆ G.support) :
    F.normal K ≤ G.normal K :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h))

lemma normal_le {F : Face ι R} {S : Submodule K (ι → K)} :
    F.normal K ≤ S ↔ ∀ w ∈ F.support, w.col.vec K ∈ S := by
  rw [normal, Submodule.span_le, Set.image_subset_iff]
  rfl

lemma mem_normal {F : Face ι R} {w} (hw : w ∈ F.support) : w.col.vec K ∈ F.normal K :=
  normal_le.mp le_rfl w hw

variable [Finite ι] [CharZero K]

lemma normals_indep (F : Face ι R) (K : Type*) [Field K] [CharZero K] :
    LinearIndependent K (F.normals K).row := by
  rw [← normals_map F (Rat.castHom K)]
  exact row_indep_map F.indep _

lemma finrank_normal (F : Face ι R) :
    Module.finrank K (F.normal K) = F.support.card := by
  rw [normal_eq, finrank_span_eq_card (F.normals_indep K), Fintype.card_coe]

end Normal

/-- `T` has rows a basis of the tangent space. -/
structure IsTangent [Field K] (F : Face ι R) (T : Matrix κ ι K) : Prop where
  indep : LinearIndependent K T.row
  orth [Fintype ι] : ∀ w ∈ F.support, T *ᵥ w.col.vec K = 0
  card : Nat.card κ = F.dim

lemma isTangent_iff [Field K] [f : Fintype ι] (F : Face ι R) (T : Matrix κ ι K) :
    F.IsTangent T ↔ LinearIndependent K T.row ∧
      (∀ w ∈ F.support, T *ᵥ w.col.vec K = 0) ∧ Nat.card κ = F.dim :=
  ⟨fun h => ⟨h.indep, h.orth, h.card⟩, fun h => ⟨h.1, by
    intro f'
    obtain rfl : f' = f := Subsingleton.elim ..
    exact h.2.1, h.2.2⟩⟩


lemma exists_isTangent [Finite ι] [Finite κ] (F : Face ι R) (K : Type*) [Field K] [CharZero K]
    (h : Nat.card κ = F.dim) : ∃ T : Matrix κ ι K, F.IsTangent T := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  have hc : Module.finrank K ((ι → K) ⧸ (F.normal K)) = Module.finrank K (κ → K) := by
    rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, h]
    apply Nat.add_right_cancel (m := F.support.card)
    rw [F.dim_add_card, ← F.finrank_normal (K := K), Submodule.finrank_quotient_add_finrank,
        Module.finrank_pi, Nat.card_eq_fintype_card]
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hc
  obtain ⟨T,hT⟩ := toLin'.surjective (e.toLinearMap.comp (F.normal K).mkQ)
  refine ⟨T, (isTangent_iff ..).mpr ⟨row_indep_iff.mpr ?_, ?_, h⟩⟩
  · change Function.Surjective T.toLin'
    rw [hT]
    exact e.surjective.comp (F.normal K).mkQ_surjective
  · intro w hw
    change T.toLin' _ = 0
    have hw' : (F.normal K).mkQ (w.col.vec K) = 0 :=
      LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact mem_normal hw)
    rw [hT, LinearMap.comp_apply, hw', map_zero]

lemma IsTangent.map [Finite ι] [Finite κ] [Field K] [Field L]
    {F : Face ι R} {T : Matrix κ ι K} (h : F.IsTangent T) (f : K →+* L) :
    F.IsTangent (T.map f) where
  indep := row_indep_map h.indep f
  orth w hw := by
    rw [mulVec_map_col, h.orth w hw]
    exact funext fun _ => map_zero f
  card := h.card

/-- Chosen tangent basis, with rational entries. -/
def tangent [Finite ι] (F : Face ι R) (K : Type*) [Field K] [CharZero K] :
    Matrix (Fin F.dim) ι K :=
  (F.exists_isTangent ℚ (Nat.card_fin _)).choose.map (Rat.castHom K)

lemma tangent_map [Finite ι] [Field K] [CharZero K] [Field L] [CharZero L]
    (F : Face ι R) (f : K →+* L) :
    (F.tangent K).map f = F.tangent L :=
  Matrix.ext fun _ _ => map_ratCast f _

lemma isTangent_tangent [Finite ι] (F : Face ι R) (K : Type*) [Field K] [CharZero K] :
    F.IsTangent (F.tangent K) :=
  (F.exists_isTangent ℚ (Nat.card_fin _)).choose_spec.map _

section Kernel
variable [Fintype ι] [Finite κ] [Field K]
variable {F : Face ι R} {T : Matrix κ ι K}

lemma IsTangent.surjective (h : F.IsTangent T) : Function.Surjective T.mulVec :=
  row_indep_iff.mp h.indep

omit [Fintype ι] [Finite κ] in
lemma IsTangent.injective (h : F.IsTangent T) [Fintype κ] :
    Function.Injective Tᵀ.mulVec :=
  mulVec_injective_iff.mpr h.indep

variable [CharZero K]

lemma IsTangent.ker [DecidableEq ι] (h : F.IsTangent T) :
    LinearMap.ker T.toLin' = F.normal K := by
  let := Fintype.ofFinite κ
  symm
  refine Submodule.eq_of_le_of_finrank_eq (normal_le.mpr h.orth) ?_
  have hc := T.toLin'.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective T.toLin' from h.surjective),
      finrank_top, Module.finrank_pi, Module.finrank_pi,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h.card] at hc
  rw [finrank_normal]
  exact Nat.add_left_cancel (F.dim_add_card.trans hc.symm)

lemma IsTangent.mulVec_eq_zero (h : F.IsTangent T) (v : ι → K) :
    T *ᵥ v = 0 ↔ v ∈ F.normal K := by
  classical
  rw [← h.ker]
  rfl

lemma col_mem_normal (F : Face ι R) (c : Col ι) :
    c.vec K ∈ F.normal K ↔ c.vec ℚ ∈ F.span := by
  rw [← (F.isTangent_tangent K).mulVec_eq_zero,
      ← F.tangent_map (Rat.castHom K), mulVec_map_col,
      ← normal_rat, ← (F.isTangent_tangent ℚ).mulVec_eq_zero]
  simp only [funext_iff, Function.comp_apply, Pi.zero_apply,
    map_eq_zero]

lemma IsTangent.mulVec_ne_zero (h : F.IsTangent T) (c : Col ι) :
    T *ᵥ c.vec K ≠ 0 ↔ F.Transverse c := by
  rw [Ne, h.mulVec_eq_zero, col_mem_normal]; rfl

end Kernel

section Factor
variable [Fintype ι] [Fintype κ] [Field K] [CharZero K]
variable {F G : Face ι R} {T : Matrix κ ι K} {U : Matrix σ ι K}

lemma IsTangent.mul_section [DecidableEq κ] (h : F.IsTangent T)
    (hU : ∀ w ∈ F.support, U *ᵥ w.col.vec K = 0)
    {S : Matrix ι κ K} (hS : T * S = 1) : U * S * T = U := by
  classical
  have hker : LinearMap.ker T.toLin' ≤ LinearMap.ker U.toLin' :=
    h.ker.trans_le (normal_le.mpr hU)
  apply toLin'.injective
  apply LinearMap.ext
  intro x
  change _ *ᵥ x = _ *ᵥ x
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub]
  apply hker
  change T *ᵥ _ = 0
  rw [mulVec_sub, mulVec_mulVec, hS, one_mulVec, sub_self]

lemma IsTangent.factor_orth (h : F.IsTangent T)
    (hU : ∀ w ∈ F.support, U *ᵥ w.col.vec K = 0) :
    ∃ V : Matrix σ κ K, V * T = U := by
  classical
  obtain ⟨S,hS⟩ := exists_section h.indep
  exact ⟨_, h.mul_section hU hS⟩

lemma IsTangent.factor_mono [Finite σ] (h : F.IsTangent T) (h' : G.IsTangent U)
    (hFG : F.support ⊆ G.support) :
    ∃ V : Matrix σ κ K, LinearIndependent K V.row ∧ V * T = U := by
  obtain ⟨V,rfl⟩ := h.factor_orth (U := U) (fun w hw => h'.orth w (hFG hw))
  refine ⟨V, row_indep_iff.mpr (fun y => ?_), rfl⟩
  obtain ⟨x,rfl⟩ := h'.surjective y
  exact ⟨T *ᵥ x, mulVec_mulVec ..⟩

lemma IsTangent.factor [Finite σ] (h : F.IsTangent T) (h' : F.IsTangent U) :
    ∃ V : Matrix σ κ K, LinearIndependent K V.row ∧ V * T = U :=
  h.factor_mono h' (Finset.Subset.refl _)

lemma IsTangent.exists_mulVec_transpose_of_orth (h : F.IsTangent T) {v : ι → K}
    (hv : ∀ w ∈ F.support, v ⬝ᵥ w.col.vec K = 0) :
    ∃ y, Tᵀ *ᵥ y = v := by
  let U : Matrix Unit ι K := .of fun _ => v
  obtain ⟨V,hV⟩ := h.factor_orth (U := U) (fun w hw => funext fun _ => hv w hw)
  refine ⟨V (), ?_⟩
  rw [Matrix.mulVec_transpose]
  exact congrArg (fun A : Matrix Unit ι K => A ()) hV

omit [CharZero K] in
lemma IsTangent.dot_mulVec_transpose (h : F.IsTangent T) (y : κ → K)
    {w} (hw : w ∈ F.support) :
    (Tᵀ *ᵥ y) ⬝ᵥ w.col.vec K = 0 := by
  rw [Matrix.mulVec_transpose, ← dotProduct_mulVec, h.orth w hw, dotProduct_zero]

end Factor


section
variable [Field K] {T : Matrix κ ι K}

lemma IsTangent.congr {F G : Face ι R} (h : F.IsTangent T)
    (hs : F.support = G.support) : G.IsTangent T where
  indep := h.indep
  orth w hw := h.orth w (hs.symm ▸ hw)
  card := h.card.trans (by unfold dim; rw [hs])

lemma IsTangent.reindex {F : Face ι R} (h : F.IsTangent T) (e : κ ≃ σ) :
    F.IsTangent (Matrix.reindex e (Equiv.refl _) T) where
  indep := h.indep.comp _ e.symm.injective
  orth w hw := funext fun i => congrFun (h.orth w hw) (e.symm i)
  card := (Nat.card_congr e).symm.trans h.card

lemma IsTangent.mul [Fintype κ] [Finite ι] [Finite σ]
    {F : Face ι R} (h : F.IsTangent T)
    {U : Matrix σ κ K} (hU : LinearIndependent K U.row) (hc : Nat.card σ = Nat.card κ) :
    F.IsTangent (U * T) where
  indep := by
    let := Fintype.ofFinite ι
    rw [row_indep_iff] at hU ⊢
    have he : (U * T).mulVec = U.mulVec ∘ T.mulVec := funext fun _ => (mulVec_mulVec ..).symm
    rw [he]
    exact hU.comp h.surjective
  orth w hw := by rw [← mulVec_mulVec, h.orth w hw, mulVec_zero]
  card := hc.trans h.card
end


end OAI.NumberTheory.BSD.Face

namespace OAI.NumberTheory.BSD.Face

open Matrix

variable {ι R : Type*} [Zero R] [PartialOrder R]

lemma isTangent_bot [Finite ι] [DecidableEq ι] (K : Type*) [Field K] :
    (⊥ : Face ι R).IsTangent (1 : Matrix ι ι K) where
  indep := by
    let := Fintype.ofFinite ι
    exact row_indep_of_section (Matrix.mul_one _)
  orth := by simp
  card := dim_bot.symm

end OAI.NumberTheory.BSD.Face
