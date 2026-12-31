module

public import OAI.AlgebraicGeometry.Langlands.TateEval

/-!
# Renaming and splitting variables
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.TateAlg

variable {σ τ υ K : Type*} [NormedField K] [IsUltrametricDist K]

lemma algHom_ext_X {B : Type*} [NormedCommRing B] [Algebra K B]
    {f g : TateAlg σ K →ₐ[K] B} (hf : Continuous f) (hg : Continuous g)
    (hX : ∀ i, f (X i) = g (X i)) : f = g :=
  algHom_ext hf hg (by simp) hX

lemma surjective_algebraMap [IsEmpty σ] : Function.Surjective (algebraMap K (TateAlg σ K)) := by
  classical
  intro f
  use coeff 0 f
  ext d
  have : d = 0 := Finsupp.ext fun i => isEmptyElim i
  simp [this, coeff_algebraMap]

variable (K) [CompleteSpace K]

section Rename

variable [Finite σ]

def rename (f : σ → τ) : TateAlg σ K →ₐ[K] TateAlg τ K :=
  eval K (X ∘ f) (fun _ => powerBounded_X _)

@[simp] lemma rename_X (f : σ → τ) (i : σ) : rename K f (X i) = X (f i) := eval_X ..

lemma norm_rename_le (f : σ → τ) (x : TateAlg σ K) : ‖rename K f x‖ ≤ ‖x‖ :=
  norm_eval_le _ _ _ (by simp) _

@[fun_prop] lemma continuous_rename (f : σ → τ) : Continuous (rename K f) :=
  continuous_eval ..

variable [Finite τ]

/-- Rename variables along equivalence. -/
def renameEquiv (e : σ ≃ τ) : TateAlg σ K ≃ₐ[K] TateAlg τ K :=
  .ofAlgHom (rename K e) (rename K e.symm)
    (algHom_ext_X ((continuous_rename ..).comp (continuous_rename ..)) continuous_id (by simp))
    (algHom_ext_X ((continuous_rename ..).comp (continuous_rename ..)) continuous_id (by simp))

lemma renameEquiv_apply (e : σ ≃ τ) (x) : renameEquiv K e x = rename K e x := rfl
lemma renameEquiv_symm (e : σ ≃ τ) : (renameEquiv K e).symm = renameEquiv K e.symm := rfl

@[simp] lemma norm_renameEquiv (e : σ ≃ τ) (x) : ‖renameEquiv K e x‖ = ‖x‖ := by
  refine le_antisymm (norm_rename_le ..) ?_
  nth_rw 1 [← (renameEquiv K e).symm_apply_apply x]
  exact norm_rename_le ..

end Rename

section Split

variable (e : σ ≃ τ ⊕ υ)

def splitVar : τ ⊕ υ → TateAlg υ (TateAlg τ K) :=
  Sum.elim (algebraMap (TateAlg τ K) _ ∘ X) X

omit [CompleteSpace K] in
@[simp] lemma norm_splitVar (i : τ ⊕ υ) : ‖splitVar K i‖ = 1 := by
  cases i <;> simp [splitVar]

def splitHom [Finite σ] : TateAlg σ K →ₐ[K] TateAlg υ (TateAlg τ K) :=
  eval K (splitVar K ∘ e) (fun _ => .of_norm_le_one (norm_splitVar K _).le)

def unsplitHom [Finite τ] [Finite υ] :
    TateAlg υ (TateAlg τ K) →ₐ[K] TateAlg σ K :=
  aeval (rename K (e.symm ∘ Sum.inl)) (X ∘ e.symm ∘ Sum.inr)
    ⟨1, by simpa using norm_rename_le K _⟩ (fun _ => powerBounded_X _)

lemma splitHom_X [Finite σ] (i : σ) : splitHom K e (X i) = splitVar K (e i) :=
  eval_X ..

lemma unsplitHom_algebraMap [Finite τ] [Finite υ] (a : TateAlg τ K) :
    unsplitHom K e (algebraMap (TateAlg τ K) _ a) = rename K (e.symm ∘ Sum.inl) a :=
  aeval_algebraMap ..

lemma unsplitHom_X [Finite τ] [Finite υ] (i : υ) :
    unsplitHom K e (X i) = X (e.symm (.inr i)) :=
  aeval_X ..

lemma unsplitHom_splitVar [Finite τ] [Finite υ] (i : τ ⊕ υ) :
    unsplitHom K e (splitVar K i) = X (e.symm i) := by
  cases i
  · simp [splitVar, unsplitHom_algebraMap]
  · exact unsplitHom_X ..

@[fun_prop] lemma continuous_splitHom [Finite σ] : Continuous (splitHom K e) :=
  continuous_eval ..

@[fun_prop] lemma continuous_unsplitHom [Finite τ] [Finite υ] : Continuous (unsplitHom K e) :=
  continuous_aeval ..

variable [Finite σ] [Finite τ] [Finite υ]

/-- Split variables into inner and outer sets. -/
def split : TateAlg σ K ≃ₐ[K] TateAlg υ (TateAlg τ K) :=
  .ofAlgHom (splitHom K e) (unsplitHom K e)
    (by
      refine algHom_ext ((continuous_splitHom K e).comp (continuous_unsplitHom K e))
        continuous_id ?_ ?_
      · have h : (splitHom K e).comp (rename K (e.symm ∘ Sum.inl)) =
            IsScalarTower.toAlgHom K (TateAlg τ K) _ := by
          refine algHom_ext_X
            ((continuous_splitHom K e).comp (continuous_rename K (e.symm ∘ Sum.inl)))
            (continuous_algebraMap ..) ?_
          simp [splitHom_X, splitVar]
        intro a
        rw [AlgHom.comp_apply, unsplitHom_algebraMap]
        exact DFunLike.congr_fun h a
      · simp [unsplitHom_X, splitHom_X, splitVar])
    (by
      refine algHom_ext_X ((continuous_unsplitHom K e).comp (continuous_splitHom K e))
        continuous_id ?_
      simp [splitHom_X, unsplitHom_splitVar])

lemma split_X (i : σ) : split K e (X i) = splitVar K (e i) := splitHom_X ..

lemma split_apply (x) : split K e x = splitHom K e x := rfl
lemma split_symm_apply (x) : (split K e).symm x = unsplitHom K e x := rfl

@[simp] lemma norm_split (x) : ‖split K e x‖ = ‖x‖ := by
  apply le_antisymm
  · exact norm_eval_le K _ _ (by simp) x
  · nth_rw 1 [← (split K e).symm_apply_apply x]
    rw [split_symm_apply]
    unfold unsplitHom
    refine (norm_aeval_bound _ _ _ _ 1 zero_le_one ?_ (by simp) _).trans (one_mul _).le
    simpa using norm_rename_le K _

@[simp] lemma norm_split_symm (x) : ‖(split K e).symm x‖ = ‖x‖ := by
  rw [← norm_split K e, AlgEquiv.apply_symm_apply]

end Split

end OAI.AlgebraicGeometry.Langlands.TateAlg
