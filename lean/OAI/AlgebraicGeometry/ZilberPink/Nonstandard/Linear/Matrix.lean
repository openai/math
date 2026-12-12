module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Vector

/-!
# Internal and external matrices
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open OAI.NumberTheory.Transcendence.Groups Matrix Function

lemma nonempty_matrix {K I J : Type} [Nonempty K] : Nonempty (Matrix I J K) :=
  ⟨.of fun _ _ => Classical.ofNonempty⟩

attribute [local instance] nonempty_matrix

@[linStar]
lemma asMat_apply [M : World] (K I J : Type) [Nonempty K] [FrameIx I] [FrameIx J]
    (X : iMat K I J) (a : I) (b : J) :
    asMat K I J X a b = ☆(X ⬡(toIx I a) ⬡(toIx J b)) := rfl

variable (K : Type)

section
variable [Nonempty K]

lemma asMat_injective : ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J],
    Injective (asMat K I J) := by
  eventually M =>
  intro I J _ _ X Y h
  have h' : ∀ (a : (ixOf I).E) (b : (ixOf J).E), ☆(X a b) = ☆(Y a b) := by
    intro a b
    obtain ⟨a,rfl⟩ := (toIx I).surjective a
    obtain ⟨b,rfl⟩ := (toIx J).surjective b
    exact congrArg (fun z : Matrix I J (★ K) => z a b) h
  transfer [h']
  exact Matrix.ext h'

lemma asMat_eq : ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J]
    (X Y : iMat K I J), asMat K I J X = asMat K I J Y ↔ X = Y := by
  eventually M =>
  intro I J _ _ X Y
  exact (‡(asMat_injective K) I J).eq_iff

lin_rule asMat_eq

lemma asMat_curry :
    ∀ᵂ M, ∀ [IndexWorld M] (I J : Type) [FrameIx I] [FrameIx J]
    (x : iVec K (I × J)),
    Matrix.of (Function.curry (asVec K (I × J) x)) =
      asMat K I J ✧(Matrix.of (Function.curry x)) := by
  eventually M =>
  intro _ I J _ _ x
  ext a b
  rw [of_apply, Function.curry_apply]
  lin_transfer [toIx_prod I J a b]
  rintro rfl
  rfl

lemma asMat_uncurry :
    ∀ᵂ M, ∀ [IndexWorld M] (I J : Type) [FrameIx I] [FrameIx J]
    (X : iMat K I J),
    Function.uncurry (asMat K I J X) =
      asVec K (I × J) ✧(Function.uncurry X) := by
  eventually M =>
  intro _ I J _ _ X
  funext ⟨a,b⟩
  change asMat K I J X a b = _
  lin_transfer [toIx_prod I J a b]
  rintro rfl
  rfl

lin_rule asMat_curry, asMat_uncurry

lemma asMat_surjective :
    ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] [Finite I] [Finite J],
    Surjective (asMat K I J) := by
  eventually M =>
  have := ‡indexWorld
  intro I J _ _ _ _ X
  obtain ⟨x,hx⟩ := ‡(asVec_surjective K) (I × J) (Function.uncurry X)
  have h := (‡(asMat_curry K) I J x).symm
  rw [hx] at h
  exact ⟨_,h⟩

lemma forall_asMat :
    ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] [Finite I] [Finite J]
    (p : Matrix I J (★ K) → Prop),
    (∀ x, p x) ↔ (∀ x, p (asMat K I J x)) := by
  eventually M =>
  intro I J _ _ _ _ p
  exact (‡(asMat_surjective K) I J).forall

lemma exists_asMat :
    ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] [Finite I] [Finite J]
    (p : Matrix I J (★ K) → Prop),
    (∃ x, p x) ↔ (∃ x, p (asMat K I J x)) := by
  eventually M =>
  intro I J _ _ _ _ p
  exact (‡(asMat_surjective K) I J).exists

lin_bill forall_asMat
lin_bill exists_asMat
attribute [linStar↓] forall_asMat.linRule exists_asMat.linRule

lemma asMat_transpose :
    ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] (X : iMat K I J),
    (asMat K I J X)ᵀ = asMat K J I ✧(Xᵀ) := by
  eventually M =>
  intro I J _ _ X
  ext b a
  rw [transpose_apply]
  lin_transfer
  rfl

lemma asMat_row :
    ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] (X : iMat K I J) (a : I),
    (asMat K I J X).row a = asVec K J ✧(X.row ⬡(toIx I a)) := by
  eventually M =>
  intro I J _ _ X a
  ext b
  rw [row_apply]
  lin_transfer
  rfl

lemma asMat_col :
    ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] (X : iMat K I J) (b : J),
    (asMat K I J X).col b = asVec K I ✧(X.col ⬡(toIx J b)) := by
  eventually M =>
  intro I J _ _ X b
  ext a
  rw [col_apply]
  lin_transfer
  rfl

lemma asMat_diag :
    ∀ᵂ M, ∀ (I : Type) [FrameIx I] (X : iMat K I I),
    (asMat K I I X).diag = asVec K I ✧(X.diag) := by
  eventually M =>
  intro I _ X
  ext a
  rw [Matrix.diag_apply]
  lin_transfer
  rfl

lin_rule asMat_transpose, asMat_row, asMat_col, asMat_diag

end

lemma asMat_zero [Zero K] : ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J],
    (0 : Matrix I J (★ K)) = asMat K I J ✧0 := by
  eventually M =>
  intro I J _ _
  ext a b
  rw [Matrix.zero_apply]
  lin_transfer
  rfl

lemma asMat_add [Nonempty K] [Add K] :
    ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] (X Y : iMat K I J),
    asMat K I J X + asMat K I J Y = asMat K I J ✧(X + Y) := by
  eventually M =>
  intro I J _ _ X Y
  ext a b
  rw [Matrix.add_apply]
  lin_transfer
  rfl

lemma asMat_neg [Nonempty K] [Neg K] :
    ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] (X : iMat K I J),
    -asMat K I J X = asMat K I J ✧(-X) := by
  eventually M =>
  intro I J _ _ X
  ext a b
  rw [Matrix.neg_apply]
  lin_transfer
  rfl

lemma asMat_sub [Nonempty K] [Sub K] :
    ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] (X Y : iMat K I J),
    asMat K I J X - asMat K I J Y = asMat K I J ✧(X - Y) := by
  eventually M =>
  intro I J _ _ X Y
  ext a b
  rw [Matrix.sub_apply]
  lin_transfer
  rfl

lemma asMat_smul (R : Type) [Nonempty K] [SMul R K] :
    ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] (x : ★ R) (X : iMat K I J),
    x • asMat K I J X = asMat K I J ✧(x • X) := by
  eventually M =>
  intro I J _ _ x X
  ext a b
  rw [Matrix.smul_apply]
  lin_transfer
  rfl

lin_rule asMat_zero, asMat_add, asMat_neg, asMat_sub, asMat_smul

lemma asMat_diagonal [Zero K] :
    ∀ᵂ M, ∀ (I : Type) [FrameIx I] [DecidableEq I] (x : iVec K I),
    diagonal (asVec K I x) = asMat K I I ✧(diagonal x) := by
  eventually M =>
  intro I _ _ x
  ext a b
  by_cases h : a = b
  · subst b
    rw [diagonal_apply_eq]
    lin_transfer
    rw [diagonal_apply_eq]
  · rw [diagonal_apply_ne _ h]
    lin_transfer [(toIx I).injective.ne h]
    intro h
    rw [diagonal_apply_ne _ h]

lin_rule asMat_diagonal

lemma asMat_one [Zero K] [One K] :
    ∀ᵂ M, ∀ (I : Type) [FrameIx I] [DecidableEq I],
    (1 : Matrix I I (★ K)) = asMat K I I ✧1 := by
  eventually M =>
  intro I _ _
  change diagonal (1 : I → ★ K) = _
  lin_transfer
  rfl

lin_rule asMat_one

lemma asMat_mul [AddCommMonoid K] [Mul K] :
    ∀ᵂ M, ∀ [HasAddCommMonoid M K] (I J L : Type)
      [FrameIx I] [FrameIx J] [FrameIx L] [Fintype J]
      (X : iMat K I J) (Y : iMat K J L),
    asMat K I J X * asMat K J L Y = asMat K I L ✧(X * Y) := by
  eventually M =>
  intro _ I J L _ _ _ _ X Y
  ext a c
  change (asMat K I J X).row a ⬝ᵥ (asMat K J L Y).col c = _
  lin_transfer
  rfl

lin_rule asMat_mul

lemma asMat_mulVec [Semiring K] :
    ∀ᵂ M, ∀ [HasSemiring M K] (I J : Type)
      [FrameIx I] [FrameIx J] [Fintype J]
      (X : iMat K I J) (y : iVec K J),
    asMat K I J X *ᵥ asVec K J y = asVec K I ✧(X *ᵥ y) := by
  eventually M =>
  intro _ I J _ _ _ X y
  ext a
  change (asMat K I J X).row a ⬝ᵥ asVec K J y = _
  lin_transfer
  rfl

lemma asMat_vecMul [Semiring K] :
    ∀ᵂ M, ∀ [HasSemiring M K] (I J : Type)
      [FrameIx I] [FrameIx J] [Fintype I]
      (x : iVec K I) (Y : iMat K I J),
    asVec K I x ᵥ* asMat K I J Y = asVec K J ✧(x ᵥ* Y) := by
  eventually M =>
  intro _ I J _ _ _ x Y
  ext b
  change asVec K I x ⬝ᵥ (asMat K I J Y).col b = _
  lin_transfer
  rfl

lin_rule asMat_mulVec, asMat_vecMul

section

variable [M : World] [Nonempty K] (I J : Type) [FrameIx I] [FrameIx J]

lemma asVec_toIx (x : iVec K I) :
    asVec K I x ∘ (toIx I).symm = asVec K (ixOf I).E x := by
  ext a
  obtain ⟨b,rfl⟩ := (toIx I).surjective a
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  rfl

lemma asVec_toIx_symm (x : iVec K I) :
    asVec K (ixOf I).E x ∘ toIx I = asVec K I x := rfl

lemma asMat_toIx (X : iMat K I J) :
    reindex (toIx I) (toIx J) (asMat K I J X) =
      asMat K (ixOf I).E (ixOf J).E X := by
  ext a b
  obtain ⟨a,rfl⟩ := (toIx I).surjective a
  obtain ⟨b,rfl⟩ := (toIx J).surjective b
  rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

lemma asMat_toIx_symm (X : iMat K I J) :
    reindex (toIx I).symm (toIx J).symm (asMat K (ixOf I).E (ixOf J).E X) =
      asMat K I J X := rfl

attribute [linStar] asVec_toIx asVec_toIx_symm asMat_toIx asMat_toIx_symm

end

lemma asMat_trace [AddCommMonoid K] :
    ∀ᵂ M, ∀ [HasAddCommMonoid M K] (I : Type) [FrameIx I] [Fintype I]
    (X : iMat K I I),
    (asMat K I I X).trace = ☆X.trace := by
  eventually M =>
  intro _ I _ _ X
  change ∑ i, (asMat K I I X).diag i = _
  rw [‡(asMat_diag K)]
  lin_transfer
  rfl

lemma asMat_vecMulVec [Nonempty K] [Mul K] :
    ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J]
    (x : iVec K I) (y : iVec K J),
    vecMulVec (asVec K I x) (asVec K J y) = asMat K I J ✧(vecMulVec x y) := by
  eventually M =>
  intro I J _ _ x y
  ext a b
  rw [vecMulVec_apply]
  lin_transfer
  rfl

lemma asMat_pow [Semiring K] :
    ∀ᵂ M, ∀ [HasSemiring M K] (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
    (X : iMat K I I) (n : ℕ),
    asMat K I I X ^ n = asMat K I I ✧(X ^ ⬡(n : ★ ℕ)) := by
  eventually M =>
  intro _ I _ _ _ X n
  induction n with
  | zero =>
    rw [pow_zero]
    lin_transfer
    rw [Nat.cast_zero, pow_zero]
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    lin_transfer
    rw [pow_succ]

lin_rule asMat_trace, asMat_vecMulVec, asMat_pow

lemma asMat_single [Zero K] :
    ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] [DecidableEq I] [DecidableEq J]
    (a : I) (b : J) (x : ★ K),
    single a b x = asMat K I J ✧(single ⬡(toIx I a) ⬡(toIx J b) x) := by
  eventually M =>
  intro I J _ _ _ _ a b x
  ext i j
  rw [single_apply]
  split_ifs with h <;>
    rw [← (toIx I).injective.eq_iff, ← (toIx J).injective.eq_iff] at h <;>
    lin_transfer [h]
  · intro h; rw [single_apply, ite_eq_left h]
  · intro h; rw [single_apply, ite_eq_right h]

lemma asMat_updateRow [Nonempty K] :
    ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] [DecidableEq I]
    (X : iMat K I J) (a : I) (y : iVec K J),
    (asMat K I J X).updateRow a (asVec K J y) =
      asMat K I J ✧(X.updateRow ⬡(toIx I a) y) := by
  eventually M =>
  intro I J _ _ _ X a y
  ext i j
  rw [updateRow_apply]
  split_ifs with h <;>
    rw [← (toIx I).injective.eq_iff] at h <;>
    lin_transfer [h]
  · intro h; rw [updateRow_apply, ite_eq_left h]
  · intro h; rw [updateRow_apply, ite_eq_right h]

lin_rule asMat_single, asMat_updateRow

lemma asMat_updateCol [Nonempty K] :
    ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] [DecidableEq J]
    (X : iMat K I J) (b : J) (y : iVec K I),
    (asMat K I J X).updateCol b (asVec K I y) =
      asMat K I J ✧(X.updateCol ⬡(toIx J b) y) := by
  eventually M =>
  intro I J _ _ _ X b y
  apply transpose_injective
  rw [← updateRow_transpose]
  lin_transfer
  rw [← updateRow_transpose]

lin_rule asMat_updateCol

@[linStar]
lemma toIx_self_apply [M : World] (i : Ix) (a : i.E) : toIx i.E a = a := rfl

@[linStar]
lemma toIx_self_symm_apply [M : World] (i : Ix) (a : i.E) : (toIx i.E).symm a = a := rfl

@[linStar]
lemma toIx_apply_symm_apply [M : World] (I : Type) [FrameIx I] (a : (ixOf I).E) :
    toIx I ((toIx I).symm a) = a := (toIx I).apply_symm_apply _

@[linStar]
lemma toIx_symm_apply_apply [M : World] (I : Type) [FrameIx I] (a : I) :
    (toIx I).symm (toIx I a) = a := (toIx I).symm_apply_apply _

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
