module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnMatrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver

/-!
# Transport and descent of columns

Collect some constructions for `Columns`. In particular:
* restriction of indexing vector space to a form over the base field;
* transport through isomorphisms;
* descent through a faithful linear functor (in particular Raw base change).


-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
open CategoryTheory Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {C : Type*} [Category* C] [Preadditive C] [Linear K C]
  {D : Type*} [Category* D] [Preadditive D] [Linear K D]
  {S X : C}

section

variable (B : Columns K V S X) (F : C ⥤ D) [F.Additive] [F.Linear K]

@[simp] lemma push_col (v) : (B.push F).col v = F.map (B.col v) := rfl
@[simp] lemma push_row (u) : (B.push F).row u = F.map (B.row u) := rfl

lemma push_injective [F.Faithful] :
    Function.Injective (fun B : Columns K V S X => B.push F) :=
  fun _ _ e => ext fun v => F.map_injective (congrArg (fun b => b.col v) e)

end

section

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
lemma ext_basis (b : Basis ι K V) {B B' : Columns K V S X}
    (h : ∀ i, B.col (b i) = B'.col (b i)) : B = B' :=
  ext fun v => congrArg (fun f : V →ₗ[K] _ => f v)
    (b.ext (f₁ := B.colLinear) (f₂ := B'.colLinear) h)

lemma ext_row {B B' : Columns K V S X}
    (h : ∀ u, B.row u = B'.row u) : B = B' :=
  ext fun v => B.row_ext fun u => by rw [B.col_row,h,B'.col_row]

lemma ext_row_basis (b : Basis ι K V) {B B' : Columns K V S X}
    (h : ∀ i, B.row (b.coord i) = B'.row (b.coord i)) : B = B' :=
  ext_row fun u => by rw [← B.sum_row b, ← B'.sum_row b]; simp only [h]

end

section

variable (F : C ⥤ D) [F.Additive] [F.Linear K] [F.Faithful]

/-- Descend columns through a faithful linear functor. It suffices to lift
both rows and columns at one finite basis. -/
lemma descend {ι : Type} [Fintype ι] (b : Basis ι K V)
    (B : Columns K V (F.obj S) (F.obj X))
    (hc : ∀ i, ∃ f, F.map f = B.col (b i))
    (hr : ∀ i, ∃ f, F.map f = B.row (b.coord i)) :
    ∃ A : Columns K V S X, A.push F = B := by
  classical
  choose c ec using hc
  choose r er using hr
  refine ⟨ofBasis b c r ?_ ?_, ?_⟩
  · intro i j
    apply F.map_injective
    rw [F.map_comp, ec, er, col_row]
    by_cases h : i = j
    · subst j; simp
    · simp [h]
  · apply F.map_injective
    simp only [F.map_sum, F.map_comp, er, ec, total B b, F.map_id]
  · apply ext_basis b
    intro i
    rw [push_col, ofBasis_col, ec]

end

section

variable {T Y : C} (B : Columns K V S X) (i : S ≅ T) (j : X ≅ Y)

def along : Columns K V T Y where
  col v := i.inv ≫ B.col v ≫ j.hom
  row u := j.inv ≫ B.row u ≫ i.hom
  col_row _ _ := by simp
  span := by
    obtain ⟨ι,w,b,h⟩ := B.span
    refine ⟨ι,w,b,?_⟩
    have := congrArg (fun f => j.inv ≫ f ≫ j.hom) h
    simpa [Preadditive.comp_sum,Preadditive.sum_comp] using this

@[simp] lemma along_col (v) :
    (B.along i j).col v = i.inv ≫ B.col v ≫ j.hom := rfl

@[simp] lemma along_row (u) :
    (B.along i j).row u = j.inv ≫ B.row u ≫ i.hom := rfl

end

section

variable {W : Type*} [AddCommGroup W] [Module K W]
  (B : Columns K V S X) (e : W ≃ₗ[K] V)

/-- Re-index along e (from new space to old). -/
def reindex : Columns K W S X where
  col w := B.col (e w)
  row u := B.row (u.comp e.symm.toLinearMap)
  col_row _ _ := by simp
  span := by
    obtain ⟨ι,w,b,h⟩ := B.span
    refine ⟨ι,w,b.map e.symm,?_⟩
    have this (j) : ((b.map e.symm).coord j).comp e.symm.toLinearMap = b.coord j := by
      ext
      simp
    simpa [this] using h

@[simp] lemma reindex_col (w) :
    (B.reindex e).col w = B.col (e w) := rfl

@[simp] lemma reindex_row (u) :
    (B.reindex e).row u = B.row (u.comp e.symm.toLinearMap) := rfl

end

section

variable {U : Type*} [AddCommGroup U] [Module ℚ U] [Linear ℚ C]
  [Module ℚ V]
  (B : Columns K V S X) (e : U →ₗ[ℚ] V)

/-- Input for restricting indexing vectors: extension sends a basis to a basis. -/
def IsForm : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι ℚ U) (c : Basis ι K V), ∀ i, e (b i) = c i

variable {e}

lemma exists_restrict (h : IsForm (K := K) e) :
    ∃ A : Columns ℚ U S X, ∀ u, A.col u = B.col (e u) := by
  classical
  obtain ⟨ι,w,b,c,h⟩ := h
  refine ⟨ofBasis b (fun i => B.col (c i)) (fun i => B.row (c.coord i)) ?_
    (B.total c), ?_⟩
  · intro i j
    by_cases eq : i = j <;> simp [eq]
  intro u
  rw [← b.sum_repr u]
  change col _ _ = B.colLinear _
  simp only [col_sum, col_smul, ofBasis_col, map_sum, map_rat_smul,h,colLinear_apply]

noncomputable def restrict (h : IsForm (K := K) e) : Columns ℚ U S X :=
  (B.exists_restrict h).choose

lemma restrict_col (h : IsForm (K := K) e) (u) :
    (B.restrict h).col u = B.col (e u) :=
  (B.exists_restrict h).choose_spec u

lemma restrict_row {ι : Type*} [Fintype ι] (h : IsForm (K := K) e)
    (b : Basis ι ℚ U) (c : Basis ι K V) (he : ∀ i, e (b i) = c i) (i) :
    (B.restrict h).row (b.coord i) = B.row (c.coord i) := by
  apply (B.restrict h).col_basis_ext b
  intro j
  rw [col_row, restrict_col, he, col_row]
  by_cases eq : i = j <;> simp [eq]

end

section

variable {R T : Type*} [Ring R] [Ring T] (f : R →+* T)

lemma lift_hom {A B : Raw R} (g : (Raw.baseChange f).obj A ⟶ (Raw.baseChange f).obj B)
    (h : ∀ i j, ∃ x, f x = g.matrix i j) :
    ∃ a : A ⟶ B, (Raw.baseChange f).map a = g := by
  choose x hx using h
  let m : Matrix B.shape A.shape R := Matrix.of x
  have e : m.map f = g.matrix := funext fun i => funext (hx i)
  refine ⟨Raw.hom (B.proj * (m * A.proj)) ?_ ?_, ?_⟩
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, A.proj_idem]
  · rw [← Matrix.mul_assoc, B.proj_idem]
  · apply Proj.Hom.ext_matrix
    rw [Raw.matrix_baseChange, Proj.Hom.matrix_hom, Matrix.map_mul,Matrix.map_mul,e,
      ← Raw.proj_baseChange, ← Raw.proj_baseChange, g.right_matrix, g.left_matrix]

variable [Algebra K R] [Algebra K T] [(Raw.baseChange f).Linear K]
  {S X : Raw R} (s : S.shape)

local notation "F" => Raw.baseChange f

lemma push_embed {ι : Type*} (b : Basis ι K V) (B : Columns K V S X) :
    (B.push F).embed b s = (B.embed b s).map f := rfl

lemma push_coord {ι : Type*} (b : Basis ι K V) (B : Columns K V S X) :
    (B.push F).coord b s = (B.coord b s).map f := rfl

lemma descend_raw [Subsingleton S.shape] {ι : Type} [Fintype ι]
    (hf : Function.Injective f) (b : Basis ι K V)
    (B : Columns K V ((F).obj S) ((F).obj X))
    (m : Matrix ι X.shape R) (n : Matrix X.shape ι R)
    (hm : m.map f = B.coord b s) (hn : n.map f = B.embed b s) :
    ∃ A : Columns K V S X, A.push F = B ∧ A.coord b s = m ∧ A.embed b s = n := by
  have := Raw.faithful_baseChange f hf
  obtain ⟨A,hA⟩ := descend F b B
    (fun i => lift_hom f _ (fun a (t : S.shape) => ⟨n a i,by
      obtain rfl := Subsingleton.elim s t; exact congrArg (· a i) hn⟩))
    (fun i => lift_hom f _ (fun (t : S.shape) a => ⟨m i a,by
      obtain rfl := Subsingleton.elim s t; exact congrArg (· i a) hm⟩))
  refine ⟨A,hA,Matrix.map_injective hf ?_,Matrix.map_injective hf ?_⟩
  · beta_reduce; rw [hm,← hA,push_coord]
  · beta_reduce; rw [hn,← hA,push_embed]

end

section

variable {R : Type*} [Ring R] [Algebra K R]
  {S X : Raw R} [Subsingleton S.shape]
  {ι : Type*} (b : Basis ι K V) (s : S.shape)
  {B D : Columns K V S X}

lemma ext_embed (h : B.embed b s = D.embed b s) : B = D := by
  apply ext_basis b
  intro i
  apply Proj.Hom.ext_matrix
  ext a t
  obtain rfl := Subsingleton.elim s t
  exact congrArg (· a i) h

lemma ext_coord [Fintype ι] (h : B.coord b s = D.coord b s) : B = D := by
  apply ext_row_basis b
  intro i
  apply Proj.Hom.ext_matrix
  ext t a
  obtain rfl := Subsingleton.elim s t
  exact congrArg (· i a) h

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
