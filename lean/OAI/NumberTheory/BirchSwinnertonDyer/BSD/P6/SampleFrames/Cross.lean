module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Fixture


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames

open CategoryTheory Log P4.Graph

variable {R : Type*} [Ring R] {s t u : Subring R}

section Across

variable {m n l m' n' l' m'' n'' l'' : Shape}

/-- A way that a shape exhibits the product of two others. -/
abbrev Layout (m n l : Shape) := Equiv l (m * n : Shape)

def across (p : Layout m n l) (q : Layout m' n' l')
    (x : Matrix m m' R) (y : Matrix n n' R) : Matrix l l' R :=
  (mkron x y).submatrix p q

lemma across_apply (p : Layout m n l) (q : Layout m' n' l')
    (x : Matrix m m' R) (y : Matrix n n' R) (i j) :
    across p q x y i j = x (p i).1 (q j).1 * y (p i).2 (q j).2 :=
  rfl

lemma across_mul (h : Cross s t u)
    (p : Layout m n l) (q : Layout m' n' l') (r : Layout m'' n'' l'')
    (x : Matrix m m' R) (y : Matrix n n' R)
    (x' : Matrix m' m'' R) (y' : Matrix n' n'' R)
    (hx' : ∀ i j, x' i j ∈ s) (hy : ∀ i j, y i j ∈ t) :
    across p q x y * across q r x' y' = across p r (x * x') (y * y') := by
  unfold across
  rw [Matrix.submatrix_mul_equiv, h.mul _ _ _ _ hx' hy]

lemma across_sum {ι κ : Type} [Fintype ι] [Fintype κ]
    (p : Layout m n l) (q : Layout m' n' l')
    (x : ι → Matrix m m' R) (y : κ → Matrix n n' R) :
    ∑ b : ι × κ, across p q (x b.1) (y b.2) =
      across p q (∑ i, x i) (∑ j, y j) := by
  rw [Fintype.sum_prod_type]
  ext
  simp_rw [Matrix.sum_apply, across_apply, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]

end Across

/-- Exhibit Z as the Kronecker product. -/
structure Joint (s t : Subring R) (X Y Z : Raw R) where
  lhs : X.over s
  rhs : Y.over t
  idx : Layout X.shape Y.shape Z.shape
  proj : Z.proj = across idx idx X.proj Y.proj

namespace Joint

variable {X Y Z X' Y' Z' X'' Y'' Z'' : Raw R}

@[instance_reducible]
def obj (h : Cross s t u) (hx : X.over s) (hy : Y.over t) : Raw R :=
  Raw.mk (X.shape * Y.shape) (mkron X.proj Y.proj) (by
    rw [h.mul _ _ _ _ hx hy, X.proj_idem, Y.proj_idem])

def taut (h : Cross s t u) (hx : X.over s) (hy : Y.over t) :
    Joint s t X Y (obj h hx hy) :=
  ⟨hx, hy, Equiv.refl _, rfl⟩

def unit (s t : Subring R) : Joint s t (Raw.unit R) (Raw.unit R) (Raw.unit R) where
  lhs := by
    rintro ⟨⟩ ⟨⟩
    change (1 : Matrix Unit Unit R) () () ∈ s
    rw [Matrix.one_apply_eq]
    exact s.one_mem
  rhs := by
    rintro ⟨⟩ ⟨⟩
    change (1 : Matrix Unit Unit R) () () ∈ t
    rw [Matrix.one_apply_eq]
    exact t.one_mem
  idx :=
    { toFun := fun i => (i,i)
      invFun := fun x => x.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  proj := by
    refine Matrix.ext ?_
    rintro ⟨⟩ ⟨⟩
    rw [across_apply]
    let x := (1 : Matrix Unit Unit R) () ()
    change x = x * x
    dsimp only [x]
    rw [Matrix.one_apply_eq, one_mul]

variable (j : Joint s t X Y Z) (j' : Joint s t X' Y' Z') (j'' : Joint s t X'' Y'' Z'')
variable (h : Cross s t u)

def map (h : Cross s t u) (f : X ⟶ X') (g : Y ⟶ Y') (hf : f.over s) (hg : g.over t) :
    Z ⟶ Z' :=
  Raw.hom (across j'.idx j.idx f.matrix g.matrix) (by
    rw [j.proj, across_mul h _ _ _ _ _ _ _ j.lhs hg, f.right_matrix, g.right_matrix]) (by
    rw [j'.proj, across_mul h _ _ _ _ _ _ _ hf j'.rhs, f.left_matrix, g.left_matrix])

lemma map_matrix (f : X ⟶ X') (g : Y ⟶ Y') (hf : f.over s) (hg : g.over t) :
    (j.map j' h f g hf hg).matrix = across j'.idx j.idx f.matrix g.matrix :=
  rfl

lemma map_comp (f : X ⟶ X') (g : Y ⟶ Y') (hf : f.over s) (hg : g.over t)
    (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') (hf' : f'.over s) (hg' : g'.over t) :
    (j.map j' h f g hf hg ≫ j'.map j'' h f' g' hf' hg').matrix =
      across j''.idx j.idx (f ≫ f').matrix (g ≫ g').matrix := by
  rw [Proj.Hom.matrix_comp, map_matrix, map_matrix, across_mul h _ _ _ _ _ _ _ hf hg']
  rfl

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def fixture (h : Cross s t u) (f : Fixture ι X X') (g : Fixture κ Y Y')
    (fc : ∀ i, (f.col i).over s) (gc : ∀ i, (g.col i).over t)
    (fr : ∀ i, (f.row i).over s) (gr : ∀ i, (g.row i).over t) :
    Fixture (ι × κ) Z Z' where
  col b := j.map j' h (f.col b.1) (g.col b.2) (fc _) (gc _)
  row b := j'.map j h (f.row b.1) (g.row b.2) (fr _) (gr _)
  col_row_self _ := by
    apply Proj.Hom.ext_matrix
    rw [map_comp, Fixture.col_row_self, Fixture.col_row_self]
    exact j.proj.symm
  col_row_ne := by
    intro a b hab
    apply Proj.Hom.ext_matrix
    rw [map_comp, Proj.Hom.matrix_zero]
    ext
    rw [Matrix.zero_apply, across_apply]
    by_cases e : a.1 = b.1
    · rw [g.col_row_ne (show a.2 ≠ b.2 from fun d => hab (Prod.ext e d)),
        Proj.Hom.matrix_zero, Matrix.zero_apply, mul_zero]
    · rw [f.col_row_ne e, Proj.Hom.matrix_zero, Matrix.zero_apply, zero_mul]
  total := by
    apply Proj.Hom.ext_matrix
    rw [Raw.matrix_sum]
    simp_rw [map_comp]
    rw [across_sum _ _ (fun i => (f.row i ≫ f.col i).matrix)
      (fun i => (g.row i ≫ g.col i).matrix),
      ← Raw.matrix_sum, ← Raw.matrix_sum, f.total, g.total]
    exact j'.proj.symm

variable {R' : Type*} [Ring R'] (φ : R →+* R') {s' t' : Subring R'}
  (hs : ∀ x ∈ s, φ x ∈ s') (ht : ∀ x ∈ t, φ x ∈ t')

def push (hs : ∀ x ∈ s, φ x ∈ s') (ht : ∀ x ∈ t, φ x ∈ t') :
    Joint s' t' ((Raw.baseChange φ).obj X) ((Raw.baseChange φ).obj Y)
      ((Raw.baseChange φ).obj Z) where
  lhs i l := hs _ (j.lhs i l)
  rhs i l := ht _ (j.rhs i l)
  idx := j.idx
  proj := by
    change Z.proj.map φ = across j.idx j.idx (X.proj.map φ) (Y.proj.map φ)
    rw [j.proj]
    ext
    simp only [Matrix.map_apply, across_apply, map_mul]

lemma push_map {u' : Subring R'} (h' : Cross s' t' u')
    (f : X ⟶ X') (g : Y ⟶ Y') (hf : f.over s) (hg : g.over t) :
    (Raw.baseChange φ).map (j.map j' h f g hf hg) =
      (j.push φ hs ht).map (j'.push φ hs ht) h'
        ((Raw.baseChange φ).map f) ((Raw.baseChange φ).map g)
        (fun i l => hs _ (hf i l)) (fun i l => ht _ (hg i l)) := by
  apply Proj.Hom.ext_matrix
  ext
  rw [Raw.matrix_baseChange, map_matrix, map_matrix, Matrix.map_apply, across_apply, map_mul]
  rfl

lemma post {u' : Subring R'} (h' : Cross s' t' u')
    (x : (Raw.baseChange φ).obj X ⟶ (Raw.baseChange φ).obj X')
    (y : (Raw.baseChange φ).obj Y ⟶ (Raw.baseChange φ).obj Y')
    (hx : x.over s') (hy : y.over t')
    (f : X' ⟶ X'') (g : Y' ⟶ Y'') (hf : f.over s) (hg : g.over t) (a b) :
    ((j.push φ hs ht).map (j'.push φ hs ht) h' x y hx hy ≫
        (Raw.baseChange φ).map (j'.map j'' h f g hf hg)).matrix a b =
      (x ≫ (Raw.baseChange φ).map f).matrix (j''.idx a).1 (j.idx b).1 *
        (y ≫ (Raw.baseChange φ).map g).matrix (j''.idx a).2 (j.idx b).2 := by
  rw [push_map _ _ _ _ hs ht h', map_comp]
  rfl

end Joint

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames
