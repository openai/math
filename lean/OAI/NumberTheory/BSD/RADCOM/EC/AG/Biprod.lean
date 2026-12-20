module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Split

/-! # Sums and indexing of bundles -/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}

open Space

variable {m n p q : Type}

namespace Mat

variable {R S : Type*}

def row (f : Matrix n m R) (i : n) : Matrix Unit m R := .of fun _ j => f i j
def col (f : Matrix n m R) (j : m) : Matrix n Unit R := .of fun i _ => f i j

def rows (f : n → Matrix Unit m R) : Matrix n m R := .of fun i j => f i () j
def cols (f : m → Matrix n Unit R) : Matrix n m R := .of fun i j => f j i ()

section

variable (f : Matrix n m R)

@[simp] lemma row_apply (i u j) : row f i u j = f i j := rfl
@[simp] lemma col_apply (j i u) : col f j i u = f i j := rfl

@[simp] lemma rows_apply (x : n → Matrix Unit m R) (i j) : rows x i j = x i () j := rfl
@[simp] lemma cols_apply (x : m → Matrix n Unit R) (i j) : cols x i j = x j i () := rfl

@[simp] lemma rows_row : rows (row f) = f := rfl
@[simp] lemma cols_col : cols (col f) = f := rfl
@[simp] lemma row_rows (x : n → Matrix Unit m R) : row (rows x) = x := rfl
@[simp] lemma col_cols (x : m → Matrix n Unit R) : col (cols x) = x := rfl

lemma row_map (φ : R → S) (i) : row (f.map φ) i = (row f i).map φ := rfl
lemma col_map (φ : R → S) (j) : col (f.map φ) j = (col f j).map φ := rfl

end

lemma row_ext {f g : Matrix n m R} (h : ∀ i, row f i = row g i) : f = g :=
  congrArg rows (funext h)

lemma col_ext {f g : Matrix n m R} (h : ∀ j, col f j = col g j) : f = g :=
  congrArg cols (funext h)

variable [CommRing R]

section

variable [Fintype n] (g : Matrix p n R) (f : Matrix n m R)

lemma row_mul (i) : row (g*f) i = row g i * f := rfl
lemma col_mul (j) : col (g*f) j = g * col f j := rfl

lemma rows_mul (x : p → Matrix Unit n R) :
    rows x * f = rows (fun i => x i * f) := rfl

lemma mul_cols (x : m → Matrix n Unit R) :
    g * cols x = cols (fun j => g * x j) := rfl

lemma sum_col_mul_row : ∑ i, col g i * row f i = g*f := by
  ext; simp [Matrix.sum_apply, Matrix.mul_apply]

lemma cols_mul_rows (x : n → Matrix p Unit R) (y : n → Matrix Unit m R) :
    cols x * rows y = ∑ i, x i * y i :=
  (sum_col_mul_row (cols x) (rows y)).symm

end

/-- Block-diagonal sum. -/
def block (a : Matrix n m R) (b : Matrix q p R) : Matrix (n ⊕ q) (m ⊕ p) R :=
  Matrix.fromBlocks a 0 0 b

@[simp] lemma block_one [DecidableEq m] [DecidableEq p] :
    block (1 : Matrix m m R) (1 : Matrix p p R) = 1 := Matrix.fromBlocks_one

variable {i j : Type}

lemma block_mul [Fintype m] [Fintype p] (a : Matrix n m R) (b : Matrix q p R)
    (c : Matrix m i R) (d : Matrix p j R) :
    block a b * block c d = block (a*c) (b*d) := by simp [block, Matrix.fromBlocks_multiply]

lemma block_mul_fromRows [Fintype m] [Fintype p] (a : Matrix n m R) (b : Matrix q p R)
    (c : Matrix m i R) (d : Matrix p i R) :
    block a b * Matrix.fromRows c d = Matrix.fromRows (a*c) (b*d) := by
  simp [block, Matrix.fromBlocks_mul_fromRows]

lemma fromCols_mul_block [Fintype n] [Fintype q]
    (c : Matrix i n R) (d : Matrix i q R) (a : Matrix n m R) (b : Matrix q p R) :
    Matrix.fromCols c d * block a b = Matrix.fromCols (c*a) (d*b) := by
  simp [block, Matrix.fromCols_mul_fromBlocks]

lemma block_map [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (φ : F) (a : Matrix n m R) (b : Matrix q p R) :
    (block a b).map φ = block (a.map φ) (b.map φ) := by
  simp only [block, Matrix.fromBlocks_map, map_zero]

lemma block_smul (r : R) (a : Matrix n m R) (b : Matrix q p R) :
    r • block a b = block (r • a) (r • b) := by simp [block, Matrix.fromBlocks_smul]

lemma SplitMono.block [Fintype n] [DecidableEq m] [Fintype q] [DecidableEq p]
    {a : Matrix n m R} {b : Matrix q p R} (ha : SplitMono a) (hb : SplitMono b) :
    SplitMono (block a b) := by
  obtain ⟨c,h⟩ := ha; obtain ⟨d,k⟩ := hb
  exact ⟨Mat.block c d, by rw [block_mul, h, k, block_one]⟩

lemma SplitEpi.block [DecidableEq n] [Fintype m] [DecidableEq q] [Fintype p]
    {a : Matrix n m R} {b : Matrix q p R} (ha : SplitEpi a) (hb : SplitEpi b) :
    SplitEpi (block a b) := by
  obtain ⟨c,h⟩ := ha; obtain ⟨d,k⟩ := hb
  exact ⟨Mat.block c d, by rw [block_mul, h, k, block_one]⟩

section

variable [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]

lemma block_unit {a : Matrix m m R} {b : Matrix p p R}
    (ha : IsUnit a) (hb : IsUnit b) : IsUnit (block a b) :=
  ((SplitMono.of_unit ha).block (SplitMono.of_unit hb)).unit

lemma split_inl :
    Split (Matrix.fromRows (1 : Matrix m m R) (0 : Matrix p m R))
      (Matrix.fromCols (0 : Matrix p m R) (1 : Matrix p p R)) := by
  apply Split.of_card
  · simp [Matrix.fromCols_mul_fromRows]
  · exact ⟨Matrix.fromCols 1 0, by simp [Matrix.fromCols_mul_fromRows]⟩
  · exact ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩
  · exact Fintype.card_sum

lemma split_inr :
    Split (Matrix.fromRows (0 : Matrix m p R) (1 : Matrix p p R))
      (Matrix.fromCols (1 : Matrix m m R) (0 : Matrix m p R)) := by
  simpa [Matrix.transpose_fromRows, Matrix.transpose_fromCols]
    using (split_inl (m := m) (p := p) (R := R)).transpose

end

/-- Matrix transporting basis along an equivalence. -/
def perm (R : Type*) [CommRing R] [DecidableEq m] (e : m ≃ n) : Matrix n m R :=
  (1 : Matrix m m R).submatrix e.symm id

variable [DecidableEq m] (e : m ≃ n)

lemma perm_mul [Fintype m] (f : Matrix m p R) :
    perm R e * f = f.submatrix e.symm id := by
  ext; simp [perm, Matrix.mul_apply, Matrix.one_apply]

lemma mul_perm [Fintype n] (f : Matrix p n R) :
    f * perm R e = f.submatrix id e := by
  classical
  ext; simp [perm, Matrix.mul_apply, Matrix.one_apply, Equiv.symm_apply_eq]

lemma perm_map [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (φ : F) : (perm R e).map φ = perm S e := by
  change ((1 : Matrix m m R).map φ).submatrix _ _ = _
  rw [map_one]; rfl

lemma perm_symm_mul [DecidableEq n] [Fintype n] :
    perm R e.symm * perm R e = 1 := by
  rw [perm_mul]
  ext i j
  change (1 : Matrix m m R) (e.symm (e i)) j = _
  rw [Equiv.symm_apply_apply]

lemma perm_mul_symm [DecidableEq n] [Fintype m] :
    perm R e * perm R e.symm = 1 := perm_symm_mul e.symm

lemma reindex_unit [DecidableEq n] [Fintype m] [Fintype n]
    {a : Matrix m m R} (h : IsUnit a) : IsUnit (Matrix.reindex e e a) :=
  SplitMono.unit ⟨a⁻¹.submatrix e.symm e.symm, by
    rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, inv_mul h, Matrix.submatrix_one_equiv]⟩

end Mat

namespace Grid

variable {ι : Type} {R : ι → LR A} {S : LR A} (g : Grid R S)

lemma mat_block (a : ∀ i, Matrix n m (R i)) (b : ∀ i, Matrix q p (R i)) :
    g.mat (fun i => Mat.block (a i) (b i)) = Mat.block (g.mat a) (g.mat b) := by
  ext j k; cases j <;> cases k
  · rfl
  · exact map_zero g
  · exact map_zero g
  · rfl

lemma mat_submatrix (a : ∀ i, Matrix n m (R i)) (u : q → n) (v : p → m) :
    g.mat (fun i => (a i).submatrix u v) = (g.mat a).submatrix u v := rfl

end Grid

namespace Bundle

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

variable {V : Bundle X m} {W : Bundle X n} {f : Matrix n m X.Fn}

lemma mem_from_free_iff_col :
    f ∈ (free X m).hom W ↔ ∀ j, Mat.col f j ∈ W.sects := by
  simp only [mem_from_free]
  exact ⟨fun h j _ t => congrArg (Mat.col · j) (h t), fun h _ t => Mat.col_ext (fun j => h j t)⟩

lemma mem_to_free_iff_row :
    f ∈ V.hom (free X n) ↔ ∀ i, Mat.row f i ∈ V.hom (free X Unit) := by
  simp only [mem_hom, free_act, Matrix.one_mul]
  exact ⟨fun h i _ t => congrArg (Mat.row · i) (h t), fun h _ t => Mat.row_ext (fun i => h i t)⟩

lemma cols_mem {a : m → Matrix n Unit X.Fn} (h : ∀ j, a j ∈ W.sects) :
    Mat.cols a ∈ (free X m).hom W := mem_from_free_iff_col.mpr h

lemma rows_mem {a : n → Matrix Unit m X.Fn} (h : ∀ i, a i ∈ V.hom (free X Unit)) :
    Mat.rows a ∈ V.hom (free X n) := mem_to_free_iff_row.mpr h

lemma mem_from_twist_free (L : Line X) :
    f ∈ ((free X m).twist L).hom W ↔ ∀ j, Mat.col f j ∈ L.bundle.hom W := by
  rw [L.hom_bundle_left, twist_left, mem_from_free_iff_col]

lemma mem_to_twist_free (L : Line X) :
    f ∈ V.hom ((free X n).twist L) ↔ ∀ i, Mat.row f i ∈ V.hom L.bundle := by
  have h {k : Type} [Fintype k] [DecidableEq k] :
      V.hom ((free X k).twist L) = (V.twist (-L)).hom (free X k) := by
    rw [twist_left, neg_neg]
  rw [← L.free_twist, h, h, mem_to_free_iff_row]

lemma mem_twist_free (L : Line X) :
    f ∈ (free X m).hom ((free X n).twist L) ↔ ∀ i j, f i j ∈ L.sects := by
  rw [mem_to_twist_free]
  refine forall_congr' fun i => ?_
  rw [mem_from_free_iff_col]
  exact forall_congr' fun _ => L.mem_bundle_sects

variable (V W)

def colEquiv (m : Type) [Fintype m] [DecidableEq m] :
    (free X m).hom W ≃ₗ[X.Reg] (m → W.sects) where
  toFun a j := ⟨_,mem_from_free_iff_col.mp a.property j⟩
  invFun b := ⟨_,cols_mem (fun j => (b j).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def biprod : Bundle X (m ⊕ n) :=
  mkFast (fun t => Mat.block (V.act t) (W.act t))
    (fun t => Mat.block_unit (V.unit t) (W.unit t))
    (fun _ _ _ => by dsimp only; rw [V.proj, W.proj, Mat.block_one])
    (fun _ _ _ => by dsimp only; rw [V.comp, W.comp, Grid.mat_block, Mat.block_mul])

lemma biprod_act {S} (t : X.Test S) :
    (V.biprod W).act t = Mat.block (V.act t) (W.act t) := rfl

lemma pull_biprod (u : Y ⟶ X) :
    (V.biprod W).pull u = (V.pull u).biprod (W.pull u) := rfl

lemma base_biprod (φ : A →+* B) :
    (V.biprod W).base φ = (V.base φ).biprod (W.base φ) := rfl

lemma biprod_free : (free X m).biprod (free X n) = free X (m ⊕ n) :=
  ext fun _ => Mat.block_one

lemma twist_biprod (L : Line X) :
    (V.biprod W).twist L = (V.twist L).biprod (W.twist L) :=
  ext fun _ => Mat.block_smul ..

variable {V W} {P : Bundle X p} {Q : Bundle X q}

lemma block_mem {g : Matrix q p X.Fn} (hf : f ∈ V.hom W) (hg : g ∈ P.hom Q) :
    Mat.block f g ∈ (V.biprod P).hom (W.biprod Q) := by
  intro S t
  rw [Mat.block_map, Mat.block_map, biprod_act, biprod_act, Mat.block_mul, Mat.block_mul,
    hf t, hg t]

lemma mem_fromRows {g : Matrix p m X.Fn} :
    f.fromRows g ∈ V.hom (W.biprod P) ↔ f ∈ V.hom W ∧ g ∈ V.hom P := by
  simp only [mem_hom, Matrix.fromRows_map, Matrix.fromRows_mul, biprod_act,
    Mat.block_mul_fromRows, Matrix.fromRows_ext_iff, forall_and]

lemma mem_fromCols {g : Matrix n p X.Fn} :
    f.fromCols g ∈ (V.biprod P).hom W ↔ f ∈ V.hom W ∧ g ∈ P.hom W := by
  simp only [mem_hom, Matrix.fromCols_map, Matrix.mul_fromCols, biprod_act,
    Mat.fromCols_mul_block, Matrix.fromCols_ext_iff, forall_and]

lemma fromRows_mem {g : Matrix p m X.Fn} (hf : f ∈ V.hom W) (hg : g ∈ V.hom P) :
    f.fromRows g ∈ V.hom (W.biprod P) := mem_fromRows.mpr ⟨hf,hg⟩

lemma fromCols_mem {g : Matrix n p X.Fn} (hf : f ∈ V.hom W) (hg : g ∈ P.hom W) :
    f.fromCols g ∈ (V.biprod P).hom W := mem_fromCols.mpr ⟨hf,hg⟩

lemma mem_biprod_right {a : Matrix (n ⊕ p) m X.Fn} :
    a ∈ V.hom (W.biprod P) ↔ a.toRows₁ ∈ V.hom W ∧ a.toRows₂ ∈ V.hom P := by
  rw [← mem_fromRows, Matrix.fromRows_toRows]

lemma mem_biprod_left {a : Matrix n (m ⊕ p) X.Fn} :
    a ∈ (V.biprod P).hom W ↔ a.toCols₁ ∈ V.hom W ∧ a.toCols₂ ∈ P.hom W := by
  rw [← mem_fromCols, Matrix.fromCols_toCols]

lemma Frame.biprod {a : Matrix m m X.Fn} {b : Matrix n n X.Fn}
    (ha : V.Frame a) (hb : W.Frame b) : (V.biprod W).Frame (Mat.block a b) where
  mem := by simpa only [biprod_free] using block_mem ha.mem hb.mem
  unit := Mat.block_unit ha.unit hb.unit

variable (V W)

lemma inl_mem : Matrix.fromRows 1 0 ∈ V.hom (V.biprod W) :=
  fromRows_mem (one_mem _) (Submodule.zero_mem _)

lemma inr_mem : Matrix.fromRows 0 1 ∈ W.hom (V.biprod W) :=
  fromRows_mem (Submodule.zero_mem _) (one_mem _)

lemma fst_mem : Matrix.fromCols 1 0 ∈ (V.biprod W).hom V :=
  fromCols_mem (one_mem _) (Submodule.zero_mem _)

lemma snd_mem : Matrix.fromCols 0 1 ∈ (V.biprod W).hom W :=
  fromCols_mem (Submodule.zero_mem _) (one_mem _)

variable (e : m ≃ p)

def reindex : Bundle X p :=
  mkFast (fun t => Matrix.reindex e e (V.act t))
    (fun t => Mat.reindex_unit e (V.unit t))
    (fun _ _ _ => by dsimp only; rw [V.proj, Matrix.reindex_apply, Matrix.submatrix_one_equiv])
    (fun _ _ _ => by
      simp only [Matrix.reindex_apply, V.comp, Grid.mat_submatrix, Matrix.submatrix_mul_equiv])

lemma reindex_act {S} (t : X.Test S) :
    (V.reindex e).act t = Matrix.reindex e e (V.act t) := rfl

lemma reindex_free : (free X m).reindex e = free X p :=
  ext fun _ => Matrix.submatrix_one_equiv _

lemma reindex_twist (L : Line X) :
    (V.twist L).reindex e = (V.reindex e).twist L := rfl

lemma pull_reindex (u : Y ⟶ X) :
    (V.reindex e).pull u = (V.pull u).reindex e := rfl

lemma base_reindex (φ : A →+* B) :
    (V.reindex e).base φ = (V.base φ).reindex e := rfl

lemma reindex_refl : V.reindex (Equiv.refl m) = V := rfl

lemma perm_mem : Mat.perm X.Fn e ∈ V.hom (V.reindex e) := by
  intro S t
  rw [Mat.perm_map, Mat.perm_map, Mat.perm_mul, Mat.mul_perm, reindex_act]
  ext i j
  change _ = V.act t (e.symm i) (e.symm (e j))
  rw [Equiv.symm_apply_apply]
  rfl

lemma perm_symm_mem : Mat.perm X.Fn e.symm ∈ (V.reindex e).hom V :=
  inv_mem (perm_mem V e) (Mat.perm_symm_mul e) (Mat.perm_mul_symm e)

variable {V W} {e}

lemma reindex_mem (d : n ≃ q) (e : m ≃ p) (hf : f ∈ V.hom W) :
    Matrix.reindex d e f ∈ (V.reindex e).hom (W.reindex d) := by
  intro S t
  change (f.map t.tgt).submatrix d.symm e.symm * (V.act t).submatrix e.symm e.symm =
    (W.act t).submatrix d.symm d.symm * (f.map t.src).submatrix d.symm e.symm
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hf t]

lemma Frame.reindex {a : Matrix m m X.Fn} (ha : V.Frame a) (e : m ≃ p) :
    (V.reindex e).Frame (Matrix.reindex e e a) where
  mem := by simpa only [reindex_free] using reindex_mem e e ha.mem
  unit := Mat.reindex_unit e ha.unit

end Bundle

end OAI.NumberTheory.BSD.RADCOM.AG
