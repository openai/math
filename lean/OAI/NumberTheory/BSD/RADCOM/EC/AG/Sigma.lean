module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Biprod

/-! # Finite families of bundles -/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}

open Space

variable {ι n p : Type} {m l : ι → Type}

open Matrix (blockDiagonal')

namespace Mat

variable {R S : Type*}

def srow (f : Matrix (Σ i, m i) n R) (i) : Matrix (m i) n R :=
  Matrix.of fun a b => f ⟨i,a⟩ b

def scol (f : Matrix n (Σ i, m i) R) (i) : Matrix n (m i) R :=
  Matrix.of fun a b => f a ⟨i,b⟩

def srows (f : ∀ i, Matrix (m i) n R) : Matrix (Σ i, m i) n R :=
  Matrix.of fun a => f a.1 a.2

def scols (f : ∀ i, Matrix n (m i) R) : Matrix n (Σ i, m i) R :=
  Matrix.of fun a b => f b.1 a b.2

section
variable (f : Matrix (Σ i, m i) n R) (g : Matrix n (Σ i, m i) R)
variable (u : ∀ i, Matrix (m i) n R) (v : ∀ i, Matrix n (m i) R)

@[simp] lemma srow_apply (i a b) : srow f i a b = f ⟨i,a⟩ b := rfl
@[simp] lemma scol_apply (i a b) : scol g i a b = g a ⟨i,b⟩ := rfl

@[simp] lemma srows_apply (a b) : srows u a b = u a.1 a.2 b := rfl
@[simp] lemma scols_apply (a b) : scols v a b = v b.1 a b.2 := rfl

@[simp] lemma srows_srow : srows (srow f) = f := rfl
@[simp] lemma scols_scol : scols (scol g) = g := rfl
@[simp] lemma srow_srows : srow (srows u) = u := rfl
@[simp] lemma scol_scols : scol (scols v) = v := rfl

lemma srow_map (φ : R → S) (i) : srow (f.map φ) i = (srow f i).map φ := rfl
lemma scol_map (φ : R → S) (i) : scol (g.map φ) i = (scol g i).map φ := rfl

lemma srow_ext_iff (f') : f=f' ↔ ∀ i, srow f i = srow f' i :=
  ⟨by rintro rfl; exact fun _ => rfl, fun h => congrArg srows (funext h)⟩

lemma scol_ext_iff (g') : g=g' ↔ ∀ i, scol g i = scol g' i :=
  ⟨by rintro rfl; exact fun _ => rfl, fun h => congrArg scols (funext h)⟩

variable [CommRing R] [Fintype n]

lemma srow_mul (x : Matrix n p R) (i) : srow (f*x) i = srow f i * x := rfl
lemma scol_mul (x : Matrix p n R) (i) : scol (x*g) i = x * scol g i := rfl

lemma srows_mul (x : Matrix n p R) : srows u * x = srows (fun i => u i * x) := rfl
lemma mul_scols (x : Matrix p n R) : x * scols v = scols (fun i => x * v i) := rfl

end

variable [CommRing R] [Fintype ι] [∀ i, Fintype (m i)]

lemma sum_scol_mul_srow (f : Matrix n (Σ i, m i) R) (g : Matrix (Σ i, m i) p R) :
    ∑ i, scol f i * srow g i = f*g := by
  ext
  simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma]

lemma scols_mul_srows (f : ∀ i, Matrix n (m i) R) (g : ∀ i, Matrix (m i) p R) :
    scols f * srows g = ∑ i, f i * g i :=
  (sum_scol_mul_srow (scols f) (srows g)).symm

variable [DecidableEq ι]

lemma srow_block_mul (a : ∀ i, Matrix (l i) (m i) R) (b : Matrix (Σ i, m i) n R) (i) :
    srow (blockDiagonal' a * b) i = a i * srow b i := by
  ext x y
  rw [srow_apply, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [Matrix.mul_apply, Matrix.blockDiagonal'_apply_eq, srow_apply]
  · intro j _ h
    simp [Matrix.blockDiagonal'_apply_ne _ _ _ h.symm]
  · simp

lemma scol_mul_block (a : Matrix n (Σ i, m i) R) (b : ∀ i, Matrix (m i) (l i) R) (i) :
    scol (a * blockDiagonal' b) i = scol a i * b i := by
  ext x y
  rw [scol_apply, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [Matrix.mul_apply, Matrix.blockDiagonal'_apply_eq, scol_apply]
  · intro j _ h
    simp [Matrix.blockDiagonal'_apply_ne _ _ _ h]
  · simp

lemma blockDiagonal_unit [∀ i, DecidableEq (m i)]
    (a : ∀ i, Matrix (m i) (m i) R) (ha : ∀ i, IsUnit (a i)) :
    IsUnit (blockDiagonal' a) := by
  refine SplitMono.unit ⟨blockDiagonal' (fun i => (a i)⁻¹), ?_⟩
  rw [← Matrix.blockDiagonal'_mul]
  simp_rw [inv_mul (ha _)]
  exact Matrix.blockDiagonal'_one

end Mat

lemma Grid.mat_blockDiagonal {κ : Type} {R : κ → LR A} {S : LR A}
    (g : Grid R S) [DecidableEq ι] (a : ∀ j i, Matrix (l i) (m i) (R j)) :
    g.mat (fun j => blockDiagonal' (a j)) =
      blockDiagonal' (fun i => g.mat (fun j => a j i)) := by
  ext ⟨i,x⟩ ⟨i',y⟩
  by_cases h : i = i'
  · subst i'
    simp [Grid.mat_apply]
  · simp only [Grid.mat_apply, Matrix.blockDiagonal'_apply_ne _ _ _ h]
    exact map_zero g

variable [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

namespace Bundle

section

variable [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (V : ∀ i, Bundle X (m i))

def sigma : Bundle X (Σ i, m i) :=
  mkFast (fun t => blockDiagonal' (fun i => (V i).act t))
    (fun t => Mat.blockDiagonal_unit _ (fun i => (V i).unit t))
    (fun _ _ _ => by simp only [Bundle.proj]; exact Matrix.blockDiagonal'_one)
    (fun _ _ _ => by simp only [Bundle.comp, Grid.mat_blockDiagonal, Matrix.blockDiagonal'_mul])

lemma sigma_act {S} (t : X.Test S) :
    (sigma V).act t = blockDiagonal' (fun i => (V i).act t) := rfl

lemma pull_sigma (u : Y ⟶ X) :
    (sigma V).pull u = sigma (fun i => (V i).pull u) := rfl

lemma base_sigma (φ : A →+* B) :
    (sigma V).base φ = sigma (fun i => (V i).base φ) := rfl

lemma sigma_free : sigma (fun i => free X (m i)) = free X (Σ i, m i) :=
  ext fun _ => Matrix.blockDiagonal'_one

lemma twist_sigma (L : Line X) :
    (sigma V).twist L = sigma (fun i => (V i).twist L) :=
  ext fun t => (Matrix.blockDiagonal'_smul (L.act t).val (fun i => (V i).act t)).symm

variable {V} {W : Bundle X n}

lemma mem_sigma_left {f : Matrix n (Σ i, m i) X.Fn} :
    f ∈ (sigma V).hom W ↔ ∀ i, Mat.scol f i ∈ (V i).hom W := by
  simp only [mem_hom, sigma_act]
  conv_lhs =>
    enter [S,t]
    rw [Mat.scol_ext_iff]
    enter [i]
    rw [Mat.scol_mul_block, Mat.scol_mul, Mat.scol_map, Mat.scol_map]
  exact ⟨fun h i _ t => h t i, fun h _ t i => h i t⟩

lemma mem_sigma_right {f : Matrix (Σ i, m i) n X.Fn} :
    f ∈ W.hom (sigma V) ↔ ∀ i, Mat.srow f i ∈ W.hom (V i) := by
  simp only [mem_hom, sigma_act]
  conv_lhs =>
    enter [S,t]
    rw [Mat.srow_ext_iff]
    enter [i]
    rw [Mat.srow_block_mul, Mat.srow_mul, Mat.srow_map, Mat.srow_map]
  exact ⟨fun h i _ t => h t i, fun h _ t i => h i t⟩

lemma scols_mem {f : ∀ i, Matrix n (m i) X.Fn} (hf : ∀ i, f i ∈ (V i).hom W) :
    Mat.scols f ∈ (sigma V).hom W := mem_sigma_left.mpr hf

lemma srows_mem {f : ∀ i, Matrix (m i) n X.Fn} (hf : ∀ i, f i ∈ W.hom (V i)) :
    Mat.srows f ∈ W.hom (sigma V) := mem_sigma_right.mpr hf

lemma scol_one_mem (V : ∀ i, Bundle X (m i)) (i) :
    Mat.scol 1 i ∈ (V i).hom (sigma V) := mem_sigma_left.mp (one_mem _) i

lemma srow_one_mem (V : ∀ i, Bundle X (m i)) (i) :
    Mat.srow 1 i ∈ (sigma V).hom (V i) := mem_sigma_right.mp (one_mem _) i

lemma blockDiagonal_mem [∀ i, Fintype (l i)] [∀ i, DecidableEq (l i)]
    {U : ∀ i, Bundle X (l i)} {f : ∀ i, Matrix (l i) (m i) X.Fn}
    (hf : ∀ i, f i ∈ (V i).hom (U i)) :
    blockDiagonal' f ∈ (sigma V).hom (sigma U) := by
  intro S t
  rw [Matrix.blockDiagonal'_map _ _ (map_zero t.tgt),
    Matrix.blockDiagonal'_map _ _ (map_zero t.src),
    sigma_act, sigma_act, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  simp_rw [hf _ t]

lemma Frame.sigma {e : ∀ i, Matrix (m i) (m i) X.Fn} (h : ∀ i, (V i).Frame (e i)) :
    (sigma V).Frame (blockDiagonal' e) where
  mem := by simpa only [sigma_free] using blockDiagonal_mem (fun i => (h i).mem)
  unit := Mat.blockDiagonal_unit _ (fun i => (h i).unit)

variable (V W)

def sigmaLeftEquiv : (sigma V).hom W ≃ₗ[X.Reg] (∀ i, (V i).hom W) where
  toFun f i := ⟨_, mem_sigma_left.mp f.property i⟩
  invFun f := ⟨_, scols_mem (fun i => (f i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sigmaRightEquiv : W.hom (sigma V) ≃ₗ[X.Reg] (∀ i, W.hom (V i)) where
  toFun f i := ⟨_, mem_sigma_right.mp f.property i⟩
  invFun f := ⟨_, srows_mem (fun i => (f i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end

section

variable [Fintype p] [DecidableEq p] {V : Bundle X ι} {W : Bundle X n}

lemma mem_reindex_left (e : ι ≃ p) {f : Matrix n p X.Fn} :
    f ∈ (V.reindex e).hom W ↔ f.submatrix id e ∈ V.hom W := by
  rw [← Mat.mul_perm]
  refine ⟨fun h => mul_mem h (perm_mem V e), fun h => ?_⟩
  simpa only [Matrix.mul_assoc,Mat.perm_mul_symm, Matrix.mul_one]
    using mul_mem h (perm_symm_mem V e)

lemma mem_reindex_right (e : n ≃ p) {f : Matrix p ι X.Fn} :
    f ∈ V.hom (W.reindex e) ↔ f.submatrix e id ∈ V.hom W := by
  rw [show f.submatrix e id = _ from (Mat.perm_mul e.symm f).symm]
  refine ⟨fun h => mul_mem (perm_symm_mem W e) h, fun h => ?_⟩
  simpa only [← Matrix.mul_assoc,Mat.perm_mul_symm,Matrix.one_mul]
    using mul_mem (perm_mem W e) h

end

variable (L : ι → Line X)

def lines : Bundle X ι :=
  (sigma (fun i => (L i).bundle)).reindex (Equiv.sigmaPUnit ι)

lemma lines_act {S} (t : X.Test S) :
    (lines L).act t = Matrix.diagonal (fun i => ((L i).act t).val) := by
  ext i j
  change blockDiagonal' (fun i => (L i).bundle.act t) ⟨i,()⟩ ⟨j,()⟩ = _
  rw [Matrix.diagonal_apply]
  split
  · subst j; rw [Matrix.blockDiagonal'_apply_eq]; rfl
  · exact Matrix.blockDiagonal'_apply_ne _ _ _ ‹_›

lemma pull_lines (u : Y ⟶ X) :
    (lines L).pull u = lines (fun i => (L i).pull u) := rfl

lemma base_lines (φ : A →+* B) :
    (lines L).base φ = lines (fun i => (L i).base φ) := rfl

lemma lines_zero : lines (fun _ : ι => (0 : Line X)) = free X ι := by
  simp only [lines, Line.bundle_zero, sigma_free, reindex_free]

lemma twist_lines (M : Line X) : (lines L).twist M = lines (fun i => M + L i) := by
  rw [lines, lines, ← reindex_twist, twist_sigma]
  rfl

lemma lines_const (M : Line X) : lines (fun _ : ι => M) = (free X ι).twist M := by
  rw [← lines_zero, twist_lines, add_zero]

variable {L} {W : Bundle X n}

lemma mem_lines_left {f : Matrix n ι X.Fn} :
    f ∈ (lines L).hom W ↔ ∀ i, Mat.col f i ∈ (L i).bundle.hom W := by
  rw [lines, mem_reindex_left, mem_sigma_left]
  rfl

lemma mem_lines_right {f : Matrix ι n X.Fn} :
    f ∈ W.hom (lines L) ↔ ∀ i, Mat.row f i ∈ W.hom (L i).bundle := by
  rw [lines, mem_reindex_right, mem_sigma_right]
  rfl

lemma mem_lines_lines {M : n → Line X} {f : Matrix n ι X.Fn} :
    f ∈ (lines L).hom (lines M) ↔ ∀ i j, f i j ∈ (M i - L j).sects := by
  simp only [mem_lines_right, mem_lines_left, Line.mem_bundle_hom, Mat.col_apply, Mat.row_apply]

lemma diagonal_lines_mem {M : ι → Line X} {f : ι → X.Fn}
    (hf : ∀ i, f i ∈ (M i - L i).sects) :
    Matrix.diagonal f ∈ (lines L).hom (lines M) := by
  rw [mem_lines_lines]
  intro i j
  rw [Matrix.diagonal_apply]
  split
  · subst j; exact hf i
  · exact Submodule.zero_mem _

lemma mem_free_lines {f : Matrix ι n X.Fn} :
    f ∈ (free X n).hom (lines L) ↔ ∀ i j, f i j ∈ (L i).sects := by
  simp only [← lines_zero, mem_lines_lines, sub_zero]

lemma mem_sects_lines {f : Matrix ι Unit X.Fn} :
    f ∈ (lines L).sects ↔ ∀ i, f i () ∈ (L i).sects := by
  rw [sects, mem_free_lines]
  exact ⟨fun h i => h i (), fun h i _ => h i⟩

variable (L)

def sectsLinesEquiv : (lines L).sects ≃ₗ[X.Reg] (∀ i, (L i).sects) where
  toFun s i := ⟨_,mem_sects_lines.mp s.property i⟩
  invFun s := ⟨Matrix.of (fun i _ => (s i).val), mem_sects_lines.mpr fun i => (s i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Bundle

end OAI.NumberTheory.BSD.RADCOM.AG
