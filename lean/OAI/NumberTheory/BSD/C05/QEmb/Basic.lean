module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Rational axis embeddings

An injective rational matrix viewed as a covector transport. We use these to
write splits and changes of frame uniformly, e.g. `QIso (ι ⊕ κ) σ` for a
rational frame on σ presented by two blocks.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD

open Matrix

variable {ι κ σ τ : Type*} {K : Type*}

/-- Rational linear embedding of covector spaces (used with finite indices). -/
@[ext] structure QEmb (ι κ : Type*) where
  mat : Matrix κ ι ℚ
  indep : LinearIndependent ℚ mat.col

/-- An invertible rational frame (used with finite indices). -/
@[ext] structure QIso (ι κ : Type*) extends QEmb ι κ where
  card : Nonempty (ι ≃ κ)

namespace QEmb

lemma mat_injective [Fintype ι] (e : QEmb ι κ) :
    Function.Injective e.mat.mulVec :=
  mulVec_injective_iff.mpr e.indep

lemma exists_left [Fintype ι] [DecidableEq ι] [Fintype κ] (e : QEmb ι κ) :
    ∃ b : Matrix ι κ ℚ, b * e.mat = 1 := by
  classical
  have inj : Function.Injective (e.mat.toLin') := e.mat_injective
  obtain ⟨g,hg⟩ := e.mat.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  exact ⟨toLin'.symm g, toLin'.injective (by simpa [toLin'_mul] using hg)⟩

/-- Matrix over an extension field. -/
def M (e : QEmb ι κ) (K : Type*) [Field K] [CharZero K] : Matrix κ ι K :=
  e.mat.map (Rat.castHom K)

variable [Field K] [CharZero K]

lemma M_apply (e : QEmb ι κ) (j i) : e.M K j i = e.mat j i := rfl

lemma M_rat (e : QEmb ι κ) : e.M ℚ = e.mat := by ext; simp [M_apply]

omit [CharZero K] in
lemma indep_of_left [Fintype ι] [DecidableEq ι] [Fintype κ]
    {M : Matrix κ ι K} {L : Matrix ι κ K} (h : L * M = 1) :
    LinearIndependent K M.col :=
  mulVec_injective_iff.mp <| Function.LeftInverse.injective (g := L.mulVec)
    (fun _ => by rw [mulVec_mulVec, h, one_mulVec])

lemma M_injective [Fintype ι] [Finite κ] (e : QEmb ι κ) :
    Function.Injective (e.M K).mulVec := by
  classical
  cases nonempty_fintype κ
  obtain ⟨b,hb⟩ := e.exists_left
  apply mulVec_injective_iff.mpr
  apply indep_of_left (L := b.map (Rat.castHom K))
  rw [M, ← Matrix.map_mul, hb, Matrix.map_one _ (map_zero _) (map_one _)]

def comp [Finite κ] [Finite ι] (e : QEmb κ σ) (d : QEmb ι κ) : QEmb ι σ :=
  letI := Fintype.ofFinite κ
  letI := Fintype.ofFinite ι
  ⟨e.mat * d.mat, mulVec_injective_iff.mp fun _ _ h =>
    d.mat_injective (e.mat_injective (by simpa only [mulVec_mulVec] using h))⟩

lemma mat_comp [Fintype κ] [Finite ι] (e : QEmb κ σ) (d : QEmb ι κ) :
    (e.comp d).mat = e.mat * d.mat := by
  dsimp only [comp]
  rw [Subsingleton.elim (Fintype.ofFinite κ) inferInstance]

lemma M_comp [Fintype κ] [Finite ι] (e : QEmb κ σ) (d : QEmb ι κ) :
    (e.comp d).M K = e.M K * d.M K := by
  rw [M, mat_comp, Matrix.map_mul]; rfl

lemma comp_assoc [Finite ι] [Finite κ] [Finite σ]
    (e : QEmb σ τ) (d : QEmb κ σ) (c : QEmb ι κ) :
    (e.comp d).comp c = e.comp (d.comp c) := by
  cases nonempty_fintype κ
  cases nonempty_fintype σ
  exact QEmb.ext (by simp [mat_comp, Matrix.mul_assoc])

open Classical in
def pad [Finite ι] (f : ι ↪ κ) : QEmb ι κ where
  mat := .of fun j i => if j = f i then 1 else 0
  indep := by
    classical
    cases nonempty_fintype ι
    apply mulVec_injective_iff.mp
    intro x y h
    ext i
    simpa [mulVec, dotProduct] using congrFun h (f i)

lemma mat_pad_apply [Finite ι] (f : ι ↪ κ) [DecidableEq κ] (j i) :
    (pad f).mat j i = if j = f i then 1 else 0 := by
  by_cases h : j = f i <;> simp [pad, h]

lemma M_pad_apply [Finite ι] (f : ι ↪ κ) [DecidableEq κ] (j i) :
    (pad f).M K j i = if j = f i then 1 else 0 := by
  by_cases h : j = f i <;> simp [M_apply, mat_pad_apply, h]

lemma mat_comp_pad_apply [Finite ι] [Finite κ]
    (e : QEmb κ σ) (f : ι ↪ κ) (j i) :
    (e.comp (pad f)).mat j i = e.mat j (f i) := by
  classical
  cases nonempty_fintype κ
  simp [mat_comp, Matrix.mul_apply, mat_pad_apply]

lemma M_comp_pad_apply [Finite ι] [Finite κ]
    (e : QEmb κ σ) (f : ι ↪ κ) (j i) :
    (e.comp (pad f)).M K j i = e.M K j (f i) := by
  simp [M_apply, mat_comp_pad_apply]

lemma pad_trans [Finite ι] [Finite κ] (f : ι ↪ κ) (g : κ ↪ σ) :
    (pad g).comp (pad f) = pad (f.trans g) := by
  classical
  ext
  simp [mat_comp_pad_apply, mat_pad_apply]

def id (ι : Type*) [Finite ι] : QEmb ι ι := pad (.refl ι)

lemma mat_id [Finite ι] [DecidableEq ι] : (id ι).mat = 1 := by
  ext; simp [id, mat_pad_apply, Matrix.one_apply]

lemma M_id [Finite ι] [DecidableEq ι] : (id ι).M K = 1 := by
  ext; simp [id, M_pad_apply, Matrix.one_apply]

@[simp] lemma comp_id [Finite ι] (e : QEmb ι κ) : e.comp (id ι) = e := by
  ext
  rw [id, mat_comp_pad_apply]
  rfl

@[simp] lemma id_comp [Finite ι] [Finite κ] (e : QEmb ι κ) : (id κ).comp e = e := by
  classical
  cases nonempty_fintype κ
  exact QEmb.ext (by simp [mat_comp, mat_id])

end QEmb

namespace QIso

lemma ext_emb {e d : QIso ι κ} (h : e.toQEmb = d.toQEmb) : e = d :=
  QIso.ext (congrArg QEmb.mat h)

instance : Coe (QIso ι κ) (QEmb ι κ) := ⟨toQEmb⟩

def comp [Finite κ] [Finite ι] (e : QIso κ σ) (d : QIso ι κ) : QIso ι σ where
  toQEmb := e.toQEmb.comp d.toQEmb
  card := d.card.map2 Equiv.trans e.card

lemma comp_toQEmb [Finite κ] [Finite ι] (e : QIso κ σ) (d : QIso ι κ) :
    (e.comp d).toQEmb = e.toQEmb.comp d.toQEmb := rfl

lemma mat_comp [Fintype κ] [Finite ι] (e : QIso κ σ) (d : QIso ι κ) :
    (e.comp d).mat = e.mat * d.mat := QEmb.mat_comp _ _

lemma comp_assoc [Finite ι] [Finite κ] [Finite σ]
    (e : QIso σ τ) (d : QIso κ σ) (c : QIso ι κ) :
    (e.comp d).comp c = e.comp (d.comp c) :=
  ext_emb (QEmb.comp_assoc e.toQEmb d.toQEmb c.toQEmb)

def reindex [Finite ι] (f : ι ≃ κ) : QIso ι κ where
  toQEmb := .pad f.toEmbedding
  card := ⟨f⟩

lemma reindex_toQEmb [Finite ι] (f : ι ≃ κ) :
    (reindex f).toQEmb = QEmb.pad f.toEmbedding := rfl

def id (ι : Type*) [Finite ι] : QIso ι ι := reindex (.refl ι)

lemma id_toQEmb [Finite ι] : (id ι).toQEmb = QEmb.id ι := rfl

@[simp] lemma comp_id [Finite ι] (e : QIso ι κ) : e.comp (id ι) = e :=
  ext_emb (QEmb.comp_id e.toQEmb)

@[simp] lemma id_comp [Finite ι] [Finite κ] (e : QIso ι κ) : (id κ).comp e = e :=
  ext_emb (QEmb.id_comp e.toQEmb)

@[simp] lemma comp_reindex [Finite ι] [Finite κ] (f : ι ≃ κ) (g : κ ≃ σ) :
    (reindex g).comp (reindex f) = reindex (f.trans g) :=
  ext_emb (QEmb.pad_trans f.toEmbedding g.toEmbedding)

lemma exists_symm [Finite ι] [Finite κ] (e : QIso ι κ) :
    ∃ d : QIso κ ι, d.comp e = id ι ∧ e.comp d = id κ := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  obtain ⟨b,hb⟩ := e.exists_left
  have hb' := (Matrix.mul_eq_one_comm_of_equiv e.card.some).mp hb
  refine ⟨⟨⟨b,QEmb.indep_of_left hb'⟩, e.card.map Equiv.symm⟩, QIso.ext ?_, QIso.ext ?_⟩
  · rw [mat_comp, id_toQEmb, QEmb.mat_id]; exact hb
  · rw [mat_comp, id_toQEmb, QEmb.mat_id]; exact hb'

def symm [Finite ι] [Finite κ] (e : QIso ι κ) : QIso κ ι := e.exists_symm.choose

@[simp] lemma symm_comp [Finite ι] [Finite κ] (e : QIso ι κ) :
    e.symm.comp e = id ι := e.exists_symm.choose_spec.1

@[simp] lemma comp_symm [Finite ι] [Finite κ] (e : QIso ι κ) :
    e.comp e.symm = id κ := e.exists_symm.choose_spec.2

lemma symm_eq [Finite ι] [Finite κ] {e : QIso ι κ} {d : QIso κ ι} (h : d.comp e = id ι) :
    e.symm = d := by
  rw [← id_comp e.symm, ← h, comp_assoc, comp_symm, comp_id]

@[simp] lemma symm_symm [Finite ι] [Finite κ] (e : QIso ι κ) :
    e.symm.symm = e := symm_eq e.comp_symm

@[simp] lemma id_symm [Finite ι] : (id ι).symm = id ι := symm_eq (comp_id _)

@[simp] lemma comp_symm_eq [Finite ι] [Finite κ] [Finite σ]
    (e : QIso κ σ) (d : QIso ι κ) :
    (e.comp d).symm = d.symm.comp e.symm := by
  apply symm_eq
  rw [comp_assoc, ← comp_assoc _ e, symm_comp, id_comp, symm_comp]

@[simp] lemma reindex_symm [Finite ι] [Finite κ] (e : ι ≃ κ) :
    (reindex e).symm = reindex e.symm := by
  apply symm_eq
  rw [comp_reindex, Equiv.self_trans_symm]
  rfl

lemma mat_symm_mul [Finite ι] [DecidableEq ι] [Fintype κ] (e : QIso ι κ) :
    e.symm.mat * e.mat = 1 := by
  rw [← mat_comp, symm_comp, id_toQEmb, QEmb.mat_id]

lemma mat_mul_symm [Fintype ι] [Finite κ] [DecidableEq κ] (e : QIso ι κ) :
    e.mat * e.symm.mat = 1 := by
  rw [← mat_comp, comp_symm, id_toQEmb, QEmb.mat_id]

def dual [Finite ι] [Finite κ] (e : QIso ι κ) : QIso ι κ where
  mat := e.symm.matᵀ
  indep := by
    classical
    cases nonempty_fintype ι
    cases nonempty_fintype κ
    apply QEmb.indep_of_left (L := e.matᵀ)
    rw [← transpose_mul, mat_symm_mul, transpose_one]
  card := e.card

lemma mat_dual [Finite ι] [Finite κ] (e : QIso ι κ) :
    e.dual.mat = e.symm.matᵀ := rfl

@[simp] lemma comp_dual [Finite ι] [Finite κ] [Finite σ]
    (e : QIso κ σ) (d : QIso ι κ) :
    (e.comp d).dual = e.dual.comp d.dual := by
  cases nonempty_fintype κ
  exact QIso.ext (by simp [mat_comp, mat_dual])

@[simp] lemma id_dual [Finite ι] : (id ι).dual = id ι := by
  classical
  exact QIso.ext (by simp [mat_dual, id_toQEmb, QEmb.mat_id])

@[simp] lemma dual_symm [Finite ι] [Finite κ] (e : QIso ι κ) :
    e.dual.symm = e.symm.dual := by
  apply symm_eq
  rw [← comp_dual, symm_comp, id_dual]

@[simp] lemma dual_dual [Finite ι] [Finite κ] (e : QIso ι κ) :
    e.dual.dual = e := QIso.ext (by simp [mat_dual])

@[simp] lemma reindex_dual [Finite ι] [Finite κ] (e : ι ≃ κ) :
    (reindex e).dual = reindex e := by
  classical
  ext j i
  simp [mat_dual, reindex_toQEmb, QEmb.mat_pad_apply, Equiv.eq_symm_apply]
  simp only [eq_comm]

end QIso

namespace QEmb

def left [Finite ι] [Finite κ] (e : QEmb (ι ⊕ κ) σ) : QEmb ι σ :=
  e.comp (pad .inl)

def right [Finite ι] [Finite κ] (e : QEmb (ι ⊕ κ) σ) : QEmb κ σ :=
  e.comp (pad .inr)

lemma comp_left [Finite ι] [Finite κ] [Finite σ] (e : QEmb σ τ) (d : QEmb (ι ⊕ κ) σ) :
    (e.comp d).left = e.comp d.left :=
  comp_assoc ..

lemma comp_right [Finite ι] [Finite κ] [Finite σ] (e : QEmb σ τ) (d : QEmb (ι ⊕ κ) σ) :
    (e.comp d).right = e.comp d.right :=
  comp_assoc ..

lemma mat_left_apply [Finite ι] [Finite κ] (e : QEmb (ι ⊕ κ) σ) (j i) :
    e.left.mat j i = e.mat j (.inl i) :=
  mat_comp_pad_apply ..

lemma mat_right_apply [Finite ι] [Finite κ] (e : QEmb (ι ⊕ κ) σ) (j i) :
    e.right.mat j i = e.mat j (.inr i) :=
  mat_comp_pad_apply ..

lemma M_left_apply [Finite ι] [Finite κ] [Field K] [CharZero K] (e : QEmb (ι ⊕ κ) σ) (j i) :
    e.left.M K j i = e.M K j (.inl i) :=
  M_comp_pad_apply ..

lemma M_right_apply [Finite ι] [Finite κ] [Field K] [CharZero K] (e : QEmb (ι ⊕ κ) σ) (j i) :
    e.right.M K j i = e.M K j (.inr i) :=
  M_comp_pad_apply ..

variable [Finite ι] [Finite κ] [Finite σ] [Finite τ]

def block (e : QEmb ι σ) (d : QEmb κ τ) : QEmb (ι ⊕ κ) (σ ⊕ τ) where
  mat := .fromBlocks e.mat 0 0 d.mat
  indep := by
    classical
    cases nonempty_fintype ι
    cases nonempty_fintype κ
    cases nonempty_fintype σ
    cases nonempty_fintype τ
    obtain ⟨a,ha⟩ := e.exists_left
    obtain ⟨b,hb⟩ := d.exists_left
    apply indep_of_left (L := .fromBlocks a 0 0 b)
    simp [fromBlocks_multiply, ha, hb]

lemma mat_block (e : QEmb ι σ) (d : QEmb κ τ) :
    (e.block d).mat = .fromBlocks e.mat 0 0 d.mat := rfl

lemma M_block [Field K] [CharZero K] (e : QEmb ι σ) (d : QEmb κ τ) :
    (e.block d).M K = .fromBlocks (e.M K) 0 0 (d.M K) := by
  ext (_|_) (_|_) <;> simp [M_apply, mat_block]

lemma block_left (e : QEmb ι σ) (d : QEmb κ τ) :
    (e.block d).left = (pad .inl).comp e := by
  classical
  cases nonempty_fintype σ
  ext (_|_) <;>
    simp [mat_left_apply, mat_block, mat_comp, Matrix.mul_apply, mat_pad_apply]

lemma block_right (e : QEmb ι σ) (d : QEmb κ τ) :
    (e.block d).right = (pad .inr).comp d := by
  classical
  cases nonempty_fintype τ
  ext (_|_) <;>
    simp [mat_right_apply, mat_block, mat_comp, Matrix.mul_apply, mat_pad_apply]

end QEmb

namespace QIso

variable [Finite ι] [Finite κ] [Finite σ] [Finite τ]

def block (e : QIso ι σ) (d : QIso κ τ) : QIso (ι ⊕ κ) (σ ⊕ τ) where
  toQEmb := e.toQEmb.block d.toQEmb
  card := e.card.map2 Equiv.sumCongr d.card

lemma block_toQEmb (e : QIso ι σ) (d : QIso κ τ) :
    (e.block d).toQEmb = e.toQEmb.block d.toQEmb := rfl

lemma block_symm (e : QIso ι σ) (d : QIso κ τ) :
    (e.block d).symm = e.symm.block d.symm := by
  classical
  cases nonempty_fintype σ
  cases nonempty_fintype τ
  apply symm_eq
  apply QIso.ext
  simp [mat_comp, id_toQEmb, block_toQEmb, QEmb.mat_block, QEmb.mat_id,
    fromBlocks_multiply, mat_symm_mul]

lemma block_dual (e : QIso ι σ) (d : QIso κ τ) :
    (e.block d).dual = e.dual.block d.dual := by
  exact QIso.ext (by simp [mat_dual, block_symm, block_toQEmb, QEmb.mat_block,
    fromBlocks_transpose])

end QIso
end OAI.NumberTheory.BSD
