module

public import OAI.NumberTheory.BSD.C10.Stage.ConfigPower
public import OAI.NumberTheory.BSD.C09.Quaternion.Push
public import OAI.NumberTheory.BSD.C09.Quaternion.Defs
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open Function
open scoped Quaternion Matrix

variable {I A B C : Type} {a b c : I → Type}

section

variable [Fintype B]

lemma Decomp.matrix_ext {g : ∀ i, b i ↪ B} (hg : Decomp g)
    {X Y : Matrix A B ℍ} (h : ∀ i, X * qpush (g i) = Y * qpush (g i)) :
    X = Y := by
  ext u v : 1
  obtain ⟨i, v', rfl⟩ := hg.cover v
  simp only [mul_qpush] at h
  exact Matrix.ext_iff.mpr (h i) u v'

lemma ApartFam.qpush_ne {g : ∀ i, b i ↪ B} (hg : ApartFam g)
    {i j} (hij : i ≠ j) :
    (qpush (g i))ᴴ * qpush (g j) = 0 :=
  qpushH_mul_qpush_of_disjoint fun _ _ e => hij (hg e)

/-- The column blocks are as specified (in their matching row blocks)
and zero elsewhere. -/
def Pieces [∀ i, Fintype (a i)] (f : ∀ i, a i ↪ A) (g : ∀ i, b i ↪ B)
    (X : Matrix A B ℍ) (x : ∀ i, Matrix (a i) (b i) ℍ) : Prop :=
  ∀ i, X * qpush (g i) = qpush (f i) * x i

end

variable {f : ∀ i, a i ↪ A} {g : ∀ i, b i ↪ B} {k : ∀ i, c i ↪ C}
variable [∀ i, Fintype (a i)]

namespace Pieces

lemma one [Fintype A] [DecidableEq A] [∀ i, DecidableEq (a i)] :
    Pieces f f 1 (fun _ => 1) :=
  fun i => by rw [Matrix.one_mul, Matrix.mul_one]

variable [Fintype B] {X X' : Matrix A B ℍ} {x x' : ∀ i, Matrix (a i) (b i) ℍ}

lemma eq (h : Pieces f g X x) (h' : Pieces f g X' x') (hg : Decomp g)
    (e : ∀ i, x i = x' i) : X = X' :=
  hg.matrix_ext fun i => by rw [h i, h' i, e]

lemma unique (h : Pieces f g X x) (h' : Pieces f g X' x) (hg : Decomp g) :
    X = X' :=
  h.eq h' hg (fun _ => rfl)

lemma apply (h : Pieces f g X x) (i u v) :
    X (f i u) (g i v) = x i u v := by
  have hi := Matrix.ext_iff.mpr (h i) (f i u) v
  rwa [mul_qpush, qpush_mul_apply (f i).injective] at hi

lemma apply_ne (h : Pieces f g X x) (hf : ApartFam f) {i j} (hij : i ≠ j) (u v) :
    X (f i u) (g j v) = 0 := by
  have hi := Matrix.ext_iff.mpr (h j) (f i u) v
  rw [mul_qpush, qpush_mul_apply_of_notMem] at hi
  · exact hi
  · rintro ⟨z, hz⟩
    exact hij (hf hz.symm)

lemma add (h : Pieces f g X x) (h' : Pieces f g X' x') :
    Pieces f g (X + X') (fun i => x i + x' i) :=
  fun i => by rw [Matrix.add_mul, Matrix.mul_add, h i, h' i]

lemma sub (h : Pieces f g X x) (h' : Pieces f g X' x') :
    Pieces f g (X - X') (fun i => x i - x' i) :=
  fun i => by rw [Matrix.sub_mul, Matrix.mul_sub, h i, h' i]

lemma smul (h : Pieces f g X x) (r : ℝ) :
    Pieces f g (r • X) (fun i => r • x i) :=
  fun i => by rw [Matrix.smul_mul, Matrix.mul_smul, h i]

lemma of_qpush {u : B ↪ A} {v : ∀ i, b i ↪ a i}
    (h : ∀ i, (g i).trans u = (v i).trans (f i)) :
    Pieces f g (qpush u) (fun i => qpush (v i)) := by
  intro i
  rw [← qpush_comp, ← qpush_comp]
  change qpush ((g i).trans u) = _
  rw [h]; rfl

variable [∀ i, Fintype (b i)]

lemma adj [Fintype A] (h : Pieces f g X x) (hf : ApartFam f) (hg : Decomp g) :
    Pieces g f Xᴴ (fun i => (x i)ᴴ) := by
  classical
  intro i
  have e : (qpush (f i))ᴴ * X = x i * (qpush (g i))ᴴ := by
    refine hg.matrix_ext fun j => ?_
    rw [Matrix.mul_assoc, h j, ← Matrix.mul_assoc, Matrix.mul_assoc (x i)]
    obtain rfl|hij := eq_or_ne i j
    · rw [qpushH_mul_qpush (f i).injective, qpushH_mul_qpush (g i).injective,
        Matrix.one_mul, Matrix.mul_one]
    · rw [hf.qpush_ne hij, hg.apart.qpush_ne hij, Matrix.zero_mul, Matrix.mul_zero]
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose e

variable [Fintype C]

lemma mul {Y : Matrix B C ℍ} {y : ∀ i, Matrix (b i) (c i) ℍ}
    (h : Pieces f g X x) (hy : Pieces g k Y y) :
    Pieces f k (X * Y) (fun i => x i * y i) :=
  fun i => by rw [Matrix.mul_assoc, hy i, ← Matrix.mul_assoc, h i, Matrix.mul_assoc]

lemma submatrix {D : Type} {d : I → Type} {l : ∀ i, d i ↪ D}
    [Fintype A] [Fintype D] [∀ i, Fintype (c i)]
    {u : C ↪ A} {v : D ↪ B}
    {u' : ∀ i, c i ↪ a i} {v' : ∀ i, d i ↪ b i}
    (h : Pieces f g X x)
    (hf : ApartFam f) (hk : Decomp k)
    (hu : ∀ i, (k i).trans u = (u' i).trans (f i))
    (hv : ∀ i, (l i).trans v = (v' i).trans (g i)) :
    Pieces k l (X.submatrix u v)
      (fun i => (x i).submatrix (u' i) (v' i)) := by
  simp only [submatrix_eq_qpush]
  exact (((of_qpush hu).adj hf hk).mul h).mul (of_qpush hv)

end Pieces

variable [Fintype I]

/-- Rectangular block-diagonal matrix with the given pieces. -/
def joinMat [∀ i, Fintype (b i)] (f : ∀ i, a i ↪ A) (g : ∀ i, b i ↪ B)
    (x : ∀ i, Matrix (a i) (b i) ℍ) : Matrix A B ℍ :=
  ∑ i, qpush (f i) * x i * (qpush (g i))ᴴ

lemma ApartFam.pieces_joinMat [Fintype B] [∀ i, Fintype (b i)]
    (hg : ApartFam g) (f : ∀ i, a i ↪ A) (x : ∀ i, Matrix (a i) (b i) ℍ) :
    Pieces f g (joinMat f g x) x := by
  classical
  intro i
  rw [joinMat, Matrix.sum_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Matrix.mul_assoc, qpushH_mul_qpush (g i).injective, Matrix.mul_one]
  intro j _ hji
  rw [Matrix.mul_assoc, hg.qpush_ne hji, Matrix.mul_zero]

def joinHerm (f : ∀ i, a i ↪ A) (x : ∀ i, QHerm (a i)) : QHerm A :=
  ∑ i, (x i).cong (qpush (f i))

lemma joinHerm_m (f : ∀ i, a i ↪ A) (x : ∀ i, QHerm (a i)) :
    (joinHerm f x).m = joinMat f f (fun i => (x i).m) := by
  rw [joinHerm, QHerm.sum_m]; rfl

variable [Fintype A] {x : ∀ i, QHerm (a i)}

lemma ApartFam.pieces_joinHerm (hf : ApartFam f) (x : ∀ i, QHerm (a i)) :
    Pieces f f (joinHerm f x).m (fun i => (x i).m) := by
  rw [joinHerm_m]
  exact hf.pieces_joinMat _ _

lemma Decomp.joinHerm_pd (hf : Decomp f) (h : ∀ i, (x i).PD) :
    (joinHerm f x).PD := by
  intro z hz
  have : ∃ i, (qpush (f i))ᴴ * z ≠ 0 := by
    by_contra! he
    refine hz (Matrix.ext fun u v => ?_)
    obtain ⟨i, u, rfl⟩ := hf.cover u
    simp only [qpushH_mul] at he
    exact Matrix.ext_iff.mpr (he i) u v
  obtain ⟨i, hi⟩ := this
  rw [joinHerm, ← QHerm.inner_rankOne, sum_inner]
  simp only [QHerm.inner_rankOne, QHerm.eval_cong]
  exact Finset.sum_pos' (fun j _ => QHerm.nonneg_iff.mp (h j).nonneg _)
    ⟨i, Finset.mem_univ _, h i _ hi⟩

lemma Pieces.pd {X : QHerm A}
    (h : Pieces f f X.m (fun i => (x i).m))
    (hf : Decomp f) (hx : ∀ i, (x i).PD) :
    X.PD := by
  have he : X = joinHerm f x :=
    QHerm.ext (h.unique (hf.apart.pieces_joinHerm x) hf)
  exact he.symm ▸ hf.joinHerm_pd hx

@[fun_prop] lemma continuous_joinHerm (f : ∀ i, a i ↪ A) :
    Continuous (joinHerm f) := by
  unfold joinHerm; fun_prop

/-! ## Direct sums of same shape -/

/-- Block diagonal Hermitian matrix. -/
def blockHerm (x : I → QHerm A) : QHerm (I × A) :=
  joinHerm (fun i => Embedding.sectR i _) x

lemma pieces_blockHerm (x : I → QHerm A) :
    Pieces (fun i => Embedding.sectR i A) (fun i => Embedding.sectR i A)
      (blockHerm x).m (fun i => (x i).m) :=
  Decomp.sectR.apart.pieces_joinHerm x

@[fun_prop] lemma continuous_blockHerm :
    Continuous (blockHerm (I := I) (A := A)) :=
  continuous_joinHerm _

lemma blockHerm_apply [DecidableEq I] (x : I → QHerm A) (i j u v) :
    (blockHerm x).m (i, u) (j, v) = if i = j then (x i).m u v else 0 := by
  split
  · subst j; exact (pieces_blockHerm x).apply ..
  · exact (pieces_blockHerm x).apply_ne Decomp.sectR.apart ‹_› u v

def unitInj (i : I) : Unit ↪ I := ⟨fun _ => i, injective_of_subsingleton _⟩

omit [Fintype I] in
@[simp] lemma unitInj_apply (i : I) (u : Unit) : unitInj i u = i := rfl

omit [Fintype I] in
lemma decomp_unitInj : Decomp (unitInj (I := I)) :=
  ⟨fun _ _ _ _ e => e, fun i => ⟨i, (), rfl⟩⟩

/-- Repeating a column on each diagonal block. -/
def repeatCol (I : Type) [Fintype I] (x : QCol A) : Matrix (I × A) I ℍ :=
  joinMat (fun i => Embedding.sectR i A) unitInj (fun _ => x)

lemma pieces_repeatCol (I : Type) [Fintype I] (x : QCol A) :
    Pieces (fun i => Embedding.sectR i A) unitInj (repeatCol I x) (fun _ => x) :=
  decomp_unitInj.apart.pieces_joinMat _ _

lemma repeatCol_apply [DecidableEq I] (x : QCol A) (i u j) :
    repeatCol I x (i, u) j = if i = j then x u () else 0 := by
  split
  · subst j; exact (pieces_repeatCol I x).apply i u ()
  · exact (pieces_repeatCol I x).apply_ne Decomp.sectR.apart ‹_› u ()

def repeatRow (I : Type) [Fintype I] (x : Matrix Unit A ℍ) : Matrix I (I × A) ℍ :=
  joinMat unitInj (fun i => Embedding.sectR i A) (fun _ => x)

lemma pieces_repeatRow (I : Type) [Fintype I] (x : Matrix Unit A ℍ) :
    Pieces unitInj (fun i => Embedding.sectR i A) (repeatRow I x) (fun _ => x) :=
  Decomp.sectR.apart.pieces_joinMat _ _

lemma repeatRow_apply [DecidableEq I] (x : Matrix Unit A ℍ) (i j u) :
    repeatRow I x i (j, u) = if i = j then x () u else 0 := by
  split
  · subst j; exact (pieces_repeatRow I x).apply i () u
  · exact (pieces_repeatRow I x).apply_ne decomp_unitInj.apart ‹_› () u

end OAI.NumberTheory.BSD.C10
