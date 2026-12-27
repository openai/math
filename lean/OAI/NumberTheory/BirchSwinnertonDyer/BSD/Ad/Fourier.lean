module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Defs
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open H H.Row _root_.Filter Filter Topology
open scoped Classical


/-- Numbering of the character group of each finite abelian label group. -/
structure Spectrum (A : Slot) [∀ i, AddCommGroup (A i)] where
  char (i : ℕ) : A i ≃ AddChar (A i) ℂ

namespace Spectrum

variable {A : Slot} [∀ i, AddCommGroup (A i)] (F : Spectrum A)

instance : Inhabited (Spectrum A) :=
  ⟨⟨fun _ => Fintype.equivOfCardEq AddChar.card_eq.symm⟩⟩

/-- Fourier synthesis matrix: columns are normalized characters. -/
def mat : Op A A := fun i => Matrix.of fun x y =>
  F.char i y x / Real.sqrt (A.dim i)

theorem mat_apply (i x y) : F.mat i x y =
    F.char i y x / Real.sqrt (A.dim i) := rfl

theorem mat_adj : F.mat ◆ F.mat.adj = 1 := by
  ext i x y
  have sum := (F.char i).sum_comp (fun χ => χ (x + -y))
  rw [AddChar.sum_apply_eq_ite] at sum
  simp only [AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, add_neg_eq_zero] at sum
  simp only [Mat.mm_apply, Mat.adj_apply, Matrix.mul_apply, mat_apply,
    Matrix.conjTranspose_apply, RCLike.star_def, map_div₀, Complex.conj_ofReal,
    div_mul_div_comm, ← Finset.sum_div, sum, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (A.dim_nonneg i), Mat.one_apply, Matrix.one_apply]
  simp [Shape.dim, Shape.card, ite_div]

theorem adj_mat : F.mat.adj ◆ F.mat = 1 := by
  funext i
  exact mul_eq_one_comm.mpr (congrArg (fun m : Op A A => m i) F.mat_adj)

/-- Basis change by Fourier synthesis. -/
def change : BasisChange A A := ⟨_,_,F.mat_adj,F.adj_mat⟩

theorem unitary : F.change.Unitary := rfl

def gate [Live A] {e : Env} : Gate e A A :=
  ⟨_, .unitary F.unitary⟩

@[simp] theorem gate_change [Live A] {e : Env} :
    (F.gate (e:=e)).change = F.change := rfl

variable {B : Slot}

/-- Pull a relabeling between two abelian alphabets through Fourier
matrices; the character relabeling need not respect any group structure
on the numbering. -/
theorem reindex [∀ i, AddCommGroup (B i)] (G : Spectrum B)
    (σ : Reindex A B) (h : ∀ i x y, σ i (x+y) = σ i x + σ i y) :
    ∃ τ : Reindex A B, (BasisChange.perm σ).mul F.change =
        G.change.mul (.perm τ) := by
  let e (i) : A i ≃+ B i := ⟨σ i,h i⟩
  let c (i) : AddChar (A i) ℂ ≃ AddChar (B i) ℂ := {
    toFun χ := χ.compAddMonoidHom (e i).symm.toAddMonoidHom
    invFun χ := χ.compAddMonoidHom (e i).toAddMonoidHom
    left_inv χ := by ext; simp
    right_inv χ := by ext; simp }
  let τ : Reindex A B := fun i => (F.char i).trans ((c i).trans (G.char i).symm)
  refine ⟨τ, BasisChange.ext ?_⟩
  change σ.mat ℂ ◆ F.mat = G.mat ◆ τ.mat ℂ
  ext i x y
  simp only [Mat.mm_apply, Reindex.mat_mm_apply, Reindex.mm_mat_apply, mat_apply,
    Shape.dim, σ.card_eq, τ, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- Controlled translation becomes a diagonal phase. -/
theorem control (f : ∀ i, B i → A i)
    (σ : Reindex (B * A) (B * A))
    (h : ∀ i p, σ i p = (p.1,p.2 + f i p.1)) :
    ∃ d : BasisChange (B * A) (B * A),
      d.Unitary ∧
      (BasisChange.perm σ).mul ((BasisChange.refl B).kron F.change)
        = ((BasisChange.refl B).kron F.change).mul d ∧
      d.mat = fun i => Matrix.diagonal (fun p => F.char i p.2 (-(f i p.1))) := by
  let k := (BasisChange.refl B).kron F.change
  have uk : k.Unitary := .kron .refl F.unitary
  refine ⟨k.symm.mul ((BasisChange.perm σ).mul k), uk.symm.mul (.mul (.perm _) uk),?_,?_⟩
  · apply BasisChange.ext
    exact (k.mi_assoc _).symm
  apply k.inj.cancel
  simp only [BasisChange.mul_mat, BasisChange.symm_mat, BasisChange.perm_mat, k.mi_assoc]
  change σ.mat ℂ ◆ ((1 : Op B B) ⍟ F.mat) = ((1 : Op B B) ⍟ F.mat) ◆ _
  ext i p q
  have si : (σ i).symm p = (p.1,p.2 + -(f i p.1)) :=
    (Equiv.symm_apply_eq _).mpr (by rw [h]; simp)
  simp only [Mat.mm_apply, Reindex.mat_mm_apply, si, Mat.kron_apply, Matrix.mul_diagonal,
    mat_apply, AddChar.map_add_eq_mul, Mat.one_apply, Matrix.one_apply]
  split_ifs with eq
  · rw [eq]; ring
  · simp

end Spectrum

namespace Cross

variable (A : Slot) [∀ i, AddCommGroup (A i)]

/-- Plot pair (X,P) in (X,Y) coordinates, P=Y-X. -/
def XP : Reindex (A * A) (A * A) :=
  fun _ => {
    toFun p := (p.1,p.2+p.1)
    invFun p := (p.1,p.2-p.1)
    left_inv _ := by simp
    right_inv _ := by simp }

/-- Plot pair (P,Y) in (X,Y) coordinates, P=Y-X. -/
def PY : Reindex (A * A) (A * A) :=
  fun _ => {
    toFun p := (p.2-p.1,p.2)
    invFun p := (p.2-p.1,p.2)
    left_inv _ := by simp
    right_inv _ := by simp }

/-- Reflection shear, Y ← X−Y. -/
def reflY : Reindex (A * A) (A * A) :=
  fun _ => {
    toFun p := (p.1,p.1-p.2)
    invFun p := (p.1,p.1-p.2)
    left_inv _ := by simp
    right_inv _ := by simp }

def neg : Reindex A A := fun _ => Equiv.neg _

@[simp] theorem XP_apply (i p) : XP A i p = (p.1,p.2+p.1) := rfl
@[simp] theorem XP_symm_apply (i p) : (XP A i).symm p = (p.1,p.2-p.1) := rfl
@[simp] theorem PY_apply (i p) : PY A i p = (p.2-p.1,p.2) := rfl
@[simp] theorem PY_symm_apply (i p) : (PY A i).symm p = (p.2-p.1,p.2) := rfl
@[simp] theorem reflY_apply (i p) : reflY A i p = (p.1,p.1-p.2) := rfl
@[simp] theorem reflY_symm_apply (i p) : (reflY A i).symm p = (p.1,p.1-p.2) := rfl
@[simp] theorem neg_apply (i p) : neg A i p = -p := rfl
@[simp] theorem neg_symm_apply (i p) : (neg A i).symm p = -p := rfl

theorem reflY_eq :
    reflY A = ((Reindex.refl A).mul (neg A)).trans (XP A) := by
  funext i; ext p : 1
  change (p.1,p.1-p.2) = (p.1,-p.2+p.1)
  rw [sub_eq_add_neg, add_comm]

end Cross

/-- Plane coordinates: lower then upper. When crossing endpoints,
continue through the wire in Fourier basis. -/
def Ambient.plane (a : Ambient) (A : Slot) [Live A]
    [∀ i, AddCommGroup (A i)] (l u : ℝ) : Core a.env A :=
  if l ≤ u then a.ghz A l u else
    (a.ghz A u l).act (default : Spectrum A).gate

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
