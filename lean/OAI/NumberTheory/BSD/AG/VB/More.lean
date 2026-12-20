module
public import OAI.NumberTheory.BSD.AG.VB.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.Block
import Mathlib.Order.Filter.Finite

/-!
# Vector bundle operations

Object-level definitions. We keep strict compatibility with pullback, in
particular for `prod`/`pi` by the pointwise assemble trick as for `triv`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG
open Filter Topology
open scoped Matrix Kronecker

namespace VB
variable {X Y : Space} {E F G : VB X}

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Type*} [CommRing A]

def tensorFrame (a : (Matrix ι ι A)ˣ) (b : (Matrix κ κ A)ˣ) :
    (Matrix (ι × κ) (ι × κ) A)ˣ where
  val := a.val ⊗ₖ b.val
  inv := (a⁻¹).val ⊗ₖ (b⁻¹).val
  val_inv := by simp [← Matrix.mul_kronecker_mul]
  inv_val := by simp [← Matrix.mul_kronecker_mul]

def twistFrame (a : (Matrix ι ι A)ˣ) (u : Aˣ) : (Matrix ι ι A)ˣ where
  val := u.val • a.val
  inv := (u⁻¹).val • (a⁻¹).val
  val_inv := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp
  inv_val := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp

def dualFrame (a : (Matrix ι ι A)ˣ) : (Matrix ι ι A)ˣ where
  val := ((a⁻¹).val)ᵀ
  inv := a.valᵀ
  val_inv := by rw [← Matrix.transpose_mul]; simp
  inv_val := by rw [← Matrix.transpose_mul]; simp

end

@[implicit_reducible] def tensor (E F : VB X) : VB X where
  ι := E.ι × F.ι
  frame p := tensorFrame (E.frame p) (F.frame p)
  coherence p := by
    filter_upwards [E.coherence p, F.coherence p] with q h k
    change MatReg q ((_ ⊗ₖ _) * (_ ⊗ₖ _)) ∧ MatReg q ((_ ⊗ₖ _) * (_ ⊗ₖ _))
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    exact ⟨fun i j => (h.1 i.1 j.1).mul (k.1 i.2 j.2),
      fun i j => (h.2 i.1 j.1).mul (k.2 i.2 j.2)⟩

@[implicit_reducible] def twist (E : VB X) (L : Line X) : VB X where
  ι := E.ι
  frame p := twistFrame (E.frame p) (L.frame p)
  coherence p := by
    filter_upwards [E.coherence p, L.coherence p] with q h k
    change MatReg q (((_ : Val X) • _) * ((_ : Val X) • _)) ∧
      MatReg q (((_ : Val X) • _) * ((_ : Val X) • _))
    constructor
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      exact h.1.smul k.1
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      exact h.2.smul k.2

@[implicit_reducible] def dual (E : VB X) : VB X where
  ι := E.ι
  frame p := dualFrame (E.frame p)
  coherence p := by
    filter_upwards [E.coherence p] with q h
    change MatReg q (_ᵀ * _ᵀ) ∧ MatReg q (_ᵀ * _ᵀ)
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul]
    exact ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩

/-- Internal Hom, with section coordinates indexed by target then source. -/
@[implicit_reducible] def hom (E F : VB X) : VB X := F.tensor E.dual

theorem tensor_pull (E F : VB X) (f : AG.Hom Y X) :
    (E.tensor F).pull f = (E.pull f).tensor (F.pull f) := rfl

theorem twist_pull (E : VB X) (L : Line X) (f : AG.Hom Y X) :
    (E.twist L).pull f = (E.pull f).twist (L.pull f) := rfl

theorem dual_pull (E : VB X) (f : AG.Hom Y X) :
    E.dual.pull f = (E.pull f).dual := rfl

theorem isMat_twist (L : Line X) (M : Matrix F.ι E.ι (Val X)) :
    IsMat (E.twist L) (F.twist L) M ↔ IsMat E F M := by
  apply forall_congr'
  intro p
  change MatReg p
    ((((L.frame p)⁻¹).val • ((F.frame p)⁻¹).val) * M * ((L.frame p).val • (E.frame p).val)) ↔ _
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul]
  rfl

def Hom.twist (f : E ⟶ᵥ F) (L : Line X) : E.twist L ⟶ᵥ F.twist L :=
  ⟨f.fiber, (isMat_twist L _).mpr f.regular⟩

theorem SES.twist {f : E ⟶ᵥ F} {g : F ⟶ᵥ G} (h : SES f g) (L : Line X) :
    SES (f.twist L) (g.twist L) :=
  ⟨h.inj, h.exact, h.surj⟩

/-! ## Direct sums -/

def evalFrame {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : Point X) (a : (Matrix ι ι (Val X))ˣ) : (Matrix ι ι q.R)ˣ :=
  Units.map (Val.eval q.x).mapMatrix.toMonoidHom a

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def piFrame {A : Type*} [CommRing A] {m : ι → Type}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (a : ∀ i, (Matrix (m i) (m i) A)ˣ) :
    (Matrix (Sigma m) (Sigma m) A)ˣ where
  val := Matrix.blockDiagonal' (fun i => (a i).val)
  inv := Matrix.blockDiagonal' (fun i => ((a i)⁻¹).val)
  val_inv := by
    rw [← Matrix.blockDiagonal'_mul]
    simp only [Units.mul_inv]
    exact Matrix.blockDiagonal'_one
  inv_val := by
    rw [← Matrix.blockDiagonal'_mul]
    simp only [Units.inv_mul]
    exact Matrix.blockDiagonal'_one

def piFrameAt (B : ι → VB X) (p : Point X) :
    (Matrix ((i : ι) × (B i).ι) ((i : ι) × (B i).ι) (Val X))ˣ :=
  assembleUnit fun q => piFrame (fun i => evalFrame q ((B i).frame p))

theorem piFrameAt_eq (B : ι → VB X) (p : Point X) :
    piFrameAt B p = piFrame (fun i => (B i).frame p) := by
  apply Units.ext
  apply mat_ext
  intro q
  symm
  exact Matrix.blockDiagonal'_map _ _ (map_zero (Val.eval q.x))

omit [Fintype ι] in
theorem matReg_blockDiagonal' {m n : ι → Type} {p : Point X}
    {M : ∀ i, Matrix (m i) (n i) (Val X)} (h : ∀ i, MatReg p (M i)) :
    MatReg p (Matrix.blockDiagonal' M) := by
  rintro ⟨i, j⟩ ⟨k, l⟩
  by_cases he : i = k
  · subst k
    rw [Matrix.blockDiagonal'_apply_eq]
    exact h i _ _
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ he]
    exact AG.RegAt.zero

@[implicit_reducible] def pi (B : ι → VB X) : VB X where
  ι := (i : ι) × (B i).ι
  frame p := piFrameAt B p
  coherence p := by
    filter_upwards [eventually_all.mpr (fun i => (B i).coherence p)] with q h
    rw [piFrameAt_eq, piFrameAt_eq]
    simp only [piFrame, Units.val_mk, Units.inv_mk]
    rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    exact ⟨matReg_blockDiagonal' (fun i => (h i).1), matReg_blockDiagonal' (fun i => (h i).2)⟩

theorem pi_pull (B : ι → VB X) (f : AG.Hom Y X) :
    (pi B).pull f = pi (fun i => (B i).pull f) := rfl
end

section

def prodFrame {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Type*} [CommRing A]
    (a : (Matrix ι ι A)ˣ) (b : (Matrix κ κ A)ˣ) :
    (Matrix (ι ⊕ κ) (ι ⊕ κ) A)ˣ where
  val := Matrix.fromBlocks a.val 0 0 b.val
  inv := Matrix.fromBlocks ((a⁻¹).val) 0 0 ((b⁻¹).val)
  val_inv := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  inv_val := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

def prodFrameAt (E F : VB X) (p : Point X) :
    (Matrix (E.ι ⊕ F.ι) (E.ι ⊕ F.ι) (Val X))ˣ :=
  assembleUnit fun q => prodFrame (evalFrame q (E.frame p)) (evalFrame q (F.frame p))

theorem prodFrameAt_eq (E F : VB X) (p : Point X) :
    prodFrameAt E F p = prodFrame (E.frame p) (F.frame p) := by
  apply Units.ext
  apply mat_ext
  intro q
  symm
  change (Matrix.fromBlocks _ _ _ _).map _ = _
  rw [Matrix.fromBlocks_map, Matrix.map_zero, Matrix.map_zero]
  · rfl
  all_goals simp

theorem matReg_fromBlocks {m n m' n' : Type} {p : Point X}
    {A : Matrix m n (Val X)} {B : Matrix m n' (Val X)}
    {C : Matrix m' n (Val X)} {D : Matrix m' n' (Val X)}
    (ha : MatReg p A) (hb : MatReg p B) (hc : MatReg p C) (hd : MatReg p D) :
    MatReg p (Matrix.fromBlocks A B C D) := by
  rintro (i|i) (j|j)
  · exact ha _ _
  · exact hb _ _
  · exact hc _ _
  · exact hd _ _

@[implicit_reducible] def prod (E F : VB X) : VB X where
  ι := E.ι ⊕ F.ι
  frame p := prodFrameAt E F p
  coherence p := by
    filter_upwards [E.coherence p, F.coherence p] with q h k
    simp only [prodFrameAt_eq, prodFrame, Units.val_mk, Units.inv_mk, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact ⟨matReg_fromBlocks h.1 MatReg.zero MatReg.zero k.1,
      matReg_fromBlocks h.2 MatReg.zero MatReg.zero k.2⟩

theorem prod_pull (E F : VB X) (f : AG.Hom Y X) :
    (E.prod F).pull f = (E.pull f).prod (F.pull f) := rfl

end

@[simp] theorem rank_tensor (E F : VB X) : (E.tensor F).rank = E.rank * F.rank :=
  Fintype.card_prod _ _

@[simp] theorem rank_twist (E : VB X) (L : Line X) : (E.twist L).rank = E.rank := rfl

@[simp] theorem rank_dual (E : VB X) : E.dual.rank = E.rank := rfl

@[simp] theorem rank_hom (E F : VB X) : (E.hom F).rank = F.rank * E.rank := rank_tensor F _

@[simp] theorem rank_prod (E F : VB X) : (E.prod F).rank = E.rank + F.rank :=
  Fintype.card_sum

@[simp] theorem rank_pi {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → VB X) :
    (pi B).rank = ∑ i, (B i).rank :=
  Fintype.card_sigma

end VB
end OAI.NumberTheory.BSD.AG
