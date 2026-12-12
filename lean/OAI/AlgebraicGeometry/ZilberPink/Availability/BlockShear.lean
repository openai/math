module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.MatrixCost
public import OAI.NumberTheory.Transcendence.Groups.RSys.Biprod

/-! Upper block shears (as also e.g. Groups.RSys.Entry). -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

variable {K : Type} [CommRing K]
variable {i j : Type} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
variable (A : Matrix i j K)

def slant : GL (i ⊕ j) K where
  val := fromBlocks 1 A 0 1
  inv := fromBlocks 1 (-A) 0 1
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

def wing : Matrix (i ⊕ j) j K := fromRows A 1
def nook : Matrix i (i ⊕ j) K := fromCols 1 (-A)

lemma slant_val : (slant A).val = fromBlocks 1 A 0 1 := rfl
lemma slant_cols : (slant A).val = fromCols (matInl i j K) (wing A) := by
  ext (_|_) (_|_) <;> rfl
lemma slant_rows : (slant A)⁻¹.val = fromRows (nook A) (matSnd i j K) := by
  ext (_|_) (_|_) <;> rfl

lemma slant_inl : (slant A).val * matInl i j K = matInl i j K := by
  rw [slant_cols, cols_mul_matInl]
lemma snd_slant : matSnd i j K * (slant A).val = matSnd i j K := by
  rw [matSnd_mul]
  ext _ (_|_) <;> rfl

omit [DecidableEq j] in
lemma nook_inl : nook A * matInl i j K = 1 := cols_mul_matInl ..
omit [DecidableEq i] in
lemma snd_wing : matSnd i j K * wing A = 1 := matSnd_mul_rows ..

lemma wing_snd :
    wing A * matSnd i j K + matInl i j K * nook A = 1 := by
  have := (slant A).mul_inv
  change (slant A).val * (slant A)⁻¹.val = 1 at this
  rwa [slant_cols, slant_rows, fromCols_mul_fromRows, add_comm] at this

omit [DecidableEq j] in
lemma eq_nook {r : Matrix i (i ⊕ j) K} (h : r * matInl i j K = 1) :
    r = nook (-r.toCols₂) := by
  rw [nook, neg_neg, ← h, mul_matInl, fromCols_toCols]

omit [DecidableEq i] in
lemma eq_wing {r : Matrix (i ⊕ j) j K} (h : matSnd i j K * r = 1) :
    r = wing (r.toRows₁) := by
  rw [wing, ← h, matSnd_mul, fromRows_toRows]

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
  [Readout V K] [Nontrivial K] {p : V → Prop} [AddCut p] [OneCut p]
variable {A}

omit [DecidableEq i] [Fintype i] [Fintype j] in
lemma MaxEntry.wing (h : MaxEntry p A) : MaxEntry p (Availability.wing A) :=
  h.fromRows .one

omit [DecidableEq j] [Fintype i] [Fintype j] in
lemma MaxEntry.nook (h : MaxEntry p A) : MaxEntry p (Availability.nook A) :=
  MaxEntry.one.fromCols h.neg

lemma MaxEntry.slant (h : MaxEntry p A) : Both p (Availability.slant A) :=
  ⟨MaxEntry.one.fromBlocks h .zero .one,
   MaxEntry.one.fromBlocks h.neg .zero .one⟩

omit [Fintype i] [Fintype j]
omit [DecidableEq j] in
lemma max_inl : MaxEntry p (matInl i j K) := MaxEntry.one.fromRows .zero
omit [DecidableEq j] in
lemma max_fst : MaxEntry p (matFst i j K) := MaxEntry.one.fromCols .zero
omit [DecidableEq i] in
lemma max_inr : MaxEntry p (matInr i j K) := MaxEntry.zero.fromRows .one
omit [DecidableEq i] in
lemma max_snd : MaxEntry p (matSnd i j K) := MaxEntry.zero.fromCols .one

end OAI.AlgebraicGeometry.ZilberPink.Availability
