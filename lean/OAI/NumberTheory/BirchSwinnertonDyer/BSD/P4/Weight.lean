module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PoleHeight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Weights
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsOps

/-! # Mean weights of primary letters

The pole weight bounds use uniform de Rham weights (over all
coefficient primes); the Euler characteristic can use a mean
computed at the particular coefficient prime.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

namespace Primary

open Classical

def lo (A : Primary) : ℤ :=
  if A.obj.DRWeights 0 0 then 0 else
  if Nonempty A.obj.ι ∧ A.obj.DRWeights 1 1 then 1 else 0

def mean (p : Nat.Primes) (A : Primary) : ℝ :=
  (A.obj.localRep p).totalWeight / (Fintype.card A.obj.ι : ℝ)

variable (p : Nat.Primes) (A : Primary)

lemma lo_nonneg : 0 ≤ A.lo := by unfold lo; split_ifs <;> decide
lemma lo_le_hi : A.lo ≤ A.hi := by
  have := A.one_le_height
  unfold lo hi
  split_ifs <;> omega

lemma weights : A.obj.DRWeights A.lo A.hi := by
  unfold lo hi
  split_ifs with h h'
  · exact h
  · exact h'.2.mono le_rfl (by exact_mod_cast A.one_le_height)
  · exact A.height_spec

lemma total_bounds :
    let w := (A.obj.localRep p).totalWeight
    let d := (Fintype.card A.obj.ι : ℤ)
    d * A.lo ≤ w ∧ w ≤ d * A.hi :=
  (A.weights.localRep p).totalWeight_bounds

lemma card_mul_mean :
    Fintype.card A.obj.ι * A.mean p = ((A.obj.localRep p).totalWeight : ℝ) := by
  by_cases h : Fintype.card A.obj.ι = 0
  · obtain ⟨l, r⟩ := A.total_bounds p
    simp [h] at l r
    simp [h, le_antisymm r l]
  · exact mul_div_cancel₀ _ (by exact_mod_cast h)

lemma mean_le_hi : A.mean p ≤ A.hi := by
  cases isEmpty_or_nonempty A.obj.ι
  · simpa [mean] using (A.lo_nonneg.trans A.lo_le_hi)
  · rw [← mul_le_mul_iff_right₀
      (show (0 : ℝ) < Fintype.card A.obj.ι by exact_mod_cast Fintype.card_pos),
      A.card_mul_mean]
    exact_mod_cast (A.total_bounds p).2

lemma lo_le_mean : (A.lo : ℝ) ≤ A.mean p := by
  cases isEmpty_or_nonempty A.obj.ι
  · have h : ¬ Nonempty A.obj.ι := not_nonempty_iff.mpr inferInstance
    simp [mean, lo, h]
  · rw [← mul_le_mul_iff_right₀
      (show (0 : ℝ) < Fintype.card A.obj.ι by exact_mod_cast Fintype.card_pos),
      A.card_mul_mean]
    exact_mod_cast (A.total_bounds p).1

lemma zero_of_pure (h : A.obj.DRWeights 0 0) :
    A.lo = 0 ∧ A.hi = 0 ∧ A.mean p = 0 := by
  have l := A.lo_le_mean p
  have u := A.mean_le_hi p
  simp [lo, hi, h] at l u ⊢
  exact le_antisymm u l

lemma one_of_pure [ne : Nonempty A.obj.ι] (h : A.obj.DRWeights 1 1) :
    A.lo = 1 ∧ A.hi = 1 ∧ A.mean p = 1 := by
  have h' : ¬ A.obj.DRWeights 0 0 := by
    intro hu
    have := le_trans (h.localRep p).totalWeight_bounds.1 (hu.localRep p).totalWeight_bounds.2
    simp [Fintype.card_pos.ne'] at this
  have l := A.lo_le_mean p
  have u := A.mean_le_hi p
  have hh : A.height = 1 := A.height_eq_one.mpr (h.mono zero_le_one le_rfl)
  simp [lo, hi, h', ne, h, hh] at l u ⊢
  exact le_antisymm u l

@[simp] lemma lo_triv (s : Shape) : (triv s).lo = 0 :=
  (zero_of_pure default _ (.trivial s)).1
@[simp] lemma hi_triv (s : Shape) : (triv s).hi = 0 :=
  (zero_of_pure default _ (.trivial s)).2.1
@[simp] lemma mean_triv (s : Shape) : (triv s).mean p = 0 :=
  (zero_of_pure p _ (.trivial s)).2.2

@[simp] lemma lo_tate : tate.lo = 1 :=
  (one_of_pure default tate (ne := ⟨()⟩) .tate).1
@[simp] lemma hi_tate : tate.hi = 1 :=
  (one_of_pure default tate (ne := ⟨()⟩) .tate).2.1
@[simp] lemma mean_tate : tate.mean p = 1 :=
  (one_of_pure p tate (ne := ⟨()⟩) .tate).2.2

end Primary

namespace Letter

def loInt (a : Letter) : ℤ := if a.neg then -a.prim.hi else a.prim.lo
def hiInt (a : Letter) : ℤ := if a.neg then -a.prim.lo else a.prim.hi
def lo (a : Letter) : ℝ := a.loInt
def hi (a : Letter) : ℝ := a.hiInt
def mean (p : Nat.Primes) (a : Letter) : ℝ :=
  if a.neg then -a.prim.mean p else a.prim.mean p

variable (p : Nat.Primes) (a : Letter) (A : Primary)

@[simp] lemma lo_plus : (plus A).lo = A.lo := rfl
@[simp] lemma hi_plus : (plus A).hi = A.hi := rfl
@[simp] lemma mean_plus : (plus A).mean p = A.mean p := rfl
@[simp] lemma lo_minus : (minus A).lo = -(A.hi : ℝ) := Int.cast_neg _
@[simp] lemma hi_minus : (minus A).hi = -(A.lo : ℝ) := Int.cast_neg _
@[simp] lemma mean_minus : (minus A).mean p = -(A.mean p) := rfl

@[simp] lemma lo_dual : a.dual.lo = -a.hi := by
  cases h : a.neg <;> simp [lo, loInt, hi, hiInt, h]
@[simp] lemma hi_dual : a.dual.hi = -a.lo := by
  rw [← neg_inj, ← lo_dual, dual_dual, neg_neg]
@[simp] lemma mean_dual : a.dual.mean p = -(a.mean p) := by
  cases h : a.neg <;> simp [mean, h]

lemma weights : a.coeff.DRWeights a.loInt a.hiInt := by
  rcases a with ⟨T, _|_⟩
  · exact T.weights
  · exact T.weights.dual

lemma mean_le_hi : a.mean p ≤ a.hi := by
  unfold mean hi hiInt
  split
  · rw [Int.cast_neg, neg_le_neg_iff]; exact Primary.lo_le_mean ..
  · exact Primary.mean_le_hi ..

lemma lo_le_mean : a.lo ≤ a.mean p := by simpa using a.dual.mean_le_hi p
lemma lo_le_hi : a.lo ≤ a.hi := (a.lo_le_mean default).trans (a.mean_le_hi default)

end Letter

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
