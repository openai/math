module

import Mathlib.Data.Rat.Star

public import OAI.NumberTheory.BSD.C05.Mark.Alg
public import OAI.NumberTheory.BSD.C05.QEmb.Width

/-!
# Algebraic operations on marker labels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD

variable {M : MarkAlg} {ι κ σ : Type}

namespace MarkAlg.Lbl
section
variable [Finite ι] [Finite κ]

/-- Pullback for an embedding of the column space. -/
def lift (a : M.Lbl ι) (e : QEmb ι κ) : M.Lbl κ := a.pull (e.M ℚ)

/-- Lift along an embedding of axes. -/
def pad (a : M.Lbl ι) (e : ι ↪ κ) : M.Lbl κ := a.lift (.pad e)

@[simp] lemma wt_lift (a : M.Lbl ι) (e : QEmb ι κ) :
    (a.lift e).wt = a.wt.lift e := rfl

@[simp] lemma wt_pad (a : M.Lbl ι) (e : ι ↪ κ) :
    (a.pad e).wt = a.wt.pad e := Herm.lift_pad _ _

end

section
variable [Finite ι]

lemma wt_nonneg {a : M.Lbl ι} (ha : a.val ≠ 0) : 0 ≤ a.wt :=
  M.wt_nonneg a.mem ha

variable (a b : M.Lbl ι) (r : Kalg)

lemma scalar_mul :
    M.scalar ι r * a = r • a :=
  Lbl.ext (zero_add _) (by simp [Algebra.smul_def])

lemma addRel_add (hw : a.wt = b.wt) : a.AddRel b (a.add b hw) :=
  ⟨hw, rfl, rfl⟩

lemma addRel_zero_left : (M.zero a.wt).AddRel a a :=
  ⟨rfl, rfl, zero_add _⟩

lemma addRel_zero_right : a.AddRel (M.zero a.wt) a :=
  ⟨rfl, rfl, add_zero _⟩

lemma addRel_neg : a.AddRel (-a) (M.zero a.wt) :=
  ⟨rfl, rfl, add_neg_cancel _⟩

lemma addRel_zero (W : Herm ι ℚ) :
    (M.zero W).AddRel (M.zero W) (M.zero W) :=
  addRel_zero_left (M.zero W)

variable {a b} {c : M.Lbl ι}

lemma AddRel.comm (h : a.AddRel b c) : b.AddRel a c :=
  ⟨h.1.symm, h.1.symm.trans h.2.1, by rw [add_comm, h.2.2]⟩

lemma AddRel.mul_left (h : a.AddRel b c) (d : M.Lbl ι) :
    (d * a).AddRel (d * b) (d * c) :=
  ⟨congrArg (d.wt + ·) h.1, congrArg (d.wt + ·) h.2.1,
   by simp [← mul_add, h.2.2]⟩

lemma AddRel.mul_right (h : a.AddRel b c) (d : M.Lbl ι) :
    (a * d).AddRel (b * d) (c * d) := by
  rw [mul_comm a d, mul_comm b d, mul_comm c d]
  exact h.mul_left d

lemma Pair.symm (h : a.Pair b) : b.Pair a := ⟨h.1.symm, h.2.symm⟩

lemma Pencil.pair (h : a.Pencil b) : a.Pair b := h.1

lemma Pencil.wt_eq (h : a.Pencil b) : a.wt = b.wt := h.1.1

lemma Pencil.symm (h : a.Pencil b) : b.Pencil a :=
  ⟨h.1.symm, h.wt_eq ▸ h.2⟩
end

end MarkAlg.Lbl

namespace Herm
variable {W : Herm ι ℚ}

lemma RankOne.nonneg [Finite ι] (h : W.RankOne) : 0 ≤ W := by
  cases nonempty_fintype ι
  obtain ⟨_, v, ht, _, rfl⟩ := h
  rw [nonneg_iff, mat_smul, mat_outer]
  exact (Matrix.posSemidef_vecMulVec_self_star v).smul ht.le

open Matrix

lemma RankOne.lift [Finite ι] [Finite κ] (h : W.RankOne) (e : QEmb ι κ) :
    (W.lift e).RankOne := by
  cases nonempty_fintype ι
  obtain ⟨t, v, ht, hv, rfl⟩ := h
  refine ⟨t, e.M ℚ *ᵥ v, ht, ?_, ?_⟩
  · exact fun he => hv (e.M_injective (by rw [he, mulVec_zero]))
  · rw [lift_smul, lift_outer]

lemma RankOne.pad [Finite ι] [Finite κ] (h : W.RankOne) (e : ι ↪ κ) :
    (W.pad e).RankOne := by rw [← lift_pad]; exact h.lift _

end Herm

namespace MarkAlg.Lbl

section Pull
variable [Finite ι] [Finite κ] (a b : M.Lbl ι) (r : Kalg)
  (m : Matrix κ ι ℚ)

lemma one_pull : (1 : M.Lbl ι).pull m = 1 := by
  cases nonempty_fintype ι
  ext <;> simp

lemma mul_pull : (a * b).pull m = a.pull m * b.pull m := by
  cases nonempty_fintype ι
  ext <;> simp [Matrix.mul_add, Matrix.add_mul]

lemma smul_pull : (r • a).pull m = r • a.pull m :=
  Lbl.ext rfl (map_smul (M.pull m) r a.val)

lemma scalar_pull : (M.scalar ι r).pull m = M.scalar κ r := by
  rw [scalar, scalar, smul_pull, one_pull]

@[simp] lemma pull_one [DecidableEq ι] : a.pull (1 : Matrix ι ι ℚ) = a :=
  Lbl.ext (by cases nonempty_fintype ι; ext; simp) (M.pull_one a.mem)

variable {a b}
lemma AddRel.pull {c : M.Lbl ι} (h : a.AddRel b c) :
    (a.pull m).AddRel (b.pull m) (c.pull m) :=
  ⟨by rw [wt_pull, wt_pull, h.1], by rw [wt_pull, wt_pull, h.2.1],
    by rw [val_pull, val_pull, val_pull, ← map_add, h.2.2]⟩

lemma Pair.pull (h : a.Pair b) : (a.pull m).Pair (b.pull m) :=
  ⟨by rw [wt_pull, wt_pull, h.1], h.2.map (M.pull m).toRingHom⟩

end Pull

lemma pull_pull [Finite ι] [Fintype κ] [Finite σ]
    (a : M.Lbl ι) (m : Matrix κ ι ℚ) (n : Matrix σ κ ℚ) :
    (a.pull m).pull n = a.pull (n * m) :=
  Lbl.ext (by cases nonempty_fintype ι; ext; simp [Matrix.mul_assoc])
    (M.pull_mul n m a.val).symm

variable [Finite ι] [Finite κ] [Finite σ] (a b : M.Lbl ι) (r : Kalg)

section
variable (e : QEmb ι κ)

@[simp] lemma one_lift : (1 : M.Lbl ι).lift e = 1 :=
  one_pull _

lemma mul_lift : (a * b).lift e = a.lift e * b.lift e :=
  mul_pull ..

lemma smul_lift : (r • a).lift e = r • a.lift e :=
  smul_pull ..

@[simp] lemma scalar_lift : (M.scalar ι r).lift e = M.scalar κ r :=
  scalar_pull ..

variable {a b}
lemma AddRel.lift {c : M.Lbl ι} (h : a.AddRel b c) :
    (a.lift e).AddRel (b.lift e) (c.lift e) :=
  h.pull _

lemma Pair.lift (h : a.Pair b) : (a.lift e).Pair (b.lift e) :=
  h.pull _

lemma Pencil.lift (h : a.Pencil b) : (a.lift e).Pencil (b.lift e) :=
  ⟨h.1.lift e, h.2.lift e⟩
end

section
variable (e : ι ↪ κ)

@[simp] lemma one_pad : (1 : M.Lbl ι).pad e = 1 :=
  one_pull _

lemma mul_pad : (a * b).pad e = a.pad e * b.pad e :=
  mul_pull ..

lemma smul_pad : (r • a).pad e = r • a.pad e :=
  smul_pull ..

@[simp] lemma scalar_pad : (M.scalar ι r).pad e = M.scalar κ r :=
  scalar_pull ..

variable {a b}
lemma AddRel.pad {c : M.Lbl ι} (h : a.AddRel b c) :
    (a.pad e).AddRel (b.pad e) (c.pad e) :=
  h.pull _

lemma Pair.pad (h : a.Pair b) : (a.pad e).Pair (b.pad e) :=
  h.pull _

lemma Pencil.pad (h : a.Pencil b) : (a.pad e).Pencil (b.pad e) :=
  h.lift _
end

@[simp] lemma lift_id : a.lift (.id ι) = a := by
  classical
  rw [lift, QEmb.M_id, pull_one]

lemma lift_lift (e : QEmb ι κ) (f : QEmb κ σ) :
    (a.lift e).lift f = a.lift (f.comp e) := by
  cases nonempty_fintype κ
  rw [lift, lift, lift, QEmb.M_comp, pull_pull]

@[simp] lemma pad_refl : a.pad (.refl ι) = a := a.lift_id

lemma pad_pad (e : ι ↪ κ) (f : κ ↪ σ) :
    (a.pad e).pad f = a.pad (e.trans f) := by
  rw [pad, pad, pad, lift_lift, QEmb.pad_trans]

lemma lift_pad (e : ι ↪ κ) :
    a.lift (.pad e) = a.pad e := rfl

end MarkAlg.Lbl
end OAI.NumberTheory.BSD
