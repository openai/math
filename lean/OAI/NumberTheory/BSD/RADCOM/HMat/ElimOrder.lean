module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Elim
public import OAI.NumberTheory.BSD.RADCOM.HMat.Support
import OAI.NumberTheory.BSD.RADCOM.HMat.Schur
import OAI.NumberTheory.BSD.RADCOM.QMat.Tactic

/-!
# Eliminating variables

If `A` is positive definite on finite axes `s`, then `A.elimOn s`
is the greatest form not involving those axes dominated by `A`.
We also give its variational characterization.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.HMat

variable {ι κ : Type} {s t : Finset ι} {A B : HMat ι}

theorem elimOn_eq_schur (A : HMat ι) (s) :
    A.elimOn s = (A.restr s).schur (QMat.pick s * A.mat) A := rfl

theorem On.pull_congr (ha : A.On s) {X Y : QMat ι κ}
    (h : ∀ i ∈ s, ∀ j, X i j = Y i j) : A.pull X = A.pull Y := by
  have e : QMat.pick s * X = QMat.pick s * Y :=
    QMat.ext fun i j => by simpa using h i.val i.prop j
  rw [← ha.restr_pull_pick, ← pull_mul, ← pull_mul, e]

theorem elimOn_add_of_disjoint (A : HMat ι) (hb : B.On t) (hd : Disjoint s t) :
    (A + B).elimOn s = A.elimOn s + B := by
  have hz : QMat.pick s * B.mat = 0 := by
    refine QMat.ext fun i j => ?_
    rw [QMat.pick_mul_apply, hb.rows.eq_zero (Finset.disjoint_left.mp hd i.prop)]
    rfl
  have hr : B.restr s = 0 := ext (by rw [mat_restr, hz, QMat.zero_mul]; rfl)
  rw [elimOn_eq_schur, elimOn_eq_schur, add_restr, hr, add_zero, mat_add,
    QMat.mul_add, hz, add_zero, schur, schur]
  abel

theorem On.elimOn (ha : A.On t) (s : Finset ι) : (A.elimOn s).On t := by
  rw [elimOn_eq_schur, schur]
  exact ha.sub (on_pull _ (ha.cols.mul _))

@[simp] theorem elimOn_empty (A : HMat ι) : A.elimOn ∅ = A := by
  have hz : QMat.pick (∅ : Finset ι) * A.mat = 0 :=
    QMat.ext fun i => (Finset.notMem_empty _ i.prop).elim
  rw [elimOn_eq_schur, hz, schur_zero]

namespace PosDefOn

theorem elimOn_le (ha : A.PosDefOn s) : A.elimOn s ≤ A :=
  schur_le ha.restr

theorem pick_mul_elimOn (ha : A.PosDefOn s) :
    QMat.pick s * (A.elimOn s).mat = 0 := by
  rw [elimOn_eq_schur, mat_schur]
  have h := ha.restr.mul_inv
  rw [mat_restr] at h
  qmat [h]

theorem elimOn_on [DecidableEq ι] (ha : A.PosDefOn s)
    (hs : A.On (s ∪ t)) : (A.elimOn s).On t := by
  apply on_of_rows
  intro i j hij
  rcases Finset.mem_union.mp ((hs.elimOn s).rows hij) with h|h
  · exact (hij (by
      have := QMat.pick_mul_apply s (A.elimOn s).mat ⟨i,h⟩ j
      rw [ha.pick_mul_elimOn] at this
      exact this.symm)).elim
  exact h

theorem elimOn_eq_zero (ha : A.PosDefOn s) (hs : A.On s) :
    A.elimOn s = 0 := by
  classical
  have h := ha.elimOn_on (t := ∅) (by simpa using hs)
  exact ext_on h (on_zero _) fun i hi => (Finset.notMem_empty _ hi).elim

/-- The value of the eliminated form is attained by changing the variables in `s`. -/
theorem elimOn_attains (ha : A.PosDefOn s) (Y : QMat ι κ) :
    ∃ X : QMat ι κ, (∀ i ∉ s, ∀ j, X i j = Y i j) ∧
      (A.elimOn s).pull Y = A.pull X := by
  refine ⟨Y + (QMat.pick s).adj * ((A.restr s).correction (QMat.pick s * A.mat) * Y), ?_, ?_⟩
  · intro i hi j
    rw [QMat.add_apply, ((QMat.cols_pick s).adj.mul _).eq_zero hi, add_zero]
  apply ext
  rw [mat_pull, mat_pull, elimOn_eq_schur, mat_schur_eq_add]
  have h := mul_correction ha.restr.isUnit (QMat.pick s * A.mat)
  rw [mat_restr] at h
  qmat [h]

/-- `A.elimOn s` is the greatest form away from `s` dominated by `A`. -/
theorem le_elimOn (ha : A.PosDefOn s) (hb : B.On t)
    (hd : Disjoint s t) (hle : B ≤ A) : B ≤ A.elimOn s := by
  refine le_iff.mpr fun y => ?_
  obtain ⟨x,hxy,he⟩ := ha.elimOn_attains y
  change (B.pull y).tr ≤ ((A.elimOn s).pull y).tr
  have e : B.pull x = B.pull y :=
    hb.pull_congr fun i hi => hxy i (Finset.disjoint_left.mp hd.symm hi)
  rw [he, ← e]
  exact le_iff.mp hle x

end PosDefOn
end OAI.NumberTheory.BSD.RADCOM.HMat
