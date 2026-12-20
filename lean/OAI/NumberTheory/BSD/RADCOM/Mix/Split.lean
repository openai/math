module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Width
public import OAI.NumberTheory.BSD.RADCOM.HMat.Scale

/-! Splitting markers and auxiliary variables. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix.Frame

variable {a : ℕ} {b : Frame a} {Q R A B d : HMat ℕ}

abbrev front (b : Frame a) : Frame a := ⟨b.mark,∅⟩
abbrev rear (b : Frame a) : Frame a := ⟨∅,b.slots⟩

lemma front_rear (b : Frame a) : b.front ⊔ b.rear = b := b.split
lemma Valid.apart (h : b.Valid) : b.front.Apart b.rear := h.split

@[simp] lemma axes_front (b : Frame a) : b.front.axes = b.mark := by simp [front]
@[simp] lemma axes_rear (b : Frame a) : b.rear.axes = b.aux := by simp [rear, aux]

/-- The width is the sum of its diagonal blocks. -/
def Split (b : Frame a) (Q : HMat ℕ) : Prop :=
  Q.onSet b.mark + Q.onSet b.aux = Q

lemma Split.add (h : b.Split Q) (k : b.Split R) : b.Split (Q+R) := by
  rw [Split, HMat.onSet_add, HMat.onSet_add, add_add_add_comm, h, k]

lemma Split.sub (h : b.Split Q) (k : b.Split R) : b.Split (Q-R) := by
  rw [Split, HMat.onSet_sub, HMat.onSet_sub, sub_add_sub_comm, h, k]

lemma Valid.split_front (h : b.Valid) (hA : A.On b.mark) : b.Split A := by
  rw [Split, hA.onSet_eq, hA.onSet_eq_zero h.disj, add_zero]


lemma Valid.split_rear (h : b.Valid) (hB : B.On b.aux) : b.Split B := by
  rw [Split, hB.onSet_eq, hB.onSet_eq_zero h.disj.symm, zero_add]

lemma Valid.split_add (h : b.Valid) (hA : A.On b.mark) (hB : B.On b.aux) :
    b.Split (A+B) :=
  (h.split_front hA).add (h.split_rear hB)

lemma Valid.front_add (h : b.Valid) (hA : A.On b.mark) (hB : B.On b.aux) :
    (A+B).onSet b.mark = A := by
  rw [HMat.onSet_add, hA.onSet_eq, hB.onSet_eq_zero h.disj.symm, add_zero]

lemma Valid.rear_add (h : b.Valid) (hA : A.On b.mark) (hB : B.On b.aux) :
    (A+B).onSet b.aux = B := by
  rw [HMat.onSet_add, hB.onSet_eq, hA.onSet_eq_zero h.disj, zero_add]

lemma Valid.ok_split (h : b.Valid) (hA : b.front.OK A) (hB : b.rear.OK B) :
    b.OK (A+B) :=
  b.front_rear ▸ (hA.add hB h.apart)

lemma OK.exists_split (hq : b.OK Q) :
    ∃ R, b.OK R ∧ b.Split R ∧ R.onSet b.mark = Q.onSet b.mark ∧
      (b.mark = ∅ → R = Q) := by
  have ha := hq.width_mark.on
  have hb := hq.width_aux.on
  refine ⟨_, hq.valid.ok_split hq.mark hq.aux, hq.valid.split_add ha hb,
    hq.valid.front_add ha hb, fun h => ?_⟩
  have k : Q.On b.aux := by simpa [axes,h] using hq.on
  exact hq.valid.split_rear k

end OAI.NumberTheory.BSD.RADCOM.Mix.Frame
