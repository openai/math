module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Good

/-! # Projector-respecting permutations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mold

open Filter Budget

structure Move (X Y : Mold) where
  ix (D : ℕ) : X.ix D ≃ Y.ix D
  grade : X.grade = Y.grade
  eq (D i j) : Y.id D (ix D i) (ix D j) = X.id D i j

variable {W X Y Z T U : Mold} {g : Ground}

namespace Move

variable (m : Move X Y)

def symm : Move Y X where
  ix D := (m.ix D).symm
  grade := m.grade.symm
  eq D i j := by rw [← m.eq]; simp

def mat : X.Mat Y := Mat.perm m.ix

lemma mat_src (D i j) : m.mat D i j = X.id D ((m.ix D).symm i) j := rfl

lemma mat_tgt (D i j) : m.mat D i j = Y.id D i (m.ix D j) := by
  rw [mat_src, ← m.eq, Equiv.apply_symm_apply]

lemma entries_mat : entries m.mat = entries X.id := by
  ext D x
  constructor
  · rintro ⟨i,j,rfl⟩
    exact entry_mem _ _ _
  · rintro ⟨i,j,rfl⟩
    exact ⟨m.ix D i,j, by simp [mat_src]⟩

lemma mat_comp {A : Z.Mat X} (ha : A.Good g) :
    ∀ᶠ D in divFilter, ∀ i j, (m.mat ⊚ₘ A) D i j = A D ((m.ix D).symm i) j :=
  ha.left.mono fun D h i j =>
    congrArg (fun M => M ((m.ix D).symm i) j) h

lemma comp_mat {B : Y.Mat Z} (hb : B.Good g) :
    ∀ᶠ D in divFilter, ∀ i j, (B ⊚ₘ m.mat) D i j = B D i (m.ix D j) := by
  filter_upwards [hb.right] with D h i j
  refine Eq.trans ?_ (congrArg (fun M => M i (m.ix D j)) h)
  simp [Mat.comp_apply, Matrix.mul_apply, mat_tgt]

lemma good (hx : X.Good g) (hy : Y.Good g) : m.mat.Good g := by
  refine Mat.good_mk hx hy m.grade (by rw [m.entries_mat]; exact hx.based) ?_ ?_
  · filter_upwards [m.comp_mat (Mat.good_id hy)] with D h
    ext i j
    exact (h i j).trans (m.mat_tgt D i j).symm
  · filter_upwards [m.mat_comp (Mat.good_id hx)] with D h
    ext i j
    exact h i j

lemma symm_mat (hx : X.Good g) (hy : Y.Good g) :
    m.symm.mat ⊚ₘ m.mat ≈ₘ X.id := by
  filter_upwards [m.symm.mat_comp (m.good hx hy)] with D h
  ext i j
  rw [h, mat_src]
  change X.id D ((m.ix D).symm (m.ix D i)) j = _
  simp

lemma mat_symm (hx : X.Good g) (hy : Y.Good g) :
    m.mat ⊚ₘ m.symm.mat ≈ₘ Y.id := m.symm.symm_mat hy hx

lemma natural (n : Move Z T) {A : Z.Mat X} {B : T.Mat Y}
    (ha : A.Good g) (hb : B.Good g)
    (eq : ∀ D i j, B D (m.ix D i) (n.ix D j) = A D i j) :
    m.mat ⊚ₘ A ≈ₘ B ⊚ₘ n.mat := by
  filter_upwards [m.mat_comp ha, n.comp_mat hb] with D l r
  ext i j
  rw [l,r, ← eq, Equiv.apply_symm_apply]

def swap (X Y : Mold) : Move (X*Y) (Y*X) where
  ix _ := Equiv.prodComm _ _
  grade := Nat.add_comm ..
  eq _ _ _ := mul_comm ..

def assoc (X Y Z : Mold) : Move (X*Y*Z) (X*(Y*Z)) where
  ix _ := Equiv.prodAssoc _ _ _
  grade := Nat.add_assoc ..
  eq _ _ _ := (mul_assoc ..).symm

def lunit (X : Mold) : Move (1*X) X where
  ix _ := Equiv.punitProd _
  grade := Nat.zero_add _
  eq D := by
    rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩
    change X.id D i j = (1 : Mold).id D () () * X.id D i j
    simp [id_one]

def runit (X : Mold) : Move (X*1) X where
  ix _ := Equiv.prodPUnit _
  grade := Nat.add_zero _
  eq D := by
    rintro ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
    change X.id D i j = X.id D i j * (1 : Mold).id D () ()
    simp [id_one]

@[simp] lemma swap_mat : (swap X Y).mat = X.swap Y := rfl
@[simp] lemma assoc_mat : (assoc X Y Z).mat = X.assoc Y Z := rfl
@[simp] lemma lunit_mat : (lunit X).mat = X.lunit := rfl
@[simp] lemma runit_mat : (runit X).mat = X.runit := rfl

end Move

variable {A : X.Mat Y} {B : Z.Mat T}

lemma swap_comp (ha : A.Good g) (hb : B.Good g) :
    Y.swap T ⊚ₘ A.ten B ≈ₘ B.ten A ⊚ₘ X.swap Z :=
  (Move.swap Y T).natural (Move.swap X Z) (ha.ten hb) (hb.ten ha)
    (fun _ _ _ => mul_comm ..)

lemma assoc_comp {C : W.Mat U} (ha : A.Good g) (hb : B.Good g) (hc : C.Good g) :
    Y.assoc T U ⊚ₘ (A.ten B).ten C ≈ₘ A.ten (B.ten C) ⊚ₘ X.assoc Z W :=
  (Move.assoc Y T U).natural (Move.assoc X Z W) ((ha.ten hb).ten hc) (ha.ten (hb.ten hc))
    (fun _ _ _ => (mul_assoc ..).symm)

lemma lunit_comp (ha : A.Good g) :
    Y.lunit ⊚ₘ (1 : Mold).id.ten A ≈ₘ A ⊚ₘ X.lunit := by
  apply (Move.lunit Y).natural (Move.lunit X) ((Mat.good_id good_one).ten ha) ha
  rintro D ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩
  change A D i j = (1 : Mold).id D () () * A D i j
  simp [id_one]

lemma runit_comp (ha : A.Good g) :
    Y.runit ⊚ₘ A.ten (1 : Mold).id ≈ₘ A ⊚ₘ X.runit := by
  apply (Move.runit Y).natural (Move.runit X) (ha.ten (Mat.good_id good_one)) ha
  rintro D ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
  change A D i j = A D i j * (1 : Mold).id D () ()
  simp [id_one]

lemma lunit_comp_num (ha : A.Good g) (x : ℕ → KB) :
    Y.lunit ⊚ₘ (num x).ten A ≈ₘ (x • A) ⊚ₘ X.lunit := by
  rw [num_smul, Mat.smul_ten, Mat.comp_smul, Mat.smul_comp]
  exact (lunit_comp ha).smul _

lemma runit_comp_num (ha : A.Good g) (x : ℕ → KB) :
    Y.runit ⊚ₘ A.ten (num x) ≈ₘ (x • A) ⊚ₘ X.runit := by
  rw [num_smul, Mat.ten_smul, Mat.comp_smul, Mat.smul_comp]
  exact (runit_comp ha).smul _

lemma swap_swap (hx : X.Good g) (hy : Y.Good g) :
    Y.swap X ⊚ₘ X.swap Y ≈ₘ (X*Y).id :=
  (Move.swap X Y).symm_mat (hx.mul hy) (hy.mul hx)

end OAI.NumberTheory.BSD.RADCOM.Mold
