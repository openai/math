module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP

/-!
# Rank of matrices and tame maps

The rank needn't be additive, but is assumed subadditive and to
work well with composition. It induces metrics with a useful
nonexpansivity property. The rank on all matrices matters: just
the restriction to elements wouldn't have the same force. For
example, a single bound on the rank of a whole error matrix will
absorb even very costly recombinations of rows and columns.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log
namespace Rank

variable {R : Type*} [Ring R] (r : Rank R)

section Matrix

variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k]

attribute [simp] eq_zero_iff

@[simp] lemma zero : r.mat (0 : Matrix m n R) = 0 := (r.eq_zero_iff _).mpr rfl

@[simp] lemma neg (x : Matrix m n R) : r.mat (-x) = r.mat x := by
  classical
  apply le_antisymm
  · simpa using r.mul_le_right (-1 : Matrix m m R) x
  · simpa using r.mul_le_right (-1 : Matrix m m R) (-x)

lemma sub_le (x y : Matrix m n R) : r.mat (x-y) ≤ r.mat x + r.mat y := by
  simpa [sub_eq_add_neg] using r.add_le x (-y)

lemma sub_comm (x y : Matrix m n R) : r.mat (x-y) = r.mat (y-x) := by
  rw [← neg_sub, neg]

lemma triangle (x y z : Matrix m n R) :
    r.mat (x-z) ≤ r.mat (x-y) + r.mat (y-z) := by
  simpa using r.add_le (x-y) (y-z)

lemma abs_sub_le (x y : Matrix m n R) : |r.mat x - r.mat y| ≤ r.mat (x-y) := by
  rw [_root_.abs_sub_le_iff]
  constructor
  · simpa [sub_le_iff_le_add] using r.add_le (x-y) y
  · rw [r.sub_comm x y]
    simpa [sub_le_iff_le_add] using r.add_le (y-x) x

lemma sub_mul_le (x x' : Matrix m n R) (y y' : Matrix n k R) :
    r.mat (x*y - x'*y') ≤ r.mat (x-x') + r.mat (y-y') := by
  refine (r.triangle _ (x'*y) _).trans ?_
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact add_le_add (r.mul_le_left ..) (r.mul_le_right ..)

lemma sum_le {ι : Type*} (s : Finset ι) (x : ι → Matrix m n R) :
    r.mat (∑ i ∈ s, x i) ≤ ∑ i ∈ s, r.mat (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (r.add_le ..).trans (add_le_add le_rfl ih)

lemma submatrix_le {m' n' : Type} [Fintype m'] [Fintype n']
    (x : Matrix m n R) (a : m' → m) (b : n' → n) :
    r.mat (x.submatrix a b) ≤ r.mat x := by
  classical
  conv_lhs => rw [← Matrix.mul_one x, ← Matrix.one_mul x]
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  exact (r.mul_le_left ..).trans (r.mul_le_right ..)

@[simp] lemma submatrix_equiv {m' n' : Type} [Fintype m'] [Fintype n']
    (x : Matrix m n R) (a : m' ≃ m) (b : n' ≃ n) :
    r.mat (x.submatrix a b) = r.mat x := by
  refine le_antisymm (r.submatrix_le ..) ?_
  exact le_trans (le_of_eq (congrArg r.mat (by ext; simp)))
    (r.submatrix_le _ a.symm b.symm)

lemma entry_le (x : Matrix m n R) (i j) : r.scalar (x i j) ≤ r.mat x :=
  r.submatrix_le x (fun _ => i) (fun _ => j)

@[simp] lemma single [DecidableEq m] [DecidableEq n] (i : m) (j : n) (z : R) :
    r.mat (Matrix.single i j z) = r.scalar z := by
  refine le_antisymm ?_ (by simpa using r.entry_le (Matrix.single i j z) i j)
  have e : Matrix.of (fun (_ _ : Unit) => z) = Matrix.single () () z := by ext; simp
  rw [scalar, e]
  have h := (r.mul_le_left (Matrix.single i () (1:R) * Matrix.single () () z)
    (Matrix.single () j (1:R))).trans (r.mul_le_right ..)
  simpa [Matrix.single_mul_single_same] using h

lemma le_sum_entry (x : Matrix m n R) :
    r.mat x ≤ ∑ i, ∑ j, r.scalar (x i j) := by
  classical
  conv_lhs =>
    rw [Matrix.matrix_eq_sum_single x]
  refine (r.sum_le ..).trans (Finset.sum_le_sum fun _ _ =>
    (r.sum_le ..).trans (Finset.sum_le_sum fun _ _ => (r.single ..).le))

@[simp] lemma scalar_zero : r.scalar 0 = 0 := r.zero
@[simp] lemma scalar_one : r.scalar 1 = 1 := by
  rw [scalar, ← r.normalized]
  congr 1

lemma scalar_nonneg (z : R) : 0 ≤ r.scalar z := r.nonneg _

@[simp] lemma scalar_eq_zero_iff (z : R) : r.scalar z = 0 ↔ z = 0 :=
  ⟨fun h => congrArg (fun x => x () ()) ((r.eq_zero_iff _).mp h), by rintro rfl; simp⟩

lemma one_le_card [DecidableEq m] : r.mat (1 : Matrix m m R) ≤ Fintype.card m :=
  (r.le_sum_entry _).trans (by simp [Matrix.one_apply, apply_ite r.scalar])

lemma le_row (x : Matrix m n R) : r.mat x ≤ Fintype.card m := by
  classical
  rw [← Matrix.one_mul x]
  exact (r.mul_le_left ..).trans r.one_le_card

lemma le_col (x : Matrix m n R) : r.mat x ≤ Fintype.card n := by
  classical
  rw [← Matrix.mul_one x]
  exact (r.mul_le_right ..).trans r.one_le_card

lemma scalar_le_one (z : R) : r.scalar z ≤ 1 :=
  (r.le_row _).trans (by simp)

end Matrix

section Raw

variable {X Y Z : Raw R}

/-- Rank on morphisms of projectives. -/
def raw (f : X ⟶ Y) : ℝ := r.mat f.matrix

lemma raw_nonneg (f : X ⟶ Y) : 0 ≤ r.raw f := r.nonneg _

@[simp] lemma raw_zero : r.raw (0 : X ⟶ Y) = 0 := by rw [raw, Proj.Hom.matrix_zero, zero]

@[simp] lemma raw_eq_zero_iff (f : X ⟶ Y) : r.raw f = 0 ↔ f = 0 :=
  ⟨fun h => Proj.Hom.ext_matrix ((r.eq_zero_iff _).mp h), by rintro rfl; simp⟩

@[simp] lemma raw_neg (f : X ⟶ Y) : r.raw (-f) = r.raw f := by simp [raw]

lemma raw_comp_le_left (f : X ⟶ Y) (g : Y ⟶ Z) : r.raw (f ≫ g) ≤ r.raw f := by
  simp only [raw, Proj.Hom.matrix_comp]
  exact r.mul_le_right ..

lemma raw_comp_le_right (f : X ⟶ Y) (g : Y ⟶ Z) : r.raw (f ≫ g) ≤ r.raw g := by
  simp only [raw, Proj.Hom.matrix_comp]
  exact r.mul_le_left ..

lemma raw_add_le (f g : X ⟶ Y) : r.raw (f+g) ≤ r.raw f + r.raw g := by
  simp only [raw, Proj.Hom.matrix_add]
  exact r.add_le ..

lemma raw_sub_le (f g : X ⟶ Y) : r.raw (f-g) ≤ r.raw f + r.raw g := by
  simpa [sub_eq_add_neg] using r.raw_add_le f (-g)

lemma raw_sub_comm (f g : X ⟶ Y) : r.raw (f-g) = r.raw (g-f) := by rw [← neg_sub, raw_neg]

lemma raw_triangle (f g h : X ⟶ Y) : r.raw (f-h) ≤ r.raw (f-g) + r.raw (g-h) := by
  simpa using r.raw_add_le (f-g) (g-h)

lemma raw_sum_le {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    r.raw (∑ i ∈ s, f i) ≤ ∑ i ∈ s, r.raw (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (r.raw_add_le ..).trans (add_le_add le_rfl ih)

lemma raw_retract_left (i : X ⟶ Y) (p : Y ⟶ X) (h : i ≫ p = 𝟙 X) (f : Z ⟶ X) :
    r.raw (f ≫ i) = r.raw f :=
  le_antisymm (r.raw_comp_le_left ..) (by simpa [Category.assoc, h] using r.raw_comp_le_left (f ≫ i) p)

lemma raw_retract_right (i : X ⟶ Y) (p : Y ⟶ X) (h : i ≫ p = 𝟙 X) (f : X ⟶ Z) :
    r.raw (p ≫ f) = r.raw f :=
  le_antisymm (r.raw_comp_le_right ..)
    (by simpa [← Category.assoc, h] using r.raw_comp_le_right i (p ≫ f))

@[simp] lemma mat_encode (p : Presentation X) (q : Presentation Y) (f : X ⟶ Y) :
    r.mat (p.encode q f) = r.raw f := by
  change r.raw (p.p ≫ f ≫ q.i) = _
  rw [r.raw_retract_right _ _ p.ip, r.raw_retract_left _ _ q.ip]

end Raw

section VP

open BSD.Bound

variable {I : Type} {L : Plot R} {b : Budget I} {S : I → Subring R} {X Y : VP L b S}

/-- Pointwise rank. -/
abbrev vp (f : X ⟶ Y) (i : I) : ℝ := r.raw (f.raw i)

lemma vp_scaledModerate (f : X ⟶ Y) : ScaledModerate b.v b.T (r.vp f) := by
  obtain ⟨p, hp⟩ := X.has
  obtain ⟨q, _⟩ := Y.has
  apply ScaledModerate.of_le' (X.fits hp)
  intro i
  change |r.raw (f.raw i)| ≤ _
  rw [abs_of_nonneg (r.raw_nonneg _), ← r.mat_encode (p i) (q i)]
  exact r.le_col _

lemma vp_eq_zero_iff (f : X ⟶ Y) : (∀ i, r.vp f i = 0) ↔ f = 0 := by
  simp only [vp, raw_eq_zero_iff]
  constructor
  · exact fun h => VP.Hom.ext h
  · rintro rfl; simp

end VP

end Rank
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
