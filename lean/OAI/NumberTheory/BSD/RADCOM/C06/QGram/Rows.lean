module

public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Tensor

/-!
# Quaternionic Gram: row helpers

* `HMat.rowPair x y` on row vectors.
* `QMat.RealRay c s`: real row of color c supported in s.
* `Edge.matrix s x`: link substitution matrix.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

namespace HMat
variable {ι κ : Type}

/-- Hermitian pairing on row vectors. -/
def rowPair (A : HMat ι) (x y : QRow ι) : ℍ :=
  (x * A.mat * y.adj) () ()

variable (A : HMat ι) (x y z : QRow ι)

@[simp] lemma star_rowPair : star (A.rowPair x y) = A.rowPair y x := by
  simp [rowPair, ← QMat.adj_apply, QMat.mul_assoc]

@[simp] lemma rowPair_unitRow (i j : ι) :
    A.rowPair (QMat.unitRow i) (QMat.unitRow j) = A i j := by
  simp [rowPair]

lemma rowPair_self_re : (A.rowPair x x).re = A.quad x.adj := by
  simp [rowPair, quad, QMat.tr_fintype]

lemma rowPair_self : A.rowPair x x = (A.quad x.adj : ℍ) := by
  rw [← rowPair_self_re]
  exact Quaternion.star_eq_self.mp (A.star_rowPair ..)

@[simp] lemma rowPair_add_left :
    A.rowPair (x+y) z = A.rowPair x z + A.rowPair y z := by
  simp [rowPair, QMat.add_mul]

@[simp] lemma rowPair_smul_left (r : ℝ) :
    A.rowPair (r • x) y = r • A.rowPair x y := by
  simp [rowPair]

@[simp] lemma rowPair_scalar_mul_left (q : ℍ) :
    A.rowPair (QMat.scalar q * x) y = q * A.rowPair x y := by
  simp [rowPair, QMat.mul_assoc]

@[simp] lemma rowPair_add_right :
    A.rowPair x (y+z) = A.rowPair x y + A.rowPair x z := by
  rw [← star_rowPair, rowPair_add_left, star_add, star_rowPair, star_rowPair]

@[simp] lemma rowPair_smul_right (r : ℝ) :
    A.rowPair x (r • y) = r • A.rowPair x y := by
  rw [← star_rowPair, rowPair_smul_left, star_smul, star_trivial, star_rowPair]

@[simp] lemma rowPair_scalar_mul_right (q : ℍ) :
    A.rowPair x (QMat.scalar q * y) = A.rowPair x y * star q := by
  rw [← star_rowPair, rowPair_scalar_mul_left, star_mul, star_rowPair]

/-- As a bilinear map. -/
def rowPairLin : QRow ι →ₗ[ℝ] QRow ι →ₗ[ℝ] ℍ where
  toFun x := {
    toFun := A.rowPair x
    map_add' := fun _ _ => rowPair_add_right ..
    map_smul' := fun _ _ => rowPair_smul_right ..
  }
  map_add' _ _ := LinearMap.ext fun _ => rowPair_add_left ..
  map_smul' _ _ := LinearMap.ext fun _ => rowPair_smul_left ..

@[simp] lemma rowPairLin_apply : A.rowPairLin x y = A.rowPair x y := rfl

@[simp] lemma rowPair_zero_left : A.rowPair 0 x = 0 := map_zero (A.rowPairLin.flip x)
@[simp] lemma rowPair_zero_right : A.rowPair x 0 = 0 := map_zero (A.rowPairLin x)
@[simp] lemma rowPair_neg_left : A.rowPair (-x) y = -A.rowPair x y := map_neg (A.rowPairLin.flip y) x
@[simp] lemma rowPair_neg_right : A.rowPair x (-y) = -A.rowPair x y := map_neg (A.rowPairLin x) y

@[simp] lemma rowPair_sub_left : A.rowPair (x-y) z = A.rowPair x z - A.rowPair y z :=
  map_sub (A.rowPairLin.flip z) x y
@[simp] lemma rowPair_sub_right : A.rowPair x (y-z) = A.rowPair x y - A.rowPair x z :=
  map_sub (A.rowPairLin x) y z

lemma push_rowPair (R : QMat κ ι) (x y : QRow κ) :
    (A.push R).rowPair x y = A.rowPair (x*R) (y*R) := by
  simp [rowPair, QMat.mul_assoc]

end HMat

namespace QMat

/-- Real colored ray on a support. -/
structure RealRay (x : QRow ℕ) (c : Color) (s : Finset ℕ) : Prop where
  tint : x.TintRay c
  real : x.EntriesIn qReal
  cols : x.Cols s

namespace RealRay
variable {x y : QRow ℕ} {c : Color} {s t : Finset ℕ}

lemma of_E (h : x.TintRay .E) (hs : x.Cols s) : x.RealRay .E s :=
  ⟨h, h.mem, hs⟩

lemma mono (h : x.RealRay c s) (hst : s ⊆ t) : x.RealRay c t :=
  ⟨h.tint, h.real, h.cols.mono hst⟩

lemma zero : (0 : QRow ℕ).RealRay c s :=
  ⟨.zero, by simp, by simp⟩

lemma unit {i} (hi : i ∈ s) : (unitRow i).RealRay (color i) s :=
  ⟨.unitRow _, entriesIn_unitRow _ _, cols_unitRow hi⟩

lemma unit' {i} (hi : i ∈ s) (hc : color i = c) : (unitRow i).RealRay c s :=
  hc ▸ unit hi

lemma add (h : x.RealRay c s) (k : y.RealRay c s) : (x+y).RealRay c s :=
  ⟨h.tint.add k.tint, h.real.add k.real, h.cols.add k.cols⟩

lemma neg (h : x.RealRay c s) : (-x).RealRay c s :=
  ⟨h.tint.neg, h.real.neg, by simpa using h.cols.smul (-1)⟩

lemma smul (h : x.RealRay c s) (r : ℝ) : (r • x).RealRay c s :=
  ⟨h.tint.smul _, h.real.smul (coe_mem_qReal r), h.cols.smul _⟩

lemma sub (h : x.RealRay c s) (k : y.RealRay c s) : (x-y).RealRay c s := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma rat_smul (h : x.RealRay c s) (r : ℚ) : (r • x).RealRay c s := by
  simpa only [Rat.cast_smul_eq_qsmul] using h.smul (r : ℝ)

lemma mul {P : QMat ℕ ℕ} (h : x.RealRay c s) (hp : P.Tint) (hr : P.EntriesIn qReal)
    (hc : P.Cols t) : (x*P).RealRay c t :=
  ⟨h.tint.mul hp, h.real.mul hr, hc.mul x⟩

lemma unitRow_mul {P : QMat ℕ ℕ} (hp : P.Tint) (hr : P.EntriesIn qReal)
    (hc : P.Cols t) (i : ℕ) : (unitRow i * P).RealRay (color i) t :=
  (unit (Finset.mem_singleton_self i)).mul hp hr hc

lemma decomp (h : x.RealRay c s) :
    x = ∑ i ∈ s with color i = c, (x () i).re • unitRow i := by
  ext i j : 1
  cases i
  simp only [sum_apply, smul_apply, unitRow_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_filter]
  split
  · obtain ⟨r,hr⟩ := mem_qReal.mp (h.real () j)
    rw [← hr]
    simp [Algebra.smul_def]
  · rename_i hj
    exact not_ne_iff.mp fun hn => hj ⟨h.cols hn, (h.tint.color hn).symm⟩

@[elab_as_elim]
lemma inductionOn {motive : QRow ℕ → Prop} (h : x.RealRay c s)
    (zero : motive 0) (unit : ∀ i ∈ s, color i = c → motive (unitRow i))
    (add : ∀ x y : QRow ℕ, x.RealRay c s → y.RealRay c s → motive x → motive y →
      motive (x+y))
    (smul : ∀ (r : ℝ) (x : QRow ℕ), x.RealRay c s → motive x → motive (r • x)) :
    motive x := by
  rw [h.decomp]
  refine (Finset.sum_induction _ (fun y : QRow ℕ => y.RealRay c s ∧ motive y)
    (fun _ _ hx hy => ⟨hx.1.add hy.1, add _ _ hx.1 hy.1 hx.2 hy.2⟩)
    ⟨.zero, zero⟩ (fun i hi => ?_)).2
  obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
  exact ⟨(unit' hi hc).smul _, smul _ _ (unit' hi hc) (unit i hi hc)⟩

end RealRay
end QMat

namespace Eul.Edge
open QMat

/-- Link matrix: old rows in s unchanged, a = x, b = q x. -/
def matrix (e : Edge) (s : Finset ℕ) (x : QRow ℕ) : QMat ℕ ℕ :=
  QMat.diagId s + unitCol e.a * x + unitCol e.b * (QMat.scalar e.q * x)

variable {e : Edge} {s : Finset ℕ}

lemma matrix_apply (x : QRow ℕ) (i j : ℕ) :
    e.matrix s x i j = (if i ∈ s ∧ i = j then 1 else 0) +
      (if i = e.a then x () j else 0) + (if i = e.b then e.q * x () j else 0) := by
  simp [matrix, QMat.mul_apply_fintype, QMat.unitCol_apply, QMat.diagId_apply]

lemma rows_matrix (e : Edge) (s : Finset ℕ) (x : QRow ℕ) :
    (e.matrix s x).Rows (s ∪ e.supp) := by
  unfold matrix
  exact (((QMat.rows_diagId _).mono Finset.subset_union_left).add
    ((QMat.rows_unitCol (Finset.mem_union_right _ e.a_mem)).mul _)).add
    ((QMat.rows_unitCol (Finset.mem_union_right _ e.b_mem)).mul _)

lemma cols_matrix (e : Edge) {x : QRow ℕ} (hx : x.Cols s) :
    (e.matrix s x).Cols s :=
  ((QMat.cols_diagId _).add (hx.mul _)).add ((hx.mul _).mul _)

lemma row_old (he : Disjoint s e.supp) (x : QRow ℕ) {i} (hi : i ∈ s) :
    unitRow i * e.matrix s x = unitRow i := by
  have ha : i ≠ e.a := Finset.disjoint_iff_ne.mp he _ hi _ e.a_mem
  have hb : i ≠ e.b := Finset.disjoint_iff_ne.mp he _ hi _ e.b_mem
  ext _ j : 1
  rw [unitRow_mul_apply, matrix_apply, unitRow_apply]
  simp [ha, hb, hi, eq_comm (a := j)]

lemma row_a (he : Disjoint s e.supp) (x : QRow ℕ) :
    unitRow e.a * e.matrix s x = x := by
  ext i j : 1
  cases i
  simp [matrix_apply, Finset.disjoint_right.mp he e.a_mem, e.ne]

lemma row_b (he : Disjoint s e.supp) (x : QRow ℕ) :
    unitRow e.b * e.matrix s x = QMat.scalar e.q * x := by
  ext i j : 1
  cases i
  simp [matrix_apply, Finset.disjoint_right.mp he e.b_mem, e.ne.symm]

lemma old_mul (he : Disjoint s e.supp) {κ : Type} {R : QMat κ ℕ} (hR : R.Cols s)
    (x : QRow ℕ) : R * e.matrix s x = R := by
  have ha : R * unitCol e.a = 0 := by
    ext i _ : 1
    simp [hR.eq_zero (Finset.disjoint_right.mp he e.a_mem)]
  have hb : R * unitCol e.b = 0 := by
    ext i _ : 1
    simp [hR.eq_zero (Finset.disjoint_right.mp he e.b_mem)]
  simp [matrix, QMat.mul_add, ← QMat.mul_assoc, ha, hb, hR.mul_diagId]

end Eul.Edge
end OAI.NumberTheory.BSD.RADCOM
