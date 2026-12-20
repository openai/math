module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Basic
public import OAI.NumberTheory.BSD.RADCOM.C13.MarkerPD

/-!
# Row API on marks; diagonal membership and cofinality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Filter
open scoped Quaternion RealInnerProductSpace

open Finset (subset_union_left subset_union_right)

variable {m u s : Finset ℕ} {t b x y : HMat ℕ} {c : Color} {p v : QRow ℕ}
variable {T : Tower} {W : Coh} {F : Pen T W.C} {B : Pen T W.C} {L X : HMat ℕ → W.G.Cut}
variable {d : ℕ} {M : Marks d} {i : Fin d} {ta tw : ℚ} {Q : HMat ℕ}



theorem Row.sum {α : Type*} {t : Finset α} {p : α → QRow ℕ}
    (h : ∀ i ∈ t, Row s c (p i)) : Row s c (∑ i ∈ t, p i) :=
  Finset.sum_induction _ _ (fun _ _ => Row.add) (.zero ..) h

theorem Row.unique {j : ℕ} (hp : Row {j} .E p) : ∃ a : ℚ, p = a • QMat.unitRow j := by
  obtain ⟨a,ha⟩ := mem_qRat.mp (hp.ray.mem () j)
  refine ⟨a,?_⟩
  ext _ k : 1
  rw [QMat.rat_smul_apply,QMat.unitRow_apply]
  by_cases hk : k = j
  · subst k
    simpa [Rat.smul_def] using ha.symm
  · rw [hp.cols.eq_zero (by simpa),ite_eq_right hk,smul_zero]

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation

namespace OAI.NumberTheory.BSD.RADCOM.C13.Marks.Valid
open Conservation
variable {d : ℕ} {M : Marks d} (h : M.Valid) (i : Fin d)
include h

theorem rowY : Row M.markers .E (QMat.unitRow (M.Y i)) :=
  Row.unit (by simp) (by simp [h])

theorem rowZ : Row M.markers .E (QMat.unitRow (M.Z i)) :=
  Row.unit (by simp) (by simp [h])

theorem rowVL : Row M.free .E (QMat.unitRow M.vl) :=
  Row.unit (by simp) (by simp [h])


theorem rowMu' (j : Fin 4) : Row M.refs .E (QMat.unitRow (M.mu i j)) :=
  Row.unit (by simp) (by simp [h])

theorem rowMu (j : Fin 4) : Row M.free .E (QMat.unitRow (M.mu i j)) :=
  (h.rowMu' i j).mono M.refs_subset_free

theorem rowVR' : Row M.refs .E (QMat.unitRow (M.vr i)) := h.rowMu' i 0

theorem rowVR : Row M.free .E (QMat.unitRow (M.vr i)) := h.rowMu i 0

theorem rowRef' (q : Fin 4 → ℚ) : Row M.refs .E (refRow M i q) :=
  Row.sum fun j _ => (h.rowMu' i j).smul _

theorem rowRef (q : Fin 4 → ℚ) : Row M.free .E (refRow M i q) :=
  (h.rowRef' i q).mono M.refs_subset_free

theorem rowErr (q : Fin 4 → ℚ) : Row M.free .E (err M i q) :=
  h.rowVL.sub (h.rowRef i q)

theorem rowE {c : Color} {v : QRow ℕ} (hv : Row M.free c v) : Row M.free .E v := by
  by_cases hc : c = .E
  · rwa [hc] at hv
  have : v = 0 := by
    ext j k : 1
    rw [QMat.zero_apply]
    by_contra hn
    exact hc ((hv.ray.color hn).trans (h.color k (M.free_subset_all (hv.cols hn))))
  subst v
  exact .zero ..


theorem step_free {x} (hx : Step M.free x) :
    ∃ v, ∃ a r : ℚ, Row M.refs .E v ∧ 0 < r ∧
      x = r • (a • QMat.unitRow M.vl + v).sq := by
  have hd : Disjoint ({M.vl} : Finset _) M.refs := by simp [h]
  obtain ⟨_,_,_,hw,hr,rfl⟩ := hx.exists_sq
  obtain ⟨_,_,hp,hv,rfl⟩ := (h.rowE hw).split hd
  obtain ⟨a,rfl⟩ := hp.unique
  exact ⟨_,_,_,hv,hr,rfl⟩

end OAI.NumberTheory.BSD.RADCOM.C13.Marks.Valid

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Filter
open scoped Quaternion RealInnerProductSpace

open Finset (subset_union_left subset_union_right)

variable {m u s : Finset ℕ} {t b x y : HMat ℕ} {c : Color} {p v : QRow ℕ}
variable {T : Tower} {W : Coh} {F : Pen T W.C} {B : Pen T W.C} {L X : HMat ℕ → W.G.Cut}
variable {d : ℕ} {M : Marks d} {i : Fin d} {ta tw : ℚ} {Q : HMat ℕ}

theorem inner_rat_smul (r : ℚ) (x y : HMat ℕ) :
    ⟪r • x, y⟫ = r * ⟪x, y⟫ := by
  rw [← Rat.cast_smul_eq_qsmul ℝ, real_inner_smul_left]

theorem inner_sq (v : QRow ℕ) (Q : HMat ℕ) :
    ⟪v.sq, Q⟫ = ⟪v * Q.mat, v⟫ := by
  rw [← HMat.inner_mat,HMat.mat_sq,QMat.inner_mul_left,QMat.adj_adj,real_inner_comm]

theorem inner_mul_row (Q : HMat ℕ) (i j : ℕ) :
    ⟪QMat.unitRow i * Q.mat, QMat.unitRow j⟫ = (Q i j).re := by
  rw [QMat.inner_def,QMat.tr,finsum_eq_sum_of_fintype]
  simp

theorem inner_axis (Q : HMat ℕ) (i : ℕ) :
    ⟪(QMat.unitRow i).sq, Q⟫ = (Q i i).re := by rw [inner_sq,inner_mul_row]


theorem inner_ref
    (h : ∀ i j k, Q (M.mu i j) (M.mu i k) = qb j * star (qb k))
    (i : Fin d) (q : Fin 4 → ℚ) :
    ⟪(refRow M i q).sq, Q⟫ = ‖quat q‖ ^ 2 := by
  rw [inner_sq,← real_inner_self_eq_norm_sq,refRow,quat,QMat.sum_mul]
  simp only [sum_inner, inner_sum, ← Rat.cast_smul_eq_qsmul ℝ, QMat.smul_mul,
    real_inner_smul_left, real_inner_smul_right, inner_mul_row, h]
  rfl

theorem inner_vr
    (h : ∀ i j k, Q (M.mu i j) (M.mu i k) = qb j * star (qb k))
    (i : Fin d) :
    ⟪(QMat.unitRow (M.vr i)).sq, Q⟫ = 1 := by simp [inner_axis,Marks.vr,h,qb_zero]

/-- A split root for energy estimates. -/
def Root (M : Marks d) (ta tw : ℚ) (z : HMat ℕ) : Prop :=
  ∃ a w, (∀ i, ta < a i) ∧ (∀ i, tw < w i) ∧
    ∃ l x : HMat ℕ, l.Width {M.vl} ∧ x.Width M.refs ∧ z = M.diag a w + l + x



namespace Ambient
variable [W.Linear KB] (h : Ambient M B ta tw) {a w : Fin d → ℚ}
include h

theorem diag (ha : ∀ i, ta < a i) (hw : ∀ i, tw < w i) :
    M.diag a w ∈ B.dom :=
  h.both.mem (h.marks.diag_mem ha hw)

theorem center (ha : ∀ i, ta < a i) (hw : ∀ i, tw < w i) (t) :
    M.center a w t ∈ B.dom :=
  h.both.mem (h.marks.center_mem ha hw t)

theorem root_mem (hx : Root M ta tw x) : x ∈ B.dom := by
  obtain ⟨_,_,ha,hw,_,_,hl,hx,rfl⟩ := hx
  exact h.both.twist (h.both.twist (h.diag ha hw) (hl.mono subset_union_left))
    (hx.mono subset_union_right)

theorem root (hb : b ∈ B.dom) : ∃ z, Root M ta tw z ∧ b ≤ z := by
  obtain ⟨r,hb',ha,hw⟩ := ((mixedDom.eventually_le_diagId (h.both.onWidth hb).on).and
    ((eventually_gt_atTop ta).and (eventually_gt_atTop tw))).exists
  refine ⟨_,⟨_,_,fun _ => ha,fun _ => hw,_,_,
    (HMat.Width.diagId _).rat_smul r,(HMat.Width.diagId _).rat_smul r,?_⟩,hb'⟩
  rw [← Marks.tail,h.marks.tail_same,HMat.diagId_union h.marks.disjoint,
    Marks.free,HMat.diagId_union (by simp [h.marks]),smul_add,smul_add,add_assoc]

end Ambient
end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
