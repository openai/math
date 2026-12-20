module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Defs
public import Mathlib.Data.Matrix.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Hom
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat

/-! Basic algebra of operator matrices on stacks. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
open Arr

variable {C : Sheet} {W : C.Ob} {ι κ η : Type*}

section
variable [Finite ι] [Finite κ] (s : C.Stack ι) (t : C.Stack κ)
variable (hs : ∀ i, s.part i = W) (ht : ∀ j, t.part j = W)
variable (M N : Matrix κ ι W.End) (r r' : ι → W.End)

include hs ht in
private theorem matOn (i j) : (M i j).arr :ₒ s.part j ⟶ t.part i := by
  rw [hs, ht]; exact (M i j).on

include hs in
private theorem rowOn (i) : (r i).arr :ₒ s.part i ⟶ W := by
  rw [hs]; exact (r i).on

include hs in
private theorem colOn (i) : (r i).arr :ₒ W ⟶ s.part i := by
  rw [hs]; exact (r i).on

include hs ht in
theorem pr_opMat_inc (i j) :
    t.pr i ⊚ s.opMat t M ⊚ s.inc j = (M i j).arr :=
  s.pr_mat_inc t (matOn s t hs ht M) i j

include hs ht in
theorem eq_opMat_iff {a : C.Arr} (ha : a :ₒ s.total ⟶ t.total) :
    a = s.opMat t M ↔ ∀ i j, t.pr i ⊚ a ⊚ s.inc j = (M i j).arr :=
  s.eq_mat_iff t (matOn s t hs ht M) ha

theorem opMat_toOpMat {a : C.Arr} (ha : a :ₒ s.total ⟶ t.total) :
    s.opMat t (s.toOpMat t hs ht a) = a :=
  s.mat_entries t ha

theorem toOpMat_opMat :
    s.toOpMat t hs ht (s.opMat t M) = M :=
  Matrix.ext fun i j => Ob.Hom.ext (s.pr_opMat_inc t hs ht M i j)

include hs ht in
theorem opMat_injective :
    Function.Injective (s.opMat (W := W) t) :=
  Function.LeftInverse.injective (s.toOpMat_opMat t hs ht)

include hs in
theorem opRow_inc (i) :
    s.opRow r ⊚ s.inc i = (r i).arr :=
  s.desc_inc (s.rowOn hs r) i

include hs in
theorem pr_opCol (i) :
    s.pr i ⊚ s.opCol r = (r i).arr :=
  s.pr_lift (s.colOn hs r) i

include ht in
theorem pr_opMat (i) :
    t.pr i ⊚ s.opMat t M = s.opRow (M i) := by
  unfold opMat
  rw [pr_mat, ht]
  rfl

include hs in
theorem opMat_inc (j) :
    s.opMat t M ⊚ s.inc j = t.opCol (fun i => M i j) := by
  unfold opMat
  rw [mat_inc, hs]
  rfl

theorem opMat_add : s.opMat t (M + N) = s.opMat t M + s.opMat t N :=
  s.mat_add t (fun i j => (M i j).par (N i j))

theorem opMat_neg : s.opMat t (-M) = -(s.opMat t M) :=
  s.mat_neg t (fun i j => (M i j).arr)

theorem opMat_sub : s.opMat t (M - N) = s.opMat t M - s.opMat t N :=
  s.mat_sub t (fun i j => (M i j).par (N i j))

@[simp] theorem opMat_zero :
    s.opMat t (0 : Matrix κ ι W.End) = s.total.zero t.total := by
  conv => lhs; arg -1; rw [← sub_self (0 : Matrix κ ι W.End)]
  rw [opMat_sub]
  exact add_neg_arr _

theorem opRow_add : s.opRow (r + r') = s.opRow r + s.opRow r' :=
  s.desc_add W (fun i => (r i).par (r' i))

theorem opRow_neg : s.opRow (-r) = -(s.opRow r) :=
  s.desc_neg W (fun i => (r i).arr)

theorem opRow_sub : s.opRow (r - r') = s.opRow r - s.opRow r' :=
  s.desc_sub W (fun i => (r i).par (r' i))

@[simp] theorem opRow_zero :
    s.opRow (0 : ι → W.End) = s.total.zero W := by
  conv => lhs; arg -1; rw [← sub_self (0 : ι → W.End)]
  rw [opRow_sub]
  exact add_neg_arr _

theorem opCol_add : s.opCol (r + r') = s.opCol r + s.opCol r' :=
  s.lift_add W (fun i => (r i).par (r' i))

theorem opCol_neg : s.opCol (-r) = -(s.opCol r) :=
  s.lift_neg W (fun i => (r i).arr)

theorem opCol_sub : s.opCol (r - r') = s.opCol r - s.opCol r' :=
  s.lift_sub W (fun i => (r i).par (r' i))

@[simp] theorem opCol_zero :
    s.opCol (0 : ι → W.End) = W.zero s.total := by
  conv => lhs; arg -1; rw [← sub_self (0 : ι → W.End)]
  rw [opCol_sub]
  exact add_neg_arr _

include hs ht in
theorem map_opMat_box_le_iff (U : ι → C.Cut) (V : κ → C.Cut) :
    (s.opMat t M).map (s.box U) ≤ t.box V ↔
      ∀ i j, (M i j).arr.map (U j) ≤ V i :=
  s.map_mat_box_le_iff t (matOn s t hs ht M) U V

variable [DecidableEq ι]

include hs in
theorem opMat_diagonal (v : C.Stack ι) (hv : ∀ i, v.part i = W) (d : ι → W.End) :
    s.opMat v (Matrix.diagonal d) = s.diag v (fun i => (d i).arr) := by
  rw [diag_eq_mat]
  · refine congrArg (s.mat v) (funext fun i => funext fun j => ?_)
    simp only [Matrix.diagonal_apply, hs, hv]
    split <;> rfl
  · intro i
    rw [hs, hv]; exact (d i).on

include hs in
theorem opMat_one :
    s.opMat s (1 : Matrix ι ι W.End) = s.total.id := by
  rw [← Matrix.diagonal_one, s.opMat_diagonal hs s hs, ← s.diag_id]
  refine congrArg (s.diag s) (funext fun i => ?_)
  rw [hs]; rfl

end

section
variable [Finite ι] [Fintype κ] [Finite η]
variable (s : C.Stack ι) (t : C.Stack κ) (v : C.Stack η)
variable (hs : ∀ i, s.part i = W) (ht : ∀ j, t.part j = W) (hv : ∀ k, v.part k = W)

include hs ht hv in
theorem opMat_mul (N : Matrix η κ W.End) (M : Matrix κ ι W.End) :
    s.opMat v (N * M) = t.opMat v N ⊚ s.opMat t M := by
  unfold opMat
  rw [s.mat_comp_mat t v _ (matOn s t hs ht M)]
  refine congrArg (s.mat v) (funext fun i => funext fun j => ?_)
  rw [Matrix.mul_apply, Ob.Hom.arr_sumAll, hs, hv]
  rfl

include hs ht in
theorem opRow_vecMul (r : κ → W.End) (M : Matrix κ ι W.End) :
    s.opRow (Matrix.vecMul r M) = t.opRow r ⊚ s.opMat t M := by
  unfold opRow opMat
  rw [s.desc_mat t _ _ (matOn s t hs ht M)]
  refine congrArg (s.desc W) (funext fun i => ?_)
  rw [Matrix.vecMul, dotProduct, Ob.Hom.arr_sumAll, hs]
  rfl

include hs ht in
theorem opCol_mulVec (M : Matrix ι κ W.End) (r : κ → W.End) :
    s.opCol (Matrix.mulVec M r) = t.opMat s M ⊚ t.opCol r := by
  unfold opCol opMat
  rw [t.mat_lift s _ (colOn t ht r)]
  refine congrArg (s.lift W) (funext fun i => ?_)
  rw [Matrix.mulVec, dotProduct, Ob.Hom.arr_sumAll, hs]
  rfl

include ht in
theorem opRow_opCol (p q : κ → W.End) :
    t.opRow p ⊚ t.opCol q = (dotProduct p q).arr := by
  unfold opRow opCol
  rw [t.desc_lift _ _ (colOn t ht q), dotProduct, Ob.Hom.arr_sumAll]
  rfl

include hv in
theorem opCol_opRow (p : η → W.End) (q : ι → W.End) :
    v.opCol p ⊚ s.opRow q = s.opMat v (Matrix.vecMulVec p q) :=
  s.lift_desc v (colOn v hv p) _

theorem pr_opMat_apply (s : C.Stack κ) (t : C.Stack ι)
    (hs : ∀ j, s.part j = W) (ht : ∀ i, t.part i = W)
    (M : Matrix ι κ W.End) (i : ι) (x : C.El) :
    t.pr i (s.opMat t M x) = ∑ j, (M i j).arr (s.pr j x) :=
  s.pr_mat_apply t (matOn s t hs ht M) i x

theorem pr_opMat_pack (s : C.Stack κ) (t : C.Stack ι)
    (hs : ∀ j, s.part j = W) (ht : ∀ i, t.part i = W)
    (M : Matrix ι κ W.End) (i : ι) (x : κ → C.El) :
    t.pr i (s.opMat t M (s.pack x)) = ∑ j, (M i j).arr (x j) :=
  s.pr_mat_pack t (matOn s t hs ht M) i x

include ht in
theorem opRow_apply (p : κ → W.End) (x : C.El) :
    t.opRow p x = ∑ j, (p j).arr (t.pr j x) :=
  t.desc_apply (rowOn t ht p) x

include ht in
theorem opRow_pack (p : κ → W.End) (x : κ → C.El) :
    t.opRow p (t.pack x) = ∑ j, (p j).arr (x j) :=
  t.desc_pack (rowOn t ht p) x
end

section
variable [Fintype ι] [Fintype κ]
variable (s : C.Stack ι) (t : C.Stack κ)
variable (hs : ∀ i, s.part i = W) (ht : ∀ j, t.part j = W)
variable (M : Matrix κ ι W.End)

include hs ht

theorem mono_opMat [DecidableEq ι] (N : Matrix ι κ W.End) (h : N * M = 1) :
    (s.opMat t M).Mono := by
  apply mono_of_left_inv (g := t.opMat s N)
  rw [← s.opMat_mul t s hs ht hs, h, s.opMat_one hs, src_opMat]

theorem epi_opMat [DecidableEq κ] (N : Matrix ι κ W.End) (h : M * N = 1) :
    (s.opMat t M).Epi := by
  apply epi_of_right_inv (g := t.opMat s N)
  rw [← t.opMat_mul s t ht hs ht, h, t.opMat_one ht, tgt_opMat]

theorem iso_opMat_iff [DecidableEq ι] [DecidableEq κ] :
    (s.opMat t M).Iso ↔ ∃ N : Matrix ι κ W.End, M * N = 1 ∧ N * M = 1 := by
  constructor
  · intro h
    refine ⟨t.toOpMat s ht hs (s.opMat t M).inv, ?_, ?_⟩
    · apply t.opMat_injective t ht ht
      rw [t.opMat_mul s t ht hs ht, t.opMat_one ht, opMat_toOpMat, h.comp_inv, tgt_opMat]
      exact ⟨by simp, by simp⟩
    · apply s.opMat_injective s hs hs
      rw [s.opMat_mul t s hs ht hs, s.opMat_one hs, opMat_toOpMat, h.inv_comp, src_opMat]
      exact ⟨by simp, by simp⟩
  · rintro ⟨N,h,h'⟩
    exact ⟨s.mono_opMat t hs ht M N h', s.epi_opMat t hs ht M N h⟩
end

theorem iso_opMat_iff_isUnit [Fintype ι] [DecidableEq ι] (s t : C.Stack ι)
    (hs : ∀ i, s.part i = W) (ht : ∀ j, t.part j = W) (M : Matrix ι ι W.End) :
    (s.opMat t M).Iso ↔ IsUnit M := by rw [s.iso_opMat_iff t hs ht, isUnit_iff_exists]

section
variable [Finite ι] [Finite κ] {V : C.Ob}
variable (s : C.Stack ι) (t : C.Stack κ) (s' : C.Stack ι) (t' : C.Stack κ)

theorem opMat_natural (M : Matrix κ ι W.End) (N : Matrix κ ι V.End)
    (f : ι → C.Arr) (g : κ → C.Arr)
    (hf : ∀ j, f j :ₒ s.part j ⟶ s'.part j) (hg : ∀ i, g i :ₒ t.part i ⟶ t'.part i)
    (h : ∀ i j, g i ⊚ (M i j).arr = (N i j).arr ⊚ f j) :
    t.diag t' g ⊚ s.opMat t M = s'.opMat t' N ⊚ s.diag s' f := by
  unfold opMat
  rw [s.diag_mat t t' hg, s.mat_diag t' s' _ hf]
  simp_rw [h]

theorem opRow_natural (p : ι → W.End) (q : ι → V.End)
    (f : ι → C.Arr) (g : C.Arr)
    (hf : ∀ j, f j :ₒ s.part j ⟶ s'.part j) (hg : g :ₒ W ⟶ V)
    (h : ∀ j, g ⊚ (p j).arr = (q j).arr ⊚ f j) :
    g ⊚ s.opRow p = s'.opRow q ⊚ s.diag s' f := by
  unfold opRow
  rw [s.comp_desc hg, s.desc_diag s' _ _ hf]
  simp_rw [h]

theorem opCol_natural (p : ι → W.End) (q : ι → V.End)
    (f : C.Arr) (g : ι → C.Arr)
    (hf : f :ₒ W ⟶ V) (hg : ∀ i, g i :ₒ s.part i ⟶ s'.part i)
    (h : ∀ i, g i ⊚ (p i).arr = (q i).arr ⊚ f) :
    s.diag s' g ⊚ s.opCol p = s'.opCol q ⊚ f := by
  unfold opCol
  rw [s.diag_lift s' hg, s'.lift_comp hf]
  simp_rw [h]

theorem reindex_opMat {ρ : Type*} [Finite η] [Finite ρ]
    (d : η ≃ ι) (e : ρ ≃ κ) (M : Matrix κ ι W.End) :
    (s.reindex d).opMat (t.reindex e) (M.submatrix e d) = s.opMat t M :=
  s.reindex_mat t d e (fun i j => (M i j).arr)

end

end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob

variable {C : Sheet} (W : C.Ob) {ι κ η : Type*}

section
variable [Finite ι] [Finite κ]
variable (M : Matrix κ ι W.End) (p : ι → W.End)

theorem eq_opMat_iff {a : C.Arr} (ha : a :ₒ W.cols ι ⟶ W.cols κ) :
    a = W.opMat M ↔ ∀ i j,
      (W.colsStack κ).pr i ⊚ a ⊚ (W.colsStack ι).inc j = (M i j).arr :=
  (W.colsStack ι).eq_opMat_iff _ (fun _ => rfl) (fun _ => rfl) M ha

theorem opMat_toOpMat {a : C.Arr} (ha : a :ₒ W.cols ι ⟶ W.cols κ) :
    W.opMat (W.toOpMat κ ι a) = a :=
  (W.colsStack ι).opMat_toOpMat _ _ _ ha

theorem toOpMat_opMat : W.toOpMat κ ι (W.opMat M) = M :=
  (W.colsStack ι).toOpMat_opMat _ _ _ M

theorem opMat_injective :
    Function.Injective (W.opMat (ι := ι) (κ := κ)) :=
  (W.colsStack ι).opMat_injective _ (fun _ => rfl) (fun _ => rfl)

theorem pr_opMat_inc (i j) :
    (W.colsStack κ).pr i ⊚ W.opMat M ⊚ (W.colsStack ι).inc j = (M i j).arr :=
  (W.colsStack ι).pr_opMat_inc _ (fun _ => rfl) (fun _ => rfl) M i j

theorem pr_opMat (i) :
    (W.colsStack κ).pr i ⊚ W.opMat M = W.opRow (M i) :=
  (W.colsStack ι).pr_opMat _ (fun _ => rfl) M i

theorem opMat_inc (j) :
    W.opMat M ⊚ (W.colsStack ι).inc j = W.opCol (fun i => M i j) :=
  (W.colsStack ι).opMat_inc _ (fun _ => rfl) M j

theorem opRow_inc (i) : W.opRow p ⊚ (W.colsStack ι).inc i = (p i).arr :=
  (W.colsStack ι).opRow_inc (fun _ => rfl) p i

theorem pr_opCol (i) : (W.colsStack ι).pr i ⊚ W.opCol p = (p i).arr :=
  (W.colsStack ι).pr_opCol (fun _ => rfl) p i

theorem opMat_natural {V : C.Ob} (N : Matrix κ ι V.End) (f : W.Hom V)
    (h : ∀ i j, f.arr ⊚ (M i j).arr = (N i j).arr ⊚ f.arr) :
    (f.cols κ).arr ⊚ W.opMat M = V.opMat N ⊚ (f.cols ι).arr :=
  (W.colsStack ι).opMat_natural (W.colsStack κ)
    (V.colsStack ι) (V.colsStack κ) M N (fun _ => f.arr) (fun _ => f.arr)
    (fun _ => f.on) (fun _ => f.on) h

theorem commute_opMat (f : W.End) (h : ∀ i j, Commute f (M i j)) :
    (f.cols κ).arr ⊚ W.opMat M = W.opMat M ⊚ (f.cols ι).arr :=
  W.opMat_natural M M f (fun i j => congrArg Hom.arr (h i j).eq)

variable [DecidableEq ι]

theorem opMat_diagonal :
    W.opMat (Matrix.diagonal p) = (W.colsStack ι).diag (W.colsStack ι) (fun i => (p i).arr) :=
  (W.colsStack ι).opMat_diagonal (fun _ => rfl) _ (fun _ => rfl) p

theorem opMat_diagonal_const (x : W.End) :
    W.opMat (Matrix.diagonal (fun _ : ι => x)) = (x.cols ι).arr :=
  W.opMat_diagonal _

theorem opMat_one :
    W.opMat (1 : Matrix ι ι W.End) = (W.cols ι).id :=
  (W.colsStack ι).opMat_one (fun _ => rfl)

end

section
variable [Finite ι] [Fintype κ] [Finite η]

theorem opMat_mul (N : Matrix η κ W.End) (M : Matrix κ ι W.End) :
    W.opMat (N * M) = W.opMat N ⊚ W.opMat M :=
  (W.colsStack ι).opMat_mul _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) N M

theorem opRow_vecMul (p : κ → W.End) (M : Matrix κ ι W.End) :
    W.opRow (Matrix.vecMul p M) = W.opRow p ⊚ W.opMat M :=
  (W.colsStack ι).opRow_vecMul _ (fun _ => rfl) (fun _ => rfl) p M

theorem opCol_mulVec (M : Matrix ι κ W.End) (p : κ → W.End) :
    W.opCol (Matrix.mulVec M p) = W.opMat M ⊚ W.opCol p :=
  (W.colsStack ι).opCol_mulVec _ (fun _ => rfl) (fun _ => rfl) M p

theorem pr_opMat_apply (M : Matrix ι κ W.End) (i : ι) (x : C.El) :
    (W.colsStack ι).pr i (W.opMat M x) = ∑ j, (M i j).arr ((W.colsStack κ).pr j x) :=
  (W.colsStack κ).pr_opMat_apply _ (fun _ => rfl) (fun _ => rfl) M i x

theorem opRow_apply (p : κ → W.End) (x : C.El) :
    W.opRow p x = ∑ j, (p j).arr ((W.colsStack κ).pr j x) :=
  (W.colsStack κ).opRow_apply (fun _ => rfl) p x
end

section
variable [Fintype ι] [Fintype κ]
variable (M : Matrix κ ι W.End)

theorem mono_opMat [DecidableEq ι] (N : Matrix ι κ W.End) (h : N * M = 1) :
    (W.opMat M).Mono :=
  (W.colsStack ι).mono_opMat _ (fun _ => rfl) (fun _ => rfl) M N h

theorem epi_opMat [DecidableEq κ] (N : Matrix ι κ W.End) (h : M * N = 1) :
    (W.opMat M).Epi :=
  (W.colsStack ι).epi_opMat _ (fun _ => rfl) (fun _ => rfl) M N h

theorem iso_opMat_iff_isUnit [DecidableEq ι] (M : Matrix ι ι W.End) :
    (W.opMat M).Iso ↔ IsUnit M :=
  (W.colsStack ι).iso_opMat_iff_isUnit _ (fun _ => rfl) (fun _ => rfl) M

end

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
