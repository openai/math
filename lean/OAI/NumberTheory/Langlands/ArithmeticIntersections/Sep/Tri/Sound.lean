module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.ExistDefs
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Sound (row-concise) arrays
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Tri
open Finset
open scoped Classical

variable {F R B C R' B' C' : Type} [Field F]
  [Fintype B] [Fintype C] [Fintype B'] [Fintype C'] {X : Tri F R B C}

namespace Sound

theorem some (h : X.Sound) (i : R) : ∃ b c, X.mat (i,b) c ≠ 0 := by
  obtain ⟨a,ha⟩ := h.2 i
  by_contra! hf
  simpa [hf] using ha i

theorem row_nonempty (h : X.Sound) : Nonempty R := h.1

theorem bath_nonempty (h : X.Sound) : Nonempty B :=
  let ⟨b,_⟩ := h.some (Classical.choice h.1)
  ⟨b⟩

theorem col_nonempty (h : X.Sound) : Nonempty C :=
  let ⟨_,c,_⟩ := h.some (Classical.choice h.1)
  ⟨c⟩

theorem bump (h : X.Sound) (g : C → ℝ) : (X.bump g).Sound := h

theorem shift (h : X.Sound) (d : ℝ) : (X.shift d).Sound := h

theorem map (h : X.Sound) {L : Type} [Field L] (f : F →+* L) : (X.map f).Sound := by
  refine ⟨h.1, fun i => ?_⟩
  obtain ⟨a,ha⟩ := h.2 i
  refine ⟨fun b c => f (a b c), fun r => ?_⟩
  simp only [Tri.map, Matrix.map_apply, ← map_mul, ← map_sum, ha,
    apply_ite f, map_zero, map_one]

theorem reindex (h : X.Sound) (r : R ≃ R') (b : B ≃ B') (c : C ≃ C') :
    (X.reindex r b c).Sound := by
  refine ⟨h.1.map r, fun i => ?_⟩
  obtain ⟨a,ha⟩ := h.2 (r.symm i)
  refine ⟨fun u v => a (b.symm u) (c.symm v), fun s => ?_⟩
  rw [← b.sum_comp]
  simp_rw [← c.sum_comp, Tri.reindex, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [ha, Equiv.apply_eq_iff_eq]

theorem cat (h : X.Sound) (Y : Tri F R B C') : (X.cat Y).Sound := by
  refine ⟨h.1, fun i => ?_⟩
  obtain ⟨a,ha⟩ := h.2 i
  exact ⟨fun b => Sum.elim (a b) (fun _ => 0), fun r => by
    simpa [Tri.cat,Fintype.sum_sum_type] using ha r⟩

theorem cat_right (h : X.Sound) (Y : Tri F R B C') : (Y.cat X).Sound := by
  refine ⟨h.1, fun i => ?_⟩
  obtain ⟨a,ha⟩ := h.2 i
  exact ⟨fun b => Sum.elim (fun _ => 0) (a b), fun r => by
    simpa [Tri.cat,Fintype.sum_sum_type] using ha r⟩

theorem pair (h : X.Sound) {Y : Tri F R' B C'} (k : Y.Sound) :
    (X.pair Y).Sound := by
  refine ⟨h.1.map Sum.inl, ?_⟩
  rintro (i|i)
  · obtain ⟨a,ha⟩ := h.2 i
    refine ⟨fun b => Sum.elim (a b) (fun _ => 0), ?_⟩
    rintro (s|s) <;> simp [Tri.pair,Fintype.sum_sum_type,ha]
  · obtain ⟨a,ha⟩ := k.2 i
    refine ⟨fun b => Sum.elim (fun _ => 0) (a b), ?_⟩
    rintro (s|s) <;> simp [Tri.pair,Fintype.sum_sum_type,ha]

theorem prod (h : X.Sound) {Y : Tri F R' B' C'} (k : Y.Sound) :
    (X.prod Y).Sound := by
  refine ⟨⟨(h.1.some,k.1.some)⟩, ?_⟩
  rintro ⟨i,j⟩
  obtain ⟨a,ha⟩ := h.2 i
  obtain ⟨d,hd⟩ := k.2 j
  refine ⟨fun b c => a b.1 c.1 * d b.2 c.2, ?_⟩
  rintro ⟨r,s⟩
  simp_rw [Tri.prod,Matrix.of_apply,Fintype.sum_prod_type, mul_mul_mul_comm (X.mat _ _) (Y.mat _ _)]
  simp_rw [← mul_sum, ← sum_mul, ← mul_sum, ← sum_mul, ha, hd]
  by_cases r = i <;> simp [*]


theorem pow (h : X.Sound) (I : Type) [Fintype I] [DecidableEq I] : (X.pow I).Sound := by
  refine ⟨⟨fun _ => h.1.some⟩, fun i => ?_⟩
  choose a ha using fun j => h.2 (i j)
  refine ⟨fun b c => ∏ j, a j (b j) (c j), fun r => ?_⟩
  calc
    _ = ∏ j, ∑ b, ∑ c, X.mat (r j,b) c * a j b c := by
      simp_rw [Fintype.prod_sum,prod_mul_distrib]
      rfl
    _ = _ := by
      simp_rw [ha]
      split_ifs with eq
      · simp [eq]
      · obtain ⟨j,hj⟩ : ∃ j, r j ≠ i j := not_forall.mp (eq <| funext ·)
        exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

theorem copies (h : X.Sound) {S : Type} [Fintype S] [Nonempty S] (e : S → B ≃ B') :
    (X.copies e).Sound := by
  refine ⟨⟨(Classical.ofNonempty,h.1.some)⟩, ?_⟩
  rintro ⟨s,i⟩
  obtain ⟨a,ha⟩ := h.2 i
  refine ⟨fun b c => if c.1 = s then a ((e s).symm b) c.2 else 0, ?_⟩
  rintro ⟨t,r⟩
  rw [← (e s).sum_comp]
  simp_rw [Tri.copies,Matrix.of_apply,Fintype.sum_prod_type,mul_ite,mul_zero,
    ← ite_sum_zero, sum_ite_eq', mem_univ, ite_true]
  by_cases g : t = s <;> simp [g,ha]

theorem reps (h : X.Sound) (S : Type) [Fintype S] [Nonempty S] :
    (X.reps S).Sound :=
  h.copies _

theorem of_full [Nonempty R] [Nonempty B] [DecidableEq R] [DecidableEq B]
    (M : Matrix C (R × B) F) (h : X.mat * M = 1) : X.Sound := by
  obtain ⟨b⟩ := ‹Nonempty B›
  refine ⟨inferInstance, fun i => ⟨fun t c => if t = b then M c (i,b) else 0, fun r => ?_⟩⟩
  simp [← Matrix.mul_apply, h, Matrix.one_apply]

theorem base (F R B : Type) [Field F] [Fintype R] [Fintype B]
    [Nonempty R] [Nonempty B] : (Tri.base F R B).Sound :=
  of_full 1 <| by
    rw [Matrix.mul_one]
    ext
    simp [Tri.base, Matrix.one_apply]

theorem row [Fintype R] (h : X.Sound) [DecidableEq R'] [Nonempty R']
    {M : Matrix R' R F} {N : Matrix R R' F} (he : M * N = 1) :
    (X.row M).Sound := by
  refine ⟨inferInstance, fun i => ?_⟩
  choose a ha using h.2
  refine ⟨fun b c => ∑ j, a j b c * N j i, fun r => ?_⟩
  simp_rw [Tri.row,Matrix.of_apply, sum_mul]
  simp_rw [sum_comm (γ := C) (α := R), sum_comm (γ := B) (α := R)]
  simp_rw [mul_assoc, ← mul_sum]
  calc
    _ = (M*N) r i := by
      rw [Matrix.mul_apply]
      refine sum_congr rfl fun x _ => congrArg (M r x * ·) ?_
      simp_rw [mul_sum, sum_comm (γ := C) (α := R), sum_comm (γ := B) (α := R),
        ← mul_assoc, ← sum_mul, ha]
      simp
    _ = _ := by simp [he,Matrix.one_apply]

theorem col (h : X.Sound) {Y : Tri F R B C'} {M : Matrix C' C F}
    (he : X.mat = Y.mat * M) : Y.Sound := by
  refine ⟨h.1,fun i => ?_⟩
  obtain ⟨a,ha⟩ := h.2 i
  refine ⟨fun b c => ∑ j, M c j * a b j, fun r => ?_⟩
  rw [← ha,he]
  simp_rw [Matrix.mul_apply,sum_mul,mul_assoc,mul_sum]
  exact sum_congr rfl fun _ _ => sum_comm

end Sound
end Tri
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

