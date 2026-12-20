module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diagonal.Cross

/-! # Common quaternionic space -/
set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C12.Desk

open Eul
open scoped Quaternion RealInnerProductSpace

variable {T : Tower} {W : Coh} [T.Laws]
  [W.Metric] [W.Strict] [W.TensorCompat] [W.Linear KB]
  [Pen.Laws] [Pen.FamilyService] [GramTheory]

variable {F G K : Pen T W.C} {u v : HMat ℕ} {s t : Finset ℕ} {P Q : QMat ℕ ℕ}
open QMat

variable (y : Desk T W)

/-- A quaternionic Gram kernel realized in a quaternionic inner product
space. To avoid arbitrary finite sums and quotients, we use sum closure
of the set of indices up to equivalence. -/
private lemma gram_kernel {ι : Type 1} (r : ι → ι → ℍ)
    (symm : ∀ i j, star (r i j) = r j i)
    (pos : ∀ i, 0 ≤ (r i i).re)
    (zero : ∃ i, r i = 0)
    (add : ∀ i j, ∃ k, r k = r i + r j)
    (smul : ∀ i (q : ℍ), ∃ k, r k = q • r i) :
    ∃ (L : QSpace) (v : ι → L), Function.Surjective v ∧ ∀ i j, L.H (v i) (v j) = r i j := by
  let V : Submodule ℍ (ι → ℍ) :=
    { carrier := Set.range r
      zero_mem' := zero
      add_mem' := by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩; exact add i j
      smul_mem' := by rintro q _ ⟨i,rfl⟩; exact smul i q }
  let v (i : ι) : V := ⟨r i, i, rfl⟩
  have surj : Function.Surjective v := by
    rintro ⟨_,i,rfl⟩; exact ⟨i,rfl⟩
  choose idx spec using (show Function.Surjective v from surj)
  let H (x y : V) := x.val (idx y)
  have hs (x y : V) : star (H x y) = H y x := by
    calc
      _ = star (r (idx x) (idx y)) := congrArg (fun z : V => star (H z y)) (spec x).symm
      _ = r (idx y) (idx x) := symm ..
      _ = _ := congrArg (fun z : V => H z x) (spec y)
  have hv (x : V) (i : ι) : H x (v i) = x.val i := by
    rw [← hs]
    exact (symm i (idx x)).trans (congrArg (fun z : V => z.val i) (spec x))
  have re (x y : V) : (H x y).re = (H y x).re := by rw [← hs, Quaternion.re_star]
  let pc : PreInnerProductSpace.Core ℝ V :=
    { inner := fun x y => (H x y).re
      conj_inner_symm := fun x y => re y x
      re_inner_nonneg := by
        rintro x
        change 0 ≤ (H x x).re
        obtain ⟨i,rfl⟩ := surj x
        rw [hv]
        exact pos i
      add_left := fun _ _ _ => rfl
      smul_left := fun _ _ _ => rfl }
  have null (x y : V) (h : (H x x).re = 0) : (H y x).re = 0 := by
    have z := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℝ) y x
    change ‖(H y x).re‖ * ‖(H x y).re‖ ≤ (H y y).re * (H x x).re at z
    rw [re x y, h, MulZeroClass.mul_zero] at z
    exact norm_eq_zero.mp (by nlinarith only [z])
  have definite (x : V) (h : (H x x).re = 0) : x = 0 := by
    refine Subtype.ext (funext fun i => ?_)
    change x.val i = 0
    rw [← hv]
    have z := null x ((H x (v i)) • v i) h
    change (H x (v i) * H (v i) x).re = 0 at z
    rw [← hs x, Quaternion.self_mul_star, Quaternion.re_coe] at z
    exact Quaternion.normSq_eq_zero.mp z
  let c : InnerProductSpace.Core ℝ V := ⟨pc, definite⟩
  let L : QSpace :=
    { carrier := V
      add := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
      ips := InnerProductSpace.ofCore pc
      H := H
      H_star := hs
      H_add := fun _ _ _ => rfl
      H_smul := fun _ _ _ => rfl
      H_re := fun _ _ => rfl }
  exact ⟨L, v, surj, fun i j => hv (v i) j⟩

/-- Realization on a common quaternionic inner product space. -/
structure Realization where
  L : QSpace
  v : Pen T W.C → QRow ℕ → L
  bound : ∀ w : L, ∃ F x, y.Diagonal F ∧ w = v F x
  pair {F G : Pen T W.C} (f : y.Diagonal F) (g : y.Diagonal G) (x z : QRow ℕ) :
    L.H (v F x) (v G z) = (x * y.M F G * z.adj) () ()

private lemma sum_closure (f : y.Diagonal F) (g : y.Diagonal G) (x z : QRow ℕ) :
    ∃ H, ∃ w : QRow ℕ, y.Diagonal H ∧
      ∀ {K}, y.Diagonal K → w * y.M H K = x * y.M F K + z * y.M G K := by
  obtain ⟨s,P,p,d⟩ := copy_fresh G.supp F.supp
  have m := y.transform_copy g.based p
  let G' := G.pull s P 0
  refine ⟨F.prod G', x * diagId F.supp + z * P.adj * diagId G'.supp,
    f.prod (m.diagonal g) d, ?_⟩
  intro K k
  rw [QMat.add_mul, QMat.mul_assoc, ← (y.transform_left f.based m.right d).M_left k.based,
      QMat.mul_assoc (z * P.adj), ← (y.transform_right f.based m.right d).M_left k.based,
      m.M_left k.based, QMat.mul_assoc, ← QMat.mul_assoc P.adj, p.ortho,
      (y.M_rows g.based k.based).diagId_mul]

lemma exists_realization : Nonempty y.Realization := by
  classical
  let I := {F // y.Diagonal F} × QRow ℕ
  let r (a b : I) := (a.2 * y.M a.1 b.1 * b.2.adj) () ()
  refine (gram_kernel r ?sym ?pos ?zero ?add ?smul).elim ?mk
  case mk =>
    rintro L ⟨v,surj,pair⟩
    let w (F) (x) := if f : y.Diagonal F then v (⟨F,f⟩, x) else 0
    refine ⟨L,w,?_,?_⟩
    · intro z
      obtain ⟨⟨⟨F,f⟩,x⟩,rfl⟩ := surj z
      exact ⟨F,x,f, by simp [w,f]⟩
    · intro F G f g x z
      simpa only [w, dite_eq_left f, dite_eq_left g, r] using pair (⟨F,f⟩,x) (⟨G,g⟩,z)
  · intro a b
    simp only [r]
    rw [← adj_apply, adj_mul, adj_adj, adj_mul, y.M_symm a.1.2.based b.1.2.based,
      QMat.mul_assoc]
  · intro a
    simp only [r, a.1.2.eqn]
    rw [← HMat.rowPair, HMat.rowPair_self_re]
    exact HMat.quad_nonneg (y.hg_psd a.1.2.based) _
  · obtain ⟨F,o⟩ := has_one T W
    exact ⟨(⟨F,y.diagonal_one o⟩,0), by funext; simp [r]⟩
  · intro a b
    obtain ⟨H,w,h,e⟩ := y.sum_closure a.1.2 b.1.2 a.2 b.2
    refine ⟨(⟨H,h⟩,w),?_⟩
    funext c
    simp [r, e c.1.2, QMat.add_mul]
  · intro a q
    refine ⟨(a.1, scalar q * a.2),?_⟩
    funext
    simp [r, QMat.mul_assoc]

namespace Realization

variable {y} (R : y.Realization)

def vec (F : Pen T W.C) (i : ℕ) : R.L := R.v F (unitRow i)

lemma ext_v {a b : R.L}
    (h : ∀ {K}, y.Diagonal K → ∀ x, R.L.H a (R.v K x) = R.L.H b (R.v K x)) : a = b := by
  rw [← sub_eq_zero, ← R.L.H_self_eq_zero, QSpace.H_sub, sub_eq_zero]
  obtain ⟨K,x,k,e⟩ := R.bound (a - b)
  rw [e]
  exact h k x

lemma H_vec (f : y.Diagonal F) (k : y.Diagonal K) (i : ℕ) (x : QRow ℕ) :
    R.L.H (R.vec F i) (R.v K x) = (y.M F K * x.adj) i () := by
  rw [vec, R.pair f k, QMat.mul_assoc, unitRow_mul_apply]

lemma gram (f : y.Diagonal F) (i j : ℕ) :
    R.L.H (R.vec F i) (R.vec F j) = y.hg F i j := by
  simp [vec, R.pair f f, f.eqn]

variable {i j : ℕ}

lemma off (f : y.Diagonal F) (hi : i ∉ F.supp) : R.vec F i = 0 := by
  rw [← R.L.H_self_eq_zero, R.gram f]
  exact (y.hg_on F).rows.eq_zero hi _

lemma unit (f : y.Diagonal F) (hi : i ∈ F.supp) :
    W.d (F.obj (.diagId {i})) = ‖R.vec F i‖ ^ 2 := by
  rw [y.d_axis f.based hi, ← R.gram f, QSpace.H_self, Quaternion.re_coe]

lemma pair_sum (f : y.Diagonal F) (hi : i ∈ F.supp) (hj : j ∈ F.supp) (c : color i = color j) :
    W.d (F.obj (unitRow i + unitRow j).sq) = ‖R.vec F i + R.vec F j‖ ^ 2 := by
  rw [y.d_sum f.based hi hj c, ← real_inner_self_eq_norm_sq,
    ← R.L.H_re, QSpace.H_add_right, QSpace.H_add, QSpace.H_add]
  simp only [R.gram f]

section
variable (m : y.Transform F G P) (f : y.Diagonal F)
include m f

lemma push (i : ℕ) :
    R.vec G i = ∑ j ∈ F.supp, P i j • R.vec F j := by
  apply R.ext_v
  intro K k x
  rw [R.H_vec (m.diagonal f) k, m.M_left k.based, QMat.mul_assoc, mul_apply_of_cols m.cols]
  simp only [QSpace.H_sum, QSpace.H_smul, R.H_vec f k]

lemma v_push (x : QRow ℕ) : R.v G x = R.v F (x * P) := by
  apply R.ext_v
  intro K k z
  rw [R.pair (m.diagonal f) k, R.pair f k, m.M_left k.based, ← QMat.mul_assoc]

lemma row (e : unitRow j * P = unitRow i) : R.vec G j = R.vec F i := by
  rw [vec, R.v_push m f, e, vec]

lemma row_smul {q : ℍ} (e : unitRow j * P = scalar q * unitRow i) :
    R.vec G j = q • R.vec F i := by
  rw [vec, R.v_push m f, e, vec]
  apply R.ext_v
  intro K k x
  simp only [QSpace.H_smul, R.pair f k, QMat.mul_assoc, scalar_mul_apply]

end

lemma clip (m : y.Transform F G (diagId s)) (f : y.Diagonal F)
    (hi : i ∈ s) : R.vec G i = R.vec F i :=
  R.row m f (cols_unitRow hi).mul_diagId

lemma clip_all (m : y.Transform F G (diagId F.supp)) (f : y.Diagonal F)
    (e : G.supp = F.supp) : R.vec G = R.vec F := by
  funext i
  by_cases hi : i ∈ F.supp
  · exact R.clip m f hi
  · rw [R.off (m.diagonal f) (e ▸ hi), R.off f hi]

lemma ren {σ : ℕ → ℕ} (m : y.Transform F G (selectOn s σ)) (f : y.Diagonal F)
    (hi : i ∈ s) : R.vec G i = R.vec F (σ i) :=
  R.row m f (unitRow_mul_selectOn hi _)

end Realization
end OAI.NumberTheory.BSD.RADCOM.C12.Desk
