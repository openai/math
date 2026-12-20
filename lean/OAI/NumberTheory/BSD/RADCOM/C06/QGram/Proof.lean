module

public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.API
import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Tools
import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Read

namespace OAI.NumberTheory.BSD.RADCOM.Eul
namespace QProof

open scoped Quaternion
open Finset
open QMat (unitRow)

variable {J P : PSys} {s : Finset ℕ} {U W : HMat ℕ}
variable {e : Edge} {x y z : QRow ℕ} {c d : Color}
variable (ht : Tensorial J s P) (hj : Test J)

section Linking

variable (hp : PositiveAt s P U) (hw : W.On s)
variable (he : Disjoint s e.supp) (hx : x.RealRay (color e.a) s)

local notation "H" => gram s P W
local notation "t" => s ∪ e.supp
local notation "G" => gram t (P.link e x) W
local notation "M" => e.matrix s x

include ht hj hp hw he hx

/-- Old pairings unchanged. -/
private lemma old (hy : y.RealRay c s) (hz : z.RealRay d s) :
    (G).rowPair y z = (H).rowPair y z := by
  apply edge_probe t c d
  intro f hf ha hb
  subst c d
  obtain ⟨hf',hd⟩ := disjoint_union_left.mp hf
  rw [← single (ht.link he hx.cols) hj (hw.mono subset_union_left) hf
        (hy.mono subset_union_left) (hz.mono subset_union_left),
      ← single ht hj hw hf' hy hz]
  refine Poly.op_eq_on (fun V hV => ?_) (arc_on hy.cols hz.cols _) (hw.mono subset_union_left)
  have hde : Disjoint (s ∪ f.supp) e.supp := disjoint_union_left.mpr ⟨he,hd.symm⟩
  rw [PSys.link_apply, ← singleton_union, union_comm, ← PSys.bind_apply P,
    (ht.bind_single hf').link_base hj (hp.bind_single hf') hde
      (hx.cols.mono subset_union_left) hV, PSys.bind_apply, union_empty]

omit hp in
/-- The tail acts like x, via endpoint Plücker. -/
private lemma tail (hy : y.RealRay c t) :
    (G).rowPair (unitRow e.a) y = (G).rowPair x y := by
  symm
  rw [← sub_eq_zero, ← HMat.rowPair_sub_left]
  have hx' : (x - unitRow e.a).RealRay (color e.a) t :=
    (hx.mono subset_union_left).sub (.unit (mem_union_right _ e.a_mem))
  apply edge_probe t (color e.a) c
  intro f hf ha hb
  subst c
  have hxf : (x - unitRow e.a).RealRay (color f.a) t := by rwa [← ha]
  rw [← single (ht.link he hx.cols) hj (hw.mono subset_union_left) hf hxf hy,
    PSys.link_apply, arc, ← mul_smul, mul_comm _ (ux _), ← mul_assoc,
    mul_comm _ (bra y _), mul_smul]
  have hs := (ht.bind_single he).shell_single hf
  rw [PSys.bind_apply, singleton_union] at hs
  rw [hs.endpoint hxf.tint (.unitRow _)]
  simp

/-- The head acts like q x against old rows. -/
private lemma head_old (hy : y.RealRay c s) :
    (G).rowPair (unitRow e.b) y = e.q * (H).rowPair x y := by
  apply edge_probe t (color e.b) c
  intro f hf ha hb
  subst c
  obtain ⟨hf',hd⟩ := disjoint_union_left.mp hf
  have hde : Disjoint (s ∪ f.supp) e.supp := disjoint_union_left.mpr ⟨he,hd.symm⟩
  rw [← single (ht.link he hx.cols) hj (hw.mono subset_union_left) hf
        (.unit' (mem_union_right _ e.b_mem) ha) (hy.mono subset_union_left),
    ← mul_assoc, ← pair ht hj hw he hf' hd ha hx hy]
  have wf : (P {e,f}).Weight e.supp 2 := ht.weight hj hp
    ((Fresh.singleton.mpr hf').insert (by simpa using hde)) (mem_insert_self ..)
  have wo : (arc (unitRow e.b) y f).Weight e.supp 1 :=
    (DiffOp.Weight.bra_left (QMat.cols_unitRow e.b_mem)
      (QMat.cols_unitRow (mem_union_right _ f.a_mem)) hde).mul
      ((bra_on (hy.cols.mono subset_union_left)
        (QMat.cols_unitRow (mem_union_right _ f.b_mem))).weight hde)
  rw [PSys.link_apply, ← mul_smul, ux_sub, mul_add, mul_add, add_smul, add_smul,
    Poly.add_apply, Poly.add_apply,
    wf.op_apply_zero (wo.mul ((ux_on hx.cols).weight he)) (by decide) hw he,
    wf.op_apply_zero (wo.mul (.ux_in (QMat.cols_unitRow e.a_mem))) (by decide) hw he,
    zero_add, zero_add, mul_comm, arc, ← mul_assoc]

private lemma diagonals :
    (G).rowPair (unitRow e.b) (unitRow e.b) = (G).rowPair (unitRow e.a) (unitRow e.a) := by
  have sg {y : QRow ℕ} {c} := square (x := y) (c := c) (ht.link he hx.cols) hj (hw.mono subset_union_left)
  rw [HMat.rowPair_self, HMat.rowPair_self,
    ← sg (.unit (mem_union_right _ e.b_mem)), ← sg (.unit (mem_union_right _ e.a_mem)),
    PSys.link_apply, insert_empty_eq,
    smul_comm (ux (unitRow e.b)), smul_comm (ux (unitRow e.a)),
    ht.u_a hj hp he, ht.u_b hj hp he]

private lemma link : G = (H).push M := by
  let R (y z : QRow ℕ) := (G).rowPair y z = ((H).push M).rowPair y z
  have sym {y z} (h : R y z) : R z y := by
    exact ((G).star_rowPair y z).symm.trans ((congrArg star h).trans (HMat.star_rowPair ..))
  have old' {c d} {y z : QRow ℕ} (hy : y.RealRay c s) (hz : z.RealRay d s) : R y z := by
    unfold R
    rw [old ht hj hp hw he hx hy hz, HMat.push_rowPair,
      Edge.old_mul he hy.cols, Edge.old_mul he hz.cols]
  have tail' {c} {y : QRow ℕ} (hy : y.RealRay c t)
      (h : R x y) : R (unitRow e.a) y := by
    unfold R
    rw [tail ht hj hw he hx hy, h, HMat.push_rowPair, HMat.push_rowPair,
      Edge.old_mul he hx.cols, Edge.row_a he]
  have head' {c} {y : QRow ℕ} (hy : y.RealRay c s) : R (unitRow e.b) y := by
    unfold R
    rw [head_old ht hj hp hw he hx hy, HMat.push_rowPair, Edge.row_b he,
      Edge.old_mul he hy.cols, HMat.rowPair_scalar_mul_left]
  have coord {i} (hi : i ∈ t) {c} {y : QRow ℕ} (hy : y.RealRay c s) :
      R (unitRow i) y := by
    simp only [mem_union, Edge.supp, mem_insert, mem_singleton] at hi
    rcases hi with hi | rfl | rfl
    · exact old' (.unit hi) hy
    · exact tail' (hy.mono subset_union_left) (old' hx hy)
    · exact head' hy
  have tail_coord {i} (hi : i ∈ t) : R (unitRow e.a) (unitRow i) :=
    tail' (.unit hi) (sym (coord hi hx))
  have hb := mem_union_right s e.b_mem
  refine HMat.ext_on (gram_on ..) ((H).on_push (e.rows_matrix ..)) (fun i hi j hj' => ?_)
  rw [← HMat.rowPair_unitRow, ← HMat.rowPair_unitRow]
  simp only [mem_union, Edge.supp, mem_insert, mem_singleton] at hi
  rcases hi with hi | rfl | rfl
  · exact sym (coord hj' (.unit hi))
  · exact tail_coord hj'
  simp only [mem_union, Edge.supp, mem_insert, mem_singleton] at hj'
  rcases hj' with hj' | rfl | rfl
  · exact head' (.unit hj')
  · exact sym (tail_coord hb)
  rw [diagonals ht hj hp hw he hx,
    tail_coord (mem_union_right _ e.a_mem), HMat.push_rowPair, HMat.push_rowPair,
    Edge.row_a he, Edge.row_b he, HMat.rowPair_scalar_mul_right,
    HMat.rowPair_scalar_mul_left, HMat.rowPair_self, ← Quaternion.coe_commutes,
    mul_assoc, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
    e.unit, one_mul, Quaternion.coe_one, mul_one]

end Linking

/-! ## Positivity by linking to a common color -/

private lemma polar (q : ℍ) : ∃ u : ℍ, ‖u‖ = 1 ∧ ‖q‖ • u = q := by
  by_cases h : q = 0
  · exact ⟨1, by simp, by simp [h]⟩
  have hn := norm_ne_zero_iff.mpr h
  exact ⟨‖q‖⁻¹ • q, by rw [norm_smul]; simp [hn], smul_inv_smul₀ hn q⟩

include ht hj

private lemma pos_aux (hp : PositiveAt s P W)
    (y : QRow ℕ) (v : Finset ℕ) (hv : v ⊆ s) (hx : x.RealRay c s) :
    0 ≤ (gram s P W).quad (x + y * QMat.diagId v).adj := by
  induction v using Finset.induction_on generalizing s P x with
  | empty =>
    rw [QMat.diagId_empty, QMat.mul_zero, add_zero, ← square ht hj hp.on hx]
    exact (hp.ux ht x).sunny (Fresh.empty s) le_rfl
  | @insert i v hi ih =>
    obtain ⟨hi',hv'⟩ := insert_subset_iff.mp hv
    obtain ⟨q,hq,hq'⟩ := polar (y () i)
    obtain ⟨e,he,ha,hb,heq⟩ := exists_edge s (color i) c hq
    have he' := QMat.RealRay.unit' hi' ha.symm
    let z := x + ‖y () i‖ • unitRow e.b
    have hz : z.RealRay c (s ∪ e.supp) :=
      (hx.mono subset_union_left).add
        ((QMat.RealRay.unit' (mem_union_right _ e.b_mem) hb).smul _)
    have h := ih (ht.link he he'.cols) (hp.link ht he _) (hv'.trans subset_union_left) hz
    have hm : (z + y * QMat.diagId v) * e.matrix s (unitRow i) =
        x + y * QMat.diagId (insert i v) := by
      dsimp only [z]
      rw [QMat.add_mul, QMat.add_mul, Edge.old_mul he hx.cols,
        Edge.old_mul he (((QMat.cols_diagId v).mul y).mono hv'),
        QMat.smul_mul, Edge.row_b he, heq, add_assoc]
      congr 1
      ext k j : 1
      cases k
      by_cases hji : j = i <;>
        simp [QMat.unitRow_apply, QMat.mul_diagId_apply, hji, hi, hq']
    rw [link ht hj hp hp.on he he', HMat.push_quad, ← QMat.adj_mul, hm] at h
    exact h

private lemma pos (hp : PositiveAt s P W) : 0 ≤ gram s P W := by
  refine HMat.nonneg_iff.mpr fun z => ?_
  rw [← (gram_on s P W).pull_diagId, HMat.pull_quad]
  simpa only [zero_add, QMat.adj_mul, QMat.adj_diagId, QMat.adj_adj] using
    pos_aux ht hj hp z.adj s Subset.rfl (c := .E) .zero

end QProof

public theorem gramTheory : GramTheory where
  casimir ht hj _ hw _ _ _ _ _ _ hx hx' hy hy' _ _ he hf hef hea heb hfa hfb ho hq :=
    QProof.casimir ht hj hw hx hx' hy hy' he hf hef hea heb hfa hfb ho hq
  gram_single ht hj _ hw _ he _ _ hx hy := QProof.single ht hj hw he hx hy
  gram_bra ht hj _ hw _ _ _ hx hy := QProof.empty_path ht hj hw hx hy
  gram_pair ht hj _ hw _ _ he hf hd hc _ _ hx hy := QProof.pair ht hj hw he hf hd hc hx hy
  gram_nonneg ht hj _ hp := QProof.pos ht hj hp
  gram_link ht hj _ hp _ hw _ he _ hx := QProof.link ht hj hp hw he hx

end OAI.NumberTheory.BSD.RADCOM.Eul
