module
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.API
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Decompose

/-!
# Gram tools

Ordinary API derived with `[GramTheory]`.

* Readout via fresh edges. Endpoint independence.
* Real part formula.
* Monotonicity.
* Casimir split.
* Link movement.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Eul

open scoped Quaternion RealInnerProductSpace
open QMat (unitRow)

/-- Equality of quaternions by all fresh edge probes in given colors. -/
lemma edge_probe (s : Finset ℕ) (c d : Color) {x y : ℍ}
    (h : ∀ e : Edge, Disjoint s e.supp → c = color e.a → d = color e.b →
      -2 * (e.q * x).re = -2 * (e.q * y).re) : x = y := by
  suffices ∀ i, ⟪qb i, x⟫ = ⟪qb i, y⟫ by
    rw [← qb.sum_repr' x, ← qb.sum_repr' y]
    simp only [this]
  intro i
  obtain ⟨e,he,ha,hb,hq⟩ := exists_edge s c d (q := star (qb i))
    (by rw [norm_star, qb.orthonormal.1])
  rw [real_inner_quat_def', real_inner_quat_def', ← hq]
  exact mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0) (h e he ha.symm hb.symm)

namespace Tensorial
variable [GramTheory] {s t : Finset ℕ} {P J : PSys}
variable {x y : QRow ℕ} {W U : HMat ℕ} {i j : ℕ} {e : Edge} {a b : Color}

section
variable (h : Tensorial J s P) (hj : Test J)
include h hj

lemma gram_entry (hw : W.On s) (hi : i ∈ s) (hj' : j ∈ s)
    (he : Disjoint s e.supp) (ha : color i = color e.a) (hb : color j = color e.b) :
    ((br i e.a * br j e.b) • P {e}) W = -2 * (e.q * gram s P W i j).re := by
  simpa using h.gram_single hj hw he (.unit' hi ha) (.unit' hj' hb)

lemma gram_br (hw : W.On s) (hi : i ∈ s) (hj' : j ∈ s) (hc : color i = color j) :
    (br i j • P ∅) W = -2 * (gram s P W i j).re := by
  simpa using h.gram_bra hj hw (.unit' hi hc) (.unit hj')

lemma gram_ux (hw : W.On s) (hx : x.RealRay a s) :
    (ux x • P ∅) W = (gram s P W).quad x.adj := by
  have hh := h.gram_bra hj hw hx hx
  rw [bra_self, two_mul, neg_smul, add_smul, Poly.neg_apply, Poly.add_apply,
    HMat.rowPair_self_re] at hh
  linarith

lemma gram_diag (hw : W.On s) (hi : i ∈ s) :
    (ux (unitRow i) • P ∅) W = (gram s P W).diagonal i := by
  simpa using h.gram_ux hj hw (.unit hi)

/-- Independence when moving along an endpoint of a readout. -/
lemma gram_endpoint (hw : W.On s) (hx : x.RealRay a s) (hy : y.RealRay b s) (r : ℝ) :
    (gram s P (W + r • x.sq)).rowPair x y = (gram s P W).rowPair x y := by
  apply edge_probe s a b
  intro e he ha hb
  subst a b
  rw [← h.gram_single hj (hw.add (hx.cols.sq.smul r)) he hx hy,
    ← h.gram_single hj hw he hx hy, mul_smul]
  exact ((h.shell_single he).op _).eval_endpoint hx.tint (.unitRow _) W r

lemma gram_endpoint_entry (hw : W.On s) (hi : i ∈ s) (hj' : j ∈ s) (r : ℝ) :
    gram s P (W + r • HMat.diagId {i}) i j = gram s P W i j := by
  simpa only [HMat.rowPair_unitRow, QMat.sq_unitRow] using
    h.gram_endpoint hj hw (.unit hi) (.unit hj') r

lemma gram_mono (hw : PositiveAt s P W) (hu : U.On s) (hle : W ≤ U) :
    gram s P W ≤ gram s P U := by
  rw [← sub_nonneg]
  have hp := ((h.shift (hu.sub hw.on)).sub h).gram_nonneg hj
    (hw.shift_sub h (sub_nonneg.mpr hle))
  rw [← gramLinear_apply, map_sub, gramLinear_apply, gram_shift, add_sub_cancel,
    gramLinear_apply] at hp
  exact hp

/-- Real directions read as derivatives. -/
lemma gram_deriv (hw : W.On s) (hu : U.On s) (hc : U.Tint) (hr : U.EntriesIn qReal) :
    (d U • P ∅) W = ⟪U, gram s P W⟫ := by
  have hg : U.Graded (fun _ => qReal) color := ⟨hc.color, hr⟩
  obtain ⟨v,r,hv,hs,_,_,he⟩ := hg.exists_sum_sq hu
  rw [he, map_sum, Finset.sum_smul, Poly.sum_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : (v i).RealRay (color i) s :=
    ⟨(hv i).mono Color.qReal_le_tintCoeff, (hv i).mem, hs i⟩
  rw [map_smul, smul_assoc, Poly.smul_apply, real_inner_smul_left, ← ux,
    h.gram_ux hj hw hx, ← HMat.inner_cov, real_inner_comm]
  simp

lemma gram_bind_b (hw₀ : PositiveAt s P U) (hw : W.On s) (he : Disjoint s e.supp)
    (hj' : j ∈ s) :
    gram (s ∪ e.supp) (P.bind {e}) W e.b j = 0 := by
  apply edge_probe (s ∪ e.supp) (color e.b) (color j)
  intro f hf ha hb
  rw [← (h.bind_single he).gram_entry hj (hw.mono Finset.subset_union_left)
    (Finset.mem_union_right _ e.b_mem) (Finset.mem_union_left _ hj') hf ha hb,
    PSys.bind_apply]
  have hs : Fresh s ({e} ∪ {f}) :=
    (Fresh.singleton.mpr he).append (by simpa using hf)
  have hd : Disjoint (s ∪ f.supp) e.supp :=
    Finset.disjoint_union_left.mpr ⟨he, (Finset.disjoint_union_left.mp hf).2.symm⟩
  have hwgt : (br e.b f.a * br j f.b).Weight e.supp 1 :=
    (DiffOp.Weight.bra_left (QMat.cols_unitRow e.b_mem)
        (QMat.cols_unitRow (Finset.mem_union_right _ f.a_mem)) hd).mul
      ((br_on (Finset.mem_union_left _ hj') (Finset.mem_union_right _ f.b_mem)).weight hd)
  rw [(h.weight hj hw₀ hs (e := e) (by simp)).op_apply_zero hwgt (by decide) hw he]
  simp

lemma gram_bind_line (hw₀ : PositiveAt s P U) (hw : W.On s) (he : Disjoint s e.supp)
    (hx : x.RealRay (color e.a) s) (t : ℝ) :
    gram (s ∪ e.supp) (P.bind {e}) (W + t • (x - unitRow e.a).sq)
    = gram (s ∪ e.supp) (P.bind {e}) W + t • (gram s P W).push (e.matrix s x) := by
  rw [h.gram_link_along he hx.tint, h.gram_link hj hw₀ hw he hx]

lemma gram_bind_line_entry (hw₀ : PositiveAt s P U) (hw : W.On s)
    (he : Disjoint s e.supp) (hi : i ∈ s) (hc : color i = color e.a)
    (hj' : j ∈ s) (t : ℝ) :
    gram (s ∪ e.supp) (P.bind {e}) (W + t • (unitRow i - unitRow e.a).sq) e.b j
    = t • (e.q * gram s P W i j) := by
  rw [h.gram_bind_line hj hw₀ hw he (.unit' hi hc), HMat.mat_add, QMat.add_apply,
    h.gram_bind_b hj hw₀ hw he hj', zero_add, HMat.mat_smul, QMat.smul_apply, ← HMat.rowPair_unitRow,
    HMat.push_rowPair, Edge.row_b he, Edge.row_old he _ hj']
  simp

lemma gram_move (hw₀ : PositiveAt s P U) (hw : W.On s)
    (he : Disjoint s e.supp) (hi : i ∈ s) (hc : color i = color e.a)
    (hj' : j ∈ s) (c t : ℝ) :
    gram (s ∪ e.supp) (P.bind {e}) (W - c • HMat.diagId {i}
      + c • HMat.diagId {e.b} + t • (unitRow e.a - unitRow i).sq) e.b j
    = t • (e.q * gram s P W i j) := by
  have hw' : (W + -c • HMat.diagId {i}).On s :=
    hw.add (((HMat.on_diagId _).mono (Finset.singleton_subset_iff.mpr hi)).smul _)
  have hd : (unitRow i - unitRow e.a).sq.On (s ∪ e.supp) :=
    ((QMat.cols_unitRow (Finset.mem_union_left _ hi)).sub
      (QMat.cols_unitRow (Finset.mem_union_right _ e.a_mem))).sq
  rw [add_right_comm, sub_eq_add_neg, ← neg_smul,
    ← neg_sub (unitRow i), QMat.sq_neg,
    (h.bind_single he).gram_endpoint_entry hj
      ((hw'.mono Finset.subset_union_left).add (hd.smul _))
      (Finset.mem_union_right _ e.b_mem) (Finset.mem_union_left _ hj'),
    h.gram_bind_line_entry hj hw₀ hw' he hi hc hj',
    h.gram_endpoint_entry hj hw hi hj']

end

end Tensorial

/-- Splitting identity between two blocks of a polynomial system,
with independent test extensions. -/
@[expose]
def Blocks (s t : Finset ℕ) (P L R : PSys) : Prop :=
  ∀ ⦃S T⦄, Fresh (s ∪ t) S → Fresh (s ∪ t) T →
    Disjoint (footprint S) (footprint T) →
    ∀ ⦃W U : HMat ℕ⦄, W.On (s ∪ footprint S) → U.On (t ∪ footprint T) →
      P (S ∪ T) (W+U) = L S W * R T U

private lemma parseval (X Y : ℍ) :
    ∑ k, (-2 * (qb k * X).re) * (-2 * (qb k * Y).re) = 4 * ⟪X,Y⟫ := by
  rw [show ⟪X,Y⟫ = ⟪star X, star Y⟫ by
        rw [Quaternion.inner_def X, real_inner_quat_def' (star X), star_star],
    ← qb.sum_inner_mul_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← real_inner_comm (star X), Quaternion.inner_def, Quaternion.inner_def,
    star_star, star_star]
  ring

namespace Tensorial
variable [GramTheory] {s t : Finset ℕ} {P J L R : PSys}
variable (h : Tensorial J (s ∪ t) P) (hj : Test J)
    (hl : Tensorial J s L) (hr : Tensorial J t R)
    (hb : Blocks s t P L R) {W U : HMat ℕ} (hw : W.On s) (hu : U.On t)

include h hj hl hr hb hw hu

lemma casimir_split {a b : Color} {x x' y y' : QRow ℕ}
    (hx : x.RealRay a s) (hx' : x'.RealRay a t)
    (hy : y.RealRay b s) (hy' : y'.RealRay b t) :
    (-1/2) * ((bra x x' * bra y y') • P ∅) (W+U) =
      ⟪(gram s L W).rowPair x y, (gram t R U).rowPair x' y'⟫ := by
  choose e he hea heb heq using fun k => exists_edge (s ∪ t) a b (qb.orthonormal.1 k)
  choose f hf hfa hfb hfq using fun k =>
    exists_edge (s ∪ t ∪ (e k).supp) a b (qb.orthonormal.1 k)
  have hf' k := (Finset.disjoint_union_left.mp (hf k)).1
  have hef k := (Finset.disjoint_union_left.mp (hf k)).2
  have hon : Orthonormal ℝ (fun k => (e k).q) := (funext heq).symm ▸ qb.orthonormal
  apply mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0)
  rw [← mul_assoc, show (4:ℝ) * (-1/2) = -2 by norm_num,
    h.casimir hj ((hw.mono Finset.subset_union_left).add (hu.mono Finset.subset_union_right))
      (hx.mono Finset.subset_union_left) (hx'.mono Finset.subset_union_right)
      (hy.mono Finset.subset_union_left) (hy'.mono Finset.subset_union_right)
      he hf' hef hea heb hfa hfb hon (by simp [heq,hfq]), ← parseval]
  refine Finset.sum_congr rfl fun k _ => ?_
  have sp := @hb {e k} {f k} (Fresh.singleton.mpr (he k)) (Fresh.singleton.mpr (hf' k))
    (by simpa using hef k)
  rw [footprint_singleton, footprint_singleton, Finset.singleton_union] at sp
  have on {g : Edge} {u : Finset ℕ} {v w : QRow ℕ} (hv : v.Cols u) (hw : w.Cols u) :
      (bra v (unitRow g.a) * bra w (unitRow g.b)).On (u ∪ g.supp) :=
    (bra_on (hv.mono Finset.subset_union_left)
      (QMat.cols_unitRow (Finset.mem_union_right _ g.a_mem))).mul
    (bra_on (hw.mono Finset.subset_union_left)
      (QMat.cols_unitRow (Finset.mem_union_right _ g.b_mem)))
  rw [Poly.split_on (@sp) (on hx.cols hy.cols) (on hx'.cols hy'.cols)
      (hw.mono Finset.subset_union_left) (hu.mono Finset.subset_union_left),
    hl.gram_single hj hw ((he k).mono_left Finset.subset_union_left)
      (x := x) (y := y) (by rwa [hea]) (by rwa [heb]),
    hr.gram_single hj hu ((hf' k).mono_left Finset.subset_union_right)
      (x := x') (y := y') (by rwa [hfa]) (by rwa [hfb]),
    heq, hfq]

lemma casimir_split_entry {i i' j j'} (hi : i ∈ s) (hi' : i' ∈ t)
    (hj₁ : j ∈ s) (hj' : j' ∈ t) (ca : color i = color i') (cb : color j = color j') :
    (-1/2) * ((br i i' * br j j') • P ∅) (W+U) =
      ⟪gram s L W i j, gram t R U i' j'⟫ := by
  simpa using h.casimir_split hj hl hr hb hw hu (.unit' hi ca) (.unit hi')
    (.unit' hj₁ cb) (.unit hj')

end Tensorial
end OAI.NumberTheory.BSD.RADCOM.Eul
