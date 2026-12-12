module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.GaugeOperations
public import OAI.AlgebraicGeometry.ZilberPink.Availability.BlockShear

/-!
# Triangular gauges

Diagonal blocks inherit and descend.
Conversely we can triangularize (up to similarity) with
any prescribed such blocks.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
variable {K : Type} [Field K] [Readout V K]
variable {i j k : Type} [Fintype i] [Fintype j] [Fintype k]
  [DecidableEq i] [DecidableEq j] [DecidableEq k]
variable {p : V → Prop} {D : GL i K} {E : GL j K} {F : GL k K}

lemma ComparisonGauge.sub [AddCut p] {f g : Matrix j i K}
    (h : ComparisonGauge p D E f) (a : ComparisonGauge p D E g) : ComparisonGauge p D E (f-g) := by
  rw [ComparisonGauge, Matrix.mul_sub, Matrix.sub_mul]
  exact h.entry.sub a.entry

lemma ComparisonGauge.cols {f : Matrix k i K} {g : Matrix k j K}
    (h : ComparisonGauge p D F f) (a : ComparisonGauge p E F g) :
    ComparisonGauge p (glSum (D,E)) F (fromCols f g) := by
  obtain ⟨_,ha,h⟩ := iff.mp h
  obtain ⟨_,hb,a⟩ := iff.mp a
  exact iff.mpr ⟨_,ha.fromCols hb,msq_fromCols h a⟩

lemma ComparisonGauge.rows {f : Matrix i k K} {g : Matrix j k K}
    (h : ComparisonGauge p F D f) (a : ComparisonGauge p F E g) :
    ComparisonGauge p F (glSum (D,E)) (fromRows f g) := by
  obtain ⟨_,ha,h⟩ := iff.mp h
  obtain ⟨_,hb,a⟩ := iff.mp a
  exact iff.mpr ⟨_,ha.fromRows hb,msq_fromRows h a⟩

lemma like_of_gaze {g : GL i K} {D' : GL i K} (h : ComparisonGauge p D D' g.val)
    (a : ComparisonGauge p D' D g⁻¹.val) : GaugeClose p D' (g * D) := by
  unfold GaugeClose
  rw [← _root_.mul_assoc]
  exact ⟨h, by
    rw [_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv, ← _root_.mul_assoc]
    exact a⟩

structure Upper (D : GL i K) (E : GL j K) (H : GL (i ⊕ j) K) : Prop where
  inl : matInl i j K * D.val = H.val * matInl i j K
  snd : matSnd i j K * H.val = E.val * matSnd i j K

variable {H : GL (i ⊕ j) K}

namespace Upper

lemma inv (h : Upper D E H) : Upper D⁻¹ E⁻¹ H⁻¹ :=
  ⟨msq_inv h.inl,msq_inv h.snd⟩

lemma block (h : Upper D E H) :
    ∃ b : Matrix i j K, H.val = fromBlocks D.val b 0 E.val := by
  have hi := h.inl
  have hs := h.snd
  rw [mul_matInl, matInl, fromRows_mul] at hi
  rw [matSnd_mul, matSnd, mul_fromCols] at hs
  simp only [Matrix.one_mul,Matrix.zero_mul] at hi
  simp only [Matrix.mul_one,Matrix.mul_zero] at hs
  refine ⟨H.val.toBlocks₁₂,?_⟩
  ext (x|x) (y|y)

  · exact congrArg (fun M => M (Sum.inl x) y) hi.symm
  · rfl
  · exact congrArg (fun M => M (Sum.inr x) y) hi.symm
  · exact congrArg (fun M => M x (Sum.inr y)) hs

lemma det (h : Upper D E H) : H.val.det = D.val.det * E.val.det := by
  obtain ⟨_,e⟩ := h.block
  rw [e,det_fromBlocks_zero₂₁]

lemma slants (D : GL i K) (E : GL j K) (A : Matrix i j K) :
    Upper D E (slant A * glSum (D,E)) where
  inl := by
    rw [Units.val_mul, glSum_val, Matrix.mul_assoc, ← msq_matInl, ← Matrix.mul_assoc,
      slant_inl]
  snd := by rw [Units.val_mul, glSum_val, ← Matrix.mul_assoc, snd_slant, msq_matSnd]

lemma left (h : Upper D E H) (c : Both p H) : Both p D := by
  obtain ⟨_,a⟩ := h.block
  obtain ⟨_,b⟩ := h.inv.block
  obtain ⟨x,y⟩ := c
  rw [a] at x
  rw [b] at y
  exact ⟨x.submatrix Sum.inl Sum.inl, y.submatrix Sum.inl Sum.inl⟩

lemma right (h : Upper D E H) (c : Both p H) : Both p E := by
  obtain ⟨_,a⟩ := h.block
  obtain ⟨_,b⟩ := h.inv.block
  obtain ⟨x,y⟩ := c
  rw [a] at x
  rw [b] at y
  exact ⟨x.submatrix Sum.inr Sum.inr, y.submatrix Sum.inr Sum.inr⟩

lemma inherit [Alcove p] (h : Upper D E H) : Inherit p D H (matInl i j K) :=
  Inherit.mk' h.inl max_inl matFst_mul_matInl max_fst

lemma descend [Alcove p] (h : Upper D E H) : Descend p H E (matSnd i j K) :=
  Descend.mk' h.snd max_snd matSnd_mul_matInr max_inr

end Upper

lemma like_upper [Alcove p]
    (h : Inherit p D H (matInl i j K)) (k : Descend p H E (matSnd i j K)) :
    ∃ G, Upper D E G ∧ GaugeClose p H G := by
  obtain ⟨r,hr,a⟩ := h.split
  rw [eq_nook hr] at a
  let A := -r.toCols₂
  have b : ComparisonGauge p E H (wing A) := by
    apply k.cancel (q := p)
    rw [eq_sub_of_add_eq (wing_snd A)]
    exact ComparisonGauge.id.sub (h.gaze.mul a)
  refine ⟨_,Upper.slants D E A,like_of_gaze ?_ ?_⟩
  · rw [slant_cols]
    exact h.gaze.cols b
  · rw [slant_rows]
    exact a.rows k.gaze

end OAI.AlgebraicGeometry.ZilberPink.Availability
