module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HyperRaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Widths

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

open scoped Slices

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : ℕ → Type}

lemma QBatch.sum [∀ n, Fintype (I n)] (h : QBatch I)
    {f : RowSeq I ℝ} (hf : RowQP f) : QP' (fun n => ∑ i, f n i) := by
  obtain ⟨c,hc,hf⟩ := hf
  refine QP.of_abs_le (QP.mul h.qp hc) ?_
  ultra [hf] with n hn
  exact (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum (fun i _ => hn i)).trans (by simp [Nat.card_eq_fintype_card]))

lemma QBatch.finsum (h : QBatch I)
    {f : RowSeq I ℝ} (hf : RowQP f) : QP' (fun n => ∑ᶠ i, f n i) := by
  have := h.finite
  let := fun n => Fintype.ofFinite (I n)
  simpa only [finsum_eq_sum_of_fintype] using h.sum hf

namespace Raw

variable (P : Packets K) (b : ℕ → ℝ)

/-- Volume over a finite box of axes. -/
def box (d : Paint K) (L : Finset ℕ) : ℝ :=
  ∏ j ∈ L, max ((P.bed b).w d j) 0 / b j

lemma box_nonneg (hb : 0 ≤ b) (d : Paint K) (L) : 0 ≤ box P b d L :=
  Finset.prod_nonneg (fun _ _ => div_nonneg (le_max_right ..) (hb _))

lemma box_insert (d : Paint K) {L : Finset ℕ} {j : ℕ} (hj : j ∉ L) :
    box P b d (insert j L) = (max ((P.bed b).w d j) 0 / b j) * box P b d L :=
  Finset.prod_insert hj

lemma vol_eq_box (hb : ∀ j, 0 < b j) (d : Paint K) (L : Finset ℕ)
    (h : ∀ j ∉ L, (P.bed b).w d j = b j) : vol P b d = box P b d L := by
  refine finprod_eq_prod_of_mulSupport_subset _ ?_
  intro j hj
  by_contra k
  exact hj (by dsimp only; rw [h j k, max_eq_left (hb j).le, div_self (hb j).ne'])

end Raw

variable {d : HD I K} {f : RowSeq I (Paint K)}

lemma Draw.qp_box (P : Packets K) (b : ℕ → ℝ) (h : Draw d f) (L) :
    RowQP (fun n i => Raw.box P b (f n i) L) := by
  induction L using Finset.induction_on with
  | empty => simpa only [Raw.box, Finset.prod_empty] using RowQP.one
  | @insert j L hj ih =>
    simp only [Raw.box_insert _ _ _ hj, div_eq_mul_inv]
    have q : RowQP _ := (HB.qp _).congr ((h.w P b j).eventually)
    exact ((q.max RowQP.zero).mul (.const _)).mul ih

lemma Draw.rest (P : Packets K) (b : ℕ → ℝ) (h : Draw d f) :
    ∀ᶠ n in uf.f, ∀ i j, j ∉ ((P.hbed I b).shift d).support → (P.bed b).w (f n i) j = b j := by
  filter_upwards [(h.shift P b).support] with n hn i j hj
  rw [Bed.w, Finsupp.notMem_support_iff.mp (fun e => hj (hn i e)), add_zero]
  rfl

lemma Draw.qp_vol (P : Packets K) {b : ℕ → ℝ} (hb : ∀ j, 0 < b j) (h : Draw d f) :
    RowQP (fun n i => Raw.vol P b (f n i)) :=
  (h.qp_box P b _).congr ((h.rest P b).mono fun _ hn i =>
    (Raw.vol_eq_box P b hb _ _ (hn i)).symm)

lemma QBatch.qp_total (P : Packets K) {b : ℕ → ℝ} (hb : ∀ j, 0 < b j) (hI : QBatch I)
    (d : HD I K) : QP' (fun n => ∑ᶠ i, Raw.vol P b (reps d n i)) :=
  hI.finsum ((draw d).qp_vol P hb)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
