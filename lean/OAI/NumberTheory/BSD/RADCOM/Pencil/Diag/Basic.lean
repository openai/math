module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Matrix
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Integral

/-! Positive diagonal grid: basic API. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

variable {s t : Finset ℕ} {A B : HMat ℕ} {i : ℕ} {q : ℚ}

namespace HMat

namespace DP

lemma width (ha : A.DP s) : A.Width s := ha.toWidth
lemma nonneg (ha : A.DP s) : 0 ≤ A := ha.pd.nonneg ha.on
lemma pos (ha : A.DP s) (hi : i ∈ s) : 0 < A.diagonal i := ha.pd.diagonal_pos hi

lemma rat (ha : A.DP s) (i) : ∃ q : ℚ, (q : ℝ) = A.diagonal i :=
  ha.allowed.rat_diagonal i

lemma qReal (ha : A.DP s) : A.EntriesIn qReal := ha.diag.qReal

lemma ext (ha : A.DP s) (hb : B.DP s) (h : ∀ i ∈ s, A.diagonal i = B.diagonal i) :
    A = B :=
  ha.diag.ext_on hb.diag ha.on hb.on h

lemma le_iff (ha : A.DP s) (hb : B.DP s) :
    A ≤ B ↔ ∀ i ∈ s, A.diagonal i ≤ B.diagonal i :=
  ha.diag.le_iff_on hb.diag ha.on hb.on

lemma of_pos (hw : A.Width s) (hd : A.Diagonal) (hp : ∀ i ∈ s, 0 < A.diagonal i) :
    A.DP s :=
  ⟨⟨hw, hd.posDefOn_iff.mpr hp⟩, hd⟩

lemma rat_smul (ha : A.DP s) (hq : 0 < q) : (q • A).DP s :=
  ⟨⟨ha.width.rat_smul q, ha.pd.rat_smul hq⟩, ha.diag.rat_smul q⟩

lemma add_nonneg (ha : A.DP s) (hw : B.Width s) (hd : B.Diagonal) (hb : 0 ≤ B) :
    (A+B).DP s :=
  ⟨⟨ha.width.add hw, ha.pd.of_le (le_add_of_nonneg_right hb)⟩, ha.diag.add hd⟩

lemma step (ha : A.DP s) (hi : i ∈ s) (hq : 0 ≤ q) :
    (A + q • diagId {i}).DP s :=
  ha.add_nonneg
    (((Width.diagId _).mono (Finset.singleton_subset_iff.mpr hi)).rat_smul q)
    ((Diagonal.diagId _).rat_smul q)
    (smul_nonneg hq (diagId_nonneg _))

lemma add (ha : A.DP s) (hb : B.DP s) : (A+B).DP s :=
  ha.add_nonneg hb.width hb.diag hb.nonneg

lemma add_union (ha : A.DP s) (hb : B.DP t) : (A+B).DP (s ∪ t) := by
  apply of_pos
    ((ha.width.mono Finset.subset_union_left).add (hb.width.mono Finset.subset_union_right))
    (ha.diag.add hb.diag)
  intro i hi
  rw [diagonal_add]
  rcases Finset.mem_union.mp hi with hi|hi
  · exact add_pos_of_pos_of_nonneg (ha.pos hi) (diagonal_nonneg hb.nonneg i)
  · exact add_pos_of_nonneg_of_pos (diagonal_nonneg ha.nonneg i) (hb.pos hi)

lemma zero : (0 : HMat ℕ).DP ∅ :=
  of_pos .zero .zero (by simp)

lemma lower (ha : A.DP s) :
    ∃ q : ℚ, 0 < q ∧ (A - q • diagId s).DP s := by
  obtain ⟨q, hq, h⟩ := ha.pd.exists_sub_rat_smul (diagId s)
  exact ⟨q, hq, ⟨ha.width.sub ((Width.diagId s).rat_smul q), h⟩,
    ha.diag.sub ((Diagonal.diagId s).rat_smul q)⟩

lemma diagId (s : Finset ℕ) : (diagId s).DP s :=
  ⟨⟨.diagId _, posDefOn_diagId s⟩, .diagId _⟩

lemma diagOn {d : ℕ → ℝ} (hp : ∀ i ∈ s, 0 < d i) (hq : ∀ i ∈ s, ∃ q : ℚ, (q : ℝ) = d i) :
    (diagOn s d).DP s :=
  ⟨⟨.diagOn hq, posDefOn_diagOn.mpr hp⟩, .diagOn ..⟩

lemma diagOn_rat {d : ℕ → ℚ} (hp : ∀ i ∈ s, 0 < d i) :
    (HMat.diagOn s fun i => (d i : ℝ)).DP s :=
  .diagOn (fun i hi => Rat.cast_pos.mpr (hp i hi)) fun i _ => ⟨d i, rfl⟩

lemma piece (ha : A.DP s) (hst : t ⊆ s) : (HMat.diagOn t A.diagonal).DP t :=
  .diagOn (fun _ hi => ha.pos (hst hi)) (fun i _ => ha.rat i)

lemma split (ha : A.DP (s ∪ t)) (h : Disjoint s t) :
    ∃ B C : HMat ℕ, B.DP s ∧ C.DP t ∧ A = B + C := by
  have hb := ha.piece Finset.subset_union_left
  have hc := ha.piece Finset.subset_union_right
  refine ⟨_, _, hb, hc, ha.ext (hb.add_union hc) ?_⟩
  intro i hi
  rw [diagonal_add, diagonal_diagOn, diagonal_diagOn]
  rcases Finset.mem_union.mp hi with hi|hi
  · rw [ite_eq_left hi, ite_eq_right (Finset.disjoint_left.mp h hi), add_zero]
  · rw [ite_eq_right (Finset.disjoint_right.mp h hi), ite_eq_left hi, zero_add]

end DP

lemma PD.diagPart_dp (ha : A.PD s) : A.diagPart.DP s := by
  apply DP.of_pos ⟨ha.allowed.diagPart, ha.on.diagPart⟩ (diagPart_diagonal _)
  rw [diagonal_diagPart]
  exact fun _ => ha.pd.diagonal_pos

lemma PD.exists_dp_le (ha : A.PD s) : ∃ B : HMat ℕ, B.DP s ∧ B ≤ A := by
  obtain ⟨q, hq, h⟩ := ha.pd.exists_rat_pos_lower ha.on
  exact ⟨_, (DP.diagId _).rat_smul hq, h⟩

end HMat

namespace Pen

open HMat

lemma dp_nonempty (s : Finset ℕ) : (dpDom s).Nonempty :=
  ⟨_, DP.diagId s⟩

lemma dp_grid (s : Finset ℕ) : Grid s (dpDom s) where
  width h := (mem_dpDom.mp h).width
  lower h := (mem_dpDom.mp h).lower
  step h hi _ hq := (mem_dpDom.mp h).step hi hq

lemma dp_cofinal (s : Finset ℕ) : Cofinal s (dpDom s) := by
  intro A ha
  have hb := DP.diagId s
  obtain ⟨q, hq, h⟩ := hb.pd.exists_le_rat_smul hb.on ha.on
  have hd := hb.rat_smul hq
  exact ⟨_, hd.mem, hd.width, h⟩

lemma hull_dpDom (s : Finset ℕ) : hull s (dpDom s) = pdDom s := by
  ext A
  rw [mem_pdDom]
  constructor
  · rintro ⟨hw, B, hb, hba⟩
    exact ⟨hw, (mem_dpDom.mp hb).pd.of_le hba⟩
  · intro ha
    exact ⟨ha.width, ha.exists_dp_le⟩

end Pen

end OAI.NumberTheory.BSD.RADCOM
