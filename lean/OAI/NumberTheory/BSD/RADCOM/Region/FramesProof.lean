module
public import OAI.NumberTheory.BSD.RADCOM.Region.Tangent
public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Positive
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic
public import OAI.NumberTheory.BSD.RADCOM.ST.QField

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HMat.RegionProof
open Filter Topology
open scoped Quaternion

variable {ι κ η : Type} {I J C D W Z : HMat ι}

/-! ## Existence -/

theorem isTFrame_zero {ι : Type} {I : HMat ι} {κ : Type} {Y : QMat ι κ} :
    I.IsTFrame 0 Y ↔ I.IsFrame Y := by
  constructor
  · intro h
    exact ⟨by simpa using h.card, h.posDef⟩
  · intro h
    exact ⟨by simpa using h.card, h.posDef, by simp⟩

theorem rank_tproj (h : I.IsCost C) :
    (I.tproj C).rank = I.mat.rank - C.mat.rank := by
  apply Nat.eq_sub_of_add_eq
  have htr : ((I.tproj C).rank : ℝ) + C.mat.rank = I.mat.rank := by
    rw [← QMat.tr_rowProj, h.tproj_rowProj]
    simp [tproj, QMat.tr_rowProj]
  exact_mod_cast htr

theorem exists_tframe_in {ι : Type} {I C : HMat ι} (h : I.IsCost C)
    {K : QField} (hiK : I.EntriesIn K) (hcK : C.EntriesIn K)
    {κ : Type} [Finite κ] (card : Nat.card κ = I.mat.rank - C.mat.rank) :
    ∃ Y : QMat ι κ, I.IsTFrame C Y ∧ Y.ColLE I.mat ∧ Y.EntriesIn K := by
  obtain ⟨f, hf⟩ := QMat.exists_select_row (card.trans (rank_tproj h).symm).le
  let P := QMat.select f * I.tproj C
  have hs : P.RowLE (I.tproj C) := QMat.mul_rowLE ..
  have hp : P.pinv.ColLE (I.tproj C) := by
    rw [QMat.colLE_iff_space_le, QMat.colSpace_pinv, ← QMat.colLE_iff_space_le]
    simpa only [adj_tproj] using hs.adj
  obtain ⟨hpi, ht⟩ := h.colLE_tproj.mp hp
  exact ⟨P.pinv, ⟨card, posDef_pull_pinv h.ref_nonneg hf (hs.trans h.tproj_rowLE), ht⟩, hpi,
    ((QMat.entriesIn_select K _).mul (hiK.tproj hcK)).pinv⟩

theorem entries_top (I : HMat ι) : I.EntriesIn (⊤ : QField) := by
  intro _ _
  trivial

theorem exists_tframe {ι : Type} {I C : HMat ι} (h : I.IsCost C)
    {κ : Type} [Finite κ] (card : Nat.card κ = I.mat.rank - C.mat.rank) :
    ∃ Y : QMat ι κ, I.IsTFrame C Y ∧ Y.ColLE I.mat := by
  obtain ⟨Y, hy, hs, -⟩ := exists_tframe_in h (entries_top _) (entries_top _) card
  exact ⟨Y, hy, hs⟩

theorem exists_frame_in {ι : Type} {I : HMat ι} (hi : 0 ≤ I) {K : QField} (hiK : I.EntriesIn K)
    {κ : Type} [Finite κ] (card : Nat.card κ = I.mat.rank) :
    ∃ X : QMat ι κ, I.IsFrame X ∧ X.ColLE I.mat ∧ X.EntriesIn K := by
  simpa only [isTFrame_zero] using exists_tframe_in (κ := κ) (isCost_zero hi) hiK
    (entriesIn_zero _) (by simpa using card)

theorem exists_frame {ι : Type} {I : HMat ι} (hi : 0 ≤ I) {κ : Type} [Finite κ]
    (card : Nat.card κ = I.mat.rank) :
    ∃ X : QMat ι κ, I.IsFrame X ∧ X.ColLE I.mat := by
  obtain ⟨X, hx, hs, -⟩ := exists_frame_in hi (entries_top _) card
  exact ⟨X, hx, hs⟩

theorem getT (h : I.IsCost C) :
    ∃ Y : QMat ι (Fin (I.mat.rank - C.mat.rank)), I.IsTFrame C Y ∧ Y.ColLE I.mat :=
  exists_tframe h (Nat.card_fin _)

theorem getF (hi : 0 ≤ I) : ∃ X : QMat ι (Fin I.mat.rank), I.IsFrame X ∧ X.ColLE I.mat :=
  exists_frame hi (Nat.card_fin _)

theorem ref_spec (hi : 0 ≤ I) : I.IsFrame I.refFrame ∧ I.refFrame.ColLE I.mat :=
  Classical.epsilon_spec (getF hi)

/-! ## Spanning and tests -/

theorem tproj_span (h : I.IsCost C) [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y) :
    (I.tproj C).ColLE (I.tproj C * Y) := by
  apply (QMat.mul_colLE ..).symm_of_rank_le
  have hf := ((posDef_pull_iff h.ref_nonneg).mp hy.posDef).rank_eq
  rw [← tproj_mul_same I hy.tangent] at hf
  rw [rank_tproj h, ← hy.card, ← hf]
  exact (QMat.mul_rowLE ..).rank_le

theorem tframe_span {ι : Type} {I C : HMat ι} (h : I.IsCost C)
    {κ η : Type} [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y)
    {X : QMat ι η} (hx : C.mat * X = 0) :
    ∃ U : QMat κ η, I.mat * X = I.mat * Y * U := by
  obtain ⟨U, hU⟩ := tproj_span h hy
  refine ⟨U * X, ?_⟩
  calc
    I.mat * X = I.mat * (I.tproj C * X) := (tproj_mul_same I hx).symm
    _ = I.mat * ((I.tproj C * Y * U) * X) := by rw [← hU]
    _ = _ := by
      rw [QMat.mul_assoc _ U _, ← QMat.mul_assoc, tproj_mul_same I hy.tangent]

theorem tle_iff {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C)
    (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE I.mat)
    {κ : Type} [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y) :
    C.TLe W Z ↔ W.pull Y ≤ Z.pull Y := by
  refine ⟨fun hh => hh.pull_le hy.tangent, fun hh x hx => ?_⟩
  obtain ⟨u, hu⟩ := tframe_span h hy hx
  rw [QMat.mul_assoc] at hu
  rw [quad_eq_support hw hu, quad_eq_support hz hu, ← pull_quad, ← pull_quad]
  exact quad_le hh u

theorem teq_iff {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C)
    (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE I.mat)
    {κ : Type} [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y) :
    C.TEq W Z ↔ W.pull Y = Z.pull Y := by
  refine ⟨fun hh => hh.pull_eq hy.tangent, fun hh => ?_⟩
  exact ((tle_iff h hw hz hy).mpr hh.le).antisymm ((tle_iff h hz hw hy).mpr hh.ge)

theorem strict_quad (h : I.Strict W) {x : QCol ι} (hx : 0 < I.quad x) : 0 < W.quad x := by
  obtain ⟨ε, hε, h⟩ := h
  exact lt_of_lt_of_le (by rw [smul_quad]; exact mul_pos hε hx) (quad_le h x)

theorem strict_iff_quad {ι : Type} {I W : HMat ι} (hi : 0 ≤ I)
    (hw : W.mat.RowLE I.mat) :
    I.Strict W ↔ ∀ x, 0 < I.quad x → 0 < W.quad x := by
  refine ⟨fun h _ => strict_quad h, fun h => ?_⟩
  have hW : 0 ≤ W := by
    intro x
    rw [zero_quad]
    rcases (quad_nonneg hi x).eq_or_lt with e | l
    · have hx := (quad_eq_zero hi).mp e.symm
      rw [(teq_zero_of_rowLE hw) hx, zero_quad]
    · exact (h x l).le
  apply exists_smul_le_of_rowLE hW
  apply QMat.rowLE_iff_kernel.mpr
  intro x hx
  apply (quad_eq_zero hi).mp
  by_contra hn
  exact (h x (lt_of_le_of_ne' (quad_nonneg hi x) hn)).ne'
    ((quad_eq_zero hW).mpr hx)

theorem posDef_tframe_of_quad {Y : QMat ι κ} (hy : I.IsTFrame C Y)
    (h : ∀ x : QCol ι, C.mat * x = 0 → 0 < I.quad x → 0 < W.quad x) :
    (W.pull Y).PosDef := by
  intro u hu
  rw [pull_quad]
  apply h
  · rw [← QMat.mul_assoc, hy.tangent, QMat.zero_mul]
  · rw [← pull_quad]
    exact hy.posDef hu

theorem tstrict_quad (h : I.TStrict C W) {x : QCol ι} (ht : C.mat * x = 0)
    (hx : 0 < I.quad x) : 0 < W.quad x := by
  obtain ⟨s, hs⟩ := h
  rw [← teq_add_smul C W s ht]
  exact strict_quad hs hx

theorem posDef_of_tstrict (h : I.TStrict C W) {Y : QMat ι κ} (hy : I.IsTFrame C Y) :
    (W.pull Y).PosDef :=
  posDef_tframe_of_quad hy (fun _ => tstrict_quad h)

theorem frame_span (hi : 0 ≤ I) [Finite κ] {X : QMat ι κ} (hx : I.IsFrame X)
    (Z : QMat ι η) : ∃ U : QMat κ η, I.mat * Z = I.mat * (X * U) := by
  obtain ⟨U, hU⟩ := tframe_span (isCost_zero hi) (isTFrame_zero.mpr hx) (X := Z) (by simp)
  exact ⟨U, hU.trans (QMat.mul_assoc ..)⟩

theorem strict_iff_posDef {ι : Type} {I W : HMat ι} (hi : 0 ≤ I)
    (hw : W.mat.RowLE I.mat)
    {κ : Type} [Finite κ] {X : QMat ι κ} (hx : I.IsFrame X) :
    I.Strict W ↔ (W.pull X).PosDef := by
  constructor
  · intro h
    exact posDef_of_tstrict (h.tstrict _) (isTFrame_zero.mpr hx)
  · intro h
    rw [strict_iff_quad hi hw]
    intro z hz
    obtain ⟨u, hu⟩ := frame_span hi hx z
    rw [quad_eq_support (.refl _) hu, ← pull_quad] at hz
    rw [quad_eq_support hw hu, ← pull_quad]
    exact h (by rintro rfl; simp at hz)

/-! ## Concatenation and separation -/

theorem posDef_hcat (h : I.IsCost C) {X : QMat ι κ} {Y : QMat ι η}
    (hx : (C.pull X).PosDef) (hy : (I.pull Y).PosDef) (ht : C.mat * Y = 0) :
    (I.pull (X.hcat Y)).PosDef := by
  rw [posDef_pull_iff h.nonneg] at hx
  rw [posDef_pull_iff h.ref_nonneg] at hy ⊢
  intro u hu
  rw [QMat.mul_assoc, ← QMat.vcat_top_bot u, QMat.hcat_mul_vcat] at hu
  have hc := h.rowLE.mul_eq_zero hu
  rw [QMat.mul_add, ← QMat.mul_assoc _ Y, ht, QMat.zero_mul, add_zero, ← QMat.mul_assoc] at hc
  have ha := hx _ hc
  rw [ha, QMat.mul_zero, zero_add, ← QMat.mul_assoc] at hu
  rw [← QMat.vcat_top_bot u, ha, hy _ hu]
  simp [QMat.vcat_eq_zero]

theorem hcat_frame {ι : Type} {I C : HMat ι} (h : I.IsCost C)
    {κ η : Type} [Finite κ] [Finite η]
    {X : QMat ι κ} {Y : QMat ι η}
    (hx : C.IsFrame X) (hy : I.IsTFrame C Y) :
    I.IsFrame (X.hcat Y) := by
  refine ⟨?_, posDef_hcat h hx.posDef hy.posDef hy.tangent⟩
  rw [Nat.card_sum, hx.card, hy.card, Nat.add_sub_of_le h.rowLE.rank_le]

theorem exists_separator_in {ι : Type} {I J : HMat ι} (hi : 0 ≤ I) (hj : 0 ≤ J)
    (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
    {K : QField} (hiK : I.EntriesIn K) (hjK : J.EntriesIn K) :
    ∃ M : QMat ι ι, I.mat * M = I.mat ∧ J.mat * M = 0 ∧
      M.ColLE (I + J).mat ∧ M.EntriesIn K := by
  obtain ⟨T, ht, hu⟩ := QMat.disjoint_rowSpace_iff_split.mp d
  have het : (I + J).mat * T = I.mat := by
    rw [mat_add, QMat.add_mul, ht, hu, add_zero]
  have factor {A : QMat ι ι} (ha : A.RowLE (I + J).mat) :
      A * ((I + J).mat.pinv * I.mat) = A * T := by
    rw [← het, ← QMat.mul_assoc A, ← QMat.mul_assoc, ha.factor]
  have hvs : (I + J).mat.pinv.ColLE (I + J).mat := by
    rw [QMat.colLE_iff_space_le, QMat.colSpace_pinv, adj_mat]
  exact ⟨_, (factor (rowLE_add_left hi hj)).trans ht,
    (factor (rowLE_add_right hi hj)).trans hu, hvs.mul_right _,
    (hiK.add hjK).mat.pinv.mul hiK.mat⟩

theorem tframe_congr (h : I.IsCost C) {X Y : QMat ι κ} (hy : I.IsTFrame C Y)
    (he : I.mat * X = I.mat * Y) : I.IsTFrame C X :=
  ⟨hy.card, (pull_eq_of_mul_eq he).symm ▸ hy.posDef, (h.rowLE.mul_eq he).trans hy.tangent⟩

theorem exists_separated_tframe_in {ι : Type} {I J C : HMat ι} (h : I.IsCost C)
    (hj : 0 ≤ J) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
    {K : QField} (hiK : I.EntriesIn K) (hcK : C.EntriesIn K) (hjK : J.EntriesIn K)
    {κ : Type} [Finite κ] (card : Nat.card κ = I.mat.rank - C.mat.rank) :
    ∃ Y : QMat ι κ, I.IsTFrame C Y ∧ J.mat * Y = 0 ∧ Y.ColLE (I + J).mat ∧
      Y.EntriesIn K := by
  obtain ⟨Y, hy, -, hyK⟩ := exists_tframe_in h hiK hcK card
  obtain ⟨M, hm, hm', hs, hmK⟩ := exists_separator_in h.ref_nonneg hj d hiK hjK
  refine ⟨M * Y, tframe_congr h hy ?_, ?_, hs.mul_right _, hmK.mul hyK⟩
  · rw [← QMat.mul_assoc, hm]
  · rw [← QMat.mul_assoc, hm', QMat.zero_mul]

theorem exists_separated_tframe {ι : Type} {I J C : HMat ι} (h : I.IsCost C)
    (hj : 0 ≤ J) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
    {κ : Type} [Finite κ] (card : Nat.card κ = I.mat.rank - C.mat.rank) :
    ∃ Y : QMat ι κ, I.IsTFrame C Y ∧ J.mat * Y = 0 ∧ Y.ColLE (I + J).mat := by
  obtain ⟨Y, hy, hy', hs, -⟩ := exists_separated_tframe_in h hj d
    (entries_top _) (entries_top _) (entries_top _) card
  exact ⟨Y, hy, hy', hs⟩

theorem getTS (h : I.IsCost C) (hj : 0 ≤ J) (d : Disjoint I.mat.rowSpace J.mat.rowSpace) :
    ∃ Y : QMat ι (Fin (I.mat.rank - C.mat.rank)), I.IsTFrame C Y ∧
      J.mat * Y = 0 ∧ Y.ColLE (I + J).mat :=
  exists_separated_tframe h hj d (Nat.card_fin _)

theorem getFS (hi : 0 ≤ I) (hj : 0 ≤ J) (d : Disjoint I.mat.rowSpace J.mat.rowSpace) :
    ∃ X : QMat ι (Fin I.mat.rank), I.IsFrame X ∧ J.mat * X = 0 ∧ X.ColLE (I + J).mat := by
  simpa only [isTFrame_zero] using exists_separated_tframe (κ := Fin I.mat.rank)
    (isCost_zero hi) hj d (by simp)

theorem pull_hcat (W : HMat ι) (X : QMat ι κ) (Y : QMat ι η) :
    W.pull (X.hcat Y) = (W.pull X).block (X.adj * W.mat * Y) (W.pull Y) := by
  hmat

theorem pull_split {X : QMat ι κ} {Y : QMat ι η}
    (hx : Z.mat * X = 0) (hy : W.mat * Y = 0) :
    (W + Z).pull (X.hcat Y) = (W.pull X).block 0 (Z.pull Y) := by
  hmat [hx, hy]

theorem disjoint_mono (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
    (h : C.mat.RowLE I.mat) (k : D.mat.RowLE J.mat) :
    Disjoint C.mat.rowSpace D.mat.rowSpace :=
  d.mono (QMat.rowLE_iff_space_le.mp h) (QMat.rowLE_iff_space_le.mp k)

theorem mul_hcat_zero {ν : Type} {A : QMat ν ι} {X : QMat ι κ} {Y : QMat ι η}
    (hx : A * X = 0) (hy : A * Y = 0) : A * X.hcat Y = 0 := by
  hmat [hx, hy]

theorem sum_tframe {ι : Type} {I J C D : HMat ι} (h : I.IsCost C)
    (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
    {κ η : Type} [Finite κ] [Finite η]
    {X : QMat ι κ} {Y : QMat ι η}
    (hx : I.IsTFrame C X) (hy : J.IsTFrame D Y)
    (hx' : J.mat * X = 0) (hy' : I.mat * Y = 0) :
    (I + J).IsTFrame (C + D) (X.hcat Y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.card_sum, hx.card, hy.card, rank_add_eq.mpr d,
      rank_add_eq.mpr (disjoint_mono d h.rowLE k.rowLE)]
    have := h.rowLE.rank_le
    have := k.rowLE.rank_le
    omega
  · rw [pull_split hx' hy', posDef_block_zero]
    exact ⟨hx.posDef, hy.posDef⟩
  · rw [mat_add, QMat.add_mul, mul_hcat_zero hx.tangent (h.rowLE.mul_eq_zero hy'),
      mul_hcat_zero (k.rowLE.mul_eq_zero hx') hy.tangent, add_zero]

theorem sum_frame (hi : 0 ≤ I) (hj : 0 ≤ J) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
    [Finite κ] [Finite η] {X : QMat ι κ} {Y : QMat ι η}
    (hx : I.IsFrame X) (hy : J.IsFrame Y)
    (hx' : J.mat * X = 0) (hy' : I.mat * Y = 0) : (I + J).IsFrame (X.hcat Y) := by
  simpa only [add_zero, isTFrame_zero] using sum_tframe (isCost_zero hi) (isCost_zero hj)
    d (isTFrame_zero.mpr hx) (isTFrame_zero.mpr hy) hx' hy'

/-! ## Region change and pullback -/

theorem rowLE_of_eq (hs : I.mat.rowSpace = J.mat.rowSpace) : I.mat.RowLE J.mat :=
  QMat.rowLE_iff_space_le.mpr hs.le

theorem colLE_of_eq (hs : I.mat.rowSpace = J.mat.rowSpace) : I.mat.ColLE J.mat :=
  rowLE_iff_colLE.mp (rowLE_of_eq hs)

theorem rank_of_eq (hs : I.mat.rowSpace = J.mat.rowSpace) : I.mat.rank = J.mat.rank :=
  (rowLE_of_eq hs).rank_le.antisymm (rowLE_of_eq hs.symm).rank_le

theorem change_ref (hj : 0 ≤ J) (hs : I.mat.rowSpace = J.mat.rowSpace)
    {Y : QMat ι κ} (hy : I.IsTFrame C Y) : J.IsTFrame C Y := by
  have h : I.Strict J := exists_smul_le_of_rowLE hj (rowLE_of_eq hs)
  exact ⟨by rw [hy.card, rank_of_eq hs], posDef_of_tstrict (h.tstrict C) hy, hy.tangent⟩

theorem change_frame (hj : 0 ≤ J) (hs : I.mat.rowSpace = J.mat.rowSpace)
    {X : QMat ι κ} (hx : I.IsFrame X) : J.IsFrame X :=
  isTFrame_zero.mp (change_ref hj hs (isTFrame_zero.mpr hx))

theorem change_cost (hs : C.mat.rowSpace = D.mat.rowSpace)
    {Y : QMat ι κ} (hy : I.IsTFrame C Y) : I.IsTFrame D Y :=
  ⟨by rw [hy.card, rank_of_eq hs], hy.posDef, (rowLE_of_eq hs.symm).mul_eq_zero hy.tangent⟩

theorem rank_pull_cost (h : I.IsCost C) {X : QMat ι κ}
    (hx : (I.pull X).mat.rank = I.mat.rank) :
    (C.pull X).mat.rank = C.mat.rank := by
  rw [rank_pull h.ref_nonneg] at hx
  obtain ⟨U, hU⟩ := (QMat.mul_colLE I.mat X).symm_of_rank_le hx.ge
  obtain ⟨P, hp⟩ := h.rowLE
  refine (C.rank_pull_le _).antisymm ?_
  rw [rank_pull h.nonneg]
  have : C.mat.ColLE (C.mat * X) := by
    refine ⟨U, ?_⟩
    rw [hp, QMat.mul_assoc P, QMat.mul_assoc P, ← hU]
  exact this.rank_le

theorem frame_pull {X : QMat ι κ} (hx : (I.pull X).mat.rank = I.mat.rank)
    {Z : QMat κ η} (hz : (I.pull X).IsFrame Z) : I.IsFrame (X * Z) :=
  ⟨hz.card.trans hx, by rw [pull_mul]; exact hz.posDef⟩

theorem tframe_pull (h : I.IsCost C) {X : QMat ι κ}
    (hx : (I.pull X).mat.rank = I.mat.rank)
    {Y : QMat κ η} (hy : (I.pull X).IsTFrame (C.pull X) Y) :
    I.IsTFrame C (X * Y) := by
  refine ⟨by rw [hy.card, hx, rank_pull_cost h hx], ?_, ?_⟩
  · rw [pull_mul]
    exact hy.posDef
  · rw [← pull_eq_zero_iff h.nonneg, pull_mul,
      pull_eq_zero_iff (pull_nonneg h.nonneg _)]
    exact hy.tangent

end OAI.NumberTheory.BSD.RADCOM.HMat.RegionProof
