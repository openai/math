module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Palette
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Jaw
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Screen
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.PaletteOK

/-!
# Concrete grid geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Topology
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

namespace Packets

private theorem avoid (o : Pole K) (ho : 0 ≤ o) :
    ∃ c : ℝ, ∀ (Y : Anchor K), 0 ≤ Y →
      (∀ y, 0 < Y y → c < y.1.toAdd) → Pole.anchor Y ⊓ o = 0 := by
  obtain ⟨c, hc⟩ := o.2.support_time
  refine ⟨c, fun Y hy ht ↦ Prod.ext (inf_eq_left.mpr ho.1) (Voice.ext fun y ↦ ?_)⟩
  refine le_antisymm (not_lt.mp fun h ↦ ?_) (le_min (hy y) (ho.2 y))
  have hb : 0 < o.2 y := h.trans_le (min_le_right ..)
  exact (ht y (h.trans_le (min_le_left ..))).not_ge
    ((le_abs_self _).trans (hc y hb.ne'))

/-- Ask for slightly higher accuracy so the jaw has positive mass if needed,
then scale to get the replacement with exactly the right mass. -/
private theorem accuracy (m ε : ℝ) (hm : 0 ≤ m) (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ ∃ k, 1 ≤ k ∧ k * max (m - δ) 0 = m := by
  rcases hm.eq_or_lt with rfl | h
  · exact ⟨ε, he, le_rfl, 1, le_rfl, by simp [he.le]⟩
  let δ := min (m / 2) ε
  have hd := lt_min (half_pos h) he
  have hp := sub_pos.mpr ((min_le_left _ ε).trans_lt (half_lt_self h))
  exact ⟨δ, hd, min_le_right .., m / (m - δ),
    (one_le_div hp).mpr (sub_le_self _ hd.le),
    by rw [max_eq_left hp.le, div_mul_cancel₀ _ hp.ne']⟩

variable (P : Packets K) (b : ℕ → ℝ) (J : JawAPI K)
  (o : Pole K) (ε : ℝ)

private def Can (z : TimeGroup K) (X : Anchor K) (q : Seam K) : Prop :=
  ∃ Y : Anchor K, (P.space b).Jaw q ε (Pole.anchor X) (Pole.anchor Y) ∧
    Pole.anchor Y ⊓ o = 0 ∧ ∀ y, 0 < Y y → 0 < q.flip (y * z⁻¹)

include J in
private theorem one_can (ho : 0 ≤ o) (he : 0 < ε) (q : Seam K) (hq : 0 ≤ q) :
    ∃ U ∈ 𝓝 1, ∃ h, 0 < h ∧ ∃ d : ℝ, ∀ z X, Nip U h z X →
      d < z.1.toAdd → Can P b o ε z X q := by
  have hm := Seam.mass_nonneg (Seam.flip_nonneg.mpr hq)
  obtain ⟨δ, hδ, hδε, k, hk, hmk⟩ := accuracy _ _ hm he
  obtain ⟨U, hU, h, hh, d, hd⟩ := J.jaw q hq δ hδ
  obtain ⟨c, hc⟩ := avoid o ho
  refine ⟨U, hU, h, hh, c+d, fun z X hX hz ↦ ?_⟩
  obtain ⟨Y, hY, hw, hl, ht, hG⟩ := hd z
  have hk' := zero_le_one.trans hk
  have hle : Y ≤ k • Y := fun y ↦ le_mul_of_one_le_left (hY y) hk
  have flag (y) (hy : 0 < (k • Y) y) : 0 < Y y :=
    pos_of_mul_pos_right hy hk'
  have hw' : Anchor.width (k • Y) = q.flip.mass := by rw [map_smul, hw]; exact hmk
  refine ⟨_, ?_, hc _ (hY.trans hle) (fun y hy ↦ (lt_sub_iff_add_lt.mpr hz).trans
    (ht y (flag y hy))), fun y hy ↦ (flag y hy).trans_le (hl y)⟩
  refine ⟨Pole.anchor_nonneg _ |>.mpr (hY.trans hle), ?_, Pole.anchor Y,
    (Pole.anchor_nonneg _).mpr hY, (Pole.anchor_le_anchor ..).mpr hle, ?_, hG X hX⟩
  · exact (Pole.width_anchor _).trans hw'
  · change Pole.width _ ≤ Pole.width _ + ε
    rw [Pole.width_anchor, Pole.width_anchor, hw', hw]
    exact (sub_le_iff_le_add.mp (le_max_left ..)).trans (add_le_add le_rfl hδε)

include J in
private theorem all_can (ho : 0 ≤ o) (he : 0 < ε) (f : Finset (Seam K))
    (hf : ∀ q ∈ f, (P.space b).Effective q) :
    ∃ U ∈ 𝓝 1, ∃ h, 0 < h ∧ ∃ d : ℝ, ∀ z X, Nip U h z X →
      d < z.1.toAdd → ∀ q ∈ f, Can P b o ε z X q := by
  classical
  induction f using Finset.induction_on with
  | empty =>
    exact ⟨Set.univ, univ_mem, 1, zero_lt_one, 0,
      fun _ _ _ _ _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert q f _ ih =>
    obtain ⟨U, hU, h, hh, d, hd⟩ := ih fun _ hk ↦ hf _ (Finset.mem_insert_of_mem hk)
    obtain ⟨V, hV, j, hj, e, he'⟩ := one_can P b J o ε ho he q (hf q (Finset.mem_insert_self ..)).1
    refine ⟨U ∩ V, inter_mem hU hV, min h j, lt_min hh hj, max d e,
      fun z X H hz r hr ↦ ?_⟩
    obtain ⟨hz, hz'⟩ := max_lt_iff.mp hz
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact he' z X ⟨H.nn, fun x ↦ (le_min_iff.mp (H.le x)).2,
        fun x hx ↦ (H.near x hx).2⟩ hz'
    · exact hd z X ⟨H.nn, fun x ↦ (le_min_iff.mp (H.le x)).1,
        fun x hx ↦ (H.near x hx).1⟩ hz r hr

private theorem sep_flip {q r} (h : (P.space b).sep q r) :
    (P.space b).sep q.flip r.flip := by
  intro z
  rw [Seam.flip_apply, Seam.flip_apply,
    ← mul_min_of_nonneg _ _ (Real.exp_pos _).le]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (h _)

private theorem assign (z : TimeGroup K) (X : Anchor K) (f : Finset (Seam K))
    (h : ∀ q ∈ f, Can P b o ε z X q) :
    ∃ a : Seam K → Pole K,
      (∀ q ∈ f, (P.space b).Jaw q ε (Pole.anchor X) (a q) ∧ a q ⊓ o = 0) ∧
      ∀ q ∈ f, ∀ r ∈ f, (P.space b).sep q r → a q ⊓ a r = 0 := by
  unfold Can at h
  choose! Y hY ho hf using h
  refine ⟨fun q ↦ Pole.anchor (Y q), fun q hq ↦ ⟨hY q hq, ho q hq⟩, ?_⟩
  intro q hq r hr hs
  refine le_antisymm ?_ (le_inf (hY q hq).nonneg (hY r hr).nonneg)
  refine ⟨inf_le_left, fun y ↦ not_lt.mp fun hy ↦ ?_⟩
  exact (sep_flip P b hs (y * z⁻¹)).not_gt (lt_min
    (hf q hq y (hy.trans_le (min_le_left ..)))
    (hf r hr y (hy.trans_le (min_le_right ..))))

include J in
theorem space_ok (hb : ∀ i, 0 < b i) : (P.space b).OK where
  bed := P.ok (fun i ↦ (hb i).le)
  pos := hb
  turn_mem := P.flip
  upper {q} _ := ⟨_, P.null.smul_mem _ P.veil_mem, fun z ↦
    mul_nonneg (q.weight_nonneg _) (P.veil_nonneg z), P.le_veil q⟩
  sep_turn := sep_flip P b
  grids f hf w hw ε he o ho := by
    classical
    obtain ⟨U, hU, h, hh, d, hd⟩ := all_can P b J o ε ho he f hf
    obtain ⟨c, hc⟩ := avoid o ho
    obtain ⟨n, X, hsum, hoff, hX⟩ := J.probes hU hh hw (max c d)
    let m i := Pole.anchor (X i)
    have nn i : 0 ≤ X i := ((hX i).2.2.choose_spec).1.nn
    have inj : Function.Injective m := by
      intro i j h
      by_contra hne
      have hx : X i = X j := congrArg Prod.snd h
      have t : X i ⊓ X j = 0 := hoff hne
      rw [hx, inf_idem] at t
      exact (hX j).1.ne (by rw [t, map_zero])
    refine ⟨Finset.univ.image m, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro _ hp
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      exact (Pole.anchor_nonneg _).mpr (nn i)
    · intro _ hp _ hq hne
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
      exact Prod.ext (inf_idem _) (hoff (ne_of_apply_ne m hne))
    · rw [Grid.Space.price, Finset.sum_image inj.injOn]
      exact (Finset.sum_congr rfl (fun i _ ↦ Pole.width_anchor (X i))).trans hsum
    · intro _ hp
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨-, hl, z, hz, ht⟩ := hX i
      exact ⟨hc _ (nn i) (fun y hy ↦ (max_lt_iff.mp (hl y hy)).1),
        assign P b o ε z _ f (hd z _ hz (max_lt_iff.mp ht).2)⟩

end Packets

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
