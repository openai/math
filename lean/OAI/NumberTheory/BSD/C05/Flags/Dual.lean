module

public import OAI.NumberTheory.BSD.C05.Flags.Scut

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Dual flags

Use `open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen`. In expressions such as
`cut (dualF x) t = (@OrderDual.toDual L) (scut x (-t))` the explicit
type parameter is often useful to resolve elaboration ambiguity.
Double dual is a different lattice instance, so we also provide the
inverse operation.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory Filter Set OrderDual
open scoped Topology OAI.NumberTheory.HeckeWeil.AR.DualLen unitInterval

namespace OAI.NumberTheory.BSD

variable {L M : Type*} [RankLat L] [RankLat M]

/-- The identification with the double dual (lengths not defeq). -/
def bidualRIso (L : Type*) [RankLat L] : RIso L (Lᵒᵈ)ᵒᵈ where
  toOrderIso := ⟨⟨fun x => toDual (toDual x), fun y => ofDual (ofDual y), fun _ => rfl,
    fun _ => rfl⟩, Iff.rfl⟩
  len_eq := qlen_toDual

lemma isFil_dual (x : F L) : IsFil (fun t => (@toDual L) (scut x (-t))) where
  anti := fun _ _ h => antitone_scut x (neg_le_neg h)
  left t := (scut_right x (-t)).comp (continuousWithinAt_id.neg)
    (fun u (h : u ≤ t) => neg_le_neg h)
  tail := by
    refine (isFil_cut x).tail.comp_neg.neg.congr ?_
    have z : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := (countable_singleton (0 : ℝ)).ae_notMem volume
    filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (scut_ae x),
      z] with t h ht
    change -((1 + |-t|) * tailLen (cut x : ℝ → L) (-t)) = _
    rw [abs_neg, tailLen, tailLen, h, len_toDual, qlen, len_top, total_orderDual]
    simp only [neg_nonpos]
    rcases ht.lt_or_gt with h|h
    · rw [ite_eq_right h.not_ge, ite_eq_left h.le]; ring
    · rw [ite_eq_left h.le, ite_eq_right h.not_ge]; ring!

lemma cut_dualF (x : F L) (t : ℝ) : cut (dualF x) t = (@toDual L) (scut x (-t)) :=
  congrFun (cut_assemble (X := F Lᵒᵈ) (isFil_dual x)) t

lemma scut_dualF (x : F L) (t : ℝ) : scut (dualF x) t = (@toDual L) (cut x (-t)) := by
  have h : Tendsto Neg.neg (𝓝[>] t) (𝓝[<] (-t)) :=
    continuousWithinAt_id.neg.tendsto_nhdsWithin (fun s (hs : t < s) => neg_lt_neg hs)
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_cut_right (dualF x) t)
    ((tendsto_scut_left x (-t)).comp h) (Eventually.of_forall (cut_dualF x))

lemma cut_undualF (x : F Lᵒᵈ) (t : ℝ) : cut (undualF x) t = (@ofDual L) (scut x (-t)) :=
  congrFun (cut_assemble (X := F L)
    ((bidualRIso L).symm.toPush.isFil (isFil_dual x))) t

@[simp]
lemma undualF_dualF (x : F L) : undualF (dualF x) = x := by
  refine cut_ext fun t => ?_
  rw [cut_undualF, scut_dualF, neg_neg]; rfl

@[simp]
lemma dualF_undualF (x : F Lᵒᵈ) : dualF (undualF x) = x := by
  refine scut_ext fun t => ?_
  rw [scut_dualF, cut_undualF, neg_neg]; rfl

lemma scut_undualF (x : F Lᵒᵈ) (t : ℝ) : scut (undualF x) t = (@ofDual L) (cut x (-t)) := by
  rw [← dualF_undualF x, undualF_dualF, cut_dualF, neg_neg]; rfl

lemma dualF_dualF (x : F L) : dualF (dualF x) = pushF (bidualRIso L) x := by
  refine cut_ext fun t => ?_
  rw [cut_dualF, scut_dualF, neg_neg, (bidualRIso L).toPush.cut_pushF]
  rfl

@[simp]
lemma dualF_le_dualF_iff {x y : F L} : dualF x ≤ dualF y ↔ y ≤ x := by
  constructor
  · intro h
    refine le_iff_cut.mpr fun t => ?_
    have k := scut_mono h (-t)
    rw [scut_dualF, scut_dualF, neg_neg] at k
    exact k
  · intro h
    refine le_iff_cut.mpr fun t => ?_
    rw [cut_dualF, cut_dualF]
    exact scut_mono h (-t)

/-- Dual flag anti-isomorphism. -/
def dualFIso (L : Type*) [RankLat L] : (F L)ᵒᵈ ≃o F Lᵒᵈ :=
  ⟨⟨dualF, undualF, undualF_dualF, dualF_undualF⟩, dualF_le_dualF_iff⟩

lemma dualF_injective : Function.Injective (dualF (L := L)) :=
  (dualFIso L).injective

lemma dualF_surjective : Function.Surjective (dualF (L := L)) :=
  (dualFIso L).surjective

lemma dualF_inf (x y : F L) : dualF (x ⊓ y) = dualF x ⊔ dualF y :=
  (dualFIso L).map_sup _ _

lemma dualF_sup (x y : F L) : dualF (x ⊔ y) = dualF x ⊓ dualF y :=
  (dualFIso L).map_inf _ _

lemma dualF_shift (x : F L) (s : ℝ) : dualF (shift x s) = shift (dualF x) (-s) := by
  refine cut_ext fun t => ?_
  rw [cut_dualF, scut_shift, cut_shift, cut_dualF, show -t - s = -(t - -s) by ring]

@[simp]
lemma dualF_zero : dualF (0 : F L) = 0 := by
  refine cut_ext fun t => ?_
  simp only [cut_dualF, scut_zero, cut_zero, neg_nonneg, ← not_le, ite_not]
  split <;> rfl

lemma dualF_anchor (s : ℝ) : dualF (anchor s : F L) = anchor (-s) := by
  rw [anchor, dualF_shift, dualF_zero, anchor]

lemma dualF_indic (U : L) :
    dualF (indic U) = shift (indic (toDual U)) (-1) := by
  refine cut_ext fun t => ?_
  rw [cut_dualF, scut_ind, cut_shift, cut_ind]
  split_ifs <;> first | rfl | linarith

lemma gap_dualF (x y : F L) : gap (dualF x) (dualF y) = gap y x := by
  rw [← integral_gap_cut, ← integral_gap_cut, ← integral_neg_eq_self]
  refine integral_congr_ae ?_
  filter_upwards [scut_ae x, scut_ae y] with t hx hy
  simp only [cut_dualF, neg_neg, hx, hy]
  exact gap_toDual (L := L) _ _

lemma d1_dualF (x y : F L) : d1 (dualF x) (dualF y) = d1 x y := by
  rw [d1, d1, gap_dualF, gap_dualF, add_comm]

lemma len_dualF (x : F L) : len (dualF x) = -len x := by
  have h := gap_sub_rev (dualF x) (dualF 0)
  rw [gap_dualF, gap_dualF, gap_sub_rev, dualF_zero, len_zero, len_zero] at h
  linarith

lemma call_dualF (x y : F L) (t : ℝ) : call (dualF x) (dualF y) t = call y x t := by
  rw [call, call, gap_shift_right, ← dualF_shift, gap_dualF]

lemma displ_dualF (x y : F L) : displ (dualF x) (dualF y) = displ y x :=
  displ_unique (displ_int _ _) fun s => by rw [call_dualF, displ_call]

@[simp]
lemma dist_dualF (x y : F L) : dist (dualF x) (dualF y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [← displ_second (bt_tight _) (bt_tight _), displ_dualF,
    displ_second (bt_tight _) (bt_tight _), dist_comm]

lemma isometry_dualF : Isometry (dualF (L := L)) :=
  Isometry.of_dist_eq dist_dualF

@[fun_prop]
lemma continuous_dualF : Continuous (dualF (L := L)) :=
  isometry_dualF.continuous

@[simp]
lemma size_dualF (x : F L) : size (dualF x) = size x := by
  rw [size, ← dualF_zero, dist_dualF, size]

lemma pair_dualF (x y : F L) : pair (dualF x) (dualF y) = pair x y := by
  rw [pair, size_dualF, size_dualF, dist_dualF, pair]

private lemma sim (x y : F L) : dist (dualF x) (dualF y) = 1 * dist x y := by simp

lemma dualF_chord (x y : F L) (t : I) :
    dualF (chord x y t) = chord (dualF x) (dualF y) t :=
  similarity_chord sim _ _ _

lemma dualF_cadd (x y : F L) : dualF (cadd x y) = cadd (dualF x) (dualF y) :=
  similarity_cadd dualF_zero sim _ _

lemma dualF_dil (s : ℝ) (x : F L) : dualF (dil s x) = dil s (dualF x) :=
  similarity_dil dualF_zero sim _ _

@[simp]
lemma simple_dualF (x : F L) : Simple (dualF x) ↔ Simple x := by
  constructor
  · intro h
    apply (h.finite.image (@ofDual L)).subset
    rw [← range_scut h]
    exact range_subset_iff.mpr fun t => ⟨_, mem_range_self (-t), by rw [scut_dualF, neg_neg]; rfl⟩
  · intro h
    apply (h.finite.image (@toDual L)).subset
    rw [← range_scut h]
    exact range_subset_iff.mpr fun t => ⟨_, mem_range_self (-t), (cut_dualF x t).symm⟩

@[simp]
lemma undualF_le_undualF_iff {x y : F Lᵒᵈ} : undualF x ≤ undualF y ↔ y ≤ x := by
  rw [← dualF_le_dualF_iff, dualF_undualF, dualF_undualF]

@[simp]
lemma undualF_zero : undualF (0 : F Lᵒᵈ) = 0 :=
  dualF_injective (by simp)

lemma undualF_inf (x y : F Lᵒᵈ) :
    undualF (x ⊓ y) = (undualF x) ⊔ (undualF y) :=
  dualF_injective (by simp [dualF_sup])

lemma undualF_sup (x y : F Lᵒᵈ) :
    undualF (x ⊔ y) = (undualF x) ⊓ (undualF y) :=
  dualF_injective (by simp [dualF_inf])

lemma undualF_shift (x : F Lᵒᵈ) (s : ℝ) :
    undualF (shift x s) = shift (undualF x) (-s) :=
  dualF_injective (by simp [dualF_shift])

lemma undualF_anchor (s : ℝ) :
    undualF (anchor s : F Lᵒᵈ) = anchor (-s) :=
  dualF_injective (by simp [dualF_anchor])

lemma undualF_chord (x y : F Lᵒᵈ) (t : I) :
    undualF (chord x y t) = chord (undualF x) (undualF y) t :=
  dualF_injective (by simp [dualF_chord])

lemma undualF_cadd (x y : F Lᵒᵈ) :
    undualF (cadd x y) = cadd (undualF x) (undualF y) :=
  dualF_injective (by simp [dualF_cadd])

lemma undualF_dil (s : ℝ) (x : F Lᵒᵈ) :
    undualF (dil s x) = dil s (undualF x) :=
  dualF_injective (by simp [dualF_dil])

@[simp]
lemma dist_undualF (x y : F Lᵒᵈ) :
    dist (undualF x) (undualF y) = dist x y := by
  rw [← dist_dualF, dualF_undualF, dualF_undualF]

lemma pair_undualF (x y : F Lᵒᵈ) :
    pair (undualF x) (undualF y) = pair x y := by
  rw [← pair_dualF, dualF_undualF, dualF_undualF]

lemma gap_undualF (x y : F Lᵒᵈ) :
    gap (undualF x) (undualF y) = gap y x := by
  rw [← gap_dualF, dualF_undualF, dualF_undualF]

lemma d1_undualF (x y : F Lᵒᵈ) :
    d1 (undualF x) (undualF y) = d1 x y := by
  rw [← d1_dualF, dualF_undualF, dualF_undualF]

lemma displ_undualF (x y : F Lᵒᵈ) :
    displ (undualF x) (undualF y) = displ y x := by
  rw [← displ_dualF, dualF_undualF, dualF_undualF]

lemma isometry_undualF : Isometry (undualF (L := L)) :=
  Isometry.of_dist_eq dist_undualF

@[fun_prop]
lemma continuous_undualF : Continuous (undualF (L := L)) :=
  isometry_undualF.continuous

@[simp]
lemma size_undualF (x : F Lᵒᵈ) : size (undualF x) = size x := by
  rw [← size_dualF, dualF_undualF]

lemma len_undualF (x : F Lᵒᵈ) : len (undualF x) = -len x := by
  rw [eq_neg_iff_add_eq_zero, ← dualF_undualF x, undualF_dualF, len_dualF, add_neg_cancel]

@[simp]
lemma simple_undualF (x : F Lᵒᵈ) : Simple (undualF x) ↔ Simple x := by
  rw [← simple_dualF, dualF_undualF]

end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.ShaFiniteness

open BSD

variable {L M : Type*} [RankLat L] [RankLat M] {c : ℝ} {f : L → M}

lemma Push.dual (p : Push c f) : Push c (fun x : Lᵒᵈ => toDual (f (ofDual x))) where
  nonneg := p.nonneg
  bot := p.top
  top := p.bot
  gap_le x y := by
    rw [gap_toDual, ← toDual_ofDual x, ← toDual_ofDual y, gap_toDual]
    exact p.gap_le _ _

lemma Push.dualF_pushF (p : Push c f) (x : F L) :
    dualF (pushF f x) = pushF (fun u : Lᵒᵈ => toDual (f (ofDual u))) (dualF x) := by
  refine cut_ext fun t => ?_
  rw [cut_dualF, p.scut_pushF, p.dual.cut_pushF, cut_dualF]; rfl

lemma Grade.dual (p : Grade c f) : Grade c (fun x : Lᵒᵈ => toDual (f (ofDual x))) where
  nonneg := p.nonneg
  top := p.bot
  mono := p.mono.dual
  len_eq x := by
    rw [len_toDual, ← qlen_ofDual x, qlen, qlen, len_top, len_top,
      p.total_eq, p.len_eq, mul_sub]

lemma Embed.dual (p : Embed c f) : Embed c (fun x : Lᵒᵈ => toDual (f (ofDual x))) where
  toGrade := p.toGrade.dual
  inf _ _ := p.sup _ _

end OAI.NumberTheory.ShaFiniteness
