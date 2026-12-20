module

public import OAI.NumberTheory.BSD.MRP.SpanMore
public import OAI.NumberTheory.ShaFiniteness.Direct.Step

/-!
# Realizing a filtration by blocks in an enlargement

To compare flag statistics, it suffices that in a lattice enlargement the
cumulative cuts of a span filtration become the prefix sums of some block
decomposition. We recover an embedding for each individual layer into
its block. Grading commutes exactly. This avoids explicit object isomorphisms
and tracking the tensor transport on each layer.

We derive two comparison lemmas from closeness to split grading in the
enlargement. `test_estimate` controls pairing with a test split along
the blocks (this will give widths). `mean_estimate` controls record means
against a model that merely dominates in pairings with block charges
(this avoids comparing two orders of grading).
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.MRP.SpanFil

variable {C : Stage} [C.Full] {X : C.Obj} {R : Type} [LinearOrder R]

variable [Fintype R]
  {M : Type*} [RankLat M]
  {c : ℝ} {A : X.Cut → M} {P : Blocks M R}

/-- A splitting in an enlargement, specified just by the image of
all the filtration cuts. -/
structure Realization (s : SpanFil X R) (A : X.Cut → M) (c : ℝ)
    (P : Blocks M R) : Prop where
  valid : s.Valid
  embed : Embed c A
  pos : 0 < c
  prior (r) : A (s.prior r) = P.mask (Set.Iio r)
  bound (r) : A (s.bound r) = P.mask (Set.Iic r)

namespace Realization
variable {s : SpanFil X R} (h : s.Realization A c P)

/-- The resulting embedding of each layer into the block. -/
def cell (_h : s.Realization A c P) (r) (U : (s.layer r).Cut) :
    Set.Iic (P.block r) :=
  meetSub (P.block r) (A (s.lift r U))


lemma embed_cell (r) : Embed c (h.cell r) where
  nonneg := h.pos.le
  top := Subtype.ext (by
    change P.block r ⊓ A _ = P.block r
    rw [s.lift_top, h.bound, inf_eq_left]
    exact P.block_le_mask (Set.mem_Iic.mpr le_rfl))
  mono _ _ hu := inf_le_inf le_rfl (h.embed.mono (s.lift_mono _ hu))
  len_eq U := by
    classical
    have hlo := h.embed.mono (s.prior_le_lift r U)
    have hhi := h.embed.mono (s.lift_le_bound r U)
    have zero : (P.block r ⊓ A (s.lift r U)) ⊓ A (s.prior r) = ⊥ := by
      rw [inf_assoc, inf_eq_right.mpr hlo, h.prior, Blocks.block_inf_mask]
      simp
    have all : A (s.prior r) ⊔ (P.block r ⊓ A (s.lift r U)) = A (s.lift r U) := by
      rw [← sup_inf_assoc_of_le _ hlo, h.prior, sup_comm, ← Blocks.mask_Iic,
        ← h.bound, inf_eq_right.mpr hhi]
    change len (P.block r ⊓ A _) = _
    calc
      _ = gap (P.block r ⊓ A (s.lift r U)) (A (s.prior r)) := by
        rw [gap_eq, zero, len_bot, sub_zero]
      _ = _ := by
        rw [gap_eq_sup, sup_comm, all, ← gap_of_ge hlo, h.embed.gap_eq, h.valid.gap_lift]
  inf U V := Subtype.ext (by
    change P.block r ⊓ A _ = (P.block r ⊓ A _) ⊓ (P.block r ⊓ A _)
    rw [h.valid.lift_inf, h.embed.inf]
    simp only [inf_inf_inf_comm (P.block r) _ (P.block r), inf_idem])


include h

lemma len_block (r) : len (P.block r) = c * (s.layer r).vol := by
  have hh := (h.embed_cell r).len_eq ⊤
  rw [(h.embed_cell r).top] at hh
  exact hh

lemma cell_gradeCut (r) (U) :
    h.cell r (s.gradeCut r U) = meetSub (P.block r) (P.grade (A U)) := by
  apply Subtype.ext
  change P.block r ⊓ A _ = P.block r ⊓ _
  rw [h.valid.lift_gradeCut, h.embed.inf, h.embed.sup, h.prior, h.bound,
    ← inf_assoc, inf_eq_left.mpr (P.block_le_mask (Set.mem_Iic.mpr le_rfl)),
    Blocks.block_inf_grade]

lemma restr_grF (F : ShaFiniteness.F X.Cut) (r) :
    restr (P.block r) (P.grF (pushF A F)) =
      pushF (h.cell r) (s.gradeFlag r F) := by
  apply cut_ext
  intro t
  rw [cut_restr, Blocks.cut_grF]
  have e := h.embed.toPush.cut_push (Y := ShaFiniteness.F M) F t
  have e' := (h.embed_cell r).toPush.cut_push (Y := ShaFiniteness.F (Set.Iic (P.block r)))
    (s.gradeFlag r F) t
  simp only [pushF]
  rw [e, e', h.valid.cut_gradeFlag, h.cell_gradeCut]


lemma pair_grF (F G : ShaFiniteness.F X.Cut) :
    pair (P.grF (pushF A F)) (P.grF (pushF A G)) =
      c * ∑ r, pair (s.gradeFlag r F) (s.gradeFlag r G) := by
  rw [(P.fits_grF _).pair_eq (P.fits_grF _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [h.restr_grF, h.restr_grF]
  exact (h.embed_cell r).pair_push (Y := ShaFiniteness.F _) _ _

lemma pair_grF_flag (F : ShaFiniteness.F X.Cut) (z : R → ℝ) :
    pair (P.grF (pushF A F)) (P.flag z) =
      c * ∑ r, z r * len (s.gradeFlag r F) := by
  rw [(P.fits_grF _).pair_eq (P.fits_flag _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [h.restr_grF, Blocks.restr_flag, pair_anchor, mul_left_comm c]
  congr 1
  exact (h.embed_cell r).toGrade.len_push (Y := ShaFiniteness.F _) _


open scoped Real

lemma size_flag (z : R → ℝ) :
    size (P.flag z) = √c * √(∑ r, z r ^ 2 * (s.layer r).vol) := by
  rw [← Real.sqrt_sq (size_nonneg _), Blocks.size_flag_sq,
    ← Real.sqrt_mul h.pos.le, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [h.len_block]
  ring

/-- Pairing against a test known to be split in the enlargement. -/
lemma test_estimate (F G : ShaFiniteness.F X.Cut)
    {d : ℝ} (hclose : dist (pushF A F) (P.grF (pushF A F)) ≤ √c * d)
    (hG : P.Fits (pushF A G)) :
    |pair F G - ∑ r, pair (s.gradeFlag r F) (s.gradeFlag r G)| ≤ d * size G := by
  have hpair : pair (pushF A F) (pushF A G) = c * pair F G :=
    h.embed.pair_push (Y := ShaFiniteness.F _) _ _
  have hsize : size (pushF A G) = √c * size G := by
    rw [← Real.sqrt_sq (size_nonneg _), pushF,
      h.embed.toGrade.size_push_sq, Real.sqrt_mul h.pos.le,
      Real.sqrt_sq (size_nonneg _)]
  apply le_of_mul_le_mul_left _ h.pos
  rw [← abs_of_pos h.pos, ← abs_mul, abs_of_pos h.pos, mul_sub,
    ← hpair, ← h.pair_grF, hG.grF]
  refine (abs_pair_sub_left ..).trans
    ((mul_le_mul_of_nonneg_right hclose (size_nonneg _)).trans ?_)
  rw [hsize, mul_mul_mul_comm, Real.mul_self_sqrt h.pos.le]


/-- Record means against a comparison model. It suffices that in the
enlargement, *before* grading, the model dominates F in pairings
with block charges. -/
lemma mean_estimate (F G : ShaFiniteness.F X.Cut)
    {d : ℝ} (hclose : dist (pushF A F) (P.grF (pushF A F)) ≤ √c * d)
    (hdom : ∀ z, pair (pushF A F) (P.flag z) ≤ pair (pushF A G) (P.flag z))
    (z : R → ℝ) :
    |(∑ r, z r * len (s.gradeFlag r F)) - ∑ r, z r * len (s.gradeFlag r G)| ≤
      d * √(∑ r, z r ^ 2 * (s.layer r).vol) := by
  have upper (z : R → ℝ) :
      (∑ r, z r * len (s.gradeFlag r F)) - ∑ r, z r * len (s.gradeFlag r G) ≤
        d * √(∑ r, z r ^ 2 * (s.layer r).vol) := by
    apply le_of_mul_le_mul_left _ h.pos
    rw [mul_sub, ← h.pair_grF_flag, ← h.pair_grF_flag]
    have hdom' := (hdom z).trans (P.le_pair_grF ..)
    rw [(P.fits_flag z).grF] at hdom'
    apply (sub_le_sub le_rfl hdom').trans
    apply ((le_abs_self _).trans (abs_pair_sub_left ..)).trans
    rw [dist_comm]
    apply (mul_le_mul_of_nonneg_right hclose (size_nonneg _)).trans
    rw [h.size_flag, mul_mul_mul_comm, Real.mul_self_sqrt h.pos.le]
  rw [abs_le', and_iff_right (upper z)]
  simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ← neg_sub', neg_sq] using upper (-z)

end Realization
end OAI.NumberTheory.BSD.MRP.SpanFil
