module

public import OAI.NumberTheory.BSD.MRP.Ledger.Exact
public import OAI.NumberTheory.BSD.MRP.Ledger.Realization
public import OAI.NumberTheory.BSD.Cat.DiagSigns
public import OAI.NumberTheory.BSD.C08.Slot.Defs
public import OAI.NumberTheory.BSD.MRP.Mux
import OAI.NumberTheory.BSD.Cat.DiagSectors
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.MRP.MuxBasic
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.CutPi

public section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR
open scoped Real

namespace OAI.NumberTheory.BSD.MRP

variable {C : Stage} [C.Full] {S : Type} [Fintype S] {X : S → C.Obj}

private theorem embed_blocks_grade [LinearOrder S]
    {L M : Type*} [RankLat L] [RankLat M] {c : ℝ} {A : L → M}
    {P : Blocks L S} {Q : Blocks M S}
    (h : Embed c A) (hm : ∀ t, A (P.mask t) = Q.mask t) (U) :
    A (P.grade U) = Q.grade (A U) := by
  symm
  apply eq_of_len_eq
  · refine Q.glue_le fun s => ?_
    rw [← Blocks.mask_singleton, ← hm, ← hm, ← h.sup, ← h.inf,
      Blocks.mask_singleton, ← Blocks.block_inf_grade]
    exact h.mono inf_le_right
  · rw [Blocks.len_grade, h.len_eq, h.len_eq, Blocks.len_grade]

private theorem sector_grF_pi [LinearOrder S] (F : (C.pi X).Flt) :
    (sectors X).grF F =
      Flt.pi (fun s => (eval X s).mapF ((sectors X).grF F)) := by
  classical
  apply cut_ext
  intro t
  have hs (s) : Function.Surjective (eval X s) := fun x => ⟨single X s x, by simp⟩
  simp only [Flt.cut_pi, Hom.cut_mapF (hs _), Blocks.cut_grF]
  exact (sectors_split_iff_pi ..).mp ((sectors X).split_grade _)

private theorem ratio_len {Z : C.Obj} (F : Z.Flt) :
    len F / Z.vol * Z.vol = len F := by
  by_cases hz : Z.vol = 0
  · have h : |len F| ≤ √(Z.vol) * size F := by
      simpa only [← total_obj] using! abs_len_le F
    rw [hz, Real.sqrt_zero, zero_mul, abs_nonpos_iff] at h
    rw [hz, mul_zero, h]
  · exact div_mul_cancel₀ _ hz

theorem sectorMean_mul_vol (F : (C.pi X).Flt) (s : S) :
    letI := sectorOrder S
    sectorMean F s * (X s).vol = len ((eval X s).mapF ((sectors X).grF F)) :=
  ratio_len _

namespace Stencil

variable [C.Tensor] [C.TensorVol] {Y : C.Obj}
    {R : Type} [Fintype R] [LinearOrder R] {ok : R → S → Prop}
    [∀ r s, Decidable (ok r s)] {D : Stencil Y ok}

theorem Valid.len_grade_grF (h : D.Valid) (F : (C.pi X).Flt) (r : R) :
    letI := sectorOrder S
    len (D.grade ((sectors X).grF F) r) =
      ∑ a, sectorMean F a.val * (D.lanes X r a).vol := by
  let := sectorOrder S
  change len (D.grade ((sectors X).grF F) r) = _
  rw [sector_grF_pi, h.grade_pi, Flt.len_pi]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lanes, TensorVol.vol_tens, ← mul_assoc, sectorMean_mul_vol, mul_comm]
  exact (embed_ext _).toGrade.len_push (Y := (_ ⊗ₒ _).Flt) _

theorem Valid.grade_flag (h : D.Valid) (w : S → ℝ) (r : R) :
    D.grade ((sectors X).flag w) r =
      (sectors (D.lanes X r)).flag (w ∘ Subtype.val) := by
  classical
  apply cut_ext
  intro t
  rw [h.cut_grade, Blocks.cut_flag, Blocks.cut_flag,
    sectors_mask_pi, sectors_mask_pi, h.gradeCut_pi]
  refine congrArg _ (funext fun a => ?_)
  by_cases ha : t ≤ w a <;> simp [ha]

variable {M : Type*} [RankLat M] {A : (C.pi X ⊗ₒ Y).Cut → M} {c : ℝ}
    {P : Blocks M R} {Q : Blocks M S}

/-- Realization with compatible sectors. -/
structure Realization (D : Stencil Y ok) (X : S → C.Obj)
    (A : (C.pi X ⊗ₒ Y).Cut → M) (c : ℝ) (P : Blocks M R) (Q : Blocks M S) : Prop where
  valid : D.Valid
  span : (D.span X).Realization A c P
  sectors_mask (t) : A (Y.tensRight.cut ((sectors X).mask t)) = Q.mask t
  split_sectors (t) : P.Split (Q.mask t)
  split_mask (t) : Q.Split (P.mask t)

local notation "extF" => pushF Y.tensRight.cut

namespace Realization
variable (h : D.Realization X A c P Q)
include h

section
omit [∀ r s, Decidable (ok r s)]

private theorem cut_map (F : (C.pi X).Flt) (t : ℝ) :
    cut (pushF A (extF F)) t = A (Y.tensRight.cut (cut F t)) := by
  calc
    _ = A (cut (extF F) t) :=
      h.span.embed.toPush.cut_push (Y := ShaFiniteness.F M) _ _
    _ = _ := by rw [cut_extF]

private theorem test_fits (w : S → ℝ) :
    P.Fits (pushF A (extF ((sectors X).flag w))) := by
  intro t
  rw [h.cut_map, Blocks.cut_flag, h.sectors_mask]
  exact h.split_sectors _

private theorem dominates [LinearOrder S] (F : (C.pi X).Flt) (z : R → ℝ) :
    pair (pushF A (extF F)) (P.flag z) ≤
      pair (pushF A (extF ((sectors X).grF F))) (P.flag z) := by
  have hs : Q.Fits (P.flag z) := by
    intro t
    rw [Blocks.cut_flag]
    exact h.split_mask _
  refine (Q.le_pair_grF ..).trans_eq ?_
  rw [hs.grF]
  suffices pushF A (extF ((sectors X).grF F)) = Q.grF (pushF A (extF F)) by rw [this]
  apply cut_ext
  intro t
  rw [h.cut_map, Blocks.cut_grF, Blocks.cut_grF, h.cut_map]
  exact embed_blocks_grade (h.span.embed.comp (embed_ext Y)) h.sectors_mask _

theorem total_eq : total M = c * ((C.pi X).vol * Y.vol) := by
  have hh := h.span.embed.len_eq ⊤
  rw [h.span.embed.top] at hh
  rw [← TensorVol.vol_tens]
  exact hh

end

variable {F : (C.pi X).Flt} {e : ℝ}

private theorem score (hclose :
      dist (pushF A (extF F)) (P.grF (pushF A (extF F))) ≤
        √c * (e / 2 * √((C.pi X).vol * Y.vol))) (w : S → ℝ) :
    |Y.vol * pair F ((sectors X).flag w) -
      ∑ r, pair (D.grade F r) ((sectors (D.lanes X r)).flag (w ∘ Subtype.val))| ≤
    e / 2 * Y.vol * √((C.pi X).vol * ∑ s, w s ^ 2 * (X s).vol) := by
  let G := (sectors X).flag w
  have hs : size (extF G) = √(Y.vol) * √(∑ s, w s ^ 2 * (X s).vol) := by
    rw [← Real.sqrt_sq (size_nonneg _), pushF,
      (embed_ext Y).toGrade.size_push_sq, Real.sqrt_mul Y.vol_nonneg]
    unfold G
    rw [Blocks.size_flag_sq]
    simp only [len_sectors_block, mul_comm]
  have hp : pair (extF F) (extF G) = Y.vol * pair F G :=
    (embed_ext Y).pair_push (Y := (C.pi X ⊗ₒ Y).Flt) F G
  rw [← hp]
  simp_rw [← h.valid.grade_flag (X := X)]
  refine (h.span.test_estimate _ _ hclose (h.test_fits _)).trans_eq ?_
  rw [hs, Real.sqrt_mul (C.pi X).vol_nonneg, Real.sqrt_mul (C.pi X).vol_nonneg]
  conv_rhs => rw [← Real.mul_self_sqrt Y.vol_nonneg]
  ring

omit h in
private theorem two_errors {v a b p q t e : ℝ}
    (h₁ : |v * a - p| ≤ e / 2 * v * t) (h₂ : |v * b - q| ≤ e / 2 * v * t) :
    |v * (-a - b) - (-p - q)| ≤ e * v * t := by
  rw [abs_le] at *
  constructor <;> linarith

/-- Width and mean estimates from displacement in the enlargement. -/
theorem bounds (he : 0 ≤ e)
    (hclose : dist (pushF A (extF F)) (P.grF (pushF A (extF F))) ≤ e / 2 * √(total M)) :
    D.Bounds F e := by
  rw [h.total_eq, Real.sqrt_mul h.span.pos.le, mul_left_comm (e / 2)] at hclose
  constructor
  · intro w
    simp only [Blocks.width, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    apply two_errors (h.score hclose w)
    simpa only [Pi.neg_apply, neg_sq] using! h.score hclose (-w)
  intro z
  let := sectorOrder S
  have model (r) :
      (∑ a, z r * sectorMean F a.val * (D.lanes X r a).vol) =
        z r * len (D.grade ((sectors X).grF F) r) := by
    rw [h.valid.len_grade_grF, Finset.mul_sum]
    simp_rw [mul_assoc]
  simp_rw [model]
  refine (h.span.mean_estimate _ _ hclose (h.dominates F) z).trans ?_
  rw [mul_assoc (e / 2), ← Real.sqrt_mul (mul_nonneg (C.pi X).vol_nonneg Y.vol_nonneg)]
  exact mul_le_mul_of_nonneg_right (half_le_self he) (Real.sqrt_nonneg _)

end Realization
end Stencil
end OAI.NumberTheory.BSD.MRP

/-! ## Splitting by sector-dependent projections

Suppose the sector stencil filtrations split in a common enlargement of Y,
by idempotents depending on the sector. Then we have a realization by
their multiplexed projections.
-/

namespace OAI.NumberTheory.BSD.MRP

private theorem split_mask_of_commute {C : Stage} [C.Full] {X : C.Obj}
    {ι κ : Type} [Fintype ι] [Fintype κ] {p : ι → X.End} {q : κ → X.End}
    (hp : Diag p) (hq : Diag q) (h : ∀ i j, Commute (p i) (q j)) (t : Set κ) :
    hp.blocks.Split (hq.blocks.mask t) := by
  rw [hp.blocks_split, hq.blocks_mask]
  intro i
  have e : Commute (p i) (hq.mask t) := hq.commute_int _ (h i)
  change (p i).map _ ≤ _
  rw [← Hom.map_top, ← Hom.mul_map, e.eq, Hom.mul_map]
  exact (hq.mask t).map_mono le_top

namespace Stencil

variable {C : Stage} [C.Full] [C.Tensor] {S R : Type} [Fintype S] [Fintype R]
    {ok : R → S → Prop} {Y Y' : C.Obj}
    (D : Stencil Y ok) (X : S → C.Obj)

section
variable [DecidableEq S]

private theorem range_mux (f : S → Y.End) :
    (mux X Y f).range =
      ⨆ s, (single X s).range ⊗ₛ (f s).range := by
  have top : (⨆ s, (single X s ⊗ₕ Y.id).range) = ⊤ := by
    simp_rw [Hom.range_tens, Hom.range_id, ← box_iSup_left,
      ← Hom.map_top, ← Cut.pi_eq_iSup, Cut.pi_top, Cut.top_tens_top]
  rw [← Hom.map_top, ← top, Hom.map_iSup]
  simp_rw [← Hom.range_comp, mux_single, Hom.range_tens]

private theorem span_ranges (J : Set R) :
    (⨆ r : J, ((D.span X).incl r).range) =
      ⨆ s, (single X s).range ⊗ₛ
        (⨆ r : {r : {r // ok r s} // r.val ∈ J}, ((D.sector s).incl r.val).range) := by
  simp_rw [span_range, box_iSup_right]
  apply le_antisymm
  · exact iSup_le fun r => iSup_le fun a => le_iSup_of_le a.val
      (le_iSup_of_le ⟨⟨r, a.property⟩, r.property⟩ le_rfl)
  · exact iSup_le fun s => iSup_le fun r => le_iSup_of_le ⟨r.val.val, r.property⟩
      (le_iSup_of_le ⟨s, r.val.property⟩ le_rfl)

end

variable [LinearOrder R]

/-- Splitting sectorwise in an enlargement; record projections there
reconstitute every sector filtration cut. -/
@[expose] def SplitOn (d : Slot Y Y') (q : R → S → Y'.End) : Prop :=
  ∀ (s : S) (J : Set R), IsLowerSet J →
    d.cut (⨆ r : {r : {r // ok r s} // r.val ∈ J}, ((D.sector s).incl r.val).range) =
      ⨆ r : J, (q r s).range

variable [C.TensorFlat] [C.TensorVol]
    {D} {d : Slot Y Y'} {q : R → S → Y'.End}

local notation "up" => Slot.tens (Slot.id (C.pi X)) d

private theorem mask_mux (hs : D.SplitOn d q) (hq : Diag q)
    (J : Set R) (hJ : IsLowerSet J) :
    (up).cut (⨆ r : J, ((D.span X).incl r).range) =
      (hq.map (mux X Y')).blocks.mask J := by
  classical
  rw [span_ranges, Slot.cut_iSup]
  simp_rw [Slot.tens_cut, Slot.id_cut, hs _ J hJ, box_iSup_right]
  rw [iSup_comm, Blocks.mask]
  simp_rw [Diag.blocks_block, range_mux]
  exact iSup_subtype

private theorem realization_mux (h : D.Valid) (hs : D.SplitOn d q)
    (hq : Diag q) (hpos : 0 < (C.pi X ⊗ₒ Y').vol) :
    D.Realization X (up).cut (up).aux.vol (hq.map (mux X Y')).blocks
      ((diag_maskHom X).map (Slot.left _ _).end).blocks := by
  have hc (r : R) (s : S) : Commute (mux X Y' (q r))
      ((Slot.left (C.pi X) Y').end (maskHom X {s})) := by
    rw [Slot.left_end]
    exact commute_mux_mask ..
  refine
    { valid := h
      span := {
        valid := h.span X
        embed := {
          nonneg := (up).aux.vol_nonneg
          top := (up).cut_top
          mono := (up).cut_mono
          len_eq := fun _ => ((up).len_cut _).trans (mul_comm ..)
          inf := (up).cut_inf
        }
        pos := (up).aux_vol_pos hpos
        prior := ?_
        bound := ?_
      }
      sectors_mask := ?_
      split_sectors := split_mask_of_commute _ _ hc
      split_mask := split_mask_of_commute _ _ (fun s r => (hc r s).symm) }
  · intro r
    rw [← mask_mux X hs hq _ (isLowerSet_Iio r), iSup_subtype]
    rfl
  · intro r
    rw [← mask_mux X hs hq _ (isLowerSet_Iic r), iSup_subtype]
    simp only [SpanFil.bound, SpanFil.prior, Set.mem_Iic, le_iff_lt_or_eq, iSup_or,
      iSup_sup_eq, iSup_iSup_eq_left]
  · intro t
    rw [tensRight_cut, Slot.tens_cut, Slot.id_cut, Slot.cut_top,
      Diag.blocks_mask, ← (diag_maskHom X).map_mask, diag_maskHom_mask, Slot.left_end,
      Hom.range_tens, Hom.range_id, sectors_mask]

/-- Stability from sectorwise splitting and a displacement estimate. -/
theorem bounds_mux [∀ r s, Decidable (ok r s)]
    (h : D.Valid) (hs : D.SplitOn d q)
    (hq : Diag q) (hpos : 0 < (C.pi X ⊗ₒ Y').vol)
    {F : (C.pi X).Flt} {e : ℝ} (he : 0 ≤ e)
    (hclose : let G := pushF Y'.tensRight.cut F
              dist G ((hq.map (mux X Y')).blocks.grF G) ≤
                e / 2 * √((C.pi X ⊗ₒ Y').vol)) :
    D.Bounds F e := by
  have hl := realization_mux X h hs hq hpos
  apply hl.bounds he
  have hmap : pushF (up).cut (pushF Y.tensRight.cut F) = pushF Y'.tensRight.cut F := by
    apply cut_ext
    intro t
    rw [hl.cut_map, cut_extF, tensRight_cut, Slot.tens_cut, Slot.id_cut, Slot.cut_top,
      tensRight_cut]
  rw [hmap]
  exact hclose

end Stencil
end OAI.NumberTheory.BSD.MRP
