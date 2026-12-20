module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackMask
import OAI.NumberTheory.ShaFiniteness.Direct.Blocks

/-!
# Sector grading on cuts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)

theorem ker_pr_eq_mask (i : ι) : (s.pr i).ker = s.mask {i}ᶜ := by
  ext x
  simp [Arr.mem_ker, mem_mask]

variable [LinearOrder ι]

theorem mask_Iic_inf_ker (i : ι) :
    s.mask (Set.Iic i) ⊓ (s.pr i).ker = s.mask (Set.Iio i) := by
  rw [ker_pr_eq_mask, ← mask_inter]
  apply congrArg
  ext
  simp [lt_iff_le_and_ne]

theorem gradeCut_le_full (U : C.Cut) (i : ι) :
    s.gradeCut U i ≤ (s.part i).full := by
  unfold gradeCut
  rw [← s.tgt_pr i]
  apply Arr.map_le_full

theorem gradeCut_mono : Monotone s.gradeCut :=
  fun _ _ h i => (s.pr i).map_mono (inf_le_inf_right _ h)

@[simp] theorem gradeCut_bot (i : ι) : s.gradeCut ⊥ i = ⊥ := by simp [gradeCut]

@[simp] theorem gradeCut_full (i : ι) : s.gradeCut s.total.full i = (s.part i).full := by
  simp [gradeCut, mask_le_full, map_pr_mask]

theorem gradeCut_box' (U : ι → C.Cut) (i : ι) :
    s.gradeCut (s.box U) i = U i ⊓ (s.part i).full := by
  rw [gradeCut, mask, ← box_inf, map_pr_box']
  simp

theorem gradeCut_box {U : ι → C.Cut} (h : ∀ i, U i ≤ (s.part i).full) (i : ι) :
    s.gradeCut (s.box U) i = U i := by rw [gradeCut_box', inf_eq_left.mpr (h i)]

theorem gradedCut_box (U : ι → C.Cut) : s.gradedCut (s.box U) = s.box U :=

  (congrArg s.box (funext (s.gradeCut_box' U))).trans (s.box_inf_full U)

theorem gradedCut_mono : Monotone s.gradedCut :=
  fun _ _ h => s.box_mono (s.gradeCut_mono h)

theorem gradeCut_eq (U : C.Cut) (i : ι) :
    s.gradeCut U i = (s.inc i).comap (s.mask (Set.Iio i) ⊔ U) := by
  let M := s.mask (Set.Iic i)
  have loc (V : C.Cut) : (s.inc i).comap V = (s.inc i).comap (M ⊓ V) := by
    rw [Arr.comap_inf, show (s.inc i).comap M = (s.inc i).src.full by
      simp [M, mask, comap_inc_box']]
    exact (inf_of_le_right ((s.inc i).comap_le_full _)).symm
  have e : (s.inc i).comap ((s.pr i).comap (s.gradeCut U i)) = s.gradeCut U i := by
    rw [← Arr.comap_comp (by simp), pr_inc, Ob.comap_id]
    simp [gradeCut_le_full]
  refine e.symm.trans ?_
  rw [loc, gradeCut, Arr.comap_map, src_pr,
    inf_of_le_left (inf_le_right.trans (s.mask_le_full _)),
    ← inf_sup_assoc_of_le _ (inf_le_right : U ⊓ M ≤ M),
    show M ⊓ _ = _ from s.mask_Iic_inf_ker i,
    ← sup_inf_assoc_of_le _ (s.mask_mono Set.Iio_subset_Iic_self),
    inf_comm]
  exact (loc _).symm


theorem map_inc_gradeCut (U : C.Cut) (i : ι) :
    (s.inc i).map (s.gradeCut U i) =
      (s.inc i).im ⊓ (s.mask (Set.Iio i) ⊔ U) := by
  rw [gradeCut_eq, Arr.map_comap]

theorem comap_inc_gradedCut (U : C.Cut) (i : ι) :
    (s.inc i).comap (s.gradedCut U) = s.gradeCut U i :=
  s.comap_inc_box (s.gradeCut_le_full U) i

theorem map_pr_gradedCut (U : C.Cut) (i : ι) :
    (s.pr i).map (s.gradedCut U) = s.gradeCut U i :=
  s.map_pr_box (s.gradeCut_le_full U) i

theorem gradeCut_reindex {κ : Type*} [Finite κ] [LinearOrder κ]
    (e : κ ≃o ι) (U : C.Cut) (i : κ) :
    (s.reindex e.toEquiv).gradeCut U i = s.gradeCut U (e i) := by
  unfold gradeCut
  rw [← s.mask_reindex e.toEquiv,
    show e.toEquiv ⁻¹' Set.Iic (e i) = Set.Iic i by ext; simp]
  rfl

variable [C.Length]

theorem gap_gradeCut_le (U V : C.Cut) (i : ι) :
    gap (s.gradeCut U i) (s.gradeCut V i) ≤ gap U V :=
  ((s.pr i).gap_map_le ..).trans ((gap_inf_le ..).trans (by simp))

theorem len_gradeCut (U : C.Cut) (i : ι) :
    len (s.gradeCut U i) =
      len (U ⊓ s.mask (Set.Iic i)) - len (U ⊓ s.mask (Set.Iio i)) := by
  rw [gradeCut, Arr.len_map, gap_eq, inf_assoc, mask_Iic_inf_ker]
  simp; exact inf_le_right.trans (s.mask_le_full _)


theorem len_gradedCut {U : C.Cut} (h : U ≤ s.total.full) :
    len (s.gradedCut U) = len U := by
  let := Fintype.ofFinite ι
  rw [gradedCut, s.len_box (s.gradeCut_le_full U)]
  simp_rw [len_gradeCut]
  rw [Blocks.sum_prefix_diff (fun A => len (U ⊓ s.mask A))]
  simp [h]

theorem gap_gradedCut {U : C.Cut} (h : U ≤ s.total.full) (V : C.Cut) :
    gap (s.gradedCut U) (s.gradedCut V) ≤ gap U V := by
  rw [gap_eq, gap_eq, s.len_gradedCut h,
    ← s.len_gradedCut (U := U ⊓ V) (inf_le_left.trans h)]
  exact sub_le_sub_left (len_mono (le_inf (s.gradedCut_mono inf_le_left)
    (s.gradedCut_mono inf_le_right))) _

omit [C.Length] in
theorem gradedCut_inf_mask (U : C.Cut) {A : Set ι} (h : IsLowerSet A) :
    s.gradedCut (U ⊓ s.mask A) = s.gradedCut U ⊓ s.mask A := by
  conv => rhs; rw [gradedCut, mask, ← box_inf]
  refine congrArg s.box (funext fun i => ?_)
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi, inf_of_le_left (s.gradeCut_le_full ..), gradeCut, gradeCut,
      inf_assoc, inf_of_le_right (s.mask_mono (show Set.Iic i ≤ A from fun _ e => h e hi))]
  · rw [ite_eq_right hi, inf_bot_eq, gradeCut]
    refine bot_unique (((s.pr i).map_mono (inf_le_left.trans inf_le_right)).trans ?_)
    simp [map_pr_mask, hi]


theorem len_gradedCut_inf_mask (U : C.Cut) {A : Set ι} (h : IsLowerSet A) :
    len (s.gradedCut U ⊓ s.mask A) = len (U ⊓ s.mask A) := by
  rw [← s.gradedCut_inf_mask U h]
  exact s.len_gradedCut (inf_le_right.trans (s.mask_le_full A))


end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
