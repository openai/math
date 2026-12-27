module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Layout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap
public import Mathlib.Data.Fintype.WithTopBot

/-!
# Colored patches

Propagate rectangular rank axioms from one color to tints, and give
the symmetric notation `jacket` with arithmetic size included.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset
open scoped Classical

namespace BSD.P2.Primary

open SharedCat

variable {ι : Type}

abbrev Axis (ι : Type) := WithBot ι

abbrev Ink.Pattern (I : Ink ι) := ∀ i, I.Paint i

lemma Ink.frac_nonneg (I : Ink ι) (t : Finset I.Color) : 0 ≤ I.frac t :=
  div_nonneg (by positivity) I.cnt_pos.le

lemma Ink.frac_le_one (I : Ink ι) (t : Finset I.Color) : I.frac t ≤ 1 :=
  (div_le_one I.cnt_pos).mpr (by unfold Ink.cnt; exact_mod_cast card_le_univ t)

variable {I : Ink ι} {X : Type*} [CompleteLattice X]

namespace Layout

variable (g : Layout I X)

/-- Join columns over a tint. -/
def pad (t : Finset I.Color) (B : FreqBox) : X :=
  ⨆ c ∈ t, g.col c B

/-- Join rectangles over a tint. -/
def patch (t : Finset I.Color) (B : FreqBox) (P : I.Pattern) (y : ι → ℝ) : X :=
  ⨆ c ∈ t, g.rect c B (fun i ↦ P i c) y

/-- Prefix in all axes. -/
def jacket (t : Finset I.Color) (B : FreqBox) (P : I.Pattern) (y : Axis ι → ℝ) : X :=
  if h : 0 < y ⊥ then
    g.patch t (B.resize (B.h * y ⊥) (mul_pos B.pos h)) P (fun i ↦ y i)
  else ⊥

lemma jacket_of_pos (t : Finset I.Color) (B : FreqBox) (P : I.Pattern)
    {y : Axis ι → ℝ} (h : 0 < y ⊥) :
    g.jacket t B P y =
      g.patch t (B.resize (B.h * y ⊥) (mul_pos B.pos h)) P (fun i ↦ y i) :=
  _root_.dite_eq_left h

lemma jacket_of_one (t : Finset I.Color) (B : FreqBox) (P : I.Pattern)
    {y : Axis ι → ℝ} (h : y ⊥ = 1) :
    g.jacket t B P y = g.patch t B P (fun i ↦ y i) := by
  rw [jacket_of_pos _ _ _ _ (by rw [h]; exact zero_lt_one)]
  congr 1
  ext <;> simp [h]

end Layout


@[to_additive]
lemma prod_axis [Fintype ι] {M : Type*} [CommMonoid M] (f : Axis ι → M) :
    ∏ i, f i = f ⊥ * ∏ i : ι, f i :=
  Fintype.prod_option f

variable [MetricSpace X] [LengthLattice X]

lemma size_indep_smaller {J : Type*} {s : Finset J} {x y : J → X}
    (hx : size (⨆ j ∈ s, x j) = ∑ j ∈ s, size (x j))
    (h : ∀ j ∈ s, y j ≤ x j) :
    size (⨆ j ∈ s, y j) = ∑ j ∈ s, size (y j) := by
  rw [← Finset.sup_eq_iSup] at hx ⊢
  refine le_antisymm (size_finset_sup_le ..) ?_
  have hd : size (s.sup x) - size (s.sup y) ≤ ∑ j ∈ s, dist (x j) (y j) :=
    (size_sub_le_dist ..).trans (dist_finset_sup_le ..)
  rw [sum_congr rfl (fun j hj ↦ dist_eq_size_sub (h j hj)),
      sum_sub_distrib, hx, sub_le_sub_iff_left] at hd
  exact hd


namespace Layout.Good

variable [Fintype ι] {g : Layout I X} {W : ℝ}
variable (hg : g.Good W) {t t' : Finset I.Color} {B B' : FreqBox} {P P' : I.Pattern}
include hg

lemma patch_le {y y' : ι → ℝ}
    (ht : t ⊆ t') (hb : B ≤ B') (hu : B'.μ ≤ W)
    (hy : 0 ≤ y) (hle : y ≤ y') (hy' : y' ≤ 1)
    (hp : ∀ c ∈ t, ∀ i, y' i < 1 → P i c = P' i c) :
    g.patch t B P y ≤ g.patch t' B' P' y' :=
  iSup₂_le fun c hc ↦ le_iSup₂_of_le c (ht hc) (hg.rect_le c hb hu hy hle hy' (hp c hc))

lemma pad_le (ht : t ⊆ t') (hb : B ≤ B') (hu : B'.μ ≤ W) :
    g.pad t B ≤ g.pad t' B' :=
  iSup₂_le fun c hc ↦ le_iSup₂_of_le c (ht hc) (hg.col_le c hb hu)

lemma patch_one (t : Finset I.Color) (hu : B.μ ≤ W) (P : I.Pattern) :
    g.patch t B P 1 = g.pad t B :=
  iSup_congr fun c ↦ iSup_congr fun _ ↦ hg.rect_one c hu _

lemma patch_le_pad (t : Finset I.Color) (hu : B.μ ≤ W) (P : I.Pattern)
    {y} (hy : Cube y) :
    g.patch t B P y ≤ g.pad t B :=
  iSup₂_le fun c hc ↦ le_iSup₂_of_le c hc (hg.rect_le_col c le_rfl hu _ hy)


lemma onebox_indep (t : Finset I.Color) (hu : B.μ ≤ W) :
    size (⨆ c ∈ t, g.col c B) = ∑ c ∈ t, size (g.col c B) := by
  refine hg.col_indep t id (fun _ ↦ B) (fun _ _ ↦ hu)
    (fun _ _ _ _ h e ↦ (h e).elim) ?_
  rw [sum_const, nsmul_eq_mul]
  apply le_trans _ hu
  calc
    _ = B.μ * I.frac t := by unfold Ink.frac; ring
    _ ≤ _ := mul_le_of_le_one_right B.μ_pos.le (I.frac_le_one t)

lemma patch_size_sum (t : Finset I.Color) (hu : B.μ ≤ W) (P : I.Pattern)
    {y} (hy : Cube y) :
    size (g.patch t B P y) =
      ∑ c ∈ t, size (g.rect c B (fun i ↦ P i c) y) :=
  size_indep_smaller (hg.onebox_indep t hu)
    (fun c _ ↦ hg.rect_le_col c le_rfl hu _ hy)

lemma pad_size (t : Finset I.Color) (hu : B.μ ≤ W) :
    size (g.pad t B) = B.μ * I.frac t * (size (⊤ : X) / W) := by
  rw [pad, hg.onebox_indep t hu,
    sum_congr rfl (fun c _ ↦ hg.col_size c hu), sum_const, nsmul_eq_mul]
  unfold Ink.frac; ring

lemma patch_size (t : Finset I.Color) (hu : B.μ ≤ W) (P : I.Pattern)
    {y} (hy : Cube y) :
    size (g.patch t B P y) = size (g.pad t B) * ∏ i, y i := by
  rw [hg.pad_size t hu, hg.patch_size_sum t hu P hy]
  simp_rw [hg.rect_size _ hu _ hy, sum_const, nsmul_eq_mul]
  unfold Ink.frac; ring


lemma patch_axis_indep (t : Finset I.Color) (hu : B.μ ≤ W)
    (i : ι) {J : Type} (s : Finset J) (P : J → I.Pattern) (y : J → ι → ℝ)
    (hy : ∀ j ∈ s, Cube (y j))
    (full : ∀ j ∈ s, ∀ i', i' ≠ i → y j i' = 1)
    (hd : ∀ c ∈ t, Set.InjOn (fun j ↦ P j i c) s)
    (hs : ∑ j ∈ s, y j i ≤ 1) :
    size (⨆ j ∈ s, g.patch t B (P j) (y j)) = ∑ j ∈ s, size (g.patch t B (P j) (y j)) := by
  let z j c := g.rect c B (fun k ↦ P j k c) (y j)
  let Z c := ⨆ j ∈ s, z j c
  calc
    _ = size (⨆ c ∈ t, Z c) := congrArg size <| le_antisymm
      (iSup₂_le fun j hj ↦ iSup₂_le fun c hc ↦ le_iSup₂_of_le c hc (le_iSup₂_of_le j hj le_rfl))
      (iSup₂_le fun c hc ↦ iSup₂_le fun j hj ↦ le_iSup₂_of_le j hj (le_iSup₂_of_le c hc le_rfl))
    _ = ∑ c ∈ t, size (Z c) := size_indep_smaller (hg.onebox_indep t hu)
      (fun c _ ↦ iSup₂_le fun j hj ↦ hg.rect_le_col c le_rfl hu _ (hy j hj))
    _ = ∑ c ∈ t, ∑ j ∈ s, size (z j c) := sum_congr rfl fun c hc ↦
        hg.axis_indep c hu i s (fun j k ↦ P j k c) y hy full (hd c hc) hs
    _ = _ := sum_comm.trans (sum_congr rfl fun j hj ↦ (hg.patch_size_sum _ hu _ (hy j hj)).symm)

/-- Independence across pads of possibly different tints. -/
lemma pad_indep {J : Type} (s : Finset J) (t : J → Finset I.Color) (B : J → FreqBox)
    (hB : ∀ j ∈ s, (B j).μ ≤ W)
    (hd : (s : Set J).Pairwise (fun i j ↦ Disjoint (B i).band (B j).band))
    (hs : ∑ j ∈ s, (B j).μ * I.frac (t j) ≤ W) :
    size (⨆ j ∈ s, g.pad (t j) (B j)) = ∑ j ∈ s, size (g.pad (t j) (B j)) := by
  let z j c := g.col c (B j)
  calc
    _ = size (⨆ x ∈ s.sigma t, z x.1 x.2) := congrArg size <| le_antisymm
      (iSup₂_le fun j hj ↦ iSup₂_le fun c hc ↦
        le_iSup₂_of_le ⟨j,c⟩ (mem_sigma.mpr ⟨hj,hc⟩) le_rfl)
      (iSup₂_le fun ⟨j,c⟩ hjc ↦
        let ⟨hj,hc⟩ := mem_sigma.mp hjc
        le_iSup₂_of_le j hj (le_iSup₂_of_le c hc le_rfl))
    _ = ∑ x ∈ s.sigma t, size (z x.1 x.2) := by
      refine hg.col_indep (s.sigma t) Sigma.snd (fun x ↦ B x.1) (fun x hx ↦ hB _ (mem_sigma.mp hx).1) ?_ ?_
      · intro ⟨i,c⟩ hi ⟨j,d⟩ hj h e
        change c = d at e
        exact hd (mem_sigma.mp hi).1 (mem_sigma.mp hj).1 (by rintro rfl; exact h (by rw [e]))
      · rw [sum_sigma]
        apply le_trans _ hs
        apply le_of_eq (sum_congr rfl fun j _ ↦ ?_)
        dsimp only; rw [sum_const, nsmul_eq_mul]; unfold Ink.frac; ring
    _ = _ := (sum_sigma ..).trans
      (sum_congr rfl fun j hj ↦ (hg.onebox_indep (t j) (hB j hj)).symm)


omit [Fintype ι] hg in
lemma disjoint_of_bool (f : Bool → X)
    (h : size (⨆ b ∈ univ, f b) = ∑ b, size (f b)) : Disjoint (f true) (f false) := by
  have e : (⨆ b ∈ univ, f b) = f true ⊔ f false := le_antisymm
    (iSup₂_le fun b _ ↦ by cases b; exact le_sup_right; exact le_sup_left)
    (sup_le (le_iSup₂_of_le true (mem_univ _) le_rfl)
      (le_iSup₂_of_le false (mem_univ _) le_rfl))
  rw [e, Fintype.sum_bool] at h
  apply _root_.disjoint_iff.mpr; apply size_eq_zero.mp
  linarith [size_inf_add_size_sup (f true) (f false)]

lemma pad_disjoint (hu : B.μ ≤ W) (hu' : B'.μ ≤ W) (hd : Disjoint B.band B'.band)
    (hs : B.μ * I.frac t + B'.μ * I.frac t' ≤ W) :
    Disjoint (g.pad t B) (g.pad t' B') := by
  let T b := bif b then t else t'
  let A b := bif b then B else B'
  apply disjoint_of_bool (fun b ↦ g.pad (T b) (A b))
  apply hg.pad_indep univ T A (by rintro (_ | _) _; exact hu'; exact hu)
  · rintro (_|_) _ (_|_) _ ne
    · exact (ne rfl).elim
    · exact hd.symm
    · exact hd
    · exact (ne rfl).elim
  · rw [Fintype.sum_bool]; exact hs

omit [Fintype ι] hg in
lemma size_sup_disjoint {x y : X} (h : Disjoint x y) :
    size (x ⊔ y) = size x + size y := by
  simpa [h.eq_bot] using size_inf_add_size_sup x y

lemma pad_comp (t : Finset I.Color) (hu : B.μ ≤ W) : IsComplemented (g.pad t B) := by
  have h := (mul_le_of_le_one_right B.μ_pos.le (I.frac_le_one t)).trans hu
  obtain he|hlt := h.eq_or_lt
  · have : g.pad t B = ⊤ := by
      apply size_eq_size_top.mp
      rw [hg.pad_size t hu, he, mul_div_cancel₀ _ hg.pos.ne']
    rw [this]; exact ⟨⊥, isCompl_top_bot⟩
  let C := FreqBox.ofLen B.y B.len ((W - B.μ * I.frac t)/B.len)
    B.len_pos B.len_le (div_pos (sub_pos.mpr hlt) B.len_pos)
  have hC : C.μ = W - B.μ * I.frac t := by
    rw [FreqBox.μ, FreqBox.ofLen_len, FreqBox.ofLen_h, div_mul_cancel₀ _ B.len_pos.ne']
  have hu' : C.μ ≤ W := by
    rw [hC]; exact sub_le_self _ (mul_nonneg B.μ_pos.le (I.frac_nonneg _))
  have hd : Disjoint (g.pad t B) (g.pad univ C) :=
    hg.pad_disjoint hu hu' (FreqBox.band_disjoint.mpr (.inl le_rfl))
      (by rw [hC, I.frac_univ, mul_one, add_sub_cancel])
  refine ⟨_,hd,codisjoint_iff.mpr (size_eq_size_top.mp ?_)⟩
  rw [size_sup_disjoint hd, hg.pad_size _ hu, hg.pad_size _ hu', ← add_mul, hC,
    I.frac_univ, mul_one, add_sub_cancel, mul_div_cancel₀ _ hg.pos.ne']


lemma jacket_le {y y' : Axis ι → ℝ}
    (ht : t ⊆ t') (hb : B ≤ B') (hu : B'.μ ≤ W)
    (hy : 0 ≤ y) (hle : y ≤ y') (hy' : y' ≤ 1)
    (hp : ∀ c ∈ t, ∀ i : ι, y' i < 1 → P i c = P' i c) :
    g.jacket t B P y ≤ g.jacket t' B' P' y' := by
  rw [jacket]; split
  case isFalse => exact bot_le
  case isTrue h =>
    rw [jacket_of_pos _ _ _ _ (h.trans_le (hle _))]
    exact hg.patch_le ht ⟨hb.1,mul_le_mul hb.2 (hle _) h.le B'.pos.le⟩
      ((FreqBox.μ_mono ((B'.resize_le_self _).mpr
        (mul_le_of_le_one_right B'.pos.le (hy' _)))).trans hu)
      (fun i ↦ hy _) (fun i ↦ hle _) (fun i ↦ hy' _) hp

lemma jacket_one (t : Finset I.Color) (hu : B.μ ≤ W) (P : I.Pattern) :
    g.jacket t B P 1 = g.pad t B := by
  rw [g.jacket_of_one _ _ _ rfl]; exact hg.patch_one t hu P

lemma jacket_le_pad (t : Finset I.Color) (hu : B.μ ≤ W) (P : I.Pattern)
    {y} (hy : Cube y) :
    g.jacket t B P y ≤ g.pad t B := by
  rw [← hg.jacket_one t hu P]
  exact hg.jacket_le (by rfl) le_rfl hu hy.1 hy.2 le_rfl (by simp)


lemma jacket_size (t : Finset I.Color) (hu : B.μ ≤ W) (P : I.Pattern)
    {y} (hy : Cube y) :
    size (g.jacket t B P y) = size (g.pad t B) * ∏ i, y i := by
  rw [prod_axis,jacket]
  split
  case isFalse h =>
    have : y ⊥ = 0 := le_antisymm (not_lt.mp h) (hy.1 _)
    simp [this]
  case isTrue h =>
    let A := B.resize (B.h * y ⊥) (mul_pos B.pos h)
    have hu' : A.μ ≤ W :=
      (FreqBox.μ_mono ((B.resize_le_self _).mpr
        (mul_le_of_le_one_right B.pos.le (hy.2 _)))).trans hu
    have hy' : Cube (fun i : ι ↦ y i) := ⟨fun _ ↦ hy.1 _, fun _ ↦ hy.2 _⟩
    rw [hg.patch_size t hu' P hy', hg.pad_size t hu', hg.pad_size t hu]
    simp only [A, FreqBox.μ, FreqBox.resize_h, FreqBox.resize_len]
    ring

lemma jacket_axis_indep (t : Finset I.Color) (hu : B.μ ≤ W)
    (i : ι) {J : Type} (s : Finset J) (P : J → I.Pattern) (y : J → Axis ι → ℝ)
    (hy : ∀ j ∈ s, Cube (y j))
    (hd : ∀ c ∈ t, Set.InjOn (fun j ↦ P j i c) s)
    (hs : ∑ j ∈ s, y j i ≤ 1) :
    size (⨆ j ∈ s, g.jacket t B (P j) (y j)) = ∑ j ∈ s, size (g.jacket t B (P j) (y j)) := by
  let z j (i' : ι) := if i' = i then y j i' else 1
  have hz j (hj : j ∈ s) (i' : ι) : y j i' ≤ z j i' := by
    unfold z; split; exact le_rfl; exact (hy j hj).2 _
  have hc j (hj : j ∈ s) : Cube (z j) := by
    constructor
    · exact fun i' ↦ ((hy j hj).1 _).trans (hz j hj i')
    · intro i'; unfold z; split; exact (hy j hj).2 _; exact le_rfl
  refine size_indep_smaller (hg.patch_axis_indep t hu i s P z hc
    (fun _ _ _ h ↦ _root_.ite_eq_right h) hd (by simpa [z])) ?_
  intro j hj
  rw [jacket]
  split
  · exact hg.patch_le (by rfl)
      ((B.resize_le_self _).mpr (mul_le_of_le_one_right B.pos.le ((hy j hj).2 _))) hu
      (fun _ ↦ (hy j hj).1 _) (hz j hj) (hc j hj).2 (by simp)
  · exact bot_le

end Layout.Good
end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
