module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Real.Sqrt

/-!
# Polarization criterion: pure anti case
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Matrix
open scoped ComplexOrder

variable {ι : Type} [Fintype ι]

/-- Hodge decomposition and polarization positivity in even dimension
after shifting to weight 0. -/
structure PurePol (B : Matrix ι ι ℂ) (F : ℤ → Submodule ℂ (ι → ℂ)) : Prop where
  herm : B.IsHermitian
  anti : Antitone F
  top : ∃ p, F p = ⊤
  bot : ∃ p, F p = ⊥
  decomp (p : ℤ) (x : ι → ℂ) : ∃ y ∈ F p, star (x - y) ∈ F (1 - p)
  orth (p : ℤ) {x y} : x ∈ F (1-p) → y ∈ F p → x ⬝ᵥ (B *ᵥ y) = 0
  pos (p : ℤ) {x} : x ∈ F p → star x ∈ F (-p) → x ≠ 0 →
    0 < (-1 : ℂ) ^ p * (star x ⬝ᵥ (B *ᵥ x))

namespace PurePol

variable {B : Matrix ι ι ℂ} {F : ℤ → Submodule ℂ (ι → ℂ)}

private theorem outside (h : PurePol B F) (S : Submodule ℂ (ι → ℂ)) (hS : S ≠ ⊤) :
    ∃ p x, x ∈ F p ∧ star x ∈ F (-p) ∧ x ∉ S := by
  by_contra! hn
  apply hS
  obtain ⟨a, ha⟩ := h.top
  obtain ⟨b, hb⟩ := h.bot
  suffices hh : ∀ p, F p ≤ S from top_unique (ha ▸ hh a)
  refine fun p ↦ Int.inductionOn' p b (by rw [hb]; exact bot_le) ?_ ?_
  · exact fun k _ ih ↦ le_trans (h.anti (by omega)) ih
  · intro k _ ih x hx
    obtain ⟨y, hy, hxy⟩ := h.decomp k x
    have hr := hn (k-1) _ (Submodule.sub_mem _ hx (h.anti (by omega) hy))
      (by rwa [neg_sub])
    exact sub_add_cancel x y ▸ S.add_mem hr (ih hy)

private theorem switch (h : PurePol B F) (x y) :
    star x ⬝ᵥ (B *ᵥ y) = star (star y ⬝ᵥ (B *ᵥ x)) := by
  rw [Matrix.star_dotProduct, star_mulVec, h.herm.eq, ← dotProduct_mulVec]

theorem vanish (h : PurePol B F) {x y} {p q : ℤ}
    (hx : x ∈ F p) (hx' : star x ∈ F (-p)) (hy : y ∈ F q) (hy' : star y ∈ F (-q))
    (hne : p ≠ q) :
    star x ⬝ᵥ (B *ᵥ y) = 0 := by
  rcases hne.lt_or_gt with hlt|hlt
  · exact h.orth q (h.anti (by omega) hx') hy
  · rw [h.switch, h.orth p (h.anti (by omega) hy') hx, star_zero]

private theorem normalize (h : PurePol B F) {x} {p : ℤ}
    (hx : x ∈ F p) (hx' : star x ∈ F (-p)) (hne : x ≠ 0) :
    ∃ c : ℂ, star (c • x) ⬝ᵥ (B *ᵥ c • x) = (-1 : ℂ) ^ p := by
  let t := (-1 : ℂ) ^ p * (star x ⬝ᵥ (B *ᵥ x))
  have ⟨ht, him⟩ := Complex.pos_iff.mp (h.pos p hx hx' hne)
  have ht' : (t.re : ℂ) = t := Complex.ext rfl him
  change 0 < t.re at ht
  let s : ℂ := Real.sqrt t.re
  have hs : s ≠ 0 := by unfold s; exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  have hsq : s * s = t := by
    calc
      _ = (t.re : ℂ) := by unfold s; exact_mod_cast Real.mul_self_sqrt ht.le
      _ = _ := ht'
  have hsign : (-1 : ℂ) ^ p * (-1 : ℂ) ^ p = 1 := by rw [← mul_zpow]; simp
  have he : star x ⬝ᵥ (B *ᵥ x) = (-1 : ℂ) ^ p * t := by
    unfold t
    rw [← mul_assoc, hsign, one_mul]
  refine ⟨s⁻¹, ?_⟩
  rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, star_inv₀,
    show star s = s by simp [s], he, ←hsq]
  simp only [smul_eq_mul]
  field_simp

private theorem fresh [DecidableEq ι] (h : PurePol B F)
    (s : Finset ι) (w : ι → ℤ) (v : ι → ι → ℂ)
    (hw : ∀ i ∈ s, v i ∈ F (w i) ∧ star (v i) ∈ F (-w i))
    (hv : ∀ i ∈ s, ∀ j ∈ s,
      star (v i) ⬝ᵥ B *ᵥ v j = if i = j then (-1 : ℂ) ^ w i else 0)
    {k : ι} (hk : k ∉ s) :
    ∃ p y, (y ∈ F p ∧ star y ∈ F (-p)) ∧ star y ⬝ᵥ B *ᵥ y = (-1 : ℂ) ^ p ∧
      ∀ i ∈ s, star (v i) ⬝ᵥ B *ᵥ y = 0 := by
  let S := Submodule.span ℂ (Set.range (fun i : s ↦ v i))
  have hS : S ≠ ⊤ := by
    have hr : Module.finrank ℂ S ≤ Fintype.card s :=
      finrank_range_le_card (fun i : s ↦ v i)
    intro he
    rw [he, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hr
    exact not_lt_of_ge hr (Finset.card_lt_card
      ⟨Finset.subset_univ _, fun h' ↦ hk (h' (Finset.mem_univ _))⟩)
  obtain ⟨p, x, hx, hx', hn⟩ := h.outside S hS
  let c (i : ι) := (star (v i) ⬝ᵥ B *ᵥ x) / (-1 : ℂ) ^ w i
  let y := x - ∑ i ∈ s, c i • v i
  have hne : y ≠ 0 := by
    intro he
    apply hn
    rw [sub_eq_zero.mp he]
    exact S.sum_mem fun i hi ↦ S.smul_mem _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  have hcv (i) (hi : i ∈ s) :
      c i • v i ∈ F p ∧ star (c i • v i) ∈ F (-p) := by
    by_cases he : w i = p
    · rw [←he, star_smul]
      exact ⟨Submodule.smul_mem _ _ (hw i hi).1, Submodule.smul_mem _ _ (hw i hi).2⟩
    · simp [c, h.vanish (hw i hi).1 (hw i hi).2 hx hx' he]
  have hy : y ∈ F p := (F p).sub_mem hx ((F p).sum_mem fun i hi ↦ (hcv i hi).1)
  have hy' : star y ∈ F (-p) := by
    rw [show y = _ from rfl, star_sub, star_sum]
    exact Submodule.sub_mem _ hx' (Submodule.sum_mem _ fun i hi ↦ (hcv i hi).2)
  obtain ⟨a, ha⟩ := h.normalize hy hy' hne
  refine ⟨p, a • y, ⟨(F p).smul_mem _ hy, by rw [star_smul]; exact Submodule.smul_mem _ _ hy'⟩, ha, ?_⟩
  intro i hi
  rw [mulVec_smul, dotProduct_smul]
  suffices he : star (v i) ⬝ᵥ B *ᵥ y = 0 by rw [he, smul_zero]
  unfold y
  rw [mulVec_sub, mulVec_sum, dotProduct_sub, dotProduct_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [mulVec_smul, dotProduct_smul, hv i hi i hi, _root_.ite_eq_left rfl, smul_eq_mul]
    unfold c
    rw [div_mul_cancel₀ _ (zpow_ne_zero _ (by simp)), sub_self]
  · intro j hj hji
    rw [mulVec_smul, dotProduct_smul, hv i hi j hj, _root_.ite_eq_right (Ne.symm hji), smul_zero]

private theorem partial_family [DecidableEq ι] (h : PurePol B F) (s : Finset ι) :
    ∃ (w : ι → ℤ) (v : ι → ι → ℂ),
      (∀ i ∈ s, v i ∈ F (w i) ∧ star (v i) ∈ F (-w i)) ∧
      (∀ i ∈ s, ∀ j ∈ s,
        star (v i) ⬝ᵥ B *ᵥ v j = if i = j then (-1 : ℂ) ^ w i else 0) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | @insert k s hk ih =>
    obtain ⟨w, v, hw, hv⟩ := ih
    obtain ⟨p, y, hy, hyy, hvy⟩ := h.fresh s w v hw hv hk
    refine ⟨fun i ↦ if i = k then p else w i,
      fun i ↦ if i = k then y else v i, ?_, ?_⟩
    · intro i hi
      by_cases he : i = k
      · simpa [he] using hy
      · simpa [he] using hw i ((Finset.mem_insert.mp hi).resolve_left he)
    · intro i hi j hj
      by_cases he : i = k
      · by_cases hf : j = k
        · simpa [he, hf] using hyy
        simp only [he, ↓reduceIte, hf, Ne.symm hf]
        rw [h.switch, hvy j ((Finset.mem_insert.mp hj).resolve_left hf), star_zero]
      · have hi' := (Finset.mem_insert.mp hi).resolve_left he
        by_cases hf : j = k
        · simpa [he, hf] using hvy i hi'
        simpa [he, hf] using hv i hi' j ((Finset.mem_insert.mp hj).resolve_left hf)

variable [DecidableEq ι] {w : ι → ℤ} {g : Matrix ι ι ℂ}

structure Signed (B : Matrix ι ι ℂ) (F : ℤ → Submodule ℂ (ι → ℂ))
    (w : ι → ℤ) (g : Matrix ι ι ℂ) : Prop where
  col (i : ι) : g.col i ∈ F (w i)
  bar (i : ι) : star (g.col i) ∈ F (-w i)
  ortho (i j : ι) :
    star (g.col i) ⬝ᵥ B *ᵥ g.col j = if i = j then (-1 : ℂ) ^ w i else 0

theorem signed (h : PurePol B F) : ∃ w g, Signed B F w g := by
  obtain ⟨w, v, hw, hv⟩ := h.partial_family Finset.univ
  exact ⟨w, .of fun i j ↦ v j i, {
    col := fun i ↦ (hw i (Finset.mem_univ i)).1
    bar := fun i ↦ (hw i (Finset.mem_univ i)).2
    ortho := fun i j ↦ hv i (Finset.mem_univ _) j (Finset.mem_univ _) }⟩

theorem Signed.gram (hg : Signed B F w g) :
    gᴴ * B * g = diagonal (fun i ↦ (-1 : ℂ) ^ w i) := by
  ext i j
  rw [mul_assoc, diagonal_apply]
  exact hg.ortho i j

private theorem Signed.units (hg : Signed B F w g) :
    IsUnit g ∧ IsUnit B := by
  have hne : (gᴴ * B * g).det ≠ 0 := by
    rw [hg.gram, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (by simp)
  simp only [det_mul, mul_ne_zero_iff] at hne
  simpa only [isUnit_iff_isUnit_det, isUnit_iff_ne_zero] using And.intro hne.2 hne.1.2

theorem Signed.unit (hg : Signed B F w g) : IsUnit g := hg.units.1

theorem Signed.permute (hg : Signed B F w g) (σ : Equiv.Perm ι) :
    ∃ g', Signed B F (w ∘ σ) g' := by
  exact ⟨g.submatrix id σ, {
    col := fun i ↦ hg.col (σ i)
    bar := fun i ↦ hg.bar (σ i)
    ortho := fun i j ↦ by
      have := hg.ortho (σ i) (σ j)
      simpa only [EmbeddingLike.apply_eq_iff_eq] using! this }⟩

private theorem perm_det {A : Matrix ι ι ℂ} (hu : IsUnit A) :
    ∃ σ : Equiv.Perm ι, ∀ i, A (σ i) i ≠ 0 := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_apply'] at hu
  obtain ⟨σ, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  exact ⟨σ, fun i ↦ Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2 i (Finset.mem_univ _)⟩

theorem sum_zero (h : PurePol B F) (hg : Signed B F w g) : ∑ i, w i = 0 := by
  obtain ⟨σ, hσ⟩ := perm_det (((isUnit_transpose g).mpr hg.unit).mul (hg.units.2.mul hg.unit))
  have he (i) : -w (σ i) = w i := by
    by_contra hne
    apply hσ i
    have := h.vanish (hg.bar (σ i)) (by rw [star_star, neg_neg]; exact hg.col _) (hg.col i) (hg.bar i) hne
    rw [star_star] at this
    exact this
  have : -(∑ i, w i) = ∑ i, w i := by
    conv_lhs => rw [← Equiv.sum_comp σ w, ← Finset.sum_neg_distrib]
    simp_rw [he]
  omega

private theorem perm_of (h : PurePol B F) (hs : ∑ i, w i = 0)
    {a : Matrix ι ι ℂ} (ha : IsUnit a) (hw : ∀ i, a.col i ∈ F (w i)) :
    ∀ {u g}, Signed B F u g → ∃ σ : Equiv.Perm ι, w = u ∘ σ := by
  intro u g hg
  obtain ⟨σ, hσ⟩ := perm_det (((isUnit_conjTranspose g).mpr hg.unit).mul (hg.units.2.mul ha))
  have he (i) : w i ≤ u (σ i) := by
    by_contra! hlt
    exact hσ i (h.orth _ (h.anti (by omega) (hg.bar (σ i))) (hw i))
  have : w = u ∘ σ := funext fun i ↦
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦ he i).mp
      (by rw [hs, Equiv.sum_comp σ u, h.sum_zero hg]) i (Finset.mem_univ i)
  exact ⟨σ, this⟩

/-- Transfer weights via a partially adapted unit matrix for one set
of signed weights. -/
theorem signed_iff_of (h : PurePol B F) {F'} (h' : PurePol B F') (hg : Signed B F w g)
    {a : Matrix ι ι ℂ} (ha : IsUnit a) (hw : ∀ i, a.col i ∈ F' (w i))
    (u : ι → ℤ) :
    (∃ G, Signed B F u G) ↔ ∃ G, Signed B F' u G := by
  obtain ⟨v, G', hG'⟩ := h'.signed
  obtain ⟨σ, he⟩ := h'.perm_of (h.sum_zero hg) ha hw hG'
  obtain ⟨g', hg'⟩ : ∃ g', Signed B F' w g' := he ▸ hG'.permute σ
  constructor
  · rintro ⟨G, hG⟩
    obtain ⟨τ, he'⟩ := h.perm_of (h.sum_zero hG) hG.unit hG.col hg
    exact he' ▸ hg'.permute τ
  · rintro ⟨G, hG⟩
    obtain ⟨τ, he'⟩ := h'.perm_of (h'.sum_zero hG) hG.unit hG.col hg'
    exact he' ▸ hg.permute τ

theorem coeff_zero (h : PurePol B F) (hg : Signed B F w g) {p : ℤ} (v)
    (hx : ∀ y ∈ F (1-p), y ⬝ᵥ B *ᵥ g *ᵥ v = 0)
    (i) (hi : w i < p) : v i = 0 := by
  have : (gᴴ *ᵥ B *ᵥ g *ᵥ v) i = 0 :=
    hx _ (h.anti (by omega) (hg.bar i))
  rw [mulVec_mulVec, mulVec_mulVec, hg.gram, mulVec_diagonal] at this
  exact (mul_eq_zero.mp this).resolve_left (zpow_ne_zero _ (by simp))

theorem mem_of_orth (h : PurePol B F) {p : ℤ} {x}
    (hx : ∀ y ∈ F (1-p), y ⬝ᵥ B *ᵥ x = 0) : x ∈ F p := by
  obtain ⟨w, g, hg⟩ := h.signed
  obtain ⟨v, rfl⟩ : ∃ v, g *ᵥ v = x := by
    obtain ⟨g, rfl⟩ := hg.unit
    exact ⟨(g⁻¹ : (Matrix ι ι ℂ)ˣ) *ᵥ x, by simp⟩
  have hv := h.coeff_zero hg v hx
  rw [mulVec_eq_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hi : w i < p
  · simp [hv i hi]
  · rw [op_smul_eq_smul]
    exact Submodule.smul_mem _ _ (h.anti (not_lt.mp hi) (hg.col i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.PurePol
