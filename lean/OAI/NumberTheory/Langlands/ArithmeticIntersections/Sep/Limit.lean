module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.CostAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.ArchGram
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Growth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Siegel

/-!
# Convergence and positivity of row cost
-/


@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter
open scoped BigOperators Matrix Classical Topology
set_option autoImplicit false


lemma SizeBD.tendsto_log_card {i} [∀ K, Fintype (i K)] [∀ K, Nonempty (i K)]
    (h : SizeBD i) {l : Filter ℕ+} (hl : l ≤ atTop) :
    Tendsto (fun K ↦ Real.log (Fintype.card (i K)) / K.val) l (𝓝 0) := by
  obtain ⟨g, hg, h⟩ := h.logBound
  refine Tendsto.mono_left (squeeze_zero ?_ ?_ (hg.tendsto rfl)) hl
  · exact fun K ↦ div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) (by positivity)
  · exact fun K ↦ div_le_div_of_nonneg_right
      ((Real.log_le_iff_le_exp (by positivity)).mpr (h K)) (by positivity)


open scoped Ac
namespace Assay

variable {F B : Type} [Field F] [NumberField F] (s : Assay F B)
  {A A' D E : Row s.C} {U : Ultrafilter ℕ+}

omit [NumberField F] in
lemma wide_ev (p : A.Proj D) (K : ℕ+) : Wide (s.ev p.hom K) := by
  obtain ⟨g,h⟩ := p.split
  exact Wide.of_split (s.ev_cancel _ _ h K)

omit [NumberField F] in
lemma card_mul_normalize (A : Row s.C) (K : ℕ+) (x : ℝ) :
    (Fintype.card (s.I A.obj K) * x) / ((s.base A.grade K).val * K.val) =
    A.dim * (x / K.val) := by
  rw [s.card]
  field_simp

lemma costAt_eq_dim (p : A.Proj D) (K : ℕ+) :
    s.costAt p K =
      D.dim * (archGram (s.ev p.hom K) / Fintype.card (s.I D.obj K) / K.val) := by
  rw [costAt, ← card_mul_normalize, mul_div_cancel₀ _ (by positivity)]

lemma costAt_lower (hU : U.toFilter ≤ atTop) (p : A.Proj D) :
    ∃ g : ℕ+ → ℝ, Tendsto g U (𝓝 0) ∧ g ≤ s.costAt p := by
  obtain ⟨d, hd⟩ := (s.bd p.hom).denom
  let C := Real.log d.val + (Real.log 4 + Stretch.logBasis F)
  refine ⟨fun K ↦ -(D.dim * ((C + Real.log (Fintype.card (s.I D.obj K))) / K.val)), ?_, ?_⟩
  · have h := tendsto_const_nhds (x := C) |>.div_atTop (tendsto_pnat.mono_left hU)
    simpa [add_div] using (h.add ((s.size D.obj).tendsto_log_card hU)).const_mul D.dim |>.neg
  intro K
  dsimp only
  rw [← s.card_mul_normalize, ← neg_div, costAt]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have l := archGram_lower ((s.wide_ev p K).smul (Nat.cast_ne_zero.mpr d.pos.ne')) (hd K)
  rw [archGram_smul_natCast (s.wide_ev ..) _ d.pos.ne', Real.log_mul] at l
  · dsimp [C]
    linarith only [l]
  all_goals positivity

lemma costAt_upper (p : A.Proj D) : ∃ C : ℝ, ∀ K, s.costAt p K ≤ C := by
  obtain ⟨f, hf, hf'⟩ := (s.bd p.hom).arch
  obtain ⟨g, hg, hg'⟩ := (s.size A.obj).logBound
  obtain ⟨C,hC⟩ := (hg.fast.add hf).linear
  refine ⟨D.dim * C, fun K ↦ ?_⟩
  have l := archGram_le (s.wide_ev p K) (hf' K)
  apply (div_le_div_of_nonneg_right l (by positivity) : s.costAt p K ≤ _).trans
  rw [s.card_mul_normalize]
  apply mul_le_mul_of_nonneg_left _ D.dim_pos.le
  rw [div_le_iff₀ (by positivity)]
  have hs := (Real.log_le_iff_le_exp (by positivity)).mpr (hg' K)
  exact (add_le_add_left hs _).trans (hC K)

lemma tendsto_cost (hU : U.toFilter ≤ atTop) (p : A.Proj D) :
    Tendsto (s.costAt p) U (𝓝 (s.cost U p)) := by
  obtain ⟨C,hC⟩ := s.costAt_upper p
  obtain ⟨g,hg,h⟩ := s.costAt_lower hU p
  have : ∀ᶠ K in U, s.costAt p K ∈ Set.Icc (-1) C := by
    filter_upwards [hg.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))]
      with K hK using ⟨hK.le.trans (h K), hC K⟩
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map (s.costAt p)) this
  exact tendsto_nhds_limUnder ⟨x,hx⟩

lemma cost_nonneg (hU : U.toFilter ≤ atTop) (p : A.Proj D) :
    0 ≤ s.cost U p :=
  let ⟨_,hg,h⟩ := s.costAt_lower hU p
  le_of_tendsto_of_tendsto' hg (s.tendsto_cost hU p) h

lemma cost_pre_le (hU : U.toFilter ≤ atTop) (p : A.Proj D) (q : A'.Proj D)
    {f : Mor A.obj A'.obj} (hf : s.Small f) (e : p.hom = f ≫ₐ q.hom) :
    s.cost U p ≤ s.cost U q := by
  obtain ⟨x,hx,h⟩ := hf.arch
  have lx := (hx.tendsto rfl).mono_left hU
  have lA := (s.size A.obj).tendsto_log_card hU
  have lA' := (s.size A'.obj).tendsto_log_card hU
  rw [← add_zero (s.cost U q), ← mul_zero D.dim,
    show (0 : ℝ) = 0 + (0 + 0) by norm_num]
  apply le_of_tendsto_of_tendsto' (s.tendsto_cost hU p)
    ((s.tendsto_cost hU q).add ((lA.add (lA'.add lx)).const_mul _))
  intro K
  rw [← add_div, ← add_div, ← s.card_mul_normalize, costAt, costAt, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have w := s.wide_ev p K
  rw [e, s.ev_seq] at w ⊢
  exact archGram_mul_le w (h K)

lemma cost_graph (hU : U.toFilter ≤ atTop) (h : A.Same D)
    (f : Mor A.obj D.obj) (p : h.sum.Proj D) (e : p.hom = bip.desc f (aid _))
    {g : ℕ+ → (F →+* ℂ) → ℝ} {t : ℝ}
    (hb : ∀ᶠ K in U, ∀ σ, 0 ≤ g K σ ∧
      ∀ i j, ‖σ (s.ev f K i j)‖ ≤ Real.exp (g K σ))
    (hl : Tendsto (fun K ↦ (𝔼 σ, g K σ) / K.val) U (𝓝 t)) :
    s.cost U p ≤ A.dim * t := by
  rw [← zero_add t]
  have l := ((s.size D.obj).sum (s.size A.obj)).tendsto_log_card hU
  apply le_of_tendsto_of_tendsto (s.tendsto_cost hU p) ((l.add hl).const_mul A.dim)
  filter_upwards [hb] with K hb
  rw [← add_div, ← s.card_mul_normalize, costAt, h.grade_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have re : (s.ev p.hom K).submatrix (Equiv.refl _) (s.bipI A.obj D.obj K) =
      (s.ev f K).fromCols 1 := by
    ext i (j|j) <;> simp [e, s.ev_desc, s.ev_aid]
  rw [← archGram_reindex _ (Equiv.refl _) (s.bipI A.obj D.obj K), re]
  exact archGram_graph_le _ (fun σ ↦ (hb σ).1) (fun σ ↦ (hb σ).2)

end Assay
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
