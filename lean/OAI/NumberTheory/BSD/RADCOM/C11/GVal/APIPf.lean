module

public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.API
import OAI.NumberTheory.BSD.RADCOM.C11.GVal.WordLemmas
import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnLemmas
import OAI.NumberTheory.BSD.RADCOM.C11.World.Letter
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict

/-!
# CoupledPlane.API

We derive claims about letters by unary words.
To get the degree shift formula on particular cuts, we use event ranks to
identify a density and so reduce to moments.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR MeasureTheory

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete] {W : C.Ob}

namespace Label

variable {α Λ : Type} [MeasurableSpace α] [MeasurableSpace Λ] [DiscreteMeasurableSpace Λ]

open Set Filter in
private lemma integral_density [Countable Λ] {f : α → Λ} (hf : Measurable f)
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {n : Λ → ℝ}
    (h : ∀ t E, MeasurableSet E → E ⊆ f ⁻¹' {t} → ν.real E = n t * μ.real E)
    (g : α → ℝ) :
    ∫ x, g x ∂ν = ∫ x, g x * n (f x) ∂μ := by
  let F t := f ⁻¹' {t}
  have hF t : MeasurableSet (F t) := hf .of_discrete
  have ha : ∀ᵐ x ∂μ, ∀ t, f x = t → 0 ≤ n t := by
    refine ae_all_iff.mpr fun t => ?_
    by_cases ht : μ (F t) = 0
    · have hae : ∀ᵐ x ∂μ, f x ≠ t := ae_iff.mpr (by simp only [ne_eq, not_not]; exact ht)
      exact hae.mono fun _ hx e => (hx e).elim
    have hb : 0 < μ.real (F t) := ENNReal.toReal_pos ht (by finiteness)
    have hn : 0 ≤ n t := by
      apply nonneg_of_mul_nonneg_left _ hb
      rw [← h t _ (hF t) (subset_refl _)]
      exact measureReal_nonneg
    exact Eventually.of_forall fun _ _ => hn
  let d x := ENNReal.ofReal (n (f x))
  have hd : Measurable d := (measurable_of_countable (fun t => ENNReal.ofReal (n t))).comp hf
  have he : ν = μ.withDensity d := by
    have pieces (m : Measure α) : m = Measure.sum fun t => m.restrict (F t) := by
      have eq : ⋃ t, F t = univ := by ext; simp [F]
      rw [← Measure.restrict_iUnion _ hF, eq, Measure.restrict_univ]
      intro i j hij
      exact disjoint_left.mpr fun {x} (hx : f x = i) hy => hij (hx.symm.trans hy)
    rw [pieces ν, pieces (μ.withDensity d)]
    refine congrArg _ (funext fun t => ?_)
    ext E hE
    have hc : EqOn d (fun _ => ENNReal.ofReal (n t)) (E ∩ F t) := by
      rintro x ⟨-,hx : f x = t⟩
      simp [d,hx]
    rw [Measure.restrict_apply hE, Measure.restrict_apply hE, withDensity_apply _ (hE.inter (hF t)),
      setLIntegral_congr_fun (hE.inter (hF t)) hc, setLIntegral_const,
      ← ofReal_measureReal (μ := ν), h t _ (hE.inter (hF t)) inter_subset_right,
      ENNReal.ofReal_mul' measureReal_nonneg, ofReal_measureReal]
  rw [he, integral_withDensity_eq_integral_toReal_smul hd
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ha.mono fun x hx => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm (d x).toReal, show (d x).toReal = _ from ENNReal.toReal_ofReal (hx _ rfl)]

variable [Nonempty α]

private lemma shifted_rank {L : Label W.End α} {A : W.Col}
    {D D' : Deg C.Cut ℝ} {g : α → ℝ}
    (h : (L.column A).Shifted D D' g)
    [Countable Λ] {f : α → Λ} (hf : Measurable f)
    {X} (hx : D'.Reg X) (n : Λ → ℤ)
    (hr : L.EventRanks A (L.selOf f hf) X n) :
    D'.deg X = D.deg X + ∫ y, g y * n (f y) ∂L.law := by
  have hx' := (h.iff _).mpr hx
  have hs := h.stable hx'
  rw [h.eq hx']
  refine congrArg _ (integral_density hf (n := fun t => n t) (fun t E hE he => ?_) g)
  rw [law_sub_real hs hE, ← hs.map_proj, hr t E _, L.len_cut, L.len_proj hE]
  change L.event E * L.event (f ⁻¹' {t}) = _
  rw [← L.event_inter hE (hf .of_discrete), Set.inter_eq_self_of_subset_left he]

omit [C.Ab] in
private lemma column_rebase {L : Label W.End α} {V : C.Ob} {M : Label V.End α}
    (h : L.Same M) (A : W.Col) : M.column (A.rebase h.obj) = L.column A := by
  cases h using Same.recRefl
  rfl

private lemma shifted_map {L : Label W.End α}
    {β : Type} [MeasurableSpace β] [Nonempty β]
    {f : α → β} (hf : Measurable f) {g : β → ℝ} (hg : Measurable g)
    {D D' : Deg C.Cut ℝ} (h : L.Shifted D D' (g ∘ f)) :
    (L.map f).Shifted D D' g where
  measurable := hg
  integrable := by
    rw [law_map L hf]
    exact (integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable).mpr h.integrable
  iff := h.iff
  stable hx := (h.stable hx).map f
  eq hx := by
    rw [h.eq hx, ← map_sub (h.stable hx) hf, law_map _ hf,
      integral_map hf.aemeasurable hg.aestronglyMeasurable]
    rfl

end Label

namespace C11.CoupledPlane
open Word

variable [C.Tensor] [C.Rectangle] [C.ProductLength] {β : Beta} {S : Finset TBin}
variable {L : Label W.End GVal} {cen unc : Plane β W}

private lemma integral_letter (h : CoupledPlane S cen unc L) (p : PProbe) :
    L.Integral (cen.words.letter p) W.oneCol := by
  suffices ∀ E, MeasurableSet E →
      (cen.words.letter p).Integral W.oneCol W.oneCol (L.proj E) by
    intro E
    by_cases hE : MeasurableSet E
    · exact this _ hE
    · rw [L.proj_nonmeas hE, ← L.proj_empty]; exact this _ .empty
  intro E hE
  have := h.integral (fun _ : Unit => p.q) (fun i => p.x i.2) (Set.univ.pi fun _ => E)
  rw [L.proj_power (fun _ => hE), Finset.ten_univ_unique _ ()] at this
  exact (Chart.rebase_integral_iff W.word_unary _).mpr this

open scoped Matrix.Norms.Frobenius in
private lemma shifted_letter (h : CoupledPlane S cen unc L) (p : PProbe) (A : W.Col) :
    (L.column A).Shifted ((cen.words.letter p).D A) ((unc.words.letter p).D A)
      (fun y => quadM y.g p.x) := by
  let f := unaryLabel GVal
  have hf : Measurable f := measurable_unaryLabel GVal
  have hi : Measurable f.symm := measurable_unaryLabel_symm GVal
  have he : (L.power Unit).column A.asWord = (L.column A).map f.symm := by
    rw [L.map_column _ hi]
    exact Label.column_rebase L.power_unary.symm _
  have he' : ((L.power Unit).column A.asWord).map f = L.column A := by
    rw [he]
    change ((L.column A).map f.symm).map f = L.column A
    rw [Label.map_map _ hf hi, show f ∘ f.symm = id from funext f.apply_symm_apply, Label.map_id]
  have e : (fun y => quadM y.g p.x) ∘ f =
      fun y => quadM (GVal.wordG y) (fun i => p.x i.2) := by
    ext y
    simp [GVal.wordG, quadM_blocks, f, unaryLabel_apply]
  rw [← he']
  apply Label.shifted_map hf
  · exact (quadL p.x).toContinuousLinearMap.continuous.measurable.comp measurable_fst
  rw [e]
  exact h.shifted (fun _ => p.q) _ _

public theorem api : API where
  sel_moment h := h.sel_entry
  wordSel_moment h := h.wordSel_entry
  sel_unary _ _ t := by
    rw [Label.wordSel_unary]
    simp
  sel_rename _ _ := Label.wordSel_wordRename_inv _ _
  sel_split _ _ := Label.wordSel_wordSplit_inv _ _
  letter_integral := integral_letter
  letter_shifted := shifted_letter
  letter_columnShift h hc hu p :=
    ⟨hc.law_letter p, hu.law_letter p, hc.columns_letter p, hu.columns_letter p,
      integral_letter h p, shifted_letter h p⟩
  degree_shift := by
    intro C _ _ _ _ _ _ W S L β cen unc h _ I _ _ _ w d q x A X hx hr
    refine (Label.shifted_rank (h.shifted q x A) (GVal.bins_measurable S)
      hx (fun t => d + quadM (wordBin t) w) hr).trans ?_
    rw [L.law_power, h.grade.mean_wordBin_mixed]
  letter_degree_shift := by
    intro C _ _ _ _ _ _ W S L β cen unc h _ w d p A X hx hr
    refine (Label.shifted_rank (shifted_letter h p A) (GVal.bin_measurable S)
      hx (fun t => d + quadM t.val w) hr).trans ?_
    rw [h.grade.mean_bin_mixed]

end C11.CoupledPlane
end OAI.NumberTheory.BSD.RADCOM
