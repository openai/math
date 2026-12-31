module

public import OAI.NumberTheory.Langlands.FiniteRS.ChartEval
public import OAI.NumberTheory.Langlands.FiniteRS.ShellSeries
public import OAI.NumberTheory.Langlands.FiniteRS.ConeBounds

/-! # Simultaneous stabilization on pivot shells -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open _root_.MeasureTheory Filter BZ MGL
open scoped _root_.Topology

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {m d : ℕ} {ψ : AddCharacter K}

def level (x : Space K m d) : ℤ := -dg x.2

lemma lc_level : IsLocallyConstant (level (K:=K) (m:=m) (d:=d)) :=
  (lc_dg.comp_continuous continuous_snd).comp Neg.neg

def sheet (C : Set (Mat K m (m+d))) (j : ℤ) : Set (Space K m d) :=
  coreCut C ∩ {x | level x = j}

private lemma level_height :
    ∃ H : Mat K m (m+d) → ℝ, Continuous H ∧
      (∀ x : Space K m d, H (core x.2 x.1) = (resCard K : ℝ) ^ (-level x)) ∧
      ∀ y, H y ≠ 0 → ∃ x : Space K m d, core x.2 x.1 = y := by
  let e := hcatHomeo (Nat.add_comm d m) (Fin m) K
  let H (y) := (modulus K (-(e.symm y).2).det : ℝ)
  refine ⟨H,NNReal.continuous_coe.comp ((continuous_modulus K).comp
    e.symm.continuous.snd.neg.matrix_det), ?_, ?_⟩

  · intro x
    change (modulus K (-(e.symm (e (x.1,-(x.2⁻¹).val))).2).det : ℝ) = _
    rw [e.symm_apply_apply]
    dsimp only
    rw [neg_neg,level, ← dg_inv, ← detNorm_dg]
    rfl
  · refine e.surjective.forall.mpr ?_
    rintro ⟨A,B⟩ h
    have hn : (-B).det ≠ 0 := by
      intro hn
      exact h (by simp [H,hn])
    obtain ⟨g,hg⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
    refine ⟨⟨A,g⁻¹⟩,?_⟩
    change e (A,-(g⁻¹⁻¹).val) = _
    rw [inv_inv,hg,neg_neg]


lemma compact_sheet {C : Set (Mat K m (m+d))} (hc : IsCompact C) (j : ℤ) :
    IsCompact (sheet C j) := by
  have emb : Topology.IsEmbedding (fun x : Space K m d => core x.2 x.1) :=
    (hcatHomeo (Nat.add_comm d m) _ _).isEmbedding.comp
      (Topology.IsEmbedding.id.prodMap ((Homeomorph.neg _).isEmbedding.comp
        (isOpenEmbedding_matrix_val.isEmbedding.comp (Homeomorph.inv _).isEmbedding)))
  obtain ⟨H,hH,e,s⟩ := level_height (K:=K) (m:=m) (d:=d)
  have eq : (fun x : Space K m d => core x.2 x.1) '' sheet C j =
      C ∩ {y | H y = (resCard K : ℝ) ^ (-j)} := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,hx' : level x = j⟩,rfl⟩
      exact ⟨hx,(e x).trans (by rw [hx'])⟩
    · rintro ⟨hy,ey : H y = _⟩
      obtain ⟨x,rfl⟩ := s y (ey ▸ zpow_ne_zero _ (q_pos K).ne')
      exact ⟨x,⟨hy, neg_injective ((zpow_right_strictMono₀ (q_gt K)).injective
        ((e x).symm.trans ey))⟩,rfl⟩
  rw [emb.isCompact_iff, eq]
  exact hc.inter_right (isClosed_eq hH continuous_const)


lemma sheet_bot {C : Set (Mat K m (m+d))} (hc : IsCompact C) :
    ∀ᶠ j in atBot, sheet C j = ∅ := by
  obtain ⟨H,hH,e,_⟩ := level_height (K:=K) (m:=m) (d:=d)
  obtain ⟨b,hb⟩ := (hc.image hH).bddAbove
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt b (q_gt K)
  filter_upwards [eventually_le_atBot (-(n : ℤ))] with j hj
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro x ⟨hx,ex : level x = j⟩
  apply hn.not_ge
  rw [← zpow_natCast]
  exact ((zpow_right_strictMono₀ (q_gt K)).monotone (by omega)).trans
    ((e x).ge.trans (hb ⟨_,hx,rfl⟩))

variable [MeasurableSpace K] [BorelSpace K]

lemma measurable_level : Measurable (level (K:=K) (m:=m) (d:=d)) := lc_level.continuous.measurable

lemma shell_sheet {C : Set (Mat K m (m+d))} (hc : IsCompact C)
    (ψ : AddCharacter K) (W V) (s : ℂ) (j : ℤ) :
    shell (chartBase ψ m d) level (clippedProbe ψ W V s C) j =
      ∫ x in sheet C j, chartProbe ψ W V s x ∂chartBase ψ m d := by
  have hm : MeasurableSet (coreCut C) :=
    hc.measurableSet.preimage (continuous_core.comp continuous_swap).measurable
  rw [shell,clippedProbe,integral_indicator hm,Measure.restrict_restrict hm,sheet]


lemma stable_shell [CrossingInput]
    {n} (h : m+d+m=n) {π : SmRep (MGL (m+d) K)} {σ : SmRep (MGL m K)}
    (hm : 0 < m) (hp : Generic ψ π) (hs : Generic ψ σ)
    {W V} (hW : W ∈ Whittaker ψ π) (hV : V ∈ Whittaker ψ σ) :
    ∀ᶠ s in goodLeft, ∀ c, Crossing h ψ (positive π s) (negative σ s) c →
      ∃ B : Boxes K m, B.Regular ∧ ∃ a, HasSum a (c * (W 1 * V (-1))) ∧
        ∀ j : ℤ, ∀ᶠ r in spread (m+d),
          ∫ x in sheet (B.cut r) j, chartProbe ψ W V s x ∂chartBase ψ m d = a j := by
  obtain ⟨s₀,c₀,h₀⟩ := ((eventually_crossing h hp hs).filter_mono good_left).exists
  let μ := chartBase ψ m d
  let F := clippedProbe ψ W V
  let I : Set (Set (Mat K m (m+d))) :=
    {C | (IsCompact C ∧ IsOpen C) ∧ Integrable (F s₀ C) μ}
  let : Countable I := ((countable_cuts _).mono (Set.sep_subset ..) : I.Countable).to_subtype
  let Z (s : ℂ) := Q (resCard K) (s₀ - s)
  have t : Tendsto Z goodLeft cocountable := by
    have ne : -(Real.log (resCard K) : ℂ) ≠ 0 :=
      neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.log_pos (q_gt K)).ne')

    have te : Tendsto Complex.exp cocountable cocountable :=
      fun _ h => mem_cocountable.mpr (Complex.countable_preimage_exp.mpr (mem_cocountable.mp h))
    have inj : Function.Injective (fun s => -(Real.log (resCard K) : ℂ) * (s₀-s)) :=
      fun _ _ e => sub_right_inj.mp (mul_left_cancel₀ ne e)
    exact te.comp ((cocount_tend inj).mono_left good_cocount)
  have b : ∀ᶠ s in goodLeft, Z s ≠ 0 ∧ ‖Z s‖ < 1 := by
    filter_upwards [(eventually_left s₀.re).filter_mono good_left] with s hs
    unfold Z
    rw [norm_Q,Complex.sub_re]
    exact ⟨Q_ne_zero _ _, Real.rpow_lt_one_of_one_lt_of_neg (q_gt K) (by linarith)⟩
  have e (s) (i : I) (x) : F s i.val x = F s₀ i.val x * Z s ^ level x := by
    unfold F clippedProbe
    by_cases hx : x ∈ coreCut i.val
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,chartProbe,chartProbe]
      unfold Z
      rw [level,zpow_neg, ← nu_dg, ← nu_neg,mul_assoc (_ * _ * _), ← nu_add]
      rw [show s₀-1+d/2 + -(s₀-s) = s-1+d/2 by ring]
    · simp [hx]
  have bd (i : I) : ∀ᶠ j in atBot, shell μ level (F s₀ i.val) j = 0 := by
    filter_upwards [sheet_bot i.property.1.1] with j hj
    rw [shell_sheet i.property.1.1,hj,setIntegral_empty]

  filter_upwards [simultaneous_shell measurable_level (fun s (i : I) => F s i.val) s₀ Z t b e
    (fun i => i.property.2) bd] with s hz c hc
  obtain ⟨hi,hc'⟩ := chart_formula h hm hp hs hW hV hc.conv
  obtain ⟨B,hB,hc'⟩ := hc' c hc
  have big : ∀ᶠ r in spread (m+d), B.cut r ∈ I ∧ Integrable (F s (B.cut r)) μ ∧
      ∫ x, F s (B.cut r) x ∂μ = c * (W 1 * V (-1)) := by
    filter_upwards [(chart_formula h hm hp hs hW hV h₀.conv).1 B,hi B,hc'] with r h₁ h₂ h₃
    exact ⟨⟨⟨B.compact_cut r,B.open_cut r⟩,h₁⟩,h₂,h₃⟩
  obtain ⟨r,hr,hir,er⟩ := big.exists
  refine ⟨B,hB,shell μ level (F s (B.cut r)), er ▸ shell_sum measurable_level hir,fun j => ?_⟩
  filter_upwards [big] with r' hr'
  rw [← shell_sheet (B.compact_cut _)]
  exact congrFun (hz ⟨_,hr'.1⟩ ⟨_,hr⟩ hr'.2.1 hir (hr'.2.2.trans er.symm)) j

end OAI.NumberTheory.Langlands.FiniteRS
