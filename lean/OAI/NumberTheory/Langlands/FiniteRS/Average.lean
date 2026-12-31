module

public import OAI.NumberTheory.Langlands.FiniteRS.ChartShell
public import OAI.NumberTheory.Langlands.FiniteRS.Spot

/-! # Averaging the clipped integral at each level -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open _root_.MeasureTheory Filter BZ MGL
open scoped _root_.Topology

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {m d : ℕ} {ψ : AddCharacter K}

private def pre (ψ : AddCharacter K) (W : MGL (m+d) K → ℂ) (s : ℂ)
    (y : Fin m → K) (x : Space K m d) :=
  W (pivot x.2 x.1) * nu (s-1+d/2) x.2 * (ψ (y ⬝ᵥ columnTest x.2 x.1) : ℂ)

omit [IsUltrametricDist K] in
private lemma pre_cont {W : MGL (m+d) K → ℂ} (h : Wave ψ W) (s : ℂ) :
    Continuous (fun p : (Fin m → K) × Space K m d => pre ψ W s p.1 p.2) :=
  ((h.cont.comp (continuous_pivot.comp (continuous_swap.comp continuous_snd))).mul
    ((continuous_nu _).comp continuous_snd.snd)).mul
    ((continuous_subtype_val.comp ψ.continuous).comp (continuous_fst.dotProduct
      (continuous_columnTest.comp (continuous_swap.comp continuous_snd))))

abbrev sheetBase [MeasurableSpace K] [BorelSpace K] (ψ : AddCharacter K)
    (B : Boxes K m) (r : Fin (m+d) → ℕ) (j : ℤ) :=
  (chartBase ψ m d).restrict (sheet (B.cut r) j)


lemma mp_right {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] [Unimodular G] (ν : Measure G) [ν.IsHaarMeasure] (g : G) :
    MeasurePreserving (· * g) ν ν :=
  letI := Unimodular.right (dg := ν)
  measurePreserving_mul_right _ _

private lemma shift [MeasurableSpace K] [BorelSpace K] [Jacobian K]
    {B : Boxes K m} {W : MGL (m+d) K → ℂ} {V : MGL m K → ℂ}
    (hW : Wave ψ W) (hV : Wave ψ V)
    (r) (j) (s : ℂ) {t} (ht : Spot B W t) :
    ∫ x, pre ψ W s (lastRow t) x * V (t*x.2⁻¹) ∂sheetBase ψ B r j =
    ∫ x, chartProbe ψ W V s x ∂sheetBase ψ B r j := by
  let f (x : Space K m d) := (t.val * x.1,x.2*t⁻¹)
  have mp : MeasurePreserving f (chartBase ψ m d) (chartBase ψ m d) := by
    have ml := Jacobian.left (d:=d) t (mat ψ)
    have e : leftFactor d t = 1 := by simp [leftFactor,detNorm_dg,ht.dg0]
    rw [e,one_smul] at ml
    exact ml.prod (mp_right _ _)
  have eq : f ⁻¹' sheet (B.cut r) j = sheet (B.cut r) j := by
    ext x
    simp only [sheet,coreCut,Set.mem_inter_iff, Set.mem_preimage,Set.mem_ofPred_eq,f,
      core_right,ht.stable.cut,level,dg_mul,dg_inv,ht.dg0,neg_zero,add_zero]
  have mq := mp.restrict_preimage (compact_sheet (B.compact_cut r) j).measurableSet
  rw [eq] at mq

  let F (x : Space K m d) := pre ψ W s (eLast m K) x * V x.2⁻¹
  have c : Continuous F :=
    ((pre_cont hW s).comp (continuous_const.prodMk continuous_id)).mul
      (hV.cont.comp continuous_snd.inv)
  have inteq : ∫ x, F (f x) ∂sheetBase ψ B r j = ∫ x, F x ∂sheetBase ψ B r j := by
    rw [← integral_map mq.measurable.aemeasurable c.aestronglyMeasurable, mq.map_eq]
  rw [show chartProbe ψ W V s = F by funext x; unfold F chartProbe pre; ac_rfl, ← inteq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [F,f,pre]
  have ew := pivot_ul (x.2*t⁻¹) x.1 t
  rw [inv_mul_cancel_right] at ew
  have en : nu (s-1+d/2) t⁻¹ = 1 := by simp [nu_dg,dg_inv,ht.dg0]
  rw [ew,ht.fixed,columnTest_ul,inv_mul_cancel_right,Matrix.dotProduct_mulVec,
    map_mul,en,mul_one,mul_inv_rev,inv_inv]
  rfl


variable [MeasurableSpace K] [BorelSpace K] {k : ℕ} {B : Boxes K (k+1)}
  {W : MGL (k+1+d) K → ℂ} {V Z : MGL (k+1) K → ℂ}
  {Φ : (Fin (k+1) → K) → ℂ}

private lemma fold_h (c : Couple ψ V Z) (hW : Wave ψ W) (r) (j) (s : ℂ)
    {t} (hz : ∀ g, Z (g*t) = Z g) :
    ∫ x, pre ψ W s (lastRow t) x * link ψ V Z x.2 ∂sheetBase ψ B r j =
    ∫ h, ∫ x, pre ψ W s (lastRow t) x * (V (ul 1 h * t * x.2⁻¹) * Z (ul 1 h))
      ∂sheetBase ψ B r j ∂dQ ψ := by
  have cf := (pre_cont hW s).comp ((continuous_const (y:=lastRow t)).prodMk continuous_id)
  change Continuous (pre ψ W s (lastRow t)) at cf
  simp only [c.link_fix hz, ← integral_const_mul]
  have : SigmaFinite (dQ (n:=k) ψ) := (dQ_measure ψ).sigmaFinite
  refine integral_integral_swap ?_
  unfold Function.uncurry
  simp only [mul_assoc]
  rw [integrable_prod_iff]
  · refine ⟨Eventually.of_forall fun x => (c.int (t*x.2⁻¹)).const_mul (pre ψ W s (lastRow t) x),?_⟩
    have cn : Continuous (fun g => ∫ h, ‖V (ul 1 h * g) * Z (ul 1 h)‖ ∂dQ ψ) :=
      (c.left.translate_lc.comp (fun R => ∫ h, ‖R (ul 1 h) * Z (ul 1 h)‖ ∂dQ ψ)).continuous
    simp only [norm_mul (pre ψ W s (lastRow t) _) _, integral_const_mul]
    exact (cf.norm.mul (cn.comp ((continuous_const (y:=t)).mul continuous_snd.inv))).continuousOn
      |>.integrableOn_compact (compact_sheet (B.compact_cut r) j)
  · exact ((cf.comp continuous_fst).mul
      ((c.left.cont.comp ((continuous_ul.comp continuous_snd).mul
        ((continuous_const (y:=t)).mul continuous_fst.snd.inv))).mul
        (c.right.cont.comp (continuous_ul.comp continuous_snd)))).aestronglyMeasurable

private lemma point [Jacobian K] (a : Aim ψ B W V Z Φ)
    {y} (hy : Φ y ≠ 0) (r) (j) (s : ℂ) :
    ∫ x, pre ψ W s y x * link ψ V Z x.2 ∂sheetBase ψ B r j =
      (∫ x, chartProbe ψ W V s x ∂sheetBase ψ B r j) * link ψ V Z 1 := by
  obtain ⟨t,_,e⟩ := a.row
  obtain ⟨⟨ey,_⟩,sp,hz⟩ := e y hy
  rw [← ey, fold_h a.couple a.wave _ _ _ hz,Couple.link_one, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  by_cases he : Z (ul 1 h) = 0
  · simp [he]
  obtain ⟨u,h,⟨hs,hv,_⟩,_,rfl⟩ := a.tiny h he
  have v := a.couple.via_unip u h 1
  simp only [mul_one,hv,one_mul] at v
  dsimp only
  rw [v, ← shift a.wave a.couple.left _ _ _ (hs.mul sp),row_ul, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [mul_assoc, a.couple.via_unip]


lemma average [Jacobian K] (a : Aim ψ B W V Z Φ) (r) (j) (s : ℂ) :
    ∫ x, dual W (link ψ V Z) (ψ.fourierVec Φ) s x.swap ∂sheetBase ψ B r j =
      (∫ x, chartProbe ψ W V s x ∂sheetBase ψ B r j) * link ψ V Z 1 := by
  let T := tsupport Φ
  let F y x := Φ y * (pre ψ W s y x * link ψ V Z x.2)
  have hc : IsCompact T := a.bump.compact
  have hi : Integrable (Function.uncurry F) (((vec ψ).restrict T).prod (sheetBase ψ B r j)) := by
    have c : Continuous (Function.uncurry F) :=
      (a.bump.lc.continuous.comp continuous_fst).mul
        ((pre_cont a.wave s).mul (a.couple.link_lc.continuous.comp continuous_snd.snd))
    unfold sheetBase
    rw [Measure.prod_restrict]
    have : IsLocallyFiniteMeasure (chartBase ψ (k+1) d) :=
      Measure.prod.instIsLocallyFiniteMeasure
    have : IsLocallyFiniteMeasure (vec (n:=k+1) ψ) := inferInstance
    exact c.continuousOn.integrableOn_compact (hc.prod (compact_sheet (B.compact_cut r) j))
  have hz : ∀ y ∉ T, Φ y = 0 := fun y hy => by_contra fun h => hy (subset_tsupport _ h)
  refine Eq.trans ?_ ((integral_integral_swap hi).symm.trans ?_)

  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    have hx : ∀ y ∉ T, F y x = 0 := fun y hy => by simp [F,hz y hy]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hx,
      dual,AddCharacter.fourierVec,AddCharacter.fourierVecWith, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [F,pre, Prod.fst_swap, Prod.snd_swap]
    ac_rfl
  · have e : ∫ y in T, Φ y ∂vec ψ = 1 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).trans a.bump.integral
    rw [← one_mul (_ * _), ← e, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [F]
    rw [integral_const_mul]
    by_cases hy : Φ y = 0
    · rw [hy,zero_mul,zero_mul]
    · rw [point a hy]

end OAI.NumberTheory.Langlands.FiniteRS
