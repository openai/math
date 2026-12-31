module

public import OAI.NumberTheory.Langlands.FiniteRS.Entries
public import OAI.NumberTheory.Langlands.FiniteRS.SB
import OAI.NumberTheory.Langlands.MGL.Frame
import OAI.NumberTheory.Langlands.MGL.LastRowTop
import OAI.NumberTheory.Langlands.MaxK

/-! # Local row formula in plus convention (quotient measures from additive entries) -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS

open MeasureTheory.Langlands
open _root_.MeasureTheory Filter MGL
open scoped Topology NNReal ENNReal

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [MeasurableSpace K] [BorelSpace K]
  {n : ℕ} [IsUltrametricDist K]

/-- A local choice of row section near the standard last row. -/
structure LocalRow (t : (Fin n → K) → MGL n K) : Prop where
  meas : Measurable t
  tends : Tendsto t (𝓝 (eLast n K)) (𝓝 1)
  row : ∀ᶠ y in 𝓝 (eLast n K), lastRow (t y) = y

omit [IsUltrametricDist K] in
lemma exists_localRow : ∃ t : (Fin n → K) → MGL n K, LocalRow t := by
  classical
  obtain ⟨S,o,h,g,e,c,r⟩ := exists_local_section_lastRow (1 : MGL n K)
  rw [lastRow_one] at h e
  let t := S.piecewise g (fun _ => 1)
  have agree : Set.EqOn t g S := Set.piecewise_eqOn ..
  refine ⟨t, ?_, ?_, ?_⟩
  · exact ContinuousOn.measurable_piecewise c continuous_const.continuousOn o.measurableSet
  · rw [← e, ← agree h]
    exact (c.congr agree).continuousAt (o.mem_nhds h)
  · exact (o.eventually_mem h).mono fun y hy => (congrArg _ (agree hy)).trans (r y hy)

def RowOK (t : (Fin n → K) → MGL n K) (y) :=
  lastRow (t y) = y ∧ detNorm (t y) = 1

omit [BorelSpace K] in
lemma LocalRow.ok {t : (Fin n → K) → MGL n K} (h : LocalRow t) :
    ∀ᶠ y in 𝓝 (eLast n K), RowOK t y := by
  filter_upwards [h.row, h.tends.eventually ((isOpen_maxK n K).eventually_mem
    (Subgroup.one_mem _))] with y hy hK
  exact ⟨hy, detNorm_of_mem_maxK hK⟩

variable [Jacobian K] (ψ : AddCharacter K)

omit [IsUltrametricDist K] in
private lemma slice {F : Matrix (Fin (n+1)) (Fin (n+1)) K → ℝ≥0∞}
    (hF : Measurable F)
    (g : MGL (n+1) K) (hg : detNorm g = 1) :
    ∫⁻ A, F (addRow A (lastRow g)) ∂mat ψ =
    ∫⁻ h, ∫⁻ x, F (frame h x * g).val ∂vec ψ ∂plus (dG ψ) := by
  have mp : MeasurePreserving (· * g.val) (mat (a:=n) ψ) (mat ψ) := by
    simpa [leftFactor, hg] using (@Jacobian.right K _ inferInstance _ _ _ _
      g (mat (a:=n) ψ) _)
  let G (A : Matrix (Fin n) _ K) := F (addRow A (lastRow g))
  have m : Measurable G := hF.comp
    ((measurePreserving_addRow ψ.haar).measurable.comp (measurable_id.prodMk measurable_const))
  rw [← mp.lintegral_comp m]
  refine ((measurePreserving_addCol ψ.haar).lintegral_comp (m.comp mp.measurable)).symm.trans ?_
  have eq A : G (A * g.val) = F (addRow A (eLast _ K) * g.val) := by
    refine congrArg F ?_
    ext i j
    cases i using Fin.lastCases with
    | last =>
      rw [addRow_last, Matrix.mul_apply]
      simp only [addRow_last]
      rfl
    | cast =>
      rw [addRow_castSucc, Matrix.mul_apply, Matrix.mul_apply]
      simp only [addRow_castSucc]
  refine (lintegral_prod _ (((m.comp mp.measurable).comp (measurePreserving_addCol ψ.haar).measurable)
      |>.aemeasurable)).trans ?_
  simp only [Function.comp_apply, eq]
  rw [lintegral_entries ψ]
  simp only [Units.val_mul, frame_rows]

variable {t : (Fin (n+1) → K) → MGL (n+1) K} {S : Set (Fin (n+1) → K)}

omit [IsUltrametricDist K] in
private lemma row_raw (hs : MeasurableSet S) (hr : ∀ y ∈ S, RowOK t y)
    {f : MGL (n+1) K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g in lastRow ⁻¹' S, f g ∂plus (dG ψ) =
    ∫⁻ y in S, ∫⁻ h, ∫⁻ x, f (frame h x * t y) ∂vec ψ ∂plus (dG ψ) ∂vec ψ := by
  let F := Function.extend Units.val f (fun _ => 0)
  have mF : Measurable F := measurableEmbedding_matrix_val.measurable_extend hf measurable_const
  have eF g : F (Units.val g) = f g := measurableEmbedding_matrix_val.injective.extend_apply _ _ _
  let T := (fun A : Matrix (Fin (n+1)) (Fin (n+1)) K => A (Fin.last n)) ⁻¹' S
  have mt : MeasurableSet T := hs.preimage (measurable_pi_apply _)
  have e g : T.indicator F (Units.val g) = (lastRow ⁻¹' S).indicator f g := by
    have eq : g.val (Fin.last n) = lastRow g := funext fun _ => (lastRow_apply ..).symm
    have iff : g.val ∈ T ↔ g ∈ lastRow ⁻¹' S := by
      change g.val (Fin.last n) ∈ S ↔ lastRow g ∈ S; rw [eq]
    by_cases h : g.val ∈ T
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (iff.mp h), eF]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (iff.not.mp h)]
  have mp := measurePreserving_addRow (n:=n) (ι:=Fin (n+1)) ψ.haar
  rw [← lintegral_indicator (hs.preimage continuous_lastRow.measurable),
    ← lintegral_indicator hs]
  simp_rw [← e]
  rw [← lintegral_entries ψ _, ← mp.lintegral_comp (mF.indicator mt)]
  refine (lintegral_prod_symm _ (((mF.indicator mt).comp mp.measurable).aemeasurable)).trans ?_
  refine lintegral_congr fun y => ?_
  dsimp only [Function.comp_apply]
  by_cases hy : y ∈ S
  · have sl := slice ψ mF (t y) (hr y hy).2
    rw [(hr y hy).1] at sl
    simpa only [Set.indicator_of_mem hy, Function.comp_apply, T, Set.indicator,
      Set.mem_preimage, addRow_last, hy, ↓reduceIte, eF] using sl
  · simp [T, Set.indicator, addRow_last, hy]

omit [IsUltrametricDist K] [Jacobian K] in
private lemma row_quot (hs : MeasurableSet S) :
    IsQHaar (unip (n+1) K).subtype (dN ψ) ((plus (dG ψ)).restrict (lastRow ⁻¹' S))
      ((plus (dQ ψ)).restrict (lastRow ⁻¹' S)) := by
  have m := hs.preimage continuous_lastRow.measurable
  constructor
  intro f hf
  rw [← lintegral_indicator m, (plus_isQ ψ).lintegral (hf.indicator m),
    ← lintegral_indicator m]
  refine lintegral_congr fun g => ?_
  have iff (u : unip (n+1) K) : u.val*g ∈ lastRow ⁻¹' S ↔ g ∈ lastRow ⁻¹' S := by
    rw [Set.mem_preimage, Set.mem_preimage, lastRow_mul_of_mem_unip u.prop]
  by_cases h : g ∈ lastRow ⁻¹' S
  · rw [Set.indicator_of_mem h]
    exact lintegral_congr fun u => Set.indicator_of_mem ((iff u).mpr h) f
  · rw [Set.indicator_of_notMem h]
    exact (lintegral_congr (fun u => Set.indicator_of_notMem ((iff u).not.mpr h) f)).trans
      lintegral_zero

omit [IsUltrametricDist K] [Jacobian K] in
private lemma row_aux (g : MGL (n+1) K) {f : MGL (n+1) K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ h, ∫⁻ x, f (frame h x * g) ∂vec ψ ∂plus (dG ψ) =
    ∫⁻ h, ∫⁻ u, f (u.val * (embedUL (Nat.le_succ n) h * g)) ∂dN ψ ∂plus (dQ ψ) := by
  have hm : Measurable (fun h => ∫⁻ x, f (frame h x * g) ∂vec ψ) := by
    refine Measurable.lintegral_prod_right ?_
    exact hf.comp (((continuous_column.comp continuous_snd).mul
      ((continuous_embedUL _).comp continuous_fst)).measurable.mul_const _)
  rw [(plus_isQ ψ).lintegral hm]
  refine lintegral_congr fun h => ?_
  have mp := measurePreserving_uframe (n:=n) ψ.haar
  have fm : Measurable (fun u : unip (n+1) K =>
      f (u.val * (embedUL (Nat.le_succ n) h * g))) :=
    hf.comp (measurable_subtype_coe.mul_const _)
  refine Eq.trans ?_ (mp.lintegral_comp fm)
  refine Eq.trans ?_ (lintegral_prod _ ((fm.comp mp.measurable).aemeasurable)).symm
  refine lintegral_congr fun u => lintegral_congr fun x => ?_
  change f (frame (u.val*h) x * g) = f (frame u.val x * _)
  rw [frame, frame, map_mul]
  simp only [mul_assoc]

omit [IsUltrametricDist K] in
/-- Row disintegration near the last row. -/
lemma row_plus (ht : Measurable t) (hs : MeasurableSet S) (hr : ∀ y ∈ S, RowOK t y)
    {f : MGL (n+1) K → ℂ} (hf : Measurable f) (hi : LeftInv f) :
    IntegralEquiv ((plus (dQ ψ)).restrict (lastRow ⁻¹' S)) f
      (((vec ψ).restrict S).prod (plus (dQ ψ)))
      (fun p => f (embedUL (Nat.le_succ n) p.2 * t p.1)) := by
  let p := fun x : (Fin (n+1) → K) × MGL n K => embedUL (Nat.le_succ n) x.2 * t x.1
  have pm : Measurable p :=
    ((continuous_embedUL _).measurable.comp measurable_snd).mul (ht.comp measurable_fst)
  refine (row_quot ψ hs).subst ?_ isClosed_unip.isClosedEmbedding_subtypeVal pm
    hf.stronglyMeasurable hi.equiv
  constructor
  intro F hF
  have m : Measurable (fun g => ∫⁻ u, F (u.val*g) ∂dN ψ) :=
    Measurable.lintegral_prod_right (hF.comp ((measurable_subtype_coe.comp
      measurable_snd).mul measurable_fst))
  rw [row_raw ψ hs hr hF]
  refine Eq.trans ?_ (lintegral_map m pm).symm
  refine Eq.trans ?_ (lintegral_prod _ (m.comp pm).aemeasurable).symm
  exact lintegral_congr fun y => row_aux ψ (t y) hF

omit [IsUltrametricDist K] in
lemma row_factor (ht : Measurable t) (hs : MeasurableSet S) (hr : ∀ y ∈ S, RowOK t y)
    {f : MGL (n+1) K → ℂ} (hf : Measurable f) (hi : LeftInv f)
    (Φ : (Fin (n+1) → K) → ℂ) (F : MGL n K → ℂ)
    (hz : ∀ g, lastRow g ∉ S → f g = 0)
    (hΦ : ∀ y, y ∉ S → Φ y = 0)
    (eq : ∀ y ∈ S, ∀ h, f (embedUL (Nat.le_succ n) h * t y) = Φ y * F h) :
    ∫ g, f g ∂plus (dQ ψ) = (∫ y, Φ y ∂vec ψ) * ∫ h, F h ∂plus (dQ ψ) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := lastRow ⁻¹' S) hz,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hΦ,
    (row_plus ψ ht hs hr hf hi).integral_eq, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hs)] with p hp
  exact eq p.1 hp p.2
end OAI.NumberTheory.Langlands.FiniteRS
