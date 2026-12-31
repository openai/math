module

public import OAI.NumberTheory.Langlands.FiniteRS.ProjectStep
import OAI.NumberTheory.Langlands.MaxK

/-! # Whittaker projection identity for column cutoffs -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS

open RepresentationTheory.Langlands
open _root_.MeasureTheory Filter MGL
open scoped _root_.Topology NNReal ENNReal

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [MeasurableSpace K] [BorelSpace K]
  {n : ℕ} [IsUltrametricDist K]

variable {ψ : AddCharacter K}
  {V : MGL (n+1) K → ℂ} {Z : MGL n K → ℂ}

def kernel (ψ : AddCharacter K) (V : MGL (n+1) K → ℂ) (Z : MGL n K → ℂ)
    (v : unip (n+1) K) :=
  ψ⁻¹.whit v * ∫ h, V (embedUL (Nat.le_succ n) h * v.val) * Z h ∂plus (dQ ψ)

omit [IsUltrametricDist K] in
lemma kernel_cont (hV : Wave ψ V) (Z : MGL n K → ℂ) : Continuous (kernel ψ V Z) :=
  ψ⁻¹.continuous_whit.mul (((hV.translate_lc.comp_continuous continuous_subtype_val).comp
    (fun F => ∫ h, F (embedUL (Nat.le_succ n) h) * Z h ∂plus (dQ ψ))).continuous)

omit [IsUltrametricDist K] in
lemma kernel_expand (hV : Wave ψ V) (Z : MGL n K → ℂ) (v : unip n K) (x : Fin n → K) :
    kernel ψ V Z (uframe v x) = ψ⁻¹.whit v *
    ∫ h, (ψ ((lastRow h - eLast n K) ⬝ᵥ x) : ℂ) * (chop V (h * v.val) * Z h) ∂plus (dQ ψ) := by
  rw [kernel, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  simp only [AddCharacter.whit_apply, uframe, frame, chop]
  rw [simpleSum_mul (column_mem_unip x) ((embedUL_mem_unip ..).mpr v.prop),
    simpleSum_column, simpleSum_embedUL, ← mul_assoc (embedUL _ h), embedUL_mul_column,
    mul_assoc (column _), ← map_mul, hV.wh.eq (column_mem_unip _), simpleSum_column,
    Matrix.dotProduct_mulVec, ← lastRow]
  simp
  ring

lemma kernel_column (hV : Wave ψ V) (hZ : Wave ψ⁻¹ Z)
    (hc : Mirabolic.HasSupport (chop V))
    (B : Boxes K n) (i) (v : unip n K) :
    (∫ x in B.col i, kernel ψ V Z (uframe v x) ∂vec ψ) =
    ψ⁻¹.whit v * ∫ h, probe ψ B i (lastRow h) * (chop V (h*v.val) * Z h) ∂plus (dQ ψ) := by
  simp_rw [kernel_expand hV]
  rw [integral_const_mul, integral_integral_swap]
  · simp only [probe, integral_mul_const]
  · have fin : IsFiniteMeasure ((vec ψ).restrict (B.col i)) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
          exact (B.compact i).measure_lt_top (μ:=vec ψ)⟩
    apply ((wave_integrable hV.chop hZ hc v.val).comp_snd _).mono
    · have c : Continuous (fun p : (Fin n → K) × MGL n K =>
          (ψ ((lastRow p.2 - eLast n K) ⬝ᵥ p.1) : ℂ)) :=
        (continuous_subtype_val.comp ψ.continuous).comp
          (((continuous_lastRow.comp continuous_snd).sub continuous_const).dotProduct
            continuous_fst)
      exact (c.mul ((hV.chop.cont.comp (continuous_snd.mul continuous_const)).mul
        (hZ.cont.comp continuous_snd))).aestronglyMeasurable
    · exact Eventually.of_forall fun _ => by simp [Function.uncurry]

omit [IsUltrametricDist K] in
lemma ucut_integral (ψ : AddCharacter K) (B : Boxes K (n+1)) (r)
    {f : unip (n+1) K → ℂ} (hf : Continuous f) :
    ∀ᶠ i in atTop,
      ∫ u in B.ucut (padLast r i), f u ∂dN ψ =
      ∫ v in B.pred.ucut r, ∫ x in B.pred.col i, f (uframe v x) ∂vec ψ ∂dN ψ := by
  filter_upwards [B.ucut_succ r] with i e
  have hc := B.compact_ucut (padLast r i)
  have mp : MeasurePreserving (fun p => uframe p.1 p.2)
      (((dN ψ).restrict (B.pred.ucut r)).prod ((vec ψ).restrict (B.pred.col i)))
      ((dN ψ).restrict (B.ucut (padLast r i))) := by
    have eq : (fun p => uframe p.1 p.2) ⁻¹' B.ucut (padLast r i) =
        (B.pred.ucut r) ×ˢ (B.pred.col i : Set (Fin n → K)) :=
      Set.ext fun _ => e _ _
    rw [Measure.prod_restrict, ← eq]
    exact (measurePreserving_uframe ψ.haar).restrict_preimage hc.measurableSet
  have hint : IntegrableOn f (B.ucut (padLast r i)) (dN ψ) :=
    hf.continuousOn.integrableOn_compact hc
  refine Eq.trans ?_ (integral_prod _ ((mp.integrable_comp hf.aestronglyMeasurable).mpr hint))
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable hf.aestronglyMeasurable]
  rfl

/-- Column-box Whittaker projection, in the additive quotient convention. -/
lemma kernel_projection [Fourier K] [Jacobian K] (hψ : ψ ≠ 1)
    (hV : Wave ψ V) (hZ : Wave ψ⁻¹ Z) (hc : Mirabolic.HasSupport (chop V))
    (B : Boxes K (n+1)) :
    ∀ᶠ r in spread (n+1),
      ∫ v in B.ucut r, kernel ψ V Z v ∂dN ψ = V 1 * Z 1 := by
  induction n with
  | zero =>
    let : IsEmpty (Blocks.ones 1).Upper := ⟨fun p =>
      ((Blocks.ones 1).upper_lt p).ne (Subsingleton.elim ..)⟩
    have sub (v : unip 1 K) : v = 1 :=
      (Blocks.ones 1).unipotentEquiv.injective (Subsingleton.elim ..)
    filter_upwards [B.big_cut (isCompact_singleton (x:=(1 : unip 1 K).val.val))]
      with r hr
    have u : B.ucut r = Set.univ := Set.eq_univ_of_forall fun v => sub v ▸ hr (by simp)
    have eq : kernel ψ V Z = fun _ => V 1 * Z 1 := by
      funext v
      rw [sub v, kernel, map_one, one_mul]
      simp_rw [show ∀ g : MGL 0 K, V (embedUL (Nat.le_succ 0) g * (1 : unip 1 K).val) * Z g =
          V 1 * Z 1 from fun g => by rw [Subsingleton.elim g 1, map_one]; simp]
      simp
    rw [eq, u, setIntegral_univ]
    simp
  | succ n ih =>
    apply spread_succ.mpr
    filter_upwards [ih hV.chop hZ.chop (support_chop hc) B.pred] with r hr
    have c := B.pred.compact_ucut r
    filter_upwards [ucut_integral ψ B r (kernel_cont hV Z),
      row_two hψ hV.chop hZ B.pred (c.image continuous_subtype_val)] with i split eval
    rw [split]
    have e : chop V 1 * chop Z 1 = V 1 * Z 1 := by simp [chop]
    rw [← e, ← hr]
    refine setIntegral_congr_fun c.measurableSet fun v hv => ?_
    rw [kernel_column hV hZ hc, eval _ (Set.mem_image_of_mem _ hv)]
    rfl

/-- Version using Haar quotient both in the mirabolic pairing and in the final formula. -/
lemma projection [Fourier K] [Jacobian K] (hψ : ψ ≠ 1)
    (hV : Wave ψ V) {Z : MGL (n+1) K → ℂ} (hZ : Wave ψ⁻¹ Z)
    (hc : Mirabolic.HasSupport (chop V)) (B : Boxes K (n+1)) :
    ∀ᶠ r in spread (n+1),
      (∫ v in B.ucut r, ψ⁻¹.whit v *
        ∫ h, V (embedUL (Nat.le_succ n) h * v.val) * Z (embedUL (Nat.le_succ n) h)
          ∂dQ ψ ∂dN ψ) = V 1 * Z 1 := by
  let Z' (g) := chop Z g * nu (-n) g
  have w : Wave ψ⁻¹ Z' := by
    constructor
    · intro u g
      have e : detNorm u.val = 1 := by
        change uvol (det u.val) = _
        rw [det_of_mem_unip u.prop, map_one]
      dsimp only [Z']
      rw [hZ.chop.wh, nu_apply, map_mul, e, one_mul, mul_assoc, nu_apply]
    · filter_upwards [hZ.chop.sm, (isOpen_maxK n K).eventually_mem (Subgroup.one_mem _)]
        with k hk hm g
      dsimp only [Z']
      rw [hk, map_mul, nu_of_mem_maxK hm, mul_one]
  filter_upwards [kernel_projection hψ hV w hc B] with r hr
  have z1 : Z' 1 = Z 1 := by simp [Z', chop]
  rw [← z1, ← hr]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  rw [kernel, integral_plus]
  dsimp only
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only [Z', chop]
  rw [mul_left_comm (nu _ _), mul_left_comm (nu _ _), ← nu_add, add_neg_cancel,
    nu_zero, mul_one]
end OAI.NumberTheory.Langlands.FiniteRS
