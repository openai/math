module

public import OAI.NumberTheory.Langlands.FiniteRS.ChartMatrix
public import OAI.NumberTheory.Langlands.FiniteRS.Crossing
public import OAI.NumberTheory.Langlands.FiniteRS.Boxes.RegularBoxes
import OAI.NumberTheory.Langlands.SmRep.Fixed
import OAI.NumberTheory.Langlands.FiniteRS.CrossBounds
import OAI.NumberTheory.Langlands.AddCharacter.ScaleUltra
import OAI.NumberTheory.Langlands.BZ.LowerBasic
import OAI.NumberTheory.Langlands.BZ.WhOperations
import OAI.NumberTheory.Langlands.FiniteRS.JacquetGrowth
import OAI.NumberTheory.Langlands.MGL.CatMeasure
import OAI.NumberTheory.Langlands.MGL.SimpleBin

/-! # Evaluation on the chart -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open _root_.MeasureTheory Filter BZ MGL
open scoped _root_.Topology TensorProduct

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {m d n : ℕ} (h : m+d+m=n) (ψ : AddCharacter K)

abbrev phase {a b : ℕ} (h : a+b=n) (ψ : AddCharacter K) (X : Mat K a b) : ℂ :=
  (ψ (simpleSum (rad₂ a b h X)) : ℂ)⁻¹


lemma nu_chartH (g : MGL m K) (A : Mat K m d) (T : Mat K d m) (s : ℂ) :
    nu s (chartH g A T) = nu s g := by
  have us : nu s (swap₂ m d rfl (R := K)) = 1 := by simp [nu_apply,detNorm_swap]
  rw [chartH,pivot_eq,map_mul,map_mul,map_mul,
    nu_unip s (rad₂_mem_unip ..),us,nu_unip s (rad₂_mem_unip ..),one_mul,one_mul,mul_one]
  have : detNorm (ul d g) = detNorm g := congrArg (fun x => (uvol x : ℝ)) (det_embedUL _ g)
  rw [nu_apply,nu_apply,this]

omit [IsUltrametricDist K] in
lemma nu_minus (s : ℂ) (g : MGL m K) : nu s (-g) = nu s g := by
  have e : detNorm (-1 : MGL m K) = 1 := by
    have q := map_mul detNorm (-1 : MGL m K) (-1)
    rw [neg_mul_neg,one_mul,map_one] at q
    nlinarith [detNorm_pos (-1 : MGL m K)]
  rw [nu_apply,nu_apply, ← neg_one_mul g, map_mul,e,one_mul]


lemma phase_lc {a b : ℕ} (h : a+b=n) : IsLocallyConstant (phase h ψ) :=
  (ψ.locallyConstant_ultra.comp (fun z => (z:ℂ)⁻¹)).comp_continuous
    (continuous_simpleSum.comp (continuous_rad₂ h))

lemma phase_small {a b : ℕ} (h : a+b=n) :
    ∀ᶠ X in 𝓝 0, phase h ψ X = 1 := by
  filter_upwards [(phase_lc ψ h).eventually_eq 0] with X hX
  simp [hX, phase]

variable [MeasurableSpace K] [BorelSpace K]

private lemma small_bump :
    ∃ φ, Bump (rect ψ) φ ∧
      (∀ Y, φ Y ≠ 0 → phase h ψ Y = 1) ∧
      ∀ (P : Mat K m m) (T : Mat K d m), φ (vcat rfl P T) ≠ 0 →
        phase (rev h) ψ (padP d P) = 1 ∧ phase (Nat.add_comm d m) ψ (-T) = 1 := by
  let e := vcatHomeo (a:=m) (b:=d) rfl (Fin m) K
  have e0 : e.symm 0 = 0 := by
    apply e.injective
    rw [e.apply_symm_apply]
    ext i j
    change 0 = vcat (a:=m) (b:=d) rfl 0 0 i j
    induction i using cat_cases (a:=m) (b:=d) rfl <;> simp
  have p : Tendsto (fun Y => padP d (e.symm Y).1) (𝓝 0) (𝓝 0) := by
    have h0 : padP d (0 : Mat K m m) = 0 := by
      ext i j; induction j using cat_cases (Nat.add_comm d m) <;> simp [padP]
    simpa [Function.comp_def,e0,h0] using (continuous_padP (d:=d)).comp e.symm.continuous.fst |>.tendsto 0
  have t : Tendsto (fun Y => -(e.symm Y).2) (𝓝 0) (𝓝 0) := by
    simpa [e0] using (e.symm.continuous.snd.tendsto 0).neg
  obtain ⟨φ,hφ,hf⟩ := bump (rect ψ) ((phase_small ψ h).and
    ((p.eventually (phase_small ψ (rev h))).and (t.eventually (phase_small ψ (Nat.add_comm d m)))))
  refine ⟨φ,hφ,fun Y hy => (hf Y hy).1,fun P T h => ?_⟩
  simpa using (hf (e (P,T)) h).2


variable {ψ} {π : SmRep (MGL (m+d) K)} {σ : SmRep (MGL m K)}

def chartProbe (ψ : AddCharacter K)
    (W : MGL (m+d) K → ℂ) (V : MGL m K → ℂ) (s : ℂ) (x : Space K m d) :=
  W (pivot x.2 x.1) * V x.2⁻¹ *
    (ψ (eLast m K ⬝ᵥ columnTest x.2 x.1) : ℂ) * nu (s-1+d/2) x.2

def xy (L : wh ψ π) (S : wh ψ σ) (f : lowerProdAt h π σ)
    (z : Mat K m (m+d) × Mat K (m+d) m) :=
  phase (rev h) ψ z.1 *
    ev h π σ L.val S.val (cross h z.2 * rad₂ _ _ (rev h) z.1) f


omit [LocalFld K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K] in
private lemma chartW (L : wh ψ π) (w : π)
    (g : MGL m K) (A : Mat K m d) (T : Mat K d m)
    (ht : phase (Nat.add_comm d m) ψ (-T) = 1) :
    whFn L w (chartH g A T) = whFn L w (pivot g A) := by
  rw [chartH,whFn_apply, π.ρ_mul, L.property _ (rad₂_mem_unip ..)]
  have hz : (ψ (simpleSum (rad₂ d m (Nat.add_comm d m) (-T))) : ℂ) = 1 :=
    inv_eq_one.mp ht
  change (ψ _ : ℂ) * _ = _
  rw [hz,one_mul,whFn_apply]

lemma chart_section [WhInduction K] (hm : 0 < m) (hψ : ψ ≠ 1)
    (L : wh ψ π) (S : wh ψ σ) (w : π) (v : σ) (s : ℂ) :
    ∃ (L' : wh ψ (positive π s)) (S' : wh ψ (negative σ s))
      (f : lowerProdAt h (positive π s) (negative σ s)), ∃ φ,
      Bump (rect ψ) φ ∧
      (lam h L' S').val f = whFn L w 1 * whFn S v (-1) ∧
      ∀ x : Space K m d, ∀ p : Mat K m m × Mat K d m,
        nu ((m+d : ℕ) : ℂ) x.2 * xy h L' S' f (chartMap (x,p)) =
          chartProbe ψ (whFn L w) (whFn S v) s x * φ (vcat rfl p.1 p.2) := by
  let L' := whTwist L (.normPow K ((s-1)/2))
  let S' := whTwist S (.normPow K (-((s-1)/2)))
  let u := σ.ρ (-1) v
  obtain ⟨φ,hφ,h0,hpt⟩ := small_bump h ψ
  obtain ⟨f,ho,hf⟩ := bump_section (π := positive π s) (σ := negative σ s) h hφ (w ⊗ₜ[ℂ] u)
  refine ⟨L',S',f,φ,hφ,?_,?_⟩
  · rw [inducedWh_onOpen hψ _ _ _ _ ho, ← one_mul (_ * _), ← hφ.integral,
      ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    rw [inducedWhIntegrand,hf,map_smul,tensorEval_tmul,smul_eq_mul]
    rw [whFn_apply, π.ρ_one]
    by_cases hy : φ Y = 0
    · simp [hy]
    · rw [show (ψ (simpleSum (rad₂ _ _ h Y)) : ℂ)⁻¹ = 1 from h0 Y hy, one_mul]; rfl
  rintro ⟨A,g⟩ ⟨P,T⟩
  obtain ⟨_,hu,he⟩ := chart_factor h g A P T
  dsimp only [xy,chartMap,chartProbe]
  rw [ev_eq, he, lowerEval_unipotent _ _ _ hu,lowerEval_block,hf,map_smul,map_smul,
    map_smul,TensorProduct.map_tmul,tensorEval_tmul,smul_eq_mul,smul_eq_mul]
  by_cases hy : φ (vcat rfl P T) = 0
  · simp [hy]
  obtain ⟨hp,ht⟩ := hpt P T hy
  rw [← whFn_apply, ← whFn_apply, whFn_whTwist,whFn_whTwist,
    normPow_det,normPow_det,deltaHalf_nu,chartW _ _ _ _ _ ht]

  have ep : phase (rev h) ψ (chartX g A P T) = (ψ (eLast m K ⬝ᵥ columnTest g A) : ℂ) := by
    unfold phase at hp ⊢
    rw [chartX_simple h _ _ _ _ hm, ψ.map_sub, Circle.coe_div, inv_eq_one.mp hp,
      one_div, inv_inv]
  have ev : whFn S u (-g⁻¹) = whFn S v g⁻¹ := by
    rw [whFn_apply, ← σ.ρ_mul, neg_mul_neg, mul_one, whFn_apply]
  rw [ep, ev]
  simp only [nu_chartH, nu_minus, map_inv, ← nu_neg]
  let t := (s-1)/2
  rw [show s - 1 + d/2 = ((m+d : ℕ) : ℂ) + -(m/2 + -(-((m+d : ℕ) : ℂ)/2)) +
    t + - -t by dsimp [t]; push_cast; ring]
  rw [nu_add g (_ + t) _,nu_add g _ t,nu_add g ((m+d : ℕ) : ℂ)]
  rw [← nu_add g (m/2), ← nu_neg]
  dsimp only [t]; ac_rfl


/-! ## Integrating with cutoffs -/

private def clipped (s : Set (Mat K m (m+d))) (L : wh ψ π) (S : wh ψ σ)
    (f : lowerProdAt h π σ) :=
  (Prod.fst ⁻¹' s).indicator (xy h L S f)

private lemma clipped_int (hc : Converges h ψ π σ)
    {s : Set (Mat K m (m+d))} (hs : IsCompact s)
    (L : wh ψ π) (S : wh ψ σ) (f : lowerProdAt h π σ) :
    Integrable (clipped h s L S f) ((mat ψ).prod (mat ψ)) := by
  have cont : Continuous (xy h L S f) := by
    unfold xy; simp only [ev_eq]
    refine ((phase_lc _ _).continuous.comp continuous_fst).mul
      (((lc_lower h f).comp (tensorEval L.val S.val)).continuous.comp ?_)
    exact (((continuous_rad₂ h).comp continuous_snd).mul continuous_const).mul
      ((continuous_rad₂ (rev h)).comp continuous_fst)
  have lc : IsLocallyConstant (fun X Y => xy h L S f (X,Y)) := by
    simp only [xy, ← ev_ρ]
    exact ((phase_lc ψ (rev h)).prodMk (((lowerProdAt h π σ).locallyConstant_ρ f
      ).comp_continuous (continuous_rad₂ (rev h)))).comp
      (fun p Y => p.1 * ev h π σ L.val S.val (cross h Y) p.2)
  rw [clipped, integrable_prod_iff ((cont.measurable.indicator
    (hs.measurableSet.preimage measurable_fst)).aestronglyMeasurable)]
  constructor
  · refine Eventually.of_forall fun X => ?_
    by_cases hx : X ∈ s <;> simp only [Set.indicator,Set.mem_preimage,hx,↓reduceIte]
    · exact (hc L S f (rad₂ _ _ (rev h) X)).const_mul (phase (rev h) ψ X)
    · exact integrable_zero _ _ _
  · have c : Continuous (fun X => ∫ Y, ‖xy h L S f (X,Y)‖ ∂mat ψ) :=
      (lc.comp (fun F => ∫ Y, ‖F Y‖ ∂mat ψ)).continuous
    refine ((c.continuousOn.integrableOn_compact hs).integrable_indicator hs.measurableSet).congr
      (Eventually.of_forall fun X => ?_)
    by_cases hx : X ∈ s <;> simp [Set.indicator,hx]

omit [LocalFld K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K] in
private lemma cut_shift (B : Boxes K m)
    {s : Set (Mat K m m × Mat K d m)} (hs : IsCompact s) :
    ∀ᶠ r in spread (m+d), ∀ p ∈ s, ∀ x : Space K m d,
      chartX x.2 x.1 p.1 p.2 ∈ B.cut r ↔ core x.2 x.1 ∈ B.cut r := by
  let k := Nat.add_comm d m
  let g : Mat K d m → unip (m+d) K := fun T => ⟨_,rad₂_mem_unip k T⟩
  have cg : Continuous g := (continuous_rad₂ k).subtype_mk _
  filter_upwards [B.right (hs.image (cg.comp continuous_snd)),
    B.big_cut (hs.image ((continuous_padP (d:=d)).comp continuous_fst))] with r hr hb p hp x
  have hP : padP d p.1 ∈ B.cut r := hb ⟨p,hp,rfl⟩
  rw [chartX_eq,B.cut_add hP]
  exact hr (g p.2) ⟨p,hp,rfl⟩ _


private lemma clipped_value [WhInduction K] (hc : Converges h ψ π σ)
    {M : Operator h π σ} (hm : IsCrossMap h ψ M) (hψ : ψ ≠ 1)
    (L : wh ψ π) (S : wh ψ σ) (f : lowerProdAt h π σ) :
    ∃ B : Boxes K m, B.Regular ∧
      ∀ᶠ r in spread (m+d),
        ∫ z, clipped h (B.cut r) L S f z ∂((mat ψ).prod (mat ψ)) =
          (lam (rev h) S L).val (M f) := by
  obtain ⟨C,hC,E,F,D,t⟩ := inducedWh_cutoff hψ ψ.haar (rev h) S L (M f)
  obtain ⟨B,hB,hE⟩ := Boxes.exists_regular E.finite_toSet.isCompact
  refine ⟨B,hB,?_⟩
  filter_upwards [B.big_cut hC,B.big_cut D.finite_toSet.isCompact,B.right F.finite_toSet.isCompact]
    with r cr dr fr
  unfold lam
  rw [t _ (B.compact_cut r) (B.open_cut r) cr (fun u hu => (hE u hu).cut r) fr
      (fun _ hy _ => B.cut_add (dr hy)),
    integral_prod _ (clipped_int h hc (B.compact_cut r) L S f),
    ← integral_indicator (B.open_cut r).measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  by_cases hx : X ∈ B.cut r
  · simp only [clipped,Set.indicator,Set.mem_preimage,hx,↓reduceIte,xy]
    rw [integral_const_mul, ← hm L S f]
    rfl
  · simp [clipped,Set.indicator,hx]


abbrev coreCut (s : Set (Mat K m (m+d))) : Set (Space K m d) :=
  (fun x => core x.2 x.1) ⁻¹' s

def clippedProbe (ψ : AddCharacter K)
    (W : MGL (m+d) K → ℂ) (V : MGL m K → ℂ)
    (s : ℂ) (C : Set (Mat K m (m+d))) : Space K m d → ℂ :=
  (coreCut C).indicator (chartProbe ψ W V s)

/-- Formula for the local coefficient as a cutoff integral over the pivot chart. -/
lemma chart_formula [CrossingInput]
    (hm : 0 < m) (hp : Generic ψ π) (hs : Generic ψ σ)
    {W : MGL (m+d) K → ℂ} (hW : W ∈ Whittaker ψ π)
    {V : MGL m K → ℂ} (hV : V ∈ Whittaker ψ σ)
    {s : ℂ} (hc : Converges h ψ (positive π s) (negative σ s)) :
    (∀ B : Boxes K m, ∀ᶠ r in spread (m+d),
      Integrable (clippedProbe ψ W V s (B.cut r)) (chartBase ψ m d)) ∧
    ∀ c, Crossing h ψ (positive π s) (negative σ s) c →
      ∃ B : Boxes K m, B.Regular ∧
        ∀ᶠ r in spread (m+d),
          ∫ x, clippedProbe ψ W V s (B.cut r) x ∂chartBase ψ m d =
            c * (W 1 * V (-1)) := by
  obtain ⟨L,hL⟩ := hp.exists_wh
  obtain ⟨S,hS⟩ := hs.exists_wh
  obtain ⟨w,rfl⟩ := hp.model hL hW
  obtain ⟨v,rfl⟩ := hs.model hS hV
  obtain ⟨L',S',f,φ,hφ,hf,eq⟩ := chart_section h hm hp.char L S w v s
  let F := clippedProbe ψ (whFn L w) (whFn S v) s
  have key (B : Boxes K m) : ∀ᶠ r in spread (m+d),
      Integrable (F (B.cut r)) (chartBase ψ m d) ∧
      ∫ x, F (B.cut r) x ∂chartBase ψ m d =
        ∫ z, clipped h (B.cut r) L' S' f z ∂((mat ψ).prod (mat ψ)) := by
    let e := vcatHomeo (a:=m) (b:=d) rfl (Fin m) K
    have ht := e.isCompact_preimage.mpr hφ.compact
    filter_upwards [cut_shift B ht] with r hr
    refine chart_transfer ψ (clipped_int h hc (B.compact_cut r) L' S' f) _ (φ ∘ e) ?_ ?_
    · exact ((measurePreserving_vcat rfl (Fin m) ψ.haar).integral_comp
        e.measurableEmbedding φ).trans hφ.integral
    · intro x p
      specialize eq x p
      change _ = _ * φ (e p) at eq
      simp only [clipped,F,clippedProbe,Set.indicator,Function.comp_apply]
      by_cases hp : φ (e p) = 0
      · split <;> simp only [eq,hp,mul_zero]
      · have iff : chartMap (x,p) ∈ Prod.fst ⁻¹' B.cut r ↔ x ∈ coreCut (B.cut r) :=
          hr p (subset_tsupport _ hp) x
        split
        next h => rw [ite_eq_left (iff.mp h)]; exact eq
        next h => rw [ite_eq_right (iff.not.mp h), mul_zero, zero_mul]
  refine ⟨fun B => (key B).mono (fun _ => And.left), fun c hcr => ?_⟩
  obtain ⟨M,hm,hc'⟩ := hcr.crosses
  obtain ⟨B,hB,ht⟩ := clipped_value h hc hm hp.char L' S' f
  refine ⟨B,hB,?_⟩
  filter_upwards [key B, ht] with r hr hv
  refine (hr.2.trans hv).trans ?_
  rw [← whPull_apply,hc' L' S', ← hf]
  rfl

end OAI.NumberTheory.Langlands.FiniteRS
