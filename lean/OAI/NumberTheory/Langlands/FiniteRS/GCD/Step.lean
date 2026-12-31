module
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.StepMatrix
import OAI.NumberTheory.Langlands.FiniteRS.Crossing

/-!
# Raising j by one

A correspondence on Whittaker data W ↔ U with matching integrals
at j and j+1. Turning reverses the correspondence. This transports
the functional equation and preserves the family of integrals.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS.GCD

open MeasureTheory.Langlands RepresentationTheory.Langlands

open _root_.MeasureTheory Filter BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [MeasurableSpace K] [BorelSpace K] {ψ : AddCharacter K} {m d j k : ℕ}
  {π : SmRep (MGL (m+(d+1)) K)} {τ : SmRep (MGL m K)}
  {W U : MGL (m+(d+1)) K → ℂ} {V : MGL m K → ℂ} {μ : Measure (MGL m K)}

local notation "G" => MGL (m+(d+1)) K
local notation "Row" => Fin m → K
local notation "vol" ψ:max => Measure.pi (fun _ : Fin m => AddCharacter.haar ψ)

private def avg (ψ : AddCharacter K) (g : (Row) → G) (H : (Row) → ℂ) (W : G → ℂ) (x : G) :=
  ∫ y, H y * W (x*g y) ∂(vol ψ)

private lemma avg_mem (w : W ∈ Whittaker ψ π) {g : (Row) → G} (cg : Continuous g)
    {H} (h : IsLocalSB H) : avg ψ g H W ∈ Whittaker ψ π := by
  let f (y : Row) := H y • R W (g y)
  have lc : IsLocallyConstant f := (h.lc.prodMk
    ((Whittaker_right_lc w).comp_continuous cg)).comp (fun p => p.1 • p.2)
  have c := h.compactSupport
  obtain ⟨ι,_,y,c,_,q⟩ := quadrature lc c c.measurableSet (vol ψ) c.measure_lt_top.ne
  have eq : avg ψ g H W = ∑ i, c i • f (y i) := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [← q (fun y => f y x) (fun _ _ e => congrFun e x),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rfl
    · intro y hy; simp [f,image_eq_zero_of_notMem_tsupport hy]
  rw [eq]
  exact Submodule.sum_mem _ (fun _ _ => Submodule.smul_mem _ _
    (Submodule.smul_mem _ _ (Whittaker_right w _)))

private lemma avg_self (w : W ∈ Whittaker ψ π) {g : (Row) → G} (cg : Continuous g)
    (z : g 0 = 1) : ∃ H, IsLocalSB H ∧ avg ψ g H W = W := by
  obtain ⟨H,b,t⟩ := bump (vol ψ)
    (((Whittaker_right_lc w).comp_continuous cg).eventually_eq 0)
  refine ⟨H,.inl ⟨b.lc,b.compact⟩,?_⟩
  funext x
  rw [avg,← one_mul (W x),← b.integral, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases h : H y = 0
  · simp [h]
  · have e : W (x*g y) = W x := by simpa [z] using congrFun (t y h) x
    simp only [e]

private def Step (ψ : AddCharacter K) (π : SmRep G) (l : j < d)
    (W U : G → ℂ) :=
  ∃ B ∈ Whittaker ψ π, ∃ H, IsLocalSB H ∧
    W = avg ψ (dropRow l) (ψ⁻¹.fourierVec H) B ∧
    U = avg ψ (fun x => riseCol l (-x)) H B

variable [Fourier K]

private lemma onto_w (hψ : ψ ≠ 1) (l : j < d) (w : W ∈ Whittaker ψ π) :
    ∃ U ∈ Whittaker ψ π, Step ψ π l W U := by
  obtain ⟨H,h,e⟩ := avg_self w (continuous_drop l) (dropRow_zero l)
  exact ⟨_,avg_mem w ((continuous_rise l).comp continuous_neg) (sb_hat hψ h),
    W,w,_,sb_hat hψ h,by rw [inversion hψ h,e],rfl⟩

private lemma onto_u (hψ : ψ ≠ 1) (l : j < d) (u : U ∈ Whittaker ψ π) :
    ∃ W ∈ Whittaker ψ π, Step ψ π l W U := by
  obtain ⟨H,h,e⟩ := avg_self u ((continuous_rise l).comp continuous_neg) (by simp [riseCol_zero])
  exact ⟨_,avg_mem u (continuous_drop l) (sb_hat (inv_ne_one.mpr hψ) h),
    U,u,H,h,rfl,e.symm⟩

omit [IsUltrametricDist K] in
private lemma reverse (hψ : ψ ≠ 1) {l : j < d} (r : k < d) (h : j+k+1=d)
    (s : Step ψ π l W U) : Step ψ⁻¹ (π.pull GK.theta) r (turned U) (turned W) := by
  obtain ⟨B,b,H,t,rfl,rfl⟩ := s
  refine ⟨turned B,Whittaker_right (tilde_mem_pull b) _,
    _, sb_hat (inv_ne_one.mpr hψ) t, ?_, ?_⟩
  · rw [inversion (inv_ne_one.mpr hψ) t]
    funext g
    unfold turned RS.tilde avg
    rw [Fourier.haar_inv hψ]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      congrArg _ (congrFun (turn_rise l r h x B) g))
  · funext g
    unfold turned RS.tilde avg
    rw [Fourier.haar_inv hψ]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      congrArg _ (turn_drop l r h x B g))


private abbrev Space (m j : ℕ) (K : Type) [CommRing K] :=
  MGL m K × Matrix (Fin j) (Fin m) K

private def extend (p : Space m j K × (Row)) : Space m (j+1) K :=
  (p.1.1,addRow p.1.2 p.2)


private lemma Step.slice (hψ : ψ ≠ 1) {l : j < d} (s : Step ψ π l W U)
    (V : MGL m K → ℂ) :
    (∀ z p, ∫ x, integrand U V (j+1) z (extend (p,x)) ∂(vol ψ) = integrand W V j z p) ∧
    ∃ T, IsLocallyConstant T ∧ (∀ x, T x ∈ Whittaker ψ π) ∧
      (∀ x z p, integrand U V (j+1) z (extend (p,x)) = integrand (T x) V j z p) ∧
      ∃ S, IsCompact S ∧ ∀ x ∉ S, T x = 0 := by
  obtain ⟨B,b,H,t,rfl,rfl⟩ := s
  let U := avg ψ (fun x => riseCol l (-x)) H B
  let F := ψ⁻¹.fourierVec H
  let T (x : Row) := F x • R B (dropRow l x)
  have f := sb_hat (inv_ne_one.mpr hψ) t
  have e x z p : integrand U V (j+1) z (extend (p,x)) = integrand (T x) V j z p := by
    rcases p with ⟨g,X⟩
    simp only [integrand,extend]
    congr 2
    dsimp only [T,Pi.smul_apply,R,smul_eq_mul]
    rw [stage_drop]
    unfold U avg F AddCharacter.fourierVec AddCharacter.fourierVecWith
    rw [Fourier.haar_inv hψ,← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [rise_modulate (Whittaker_isWhittaker b)]
    ring

  refine ⟨fun z p => ?_, T,
    (f.lc.prodMk ((Whittaker_right_lc b).comp_continuous (continuous_drop l))).comp
      (fun p => p.1 • p.2),
    fun x => Submodule.smul_mem _ _ (Whittaker_right b _),e,_,f.compactSupport,?_⟩
  · change ∫ x, integrand U V _ _ (extend (p,x)) ∂(vol ψ) = _
    simp_rw [e,integrand]
    rw [integral_mul_const,integral_mul_const]; rfl
  · intro x hx; exact (by simp [T,F,image_eq_zero_of_notMem_tsupport hx])


omit [IsUltrametricDist K] [Fourier K] in
private lemma preserving (ψ : AddCharacter K) (j : ℕ) (μ : Measure (MGL m K))
    [SigmaFinite μ] :
    MeasurePreserving extend ((backMeasure ψ μ j).prod (vol ψ)) (backMeasure ψ μ (j+1)) :=
  ((MeasurePreserving.id μ).prod (measurePreserving_addRow _)).comp
    (measurePreserving_prodAssoc ..)


private lemma Step.down [SigmaFinite μ] (hψ : ψ ≠ 1) {l : j < d} (s : Step ψ π l W U)
    {f : ℂ → ℂ} {I z}
    (h : Value (backMeasure ψ μ (j+1)) (fun z => integrand U V (j+1) (f z)) I z) :
    Value (backMeasure ψ μ j) (fun z => integrand W V j (f z)) I z := by
  have e := IntegralEquiv.measurePreserving (preserving ψ j μ) h.integrable.aestronglyMeasurable
  exact (h.equiv (g:=fun z p => integrand U V (j+1) (f z) (extend p)) e).slice
    ((s.slice hψ V).1 (f z))

variable {x y : Irr K}

private lemma Step.up [SigmaFinite μ] (hψ : ψ ≠ 1) {l : j < d} (s : Step ψ π l W U)
    (h : UnequalRank ψ μ π τ x y j)
    (w : W ∈ Whittaker ψ π) (u : U ∈ Whittaker ψ π) (v : V ∈ Whittaker ψ⁻¹ τ) :
    ∀ᶠ z in rightHalf,
      Value (backMeasure ψ μ (j+1)) (integrand U V (j+1)) (jZ ψ μ W V j) z := by
  obtain ⟨sl,T,lc,t,e,S,hS,supp⟩ := s.slice hψ V
  have fin : (Set.range T).Finite := by
    apply ((lc_image lc hS).insert 0).subset
    rintro _ ⟨a,rfl⟩
    by_cases ha : a ∈ S
    · exact .inr ⟨a,ha,rfl⟩
    · exact .inl (supp a ha)

  have all : ∀ᶠ z in rightHalf, ∀ A ∈ Set.range T, Integrable (integrand A V j z) (backMeasure ψ μ j) := by
    rw [eventually_all_finite fin]
    rintro _ ⟨a,rfl⟩
    exact (h.right (t a) v).mono (fun _ => Value.integrable)
  filter_upwards [all,h.right w v] with z hz lo

  have lcU : IsLocallyConstant (integrand U V (j+1) z) :=
    (((Whittaker_locallyConstant u).comp_continuous (continuous_stage _)).mul
      ((Whittaker_locallyConstant v).comp_continuous continuous_fst)).mul
      ((lc_nu _).comp_continuous continuous_fst)
  have mp := preserving ψ j μ
  have hi : Integrable (integrand U V (j+1) z ∘ extend)
      ((backMeasure ψ μ j).prod (vol ψ)) := by
    refine integrable_prod_lc_right (lcU.continuous.measurable.comp mp.measurable)
      ?_ hS ?_ ?_
    · simp only [Function.comp_apply,e]
      exact lc.comp (fun A => integrand A V j z)
    · intro a ha p
      simp only [Function.comp_apply,e,supp a ha]
      simp [integrand]
    · intro a; simp only [Function.comp_apply,e]
      exact hz _ ⟨a,rfl⟩
  have q := IntegralEquiv.measurePreserving mp lcU.continuous.measurable.aestronglyMeasurable
  refine ⟨q.integrable_iff.mpr hi,lo.reg,?_⟩
  simp only [Function.comp_def] at hi
  rw [lo.eq,q.integral_eq,integral_prod _ hi]
  simp [sl]

lemma raise [SigmaFinite μ] (hψ : ψ ≠ 1) (l : j < d)
    (h : UnequalRank ψ μ π τ x y j) :
    UnequalRank ψ μ π τ x y (j+1) := by
  have eq {W U V} (s : Step ψ π l W U) (w : W ∈ Whittaker ψ π) (u : U ∈ Whittaker ψ π)
      (v : V ∈ Whittaker ψ⁻¹ τ) :
      jZ ψ μ U V (j+1) = jZ ψ μ W V j :=
    cont_eq right_neBot (s.up hψ h w u v)
  constructor
  · intro U V u v
    obtain ⟨W,w,s⟩ := onto_u hψ l u
    rw [eq s w u v]
    exact s.up hψ h w u v
  · intro U V u v
    obtain ⟨W,w,s⟩ := onto_u hψ l u
    rw [eq s w u v]
    let k := d-(j+1)
    have rev := reverse hψ (show k<d by omega) (by omega) s
    have m k : backMeasure ψ μ k = backMeasure ψ⁻¹ μ k := by
      unfold backMeasure; rw [Fourier.haar_inv hψ]
    filter_upwards [h.left w v] with z hz
    rw [show d-j=k+1 by omega,m] at hz
    rw [m]
    exact rev.down (inv_ne_one.mpr hψ) (f:=fun z => 1-z) hz

  · convert h.gcd using 1
    ext
    constructor
    · rintro ⟨U,u,V,v,rfl⟩
      obtain ⟨W,w,s⟩ := onto_u hψ l u
      exact ⟨W,w,V,v,by rw [eq s w u v]⟩
    · rintro ⟨W,w,V,v,rfl⟩
      obtain ⟨U,u,s⟩ := onto_w hψ l w
      exact ⟨U,u,V,v,by rw [eq s w u v]⟩
end OAI.NumberTheory.Langlands.FiniteRS.GCD
