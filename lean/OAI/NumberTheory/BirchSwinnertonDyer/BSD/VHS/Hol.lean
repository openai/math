module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Frames
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Flags on holomorphic germs and transversality tests.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  {D E G H : Type*} [NormedAddCommGroup D] [NormedSpace K D]
  [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
  [NormedAddCommGroup G] [NormedSpace K G] [FiniteDimensional K G]
  [NormedAddCommGroup H] [NormedSpace K H]

lemma analytic_linear (L : E →ₗ[K] H)
    {f : D → E} {z : D} (hf : AnalyticAt K f z) :
    AnalyticAt K (fun t => L (f t)) z :=
  (L.toContinuousLinearMap.analyticAt _).comp hf

lemma deriv_linear (L : E →ₗ[K] H)
    {f : K → E} {z : K} {v : E} (hf : HasDerivAt f v z) :
    HasDerivAt (fun t => L (f t)) (L v) z :=
  L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z hf

private def bilift (B : E →ₗ[K] G →ₗ[K] H) : E →L[K] G →L[K] H :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp B).toContinuousLinearMap

lemma analytic_bilinear (B : E →ₗ[K] G →ₗ[K] H)
    {f : D → E} {g : D → G} {z : D} (hf : AnalyticAt K f z) (hg : AnalyticAt K g z) :
    AnalyticAt K (fun t => B (f t) (g t)) z :=
  ((bilift B).analyticAt_bilinear _).comp (hf.prod hg)

lemma deriv_bilinear (B : E →ₗ[K] G →ₗ[K] H)
    {f : K → E} {g : K → G} {z : K} {v : E} {w : G}
    (hf : HasDerivAt f v z) (hg : HasDerivAt g w z) :
    HasDerivAt (fun t => B (f t) (g t)) (B v (g z) + B (f z) w) z := by
  rw [add_comm]
  exact ContinuousLinearMap.hasDerivAt_of_bilinear (B := bilift B) (fun _ => hf) (fun _ => hg)

end

section
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]

omit [DecidableEq ι] in
lemma analytic_col_iff {f : D → Matrix ι ι ℂ} {z : D} :
    AnalyticAt ℂ f z ↔ ∀ i, AnalyticAt ℂ (fun t => (f t).col i) z := by
  constructor
  · intro hf i
    let L : Matrix ι ι ℂ →ₗ[ℂ] ι → ℂ :=
      { toFun := fun A => A.col i
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    exact analytic_linear L hf
  · intro hf
    let L : (ι → ι → ℂ) →ₗ[ℂ] Matrix ι ι ℂ :=
      { toFun := fun A => of fun i j => A j i
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    exact analytic_linear L (analyticAt_pi_iff.mpr hf)

lemma analytic_mat_inv {f : D → Matrix ι ι ℂ} {z : D}
    (hf : AnalyticAt ℂ f z) (hu : IsUnit (f z)) :
    AnalyticAt ℂ (fun t => (f t)⁻¹) z := by
  simp only [nonsing_inv_eq_ringInverse]
  exact (analyticAt_inverse (𝕜 := ℂ) hu.unit).comp_of_eq hf rfl

lemma analytic_mulVec {f : D → Matrix ι ι ℂ} {v : D → ι → ℂ} {z : D}
    (hf : AnalyticAt ℂ f z) (hv : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (fun t => f t *ᵥ v t) z :=
  analytic_bilinear toLin'.toLinearMap hf hv

end

lemma deriv_mulVec {f : ℂ → Matrix ι ι ℂ} {v : ℂ → ι → ℂ} {z : ℂ}
    {A : Matrix ι ι ℂ} {x : ι → ℂ}
    (hf : HasDerivAt f A z) (hv : HasDerivAt v x z) :
    HasDerivAt (fun t => f t *ᵥ v t) (A *ᵥ v z + f z *ᵥ x) z :=
  deriv_bilinear toLin'.toLinearMap hf hv

omit [DecidableEq ι] in
lemma deriv_col {f : ℂ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ} {z : ℂ}
    (hf : HasDerivAt f A z) (i : ι) :
    HasDerivAt (fun t => (f t).col i) (A.col i) z := by
  let L : Matrix ι ι ℂ →ₗ[ℂ] ι → ℂ :=
    { toFun := fun M => M.col i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact deriv_linear L hf

variable {w : ι → ℤ} {F : ℂ → Fil ι} {z : ℂ} {g : ℂ → Matrix ι ι ℂ}

/-- Column criterion for transversality, in one frame. -/
lemma horizAt_iff_columns (hg : AnalyticAt ℂ g z)
    (hF : ∀ᶠ t in 𝓝 z, Frames w (F t) (g t)) :
    HorizAt F z ↔ ∀ i, deriv (fun t => (g t).col i) z ∈ F z (w i - 1) := by
  constructor
  · intro h i
    exact h (w i) _ (analytic_col_iff.mp hg i) (hF.mono fun t ht => ht.col_mem i)
  · intro h p v hv hmem
    have hz := hF.self_of_nhds
    let c (t : ℂ) := (g t)⁻¹ *ᵥ v t
    have hc : AnalyticAt ℂ c z := analytic_mulVec (analytic_mat_inv hg hz.isUnit) hv
    have vanish (i : ι) (hi : w i < p) : ∀ᶠ t in 𝓝 z, c t i = 0 := by
      filter_upwards [hF, hmem] with t ht hm
      exact ht.mem_iff.mp hm i hi
    have dg : HasDerivAt g (deriv g z) z := hg.differentiableAt.hasDerivAt
    have dc := hc.differentiableAt.hasDerivAt
    have dv : HasDerivAt v (deriv g z *ᵥ c z + g z *ᵥ deriv c z) z :=
      (deriv_mulVec dg dc).congr_of_eventuallyEq
        (hF.mono fun t ht => (mat_mulVec_inv ht.isUnit _).symm)
    rw [dv.deriv]
    apply Submodule.add_mem
    · rw [mulVec_sum_col]
      apply Submodule.sum_mem
      intro i _
      by_cases hi : w i < p
      · rw [(vanish i hi).self_of_nhds, zero_smul]
        exact Submodule.zero_mem _
      · apply Submodule.smul_mem
        rw [← (deriv_col dg i).deriv]
        exact hz.antitone (show p - 1 ≤ w i - 1 by omega) (h i)
    · apply hz.mulVec_mem_iff.mpr
      intro i hi
      have di : HasDerivAt (fun t => c t i) (deriv c z i) z :=
        deriv_linear (LinearMap.proj i) dc
      exact di.unique ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq
        (vanish i (by omega)))

lemma HolFilAt.comp {s : ℂ → ℂ} (hF : HolFilAt w F (s z))
    (hs : AnalyticAt ℂ s z) : HolFilAt w (F ∘ s) z := by
  obtain ⟨g,hg,h⟩ := hF
  exact ⟨_, hg.comp hs, hs.continuousAt.eventually h⟩

lemma HorizAt.comp {s : ℂ → ℂ} (hF : HorizAt F (s z))
    (hhol : HolFilAt w F (s z)) (hs : AnalyticAt ℂ s z) : HorizAt (F ∘ s) z := by
  obtain ⟨g,hg,h⟩ := hhol
  rw [horizAt_iff_columns hg h] at hF
  apply (horizAt_iff_columns (hg.comp hs) (hs.continuousAt.eventually h)).mpr
  intro i
  have hcol := (analytic_col_iff.mp hg i).differentiableAt.hasDerivAt
  have d := hcol.scomp z hs.differentiableAt.hasDerivAt
  change deriv ((fun t => (g t).col i) ∘ s) z ∈ F (s z) _
  rw [d.deriv]
  exact Submodule.smul_mem _ _ (hF i)

lemma GoodAt.comp {s : ℂ → ℂ} {B : Matrix ι ι ℂ} (hF : GoodAt w B F (s z))
    (hs : AnalyticAt ℂ s z) : GoodAt w B (F ∘ s) z :=
  ⟨hF.polar,hF.hol.comp hs,hF.horiz.comp hF.hol hs⟩

lemma HolFilAt.congr {G : ℂ → Fil ι} (hF : HolFilAt w F z) (he : F =ᶠ[𝓝 z] G) :
    HolFilAt w G z := by
  obtain ⟨g,hg,h⟩ := hF
  refine ⟨g,hg,?_⟩
  filter_upwards [he,h] with t ht hm
  rwa [← ht]

omit [DecidableEq ι] in
lemma HorizAt.congr {G : ℂ → Fil ι} (hF : HorizAt F z) (he : F =ᶠ[𝓝 z] G) :
    HorizAt G z := by
  intro p v hv hm
  rw [← he.self_of_nhds]
  apply hF p v hv
  filter_upwards [he,hm] with t ht hx
  rwa [ht]

lemma GoodAt.congr {G : ℂ → Fil ι} {B : Matrix ι ι ℂ}
    (hF : GoodAt w B F z) (he : F =ᶠ[𝓝 z] G) :
    GoodAt w B G z :=
  ⟨by rw [← he.self_of_nhds]; exact hF.polar,
   hF.hol.congr he, hF.horiz.congr he⟩

lemma HolFilAt.push {A : ℂ → Matrix ι ι ℂ}
    (hF : HolFilAt w F z) (ha : AnalyticAt ℂ A z)
    (hu : ∀ᶠ t in 𝓝 z, IsUnit (A t)) :
    HolFilAt w (fun t => pushFil (A t) (F t)) z := by
  obtain ⟨g,hg,h⟩ := hF
  refine ⟨_,ha.mul hg,?_⟩
  filter_upwards [hu,h] with t ht hm
  exact hm.push ht

/-- Holomorphic frames through any prescribed value. -/
lemma HolFilAt.through (hF : HolFilAt w F z) {g₀ : Matrix ι ι ℂ}
    (h₀ : Frames w (F z) g₀) :
    ∃ g : ℂ → Matrix ι ι ℂ, g z = g₀ ∧ AnalyticAt ℂ g z ∧
      ∀ᶠ t in 𝓝 z, Frames w (F t) (g t) := by
  obtain ⟨g,hg,h⟩ := hF
  have hz := h.self_of_nhds
  let c := (g z)⁻¹ * g₀
  refine ⟨fun t => g t * c, (g z).mul_nonsing_inv_cancel_left _ (mat_det_unit hz.isUnit), hg.mul analyticAt_const,?_⟩
  filter_upwards [h] with t ht
  exact ht.mul_right ((mat_inv_unit hz.isUnit).mul h₀.isUnit) (hz.transition h₀)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
