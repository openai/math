module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Basic tools for sky spheres, ranks and local inversion
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

namespace Cyl

open Set Function Filter Topology

section Local

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞} {f : E → F} {x : E}

/-- Germ of inverse. -/
structure InverseAt (k : ℕ∞) (f : E → F) (x : E) (g : F → E) (y : F) : Prop where
  reg : CAt k g y
  value : g y = x
  left : ∀ᶠ a in 𝓝 x, g (f a) = a
  right : ∀ᶠ b in 𝓝 y, f (g b) = b

namespace InverseAt

variable {g : F → E} {y : F} (h : InverseAt k f x g y)
include h

lemma tendsto : Tendsto g (𝓝 y) (𝓝 x) := h.value ▸ h.reg.continuousAt

lemma inj : ∃ s ∈ 𝓝 x, InjOn f s :=
  ⟨_, h.left, LeftInvOn.injOn (f₁' := g) fun _ he => he⟩

end InverseAt

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma clm_bijective {L : E →L[ℝ] F}
    (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (ker : ∀ v, L v = 0 → v = 0) : Bijective L := by
  have hi : Injective L.toLinearMap := (injective_iff_map_eq_zero _).mpr ker
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

lemma invertible_kernel {L : E →L[ℝ] F}
    (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (ker : ∀ v, L v = 0 → v = 0) : L.IsInvertible := by
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap
    (clm_bijective hd ker)).toContinuousLinearEquiv, rfl⟩

lemma inverseAt (hr : CAt k f x) (hk : 1 ≤ k)
    (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (ker : ∀ v, fderiv ℝ f x v = 0 → v = 0) : ∃ g, InverseAt k f x g (f x) := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨L, eq⟩ := invertible_kernel hd ker
  have hl : HasFDerivAt f (L : E →L[ℝ] F) x := by rw [eq]; exact (hr.diff hk).hasFDerivAt
  have h0 : (k : WithTop ℕ∞) ≠ 0 := WithTop.coe_injective.ne ((zero_lt_one.trans_le hk).ne')
  have hs := hr.hasStrictFDerivAt' hl h0
  exact ⟨_, hr.to_localInverse hl h0, hr.localInverse_apply_image hl h0,
    hs.eventually_left_inverse, hs.eventually_right_inverse⟩

end Local

/-! ## Sphere rank -/

namespace SkyRank
variable {f : X 3 → X 3} {p : X 3} {k : ℕ∞}

/-- Local inverse on the sphere with ambient regularity. -/
lemma inverse (hs : SkyRank f p) (hp : p ∈ shell 3) (hr : CAt k f p) (hk : 1 ≤ k)
    (hf : ∀ᶠ x in 𝓝[shell 3] p, f x ∈ shell 3) :
    ∃ g, CAt k g (f p) ∧ g (f p) = p ∧ (∀ᶠ x in 𝓝[shell 3] p, g (f x) = x) ∧
      (∀ᶠ y in 𝓝[shell 3] (f p), g y ∈ shell 3 ∧ f (g y) = y) := by
  have h0 := ne_zero_of_mem_shell hp
  let F (x : X 3) := len x • f (ang x)
  have eq {x : X 3} (hx : x ∈ shell 3) : F x = f x := by
    simp only [F, ang_of_mem hx, len_of_mem_shell hx, one_smul]
  have lenEq : (fun x => len (F x)) =ᶠ[𝓝 p] len := by
    filter_upwards [(tendsto_ang_of_mem hp).eventually hf] with x hx
    simp only [F, len_smul, len_of_mem_shell hx, abs_len, mul_one]
  have hf₁ := hf.self_of_nhdsWithin hp
  have hr' : CAt k f (ang p) := by rwa [ang_of_mem hp]
  have hF : CAt k F p := (contDiffAt_len h0).smul
    (hr'.comp p (contDiffAt_ang h0))
  obtain ⟨g, hg⟩ := inverseAt hF hk rfl (by
    intro v hv
    have h := DFunLike.congr_fun (lenEq.fderiv_eq (𝕜 := ℝ)) v
    have hne : F p ≠ 0 := eq hp ▸ ne_zero_of_mem_shell hf₁
    rw [fderiv_fun_comp _ (differentiableAt_len hne) (hF.diff hk),
      ContinuousLinearMap.comp_apply, hv, map_zero, fderiv_len_ang h0, ang_of_mem hp] at h
    exact hs v h.symm ((shell_fderiv_congr hp (hF.diff hk) (hr.diff hk)
      (eventually_mem_nhdsWithin.mono fun _ hx => eq hx) h.symm).symm.trans hv))
  rw [eq hp] at hg
  refine ⟨g, hg.reg, hg.value, ?_, ?_⟩
  · filter_upwards [eventually_mem_nhdsWithin, hg.left.filter_mono nhdsWithin_le_nhds]
      with x hx he using eq hx ▸ he
  · filter_upwards [eventually_mem_nhdsWithin, (hg.right.and
      (hg.tendsto.eventually lenEq)).filter_mono nhdsWithin_le_nhds] with y hy he
    have hm : g y ∈ shell 3 := he.2.symm.trans (by rw [he.1, len_of_mem_shell hy])
    exact ⟨hm, eq hm ▸ he.1⟩

lemma localMap (hs : SkyRank f p) (hp : p ∈ shell 3) (hr : CAt 1 f p)
    (hf : ∀ᶠ x in 𝓝[shell 3] p, f x ∈ shell 3) :
    (∃ s ∈ 𝓝[shell 3] p, InjOn f s) ∧ map f (𝓝[shell 3] p) = 𝓝[shell 3] (f p) := by
  obtain ⟨g, hg, he, hl, hr'⟩ := hs.inverse hp hr le_rfl hf
  refine ⟨⟨_, hl, LeftInvOn.injOn (f₁' := g) fun _ hx => hx⟩, le_antisymm
    (tendsto_nhdsWithin_iff.mpr ⟨hr.continuousAt.continuousWithinAt, hf⟩) ?_⟩
  have ht : Tendsto g (𝓝[shell 3] (f p)) (𝓝[shell 3] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hr'.mono fun _ => And.left⟩
    nth_rw 2 [← he]
    exact hg.continuousAt.continuousWithinAt
  calc
    _ = map id _ := map_id.symm
    _ = map (f ∘ g) _ := (map_congr (hr'.mono fun _ => And.right)).symm
    _ ≤ _ := map_map ▸ map_mono ht

end SkyRank

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.avoid_finite_of_fderiv_ne
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} {B : Set F} (h : fderiv ℝ f x ≠ 0) (hb : B.Finite) :
    ∃ᶠ y in 𝓝 x, f y ∉ B := by
  by_contra! bad
  have d : DifferentiableAt ℝ f x :=
    not_not.mp fun n => h (fderiv_zero_of_not_differentiableAt n)
  have t := tendsto_nhdsWithin_iff.mpr ⟨d.continuousAt, bad⟩
  rw [hb.isDiscrete.nhdsWithin _ bad.self_of_nhds] at t
  have e : f =ᶠ[𝓝 x] fun _ => f x := tendsto_pure.mp t
  exact h (by rw [e.fderiv_eq, fderiv_fun_const]; rfl)

lemma exists_ortho (p : X 3) : ∃ x, p ⬝ᵥ x = 0 ∧ x ≠ 0 := by
  by_contra! h
  have hi : Injective (dotProductEquiv ℝ _ p) := (injective_iff_map_eq_zero _).mpr h
  simpa using LinearMap.finrank_le_finrank_of_injective hi

lemma SkyRank.fderiv_ne {f : X 3 → X 3} {p : X 3} (h : SkyRank f p) :
    fderiv ℝ f p ≠ 0 := by
  intro e
  obtain ⟨x, hx, hn⟩ := exists_ortho p
  exact hn (h x hx (by rw [e]; rfl))

lemma SkyRank.avoid {f : X 3 → X 3} {p : X 3} (h : SkyRank f p) {B : Set (X 3)} (hb : B.Finite) :
    ∃ᶠ q in 𝓝 p, f q ∉ B :=
  avoid_finite_of_fderiv_ne h.fderiv_ne hb

/-! ## Some limit helpers -/

section
variable {α : Type*} [TopologicalSpace α] {x y : ℋ α} {a b : α}

lemma cvK (a : α) : Cv a a := cv_const

lemma cvEq [T2Space α] (hx : Cv x a) (hy : Cv y b) (he : Ev (x = y)) : a = b :=
  tendsto_nhds_unique (hx.congr_ev he) hy

lemma cvEqK [T2Space α] (hx : Cv x a) (he : Ev (x = b)) : a = b :=
  cvEq hx cv_const he

lemma cv_ne [T2Space α] (hx : Cv x a) (hy : Cv y b) (he : a ≠ b) : Ev (x ≠ y) :=
  Ev.not_iff.mpr fun eq => he (cvEq hx hy eq)

end

lemma cvLe {x y : ℋ ℝ} {a b : ℝ} (hx : Cv x a) (hy : Cv y b) (he : Ev (x ≤ y)) : a ≤ b :=
  le_of_tendsto_of_tendsto hx hy he

lemma cvLt {x y : ℋ ℝ} {a b : ℝ} (hx : Cv x a) (hy : Cv y b) (he : a < b) : Ev (x < y) :=
  hx.eventually_lt hy he

section

variable {E : Type} [NormedAddCommGroup E] {x : ℋ E}

lemma cvUnit [ProperSpace E] (hx : Ev (‖x‖ = 1)) :
    ∃ a, Cv x a ∧ a ≠ 0 := by
  obtain ⟨a, ha, hc⟩ := exists_cv_mem (isCompact_sphere (0 : E) 1)
    (hx.mono (fun h => mem_sphere_zero_iff_norm.mpr h))
  exact ⟨a, hc, norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp ha]; exact one_ne_zero)⟩

variable [NormedSpace ℝ E]

lemma cv_space [FiniteDimensional ℝ E] {a : E} {S : Submodule ℝ E}
    (hx : Cv x a) (he : Ev (x ∈ S)) : a ∈ S :=
  hx.mem_closed S.closed_of_finiteDimensional he

/-- Establish convergence of vectors by rescaling to finite ones. -/
lemma cvLin [ProperSpace E] {target : E}
    (h : ∀ (c : ℋ ℝ) (d : ℝ) (a : E), Cv c d → Cv (c • x) a → a = d • target) :
    Cv x target := by
  let c : ℋ ℝ := ‖((1 : ℝ), x)‖⁻¹
  have unit : Ev (‖c • ((1 : ℝ), x)‖ = 1) :=
    .all (norm_smul_inv_norm (𝕜 := ℝ) fun e => one_ne_zero (congrArg Prod.fst e))
  obtain ⟨⟨d, a⟩, hcv, hne⟩ := cvUnit unit
  have hc : Cv c d := Cv.congr_ev hcv.fst_nhds (.all (mul_one c))
  obtain rfl := h c d a hc hcv.snd_nhds
  have hd : d ≠ 0 := fun e => hne (by rw [e, zero_smul]; rfl)
  nth_rw 1 [← inv_smul_smul₀ hd target]
  refine Cv.congr_ev ((hc.inv₀ hd).smul hcv.snd_nhds) ?_
  evt [cv_ne hc cv_const hd] with hne'
  exact inv_smul_smul₀ hne' x

end

lemma cv_dot {n : ℕ} {x y : ℋ (X n)} {u v : X n} (hx : Cv x u) (hy : Cv y v) :
    Cv (x ⬝ᵥ y) (u ⬝ᵥ v) :=
  Cv.post (hx.prodMk_nhds hy) (f := fun z => z.1 ⬝ᵥ z.2)
    ((continuous_fst.dotProduct continuous_snd).tendsto (u, v))

lemma cv_eval {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : ℋ (E →L[ℝ] F)} {x : ℋ E} {M : E →L[ℝ] F} {y : E}
    (h : Cv L M) (hx : Cv x y) : Cv (L x) (M y) :=
  Cv.post (h.prodMk_nhds hx) (f := fun z => z.1 z.2)
    ((continuous_fst.clm_apply continuous_snd).tendsto (M, y))

end Cyl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
