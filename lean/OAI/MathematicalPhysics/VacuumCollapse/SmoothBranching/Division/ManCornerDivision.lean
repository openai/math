module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Division at a corner

Divide by a simple defining function `f`, in the presence of a transverse
boundary. We do it by replacing `g` by a field vanishing on `f = 0` also
through that boundary.

For instance the differential of `g` at the corner vanishes on the whole
kernel of `df`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `W` locally has at most a single boundary transverse to `f`. -/
@[expose] public def Corner (k : ℕ∞ω) (f : E → ℝ) (W : Set E) (x : E) : Prop :=
  W ∈ 𝓝 x ∨ ∃ ψ : E → ℝ, ContDiffAt ℝ k ψ x ∧
    (∃ v, fderiv ℝ f x v = 0 ∧ fderiv ℝ ψ x v ≠ 0) ∧
    ∀ᶠ y in 𝓝 x, y ∈ W ↔ 0 ≤ ψ y

variable {k : ℕ∞ω} {f ψ : E → ℝ} {g : E → F} {W : Set E} {x : E}

public lemma Corner.of_le {n : ℕ∞ω} (h : Corner k f W x) (hn : n ≤ k) :
    Corner n f W x := by
  rcases h with h | ⟨ψ, hc, rest⟩
  · exact .inl h
  · exact .inr ⟨ψ, hc.of_le hn, rest⟩

lemma surj {L : E →L[ℝ] ℝ} (h : L ≠ 0) : Function.Surjective L :=
  LinearMap.surjective_of_ne_zero (show L.toLinearMap ≠ 0 from
    fun e => by
      have h' := DFunLike.congr_fun e
      exact h (ContinuousLinearMap.ext h'))

variable [FiniteDimensional ℝ E]

lemma retract (hk : k ≠ 0) (hf : ContDiffAt ℝ k f x) (hc : ContDiffAt ℝ k ψ x)
    (hz : f x = 0) (hn : fderiv ℝ f x ≠ 0)
    (ht : ∃ v, fderiv ℝ f x v = 0 ∧ fderiv ℝ ψ x v ≠ 0) :
    ∃ r : E → E, ContDiffAt ℝ k r x ∧ ∀ᶠ y in 𝓝 x,
      (f y = 0 → r y = y) ∧ f (r y) = 0 ∧ ψ (r y) = ψ y := by
  obtain ⟨b, fb, pb⟩ : ∃ b, fderiv ℝ f x b = 0 ∧ fderiv ℝ ψ x b = 1 := by
    obtain ⟨v, hv, hn⟩ := ht
    refine ⟨(fderiv ℝ ψ x v)⁻¹ • v, ?_, ?_⟩
    · rw [map_smul, hv, smul_zero]
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hn]
  obtain ⟨a, fa, pa⟩ : ∃ a, fderiv ℝ f x a = 1 ∧ fderiv ℝ ψ x a = 0 := by
    obtain ⟨v, hv⟩ := surj hn 1
    refine ⟨v - (fderiv ℝ ψ x v) • b, ?_, ?_⟩
    · rw [map_sub, hv, map_smul, fb, smul_zero, sub_zero]
    · rw [map_sub, map_smul, pb, smul_eq_mul, mul_one, sub_self]
  let H (p : E × ℝ × ℝ) := p.1 + (p.2.1 • a + p.2.2 • b)
  let S (p : E × ℝ × ℝ) := (f (H p), ψ (H p) - ψ p.1)
  have hzH : H (x, 0) = x := by simp [H]
  have hzS : S (x, 0) = (0, 0) := by simp [S, hzH, hz]
  have hH : ContDiff ℝ k H :=
    contDiff_fst.add ((contDiff_snd.fst.smul contDiff_const).add
      (contDiff_snd.snd.smul contDiff_const))
  have hf' : ContDiffAt ℝ k f (H (x, 0)) := by rwa [hzH]
  have hc' : ContDiffAt ℝ k ψ (H (x, 0)) := by rwa [hzH]
  have hS : ContDiffAt ℝ k S (x, 0) :=
    (hf'.comp _ hH.contDiffAt).prodMk ((hc'.comp _ hH.contDiffAt).sub
      (hc.comp (x, 0) contDiffAt_fst))
  have hi : (fderiv ℝ S (x, 0) ∘L .inr ℝ _ _).IsInvertible := by
    have dH : HasFDerivAt (𝕜 := ℝ) H _ (x, 0) :=
      hasFDerivAt_fst.add ((hasFDerivAt_snd.fst.smul_const a).add
        (hasFDerivAt_snd.snd.smul_const b))
    have dS : HasFDerivAt S _ (x, 0) :=
      ((hf'.differentiableAt hk).hasFDerivAt.comp _ dH).prodMk
        (((hc'.differentiableAt hk).hasFDerivAt.comp _ dH).sub
          ((hc.differentiableAt hk).hasFDerivAt.comp (x, 0) hasFDerivAt_fst))
    rw [dS.fderiv]
    refine ⟨.refl ℝ _, ContinuousLinearMap.ext fun ⟨s, t⟩ => ?_⟩
    change (s, t) = (fderiv ℝ f (H (x, 0)) (0 + (s • a + t • b)),
      fderiv ℝ ψ (H (x, 0)) (0 + (s • a + t • b)) - fderiv ℝ ψ x 0)
    simp [hzH, fa, fb, pa, pb]
  let α := hS.implicitFunction hk hi
  refine ⟨fun y => H (y, α y), hH.contDiffAt.comp x
    (contDiffAt_id.prodMk (hS.contDiffAt_implicitFunction hk hi)), ?_⟩
  have h : Tendsto (fun y => (y, (0 : ℝ × ℝ))) (𝓝 x) (𝓝 (x, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [h.eventually (hS.eventually_apply_eq_iff_implicitFunction hk hi),
    hS.eventually_apply_implicitFunction hk hi] with y hr he
  refine ⟨fun hy => ?_, congrArg Prod.fst (he.trans hzS),
    sub_eq_zero.mp (congrArg Prod.snd (he.trans hzS))⟩
  have : α y = 0 := hr.mp (by rw [hzS]; simp [S, H, hy])
  simp [this, H]

lemma same_derivative (hc : ContDiffAt ℝ 1 ψ x) (hn : fderiv ℝ ψ x ≠ 0) (hx : 0 ≤ ψ x)
    {h : E → F} (hg : ContDiffAt ℝ 1 g x) (hh : ContDiffAt ℝ 1 h x)
    (he : ∀ᶠ y in 𝓝 x, 0 ≤ ψ y → g y = h y) :
    fderiv ℝ g x = fderiv ℝ h x := by
  have hf : ∃ᶠ y in 𝓝 x, ψ x < ψ y := by
    have hm := (hc.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.mpr (surj hn))
    exact frequently_map.mp (hm.symm ▸ frequently_gt_nhds (ψ x))
  refine tendsto_nhds_unique_of_frequently_eq (hg.continuousAt_fderiv one_ne_zero)
    (hh.continuousAt_fderiv one_ne_zero) ?_
  apply (hf.and_eventually ((hc.eventually (by decide)).and he.eventually_nhds)).mono
  rintro y ⟨hy, hc, he⟩
  have e : g =ᶠ[𝓝 y] h := by
    filter_upwards [he, hc.continuousAt.eventually (lt_mem_nhds (hx.trans_lt hy))]
      using fun z hz h => hz h.le
  exact e.fderiv_eq

lemma replace (hk : 1 ≤ k)
    (hf : ContDiffAt ℝ k f x) (hz : f x = 0) (hn : fderiv ℝ f x ≠ 0)
    (hg : ContDiffAt ℝ k g x) (h : Corner k f W x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ W → f y = 0 → g y = 0) :
    ∃ u : E → F, ContDiffAt ℝ k u x ∧
      (∀ᶠ y in 𝓝 x, f y = 0 → u y = 0) ∧
      (∀ᶠ y in 𝓝 x, y ∈ W → g y = u y ∧ fderiv ℝ g y = fderiv ℝ u y) := by
  rcases h with hw | ⟨ψ, hc, ht, hw⟩
  · exact ⟨g, hg, (he.and hw).mono fun _ h => h.1 h.2,
      .of_forall fun _ _ => ⟨rfl, rfl⟩⟩
  obtain ⟨r, hr, er⟩ := retract ((by decide : (0 : ℕ∞ω) < 1).trans_le hk).ne'
    hf hc hz hn ht
  have ex := er.self_of_nhds.1 hz
  let u := g - g ∘ r
  have hu : ContDiffAt ℝ k u x :=
    hg.sub (ContDiffAt.comp x (by rwa [ex]) hr)
  refine ⟨u, hu, er.mono fun y h fy => by simp [u, h.1 fy], ?_⟩
  have e : ∀ᶠ y in 𝓝 x, 0 ≤ ψ y → g y = u y := by
    have ht := hr.continuousAt.tendsto; rw [ex] at ht
    filter_upwards [er, ht.eventually hw, ht.eventually he] with y er hw he hy
    have z := he (hw.mpr (er.2.2.ge.trans' hy)) er.2.1
    simp [u, z]
  have hn : fderiv ℝ ψ x ≠ 0 := by
    obtain ⟨v, -, hv⟩ := ht
    intro h; exact hv (by rw [h]; rfl)
  filter_upwards [hw, (hg.of_le hk).eventually (by decide),
    (hu.of_le hk).eventually (by decide), (hc.of_le hk).eventually (by decide),
    ((hc.of_le hk).continuousAt_fderiv one_ne_zero).eventually_ne hn,
    e.eventually_nhds] with y hw hg hu hc hn e hy
  exact ⟨e.self_of_nhds (hw.mp hy), same_derivative hc hn (hw.mp hy) hg hu e⟩

variable [CompleteSpace F]

public lemma Corner.divide (h : Corner (k + 1) f W x) (hk : k ≤ ∞) (hx : x ∈ W)
    (hf : ContDiffAt ℝ (k + 1) f x) (hz : f x = 0) (hn : fderiv ℝ f x ≠ 0)
    (hg : ContDiffAt ℝ (k + 1) g x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ W → f y = 0 → g y = 0) :
    ContDiffWithinAt ℝ k (quot f g) W x ∧
      ∀ᶠ y in 𝓝 x, y ∈ W → f y = 0 →
        ∀ v, fderiv ℝ g y v = fderiv ℝ f y v • quot f g y := by
  have hk1 : 1 ≤ k + 1 := le_add_self
  obtain ⟨u, hu, he, hgu⟩ := replace hk1 hf hz hn hg h he
  have eq : ∀ᶠ y in 𝓝 x, y ∈ W → quot f g y = quot f u y :=
    hgu.mono fun y h hy => by unfold quot; rw [(h hy).1, (h hy).2]
  refine ⟨(contDiffAt_quot hk hf hu hn he).contDiffWithinAt.congr_of_eventuallyEq
    (eventually_nhdsWithin_iff.mpr eq) (eq.self_of_nhds hx), ?_⟩
  filter_upwards [(hf.of_le hk1).eventually (by decide), (hu.of_le hk1).eventually (by decide),
    (hf.continuousAt_fderiv (by simp)).eventually_ne hn,
    he.eventually_nhds, hgu, eq] with y hf hu hn he hgu eq hy fy
  rw [(hgu hy).2, eq hy]
  exact fderiv_eq_smul_quot hf fy hn (hu.differentiableAt one_ne_zero) he

public lemma Corner.fderiv_eq (h : Corner 1 f W x) (hx : x ∈ W)
    (hf : ContDiffAt ℝ 1 f x) (hz : f x = 0) (hn : fderiv ℝ f x ≠ 0)
    (hg : ContDiffAt ℝ 1 g x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ W → f y = 0 → g y = 0) :
    ∀ v, fderiv ℝ g x v = fderiv ℝ f x v • quot f g x := by
  rw [← zero_add (1 : ℕ∞ω)] at h hf hg
  exact (h.divide (by decide) hx hf hz hn hg he).2.self_of_nhds hx hz

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division
