module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Cusp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Frames

/-!
Filter and convergence utilities at cusps.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate
open Function.Periodic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {w : ι → ℤ} {B M : Matrix ι ι ℂ} {F : ℂ → Fil ι}


lemma high_iff {P : ℂ → Prop} :
    (∀ᶠ z in high, P z) ↔ ∃ y : ℝ, ∀ z : ℂ, y ≤ z.im → P z := by
  rw [eventually_comap, eventually_atTop]
  exact ⟨fun ⟨y,h⟩ => ⟨y,fun z hz => h _ hz z rfl⟩,
    fun ⟨y,h⟩ => ⟨y,fun u hu z he => h z (he.symm ▸ hu)⟩⟩

lemma high_im : Tendsto Complex.im high atTop := tendsto_comap

lemma high_add (a : ℂ) : Tendsto (fun z => z + a) high high := by
  apply tendsto_comap_iff.mpr
  simpa [Function.comp_def] using tendsto_atTop_add_const_right _ a.im high_im

lemma high_ray : Tendsto (fun y : ℝ => Complex.I * y) atTop high := by
  simpa [high, tendsto_comap_iff, Function.comp_def] using (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)

lemma high_neBot : high.NeBot := high_ray.neBot

lemma high_qParam {e : ℕ} (h : 0 < e) : Tendsto (qParam e) high (𝓝 0) :=
  (qParam_tendsto (by exact_mod_cast h)).mono_right nhdsWithin_le_nhds

lemma sector_le_high (a : ℝ) : sector a ≤ high := inf_le_left

lemma sector_im (a : ℝ) : Tendsto Complex.im (sector a) atTop :=
  high_im.mono_left (sector_le_high a)

lemma sector_re (a : ℝ) : ∀ᶠ z in sector a, |z.re| ≤ a * z.im := by
  simp [sector, eventually_inf_principal]

lemma sector_norm (a : ℝ) : ∀ᶠ z in sector a, ‖z‖ ≤ (a + 1) * z.im := by
  filter_upwards [sector_re a, (sector_im a).eventually (eventually_ge_atTop 0)] with z hz hi
  apply z.norm_le_abs_re_add_abs_im.trans
  rw [abs_of_nonneg hi, add_mul, one_mul]
  gcongr

lemma sector_ray {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun y : ℝ => Complex.I * y) atTop (sector a) := by
  refine tendsto_inf.mpr ⟨high_ray, tendsto_principal.mpr ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
  simpa using mul_nonneg ha hy

lemma sector_neBot {a : ℝ} (ha : 0 ≤ a) : (sector a).NeBot :=
  (sector_ray ha).neBot

/-- Pushing a twisted framed flag by the inverse untwists its frame. -/
lemma Frames.unpush {F : Fil ι} {g : Matrix ι ι ℂ}
    (hg : Frames w F (M * g)) : Frames w (pushFil M⁻¹ F) g := by
  obtain ⟨x,hx⟩ := isUnit_iff_exists_inv.mp hg.isUnit
  rw [mul_assoc] at hx
  have hM := IsUnit.of_mul_eq_one _ hx
  have h := hg.push (mat_inv_unit hM)
  rwa [← mul_assoc, mat_inv_mul hM, one_mul] at h

lemma IsLimitFil.unique {G G' : Fil ι} (h : IsLimitFil w M F G) (h' : IsLimitFil w M F G') :
    G = G' := by
  obtain ⟨g,g₀,hg₀,hg,h⟩ := h
  obtain ⟨g',g₀',hg₀',hg',h'⟩ := h'
  have := high_neBot
  have hu : Frames w G g₀' :=
    hg₀.change_of_tendsto (G := fun z => pushFil (twist M z)⁻¹ (F z))
      hg (h.mono fun _ h => h.unpush) hg' hg₀'.isUnit (h'.mono fun _ h => h.unpush)
  exact hu.flag.trans hg₀'.flag.symm

theorem IsLimitFil.eq {G : Fil ι} (h : IsLimitFil w M F G) :
    limitFil w M F = G :=
  (Classical.epsilon_spec ⟨G,h⟩).unique h

variable {e : ℕ} {g : ℂ → Matrix ι ι ℂ}

lemma ArcFrames.isLimitFil (hg : ArcFrames w M F e g) (he : 0 < e) :
    IsLimitFil w M F (limitFil w M F) :=
  ⟨_, _, hg.limit, hg.analytic.continuousAt.tendsto.comp (high_qParam he), hg.event⟩

lemma arcFrames_intro (he : 0 < e) (hg : AnalyticAt ℂ g 0) (hu : IsUnit (g 0))
    (h : ∀ᶠ z in high, Frames w (F z) (twist M z * g (qParam e z))) :
    ArcFrames w M F e g := by
  have hl : IsLimitFil w M F (colFil w (g 0)) :=
    ⟨_, _, frames_colFil w hu, hg.continuousAt.tendsto.comp (high_qParam he), h⟩
  exact ⟨⟨hu,hl.eq⟩,hg,h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
