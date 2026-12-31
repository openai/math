module

public import OAI.NumberTheory.Langlands.AEB.Model
public import OAI.NumberTheory.Langlands.AutVolume
import OAI.NumberTheory.Langlands.AutTwist
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.NumberTheory.Langlands.RealizationBasic

/-!
# Realization manipulations for HC modules

* A complex twist can always be reduced to a real twist by
  absorbing its imaginary part into the unitary label.
* The vector and normalization properties for charge.

For normalization see also `ArithmeticShtukas.Vectors`; here keeping K-finiteness.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AEB.Model

open Langlands

set_option autoImplicit false

open Langlands.MGL _root_.MeasureTheory
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)

variable {K : Subgroup (ArchGL n F)}
  {W : Submodule ℂ (MGL n (Adele F) → ℂ)}
  {π π' : UCusp F n} {s : ℂ}

/-! ### Absorbing the imaginary part -/

set_option backward.isDefEq.respectTransparency.types false in
private def pull {σ σ' : HilbRep G} (r : CuspRealization σ)
    (L : σ' →ₗᵢ[ℂ] σ) (h : σ'.Intertwines σ L) :
    CuspRealization σ' where
  toAutoRealization := r.pull L.toContinuousLinearMap h
  cusp v := by rw [AutoRealization.pull_form]; exact r.cusp _
  memLp v := by rw [AutoRealization.pull_form]; exact r.memLp _
  inner v w := by
    rw [AutoRealization.pull_form, AutoRealization.pull_form, ← r.inner]
    exact (L.inner_map_map _ _).symm

lemma pullback (t : ℝ) (r : CuspRealization (π.shift t).rep) :
    ∃ r' : CuspRealization π.rep, ∀ v, ∃ w, twist (Complex.I * t) (r'.form v) = r.form w := by
  let a := Complex.I * t
  let χ := HeckeChar.normPow F a
  let ω := χ.comp (classDet n F)
  have hu : χ.IsUnitary := fun x => by rw [HeckeChar.norm_normPow]; simp [a]
  have val (g : G) : (ω g : ℂ) = nu a g := coe_normPow ..
  have h : HilbRep.LevelTrivial ω := by
    constructor
    · filter_upwards [eventually_nu a] with _ h using Units.ext ((val _).trans h)
    · exact fun _ _ _ hk => Units.ext ((val _).trans (nu_level _ hk))
  have hi : (π.rep.twist ω).IsIso (π.shift t).rep := (π.rep_twist χ hu).symm
  obtain ⟨e, he⟩ := hi
  let r₁ := pull r e.toLinearIsometry he
  refine ⟨r₁.untwist h hu, fun v => ?_⟩
  let v₁ := π.rep.aTwist _ h v
  obtain ⟨w, hw⟩ : ∃ w, r₁.form v₁ = r.form w := ⟨_, r.pull_form _ _ _⟩
  refine ⟨w, ?_⟩
  rw [← hw]
  funext g
  rw [twist_apply]
  change nu a g * (r₁.toAutoRealization.untwist h).form v g = _
  rw [AutoRealization.form_untwist, ← val]
  change (ω g : ℂ) * (↑((ω g)⁻¹) * _) = r₁.form v₁ g
  rw [Units.val_inv_eq_inv_val, mul_inv_cancel_left₀ (ω g).ne_zero]

section
variable [CuspDecay] [NeZero n] [HaveHC n F]

lemma pull_shift (hK : MaxCompact K) {t : ℝ} (h : Model K W (π.shift t) s) :
    Model K W π (s + Complex.I * t) := by
  have hW := (h.hc hK).simple
  obtain ⟨r, e⟩ := h
  obtain ⟨r', pull⟩ := pullback t r
  refine ⟨r', ?_⟩
  let V := (space K r').map (twist (s + Complex.I * t))
  have hV : Model K V π (s + Complex.I * t) := ⟨r', rfl⟩
  have simpV := (hV.hc hK).simple
  refine (hW.eq_of ?_ simpV.stable simpV.ne).symm
  unfold V
  rw [e, ← map_map_twist]
  refine Submodule.map_mono ?_
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  obtain ⟨w, hw⟩ := pull v
  refine ⟨w, (kFinite_form r w).mp ?_, hw.symm⟩
  rw [← hw]
  exact ((kFinite_form r' v).mpr hv).twisted _

public lemma absorb (hK : MaxCompact K) (h : Model K W π s) :
    Model K W (π.shift s.im) s.re := by
  have g : Model K W ((π.shift s.im).shift (-s.im)) s := by
    rwa [UCusp.shift_shift, add_neg_cancel, UCusp.shift_zero]
  have : s + Complex.I * ((-s.im : ℝ) : ℂ) = s.re := by apply Complex.ext <;> simp
  exact this ▸ pull_shift hK g
end

/-! ### Charge -/

lemma descends (hc : π.Centered) (r : CuspRealization π.rep) (v : π.rep.ASmooth) :
    ∃ Φ : AutoSpace n F → ℂ, Φ ∘ toAuto = r.form v ∧ Continuous Φ := by
  choose g hg using (toAuto_surjective (n := n) (F := F))
  have e : (r.form v ∘ g) ∘ toAuto = r.form v := by
    funext x
    obtain ⟨γ, t, e⟩ := toAuto_eq.mp (hg (toAuto x))
    rw [Function.comp_apply, Function.comp_apply, ← e, mul_assoc, r.rational, r.split_inv hc]
  exact ⟨_, e, isOpenQuotientMap_toAuto.isQuotientMap.continuous_iff.mpr
    (e.symm ▸ r.continuous v)⟩

public lemma vector (h : Model K W π 0) (hc : π.Centered) (f) (hf : f ∈ W) :
    ∃ Φ : AutoSpace n F → ℂ, Φ ∘ toAuto = f ∧ Continuous Φ ∧ IsCuspidal f ∧
      ∃ v : π.rep.ASmooth, ∀ g,
        l2Corr f g = ⟪π.rep.aVal v, π.rep.ρ g (π.rep.aVal v)⟫_ℂ := by
  obtain ⟨r, rfl⟩ := model_zero.mp h
  obtain ⟨v, _, rfl⟩ := hf
  obtain ⟨Φ, e, hΦ⟩ := descends hc r v
  refine ⟨Φ, e, hΦ, r.cusp v, v, fun g => ?_⟩
  rw [← π.rep.aVal_aρ, r.inner, l2Corr]
  simp_rw [r.form_mul]

public lemma normalized [HasFiniteVolume] [NeZero n] [HaveHC n F]
    (hK : MaxCompact K) (h : Model K W π 0) (hc : π.Centered) :
    ∃ Φ : AutoSpace n F → ℂ, Φ ∘ toAuto ∈ W ∧ Continuous Φ ∧
      ∫ x, conj (Φ x) * Φ x ∂((spaceMeasure n F Set.univ)⁻¹ • spaceMeasure n F) = 1 := by
  obtain ⟨r, rfl⟩ := model_zero.mp h
  let m := (spaceMeasure n F Set.univ).toReal
  have hp : 0 < m := ENNReal.toReal_pos
    (isOpen_univ.measure_pos _ Set.univ_nonempty).ne' (measure_ne_top _ _)
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (HaveHC.simple hK π.base).ne
  let t := Real.sqrt m / ‖π.rep.aVal v‖
  let w := (t : ℂ) • v
  have e : ‖π.rep.aVal w‖ = Real.sqrt m := by
    have : ‖π.rep.aVal v‖ ≠ 0 := by
      rwa [norm_ne_zero_iff, ← map_zero π.rep.aVal, Ne, π.rep.aVal_injective.eq_iff]
    unfold w t
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ this]
  obtain ⟨Φ, hw, hΦ⟩ := descends hc r w
  refine ⟨Φ, ⟨w, Submodule.smul_mem _ _ hv, hw.symm⟩, hΦ, ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_inv, Complex.real_smul, Complex.ofReal_inv,
    spaceMeasure, integral_map measurable_toAuto.aemeasurable]
  · change (m : ℂ)⁻¹ * (∫ x, conj ((Φ ∘ toAuto) x) * (Φ ∘ toAuto) x ∂autoMeasure n F) = 1
    rw [hw, ← r.inner, inner_self_eq_norm_sq_to_K, e, ← RCLike.ofReal_pow, Real.sq_sqrt hp.le]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')
  · exact (hΦ.star.mul hΦ).aestronglyMeasurable

end OAI.NumberTheory.Langlands.AEB.Model
