module

public import OAI.NumberTheory.Langlands.AEB.Center
public import OAI.NumberTheory.Langlands.AEB.API
import OAI.NumberTheory.Langlands.AutCentral
import OAI.NumberTheory.Langlands.RealizationSmooth
import OAI.NumberTheory.Langlands.BasicTop
import OAI.NumberTheory.Langlands.GNS
import OAI.NumberTheory.Langlands.HilbRep.Intertwines.SchurIso

/-!
# HC dictionary on spectral models

Models are HC, with labels (unitary cuspidal representation and real twist)
identifiable independently of realization. Also characterization of unitary
and centered labels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AEB

set_option autoImplicit false

open Filter Topology MGL
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)
local notation "A" => ArchGL n F

local notation "Z" => scalar (Fin n)

variable {K : Subgroup (ArchGL n F)}
  {W : Submodule ℂ (MGL n (Adele F) → ℂ)}
  {π π' : UCusp F n} {s : ℂ}

/-! ### Realization -/

section

variable {σ : HilbRep (MGL n (Adele F))}

def inc : fin K σ →ₗ[ℂ] σ :=
  σ.aVal.toLinearMap.comp (fin K σ).subtype

lemma inc_injective : Function.Injective (inc (K := K) (σ := σ)) :=
  σ.aVal_injective.comp Subtype.val_injective

lemma step_zero (i : Cmd K) : step K σ i 0 = 0 := by
  cases i <;> exact map_zero _

variable (r : CuspRealization σ)

lemma right_form (g : G) (v : σ.ASmooth) :
    right g (r.form v) = r.form (σ.aρ g v) :=
  funext fun _ => r.form_mul ..

lemma form_step (i : Cmd K) (v : σ.ASmooth) :
    r.form (step K σ i v) = act K i (r.form v) := by
  cases i with
  | rt => exact (right_form ..).symm
  | lie X =>
    funext g
    have h := congrFun (r.leftItr_ofArch v g [X]) 1
    simpa only [map_one, mul_one] using! h.symm

lemma kFinite_form (v : σ.ASmooth) :
    KFinite K (r.form v) ↔ v ∈ fin K σ := by
  let O (k : K) := σ.aρ (ofArch k.val) v
  simp only [KFinite, right_form]
  change (Submodule.span ℂ (Set.range (r.form ∘ O))).FG ↔ _
  rw [← fg_span_iff O r.form_injective,
    fg_span_iff O (T := σ.aVal.toLinearMap) σ.aVal_injective]
  change (Submodule.span ℂ (Set.range fun k : K => σ.aVal (σ.aρ _ v))).FG ↔ _
  simp only [HilbRep.aVal_aρ]
  rfl

end

lemma model_zero :
    Model K W π 0 ↔ ∃ r : CuspRealization π.rep, W = space K r := by
  simp only [Model, map_twist_zero]

lemma model_space (r : CuspRealization π.rep) : Model K (space K r) π 0 :=
  model_zero.mpr ⟨r, rfl⟩

namespace Model

lemma iso (h : Model K W π 0) :
    Iso (step K π.rep) (act K) (fin K π.rep) W := by
  obtain ⟨r, rfl⟩ := model_zero.mp h
  exact Iso.map r.form_injective fun i v _ => form_step r i v

lemma cancel (h : Model K W π s) :
    Model K (W.map (twist (-s))) π 0 := by
  simpa only [neg_add_cancel] using h.twisted (-s)

/-! ### Models are HC -/

section
variable [CuspDecay] [NeZero n]

lemma rapid (h : Model K W π s) (f) (hf : f ∈ W) (d : ℕ) :
    ∃ C : ℝ, ∀ g, ‖f g‖ * qheight (centered g) ^ d ≤ C * detNorm g ^ s.re := by
  obtain ⟨r, rfl⟩ := h
  obtain ⟨_, ⟨v, _, rfl⟩, rfl⟩ := hf
  obtain ⟨m, hm, hv⟩ := π.rep.exists_level v
  obtain ⟨i, C, _, h⟩ :=
    CuspDecay.rapid r.toAutoRealization π.unitary r.cusp d hm
  refine ⟨C * π.rep.aSemi i v, fun g => ?_⟩
  rw [twist_apply, norm_mul, ← norm_nu, mul_assoc, mul_comm _ ‖nu s g‖]
  exact mul_le_mul_of_nonneg_left (h v hv g) (norm_nonneg _)

lemma uniform (h : Model K W π s) :
    ∃ d : ℕ, ∀ f ∈ W, ∃ C : ℝ, 0 < C ∧ ∀ g, ‖f g‖ ≤ C * height g ^ d := by
  obtain ⟨d, hd⟩ := nu_bound n F s
  refine ⟨d, fun f hf => ?_⟩
  obtain ⟨C, hC⟩ := h.rapid f hf 0
  have hp : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨_, hp, fun g => le_trans ?_
    (mul_le_mul (le_max_right ..) (hd g) (norm_nonneg _) hp.le)⟩
  simpa only [pow_zero, mul_one, norm_nu] using hC g

lemma hc [HaveHC n F] (hK : MaxCompact K) (h : Model K W π s) :
    HC K W := by
  obtain ⟨r, rfl⟩ := h
  have m : Model K (space K r) π 0 := model_space r
  apply HC.twisted
  refine ⟨(HaveHC.simple hK π.base).iso m.iso, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨d, hd⟩ := m.uniform
    obtain ⟨C, hp, hb⟩ := hd f hf
    obtain ⟨v, _, rfl⟩ := hf
    refine ⟨r.continuous v, fun γ g => r.rational .., r.cusp _, ?_, d, C, hp, hb⟩
    filter_upwards [π.rep.mem_aSub.mp v.property] with k hk
    have : π.rep.aρ k.val v = v := π.rep.aVal_injective ((π.rep.aVal_aρ ..).trans hk)
    rw [right_form, this]
  · rintro _ ⟨v, _, rfl⟩; exact r.smooth_ofArch v
  · rintro _ ⟨v, hv, rfl⟩; exact (kFinite_form r v).mpr hv

end

/-! ### Center readout -/

def character (π : UCusp F n) (s : ℂ) (z : Idele F) : ℂ :=
  nu s (Z z) * (π.central.onIdele z : ℂ)

lemma weight (h : Model K W π s) : HasWeight W (character π s) where
  continuous :=
    ((continuous_nu s).comp continuous_scalar).mul
      (Units.continuous_val.comp π.central.onIdele.continuous)
  value z f hf := by
    obtain ⟨r, rfl⟩ := h
    obtain ⟨_, ⟨v, _, rfl⟩, rfl⟩ := hf
    have : π.rep.aρ (Z z) v = (π.central.onIdele z : ℂ) • v := by
      apply π.rep.aVal_injective
      rw [π.rep.aVal_aρ, map_smul, π.ρ_scalar]
    rw [right_twist, right_form, this, map_smul, map_smul, smul_smul, character]

variable [NeZero n]

private lemma norm_split (π : UCusp F n) (u : ℝ) (t : Multiplicative ℝ) :
    ‖character π u (splitUnit n F t)‖ = Real.exp (t.toAdd * u) := by
  rw [character, norm_mul, norm_nu,
    show ‖(π.central.onIdele _ : ℂ)‖ = 1 from π.central_unitary _, mul_one]
  change detNorm (split n F t) ^ _ = _
  rw [detNorm_split, Complex.ofReal_re, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]

private lemma read (π : UCusp F n) (u : ℝ) :
    ‖character π u (splitUnit n F (.ofAdd 1))‖ = Real.exp u := by
  simpa using norm_split π u (.ofAdd 1)

variable [CuspDecay] [HaveHC n F] (hK : MaxCompact K)
include hK

lemma split_unitary {u : ℝ} (h : Model K W π u) :
    (∀ f ∈ W, ∀ t g, ‖f (split n F t * g)‖ = ‖f g‖) ↔ u = 0 := by
  constructor
  · intro e
    obtain ⟨f, hf, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h.hc hK).simple.ne
    obtain ⟨g, hg⟩ := Function.ne_iff.mp hn
    have hz := e f hf (.ofAdd 1) g
    rw [h.weight.split_value hf, norm_mul, read] at hz
    apply Real.exp_injective
    rw [Real.exp_zero]
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hg) (hz.trans (one_mul _).symm)
  · rintro rfl f hf t g
    rw [h.weight.split_value hf, norm_mul, norm_split, mul_zero, Real.exp_zero, one_mul]

lemma centered {u : ℝ} (h : Model K W π u) :
    Centered W ↔ π.Centered ∧ u = 0 := by
  constructor
  · intro c
    obtain rfl := (h.split_unitary hK).mp (fun f hf t g => congrArg _ (c f hf t g))
    rw [Complex.ofReal_zero] at h
    obtain ⟨r, rfl⟩ := model_zero.mp h
    refine ⟨fun t => ContinuousLinearMap.ext
      ((HaveHC.dense hK π.base).induction_on · ?_ ?_), rfl⟩
    · exact isClosed_eq (π.rep.ρ _).continuous continuous_id
    · intro v
      change π.rep.ρ _ (π.rep.aVal v.val) = π.rep.aVal v.val
      rw [← π.rep.aVal_aρ, π.rep.aVal_injective.eq_iff]
      apply r.form_injective
      exact funext fun g => by
        rw [← r.form_mul, ← (split_commute ..).eq]
        exact c _ ⟨v.val, v.property, rfl⟩ t g
  · rintro ⟨c, rfl⟩
    rw [Complex.ofReal_zero] at h
    obtain ⟨r, rfl⟩ := model_zero.mp h
    rintro _ ⟨v, _, rfl⟩
    exact r.split_inv c _

lemma unitarizable {u : ℝ} (h : Model K W π u) : Unitarizable K W ↔ u = 0 := by
  constructor
  · intro hu
    apply Real.exp_injective
    rw [Real.exp_zero, ← read π]
    exact h.weight.unitary (h.hc hK) hu _
  · rintro rfl
    rw [Complex.ofReal_zero] at h
    obtain ⟨e, he⟩ := h.iso.symm (HaveHC.simple hK π.base).stable
    let T := inc.comp e.toLinearMap
    have inj : Function.Injective T := inc_injective.comp e.injective
    let b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ := ((innerₛₗ ℂ).compl₂ T).comp T
    have eq f g : b f g = ⟪π.rep.aVal (e f).val, π.rep.aVal (e g).val⟫_ℂ := rfl
    refine ⟨b, fun _ _ => inner_conj_symm _ _, ?_, ?_, ?_⟩
    · intro f hf
      have : 0 < ‖T f‖ := norm_pos_iff.mpr (by rwa [← map_zero T, Ne, inj.eq_iff])
      change 0 < RCLike.re ⟪T f, T f⟫_ℂ
      rw [inner_self_eq_norm_sq]
      positivity
    · intro g hg f f' v v' hf hf'
      rw [eq, eq, ← he (.rt g hg) f v hf, ← he (.rt g hg) f' v' hf',
        step, HilbRep.aVal_aρ, HilbRep.aVal_aρ]
      exact π.unitary.inner ..
    · intro X f f' v v' hf hf'
      rw [eq, eq, ← he (.lie X) f v hf, ← he (.lie X) f' v' hf']
      exact HaveHC.skew π.base X _ _

/-! ### Isomorphisms -/

omit [NeZero n] [CuspDecay] in
private lemma eqπ (i : Iso (step K π.rep) (step K π'.rep)
    (fin K π.rep) (fin K π'.rep)) : π = π' := by
  obtain ⟨e, he⟩ := i
  obtain ⟨T, hT, ht⟩ := HaveHC.extend hK π.base π'.base e he
  have hn : T ≠ 0 := by
    have := (HaveHC.simple hK π'.base).nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : fin K π'.base.rep)
    obtain ⟨x, rfl⟩ := e.surjective x
    rintro rfl
    exact hx (inc_injective ((ht x).symm.trans (map_zero _).symm))
  exact UCusp.ext (HilbDual.eq_of_isIso
    (hT.isIso_of_ne_zero π.unitary π'.unitary π.irred π'.irred hn))

lemma isomorphic {V} {u u' : ℝ} (h : Model K W π u) (h' : Model K V π' u') :
    Isomorphic K W V ↔ π = π' ∧ u = u' := by
  constructor
  · intro i
    have e := h.weight.eq_of_iso (h.hc hK) h'.weight (h'.hc hK) i
    have : u = u' := Real.exp_injective (by rw [← read π u, e, read])
    subst u'
    refine ⟨eqπ hK ((h.cancel.iso.trans ?_).trans (h'.cancel.iso.symm ?_)), rfl⟩
    · exact i.twisted _ (h.hc hK) (h'.hc hK)
    · exact (HaveHC.simple hK π'.base).stable
  · rintro ⟨rfl, rfl⟩
    have i := (h.cancel.iso.symm (HaveHC.simple hK π.base).stable).trans h'.cancel.iso
    have j := Isomorphic.twisted u i (h.cancel.hc hK) (h'.cancel.hc hK)
    simpa only [map_map_twist, add_neg_cancel, map_twist_zero] using j

end Model

end OAI.NumberTheory.Langlands.AEB
