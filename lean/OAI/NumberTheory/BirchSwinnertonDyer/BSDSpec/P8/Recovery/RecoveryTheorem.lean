module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Construction.Extension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.L
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Rigidity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Equiv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.IsIsogeny.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.EulerAV

/-! # Recovery from a cubic base change: L-functions and conclusion -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSD BSD.Common Abelian CategoryTheory
open Filter

lemma good_cofinite (K : Base) [NumberField K] (A : AV K) :
    ∀ᶠ p : Nat.Primes in cofinite, GoodAt (Mark.standard p) A.spec := by
  let bad := {v : FPlace K | ¬ A.GoodAt v}
  have ev : ∀ᶠ p : Nat.Primes in cofinite, p ∉ FPlace.p '' bad := by
    have hb : bad.Finite := A.eventually_goodAt
    exact (hb.image _).compl_mem_cofinite
  refine ev.mono fun p hp v hv => ?_
  obtain ⟨w, rfl⟩ := FPlace.equivPrime.surjective v
  exact (good_spec _ _).mpr (by_contra fun h => hp ⟨w, h, ((Prolong.dvd_q_iff w p).mp hv).symm⟩)

lemma marking (K : Base) [NumberField K] (A : AV K) :
    ∃ m, GoodBase m K ∧ Split m K ∧ GoodAt m A.spec := by
  obtain ⟨_, sp, hp⟩ := ((frequent_split K).and_eventually (good_cofinite K A)).exists
  exact ⟨_, sp.base _ _, sp, hp⟩

variable {F : Type} [Field F] [NumberField F]

section
variable [Places F] (A : AV F)

lemma spec_L (s : ℂ) : A.spec.euler.L s = A.L s := by
  rw [A.spec_euler, L_ofCovariant]
  rfl

lemma trace_L (M : Type) [Field M] [NumberField M] [Algebra F M] [Places M]
    {s : ℂ} (hs : 3/2 < s.re) :
    (A.traceKernel M).L s = (A.bc (algebraMap F M)).L s / A.L s := by
  have hz : -1/2 + 1 < (s-1).re := by simp; linarith
  rw [← AV.res_L F (A.bc _) hs]
  unfold AV.L
  rw [← (A.traceKernel_isogenous M).euler_eq]
  have he : ((A.traceKernel M).prod A).euler = _ := (A.traceKernel M).euler_prod A.toGS
  rw [he, (A.traceKernel M).eulerCompatible.good.L_mul A.eulerCompatible.good hz,
    mul_div_cancel_right₀ _ (A.eulerCompatible.good.L_ne_zero hz)]

end

lemma outputs (M : Type) [Field M] [NumberField M] [Algebra F M] (A : AV F) :
    OutputOk M A.spec := by
  let := Places.canonical F
  let := Places.canonical M
  have over : A.spec.over M = (A.bc (algebraMap F M)).spec := rfl
  refine ⟨fun k => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · rw [output_eq]; exact (Out M A k).spec_isAV
  · rw [output_eq, over, spec_L, spec_L, AV.res_L _ _ hs]
    exact AV.res_L F _ hs
  · rw [output_eq, over, spec_L, spec_L, spec_L, AV.res_L _ _ hs]
    exact trace_L A M hs

section
open scoped RepNotation

variable {p ℓ : Nat.Primes}

omit [NumberField F] in
lemma same_of_isog {A B : AV F} (hℓ : ℓ ≠ p) (i : A.Isogenous B) :
    (rationalProbe ℓ hℓ).Same A.spec B.spec := by
  obtain ⟨f,hf⟩ := i
  exact ⟨(hf.equivVp ℓ).toLinearEquiv, (hf.equivVp ℓ).comm⟩

/-- Rigidity read-back from the probe. -/
lemma rigid (A B : AV F) :
    ∀ᶠ ℓ in cofinite, ∀ hℓ : ℓ ≠ p,
      (rationalProbe ℓ hℓ).Same A.spec B.spec → A.Isogenous B := by
  filter_upwards [A.large_rigidity B.toGS] with ℓ rigid
  rintro _ ⟨f,hf⟩
  let e : A.ρV ℓ ≃ᵣ B.ρV ℓ := .ofLinearEquiv f hf
  let := padicComplex ℓ
  exact rigid ⟨e.baseChangeEquiv ℂ⟩

end

variable {m : Mark}
variable {K : Base} [NumberField K] {M : Type} [Field M] [NumberField M] [Algebra K M]
  {j : M →ₐ[K] Ω} {A : AV K} (h : Triple m j A.spec) (k : Variant)
variable {K' : Base} [NumberField K'] {M' : Type} [Field M'] [NumberField M'] [Algebra K' M']
  {j' : M' →ₐ[K'] Ω} {B : AV K'} (h' : Triple m j' B.spec) (k' : Variant)
local notation "X" => Out M A k
local notation "Y" => Out M' B k'

include h h' in
lemma recover_L (hf : ∀ s : ℂ, 3/2 < s.re → (X).spec.euler.L s = (Y).spec.euler.L s) :
    Answer j j' A.spec B.spec Points.Isogenous := by
  simp only [spec_L] at hf
  have ev : ∀ᶠ ℓ in cofinite, ∀ (hk : K' = K) (hℓ : ℓ ≠ m.p),
      (rationalProbe ℓ hℓ).Same A.spec (hk ▸ B.spec) → A.Isogenous (hk ▸ B) :=
    eventually_all.mpr (fun hk => by subst K'; exact rigid _ _)
  obtain ⟨ℓ,r,hℓ⟩ := (ev.and (eventually_cofinite_ne m.p)).exists
  obtain ⟨hi,hk,ha⟩ := (rationalProbe ℓ hℓ).recovers h k h' k'
    (same_of_isog hℓ (((X).isogenous_iff_L Y).mpr hf))
  subst K'
  exact ⟨hi,rfl,(Points.spec_isogenous_iff _ _).mpr (r rfl hℓ ha)⟩

include h h' in
lemma recovers : Recovers m j j' A.spec B.spec (output M A.spec k) (output M' B.spec k') := by
  rw [output_eq, output_eq]
  exact ⟨recover_L h k h' k', recover_iso h k h' k',
    recover_tate h k h' k', recover_torsion h k h' k'⟩

theorem cubicRecovery : CubicRecovery where
  marking K _ _ ha := marking K ha.av
  extension _ _ _ hb := Construction.cubic hb
  distinguished _ _ _ _ _ _ _ _ _ _ hc := hc.unique
  outputs _ M _ _ _ _ _ _ ha := outputs M ha.av
  recovery _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k₁ k₂ ha hb :=
    recovers (A := ha.av.av) (B := hb.av.av) ha k₁ hb k₂

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
