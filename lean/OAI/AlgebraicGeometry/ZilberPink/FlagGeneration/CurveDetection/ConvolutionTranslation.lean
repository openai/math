module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionSocle
import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs
import OAI.NumberTheory.Transcendence.Groups.Structure.ScalarAction
import OAI.NumberTheory.Transcendence.Groups.Structure.Levi

/-!
# Detection of scalar operators by translation

 We apply OAI.NumberTheory.Transcendence.Groups.ScalarAction.actsByScalar_of_not_le to our lock,
with a normalization by scalars. Compare OAI.NumberTheory.Transcendence.IteratedPeriods Seed Detection Proof
(calibration via intersection there; here we use translates/germ propagation
will be separate).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace MiddleConvolution
open Groups

variable {n k : Type} [DecidableEq n] [Fintype n] [DecidableEq k] [Fintype k]

def Scales (Γ : Subgroup (GL k ℂ)) (D : Submodule ℂ (k → ℂ)) : Prop :=
  ∀ g ∈ Γ, ∃ a : ℂ, a ≠ 0 ∧ ∀ v, g.val *ᵥ v - a • v ∈ D

/-- Loss condition tested on all translates of a pair of flag terms A ≤ B. -/
def tested (Γ : Subgroup (GL k ℂ)) (A B : Submodule ℂ (k → ℂ)) :
    Submodule ℂ (Matrix k k ℂ) where
  carrier := {T | ∀ g ∈ Γ, ∀ v ∈ glSub g A, T *ᵥ v ∈ glSub g B}
  zero_mem' := by simp
  add_mem' := by
    intro T T' h h' g hg v hv
    rw [add_mulVec]
    exact Submodule.add_mem _ (h g hg v hv) (h' g hg v hv)
  smul_mem' := by
    intro a T h g hg v hv
    rw [smul_mulVec]
    exact Submodule.smul_mem _ _ (h g hg v hv)

variable {Γ : Subgroup (GL k ℂ)} {A B D : Submodule ℂ (k → ℂ)}

lemma mem_tested {T} : T ∈ tested Γ A B ↔
    ∀ g ∈ Γ, ∀ v ∈ glSub g A, T *ᵥ v ∈ glSub g B := Iff.rfl

lemma tested_conj {g} (hg : g ∈ Γ) {T} (t : T ∈ tested Γ A B) :
    g.val * T * g⁻¹.val ∈ tested Γ A B := by
  intro h hh v hv
  have ti := (mem_tested.mp t) _ (Γ.mul_mem (Γ.inv_mem hg) hh)
  rw [glSub_mul, glSub_mul] at ti
  have ht := ti _ ((gl_mem_glSub _ _).mpr hv)
  rw [mem_glSub, inv_inv, mulVec_mulVec, mulVec_mulVec] at ht
  exact ht

/-- Calibration. -/
lemma SimpleSocle.calibrates (L : SimpleSocle Γ ⊥ D)
    (sc : Scales Γ D) (db : ¬ D ≤ B)
    {T} (t : T ∈ tested Γ A B)
    (kill : ∀ v ∈ D, T *ᵥ v = 0)
    (v) (hv : v ∈ A) : T *ᵥ v = 0 := by
  have z : intersection Γ B ≤ ⊥ := by
    by_contra nz
    exact db ((L.grabs (stable_intersection _ _) (lt_of_le_not_ge bot_le nz)).trans
      (intersection_le _ _))
  apply z
  rw [mem_intersection]
  intro h hh
  obtain ⟨a,ha,d⟩ := sc _ (Γ.inv_mem hh)
  have e := kill _ (d v)
  rw [mulVec_sub, mulVec_smul, sub_eq_zero] at e
  have ht := mem_tested.mp t _ (Γ.inv_mem hh) _ ((gl_mem_glSub _ _).mpr hv)
  rwa [e, Submodule.smul_mem_iff _ ha, mem_glSub, inv_inv] at ht

open OAI.NumberTheory.Transcendence.Groups.ScalarAction

lemma SimpleSocle.absolute (L : SimpleSocle Γ ⊥ D) (sc : Scales Γ D)
    (ab : A ≤ B) (db : ¬ D ≤ B) (ad : ¬ A ≤ D)
    {T} (t : T ∈ tested Γ A B) :
    ∃ c : ℂ, ∀ v ∈ A, T *ᵥ v = c • v := by
  have : ∀ g : Γ, ∃ a : ℂˣ, ∀ v, (a • g.val).val *ᵥ v - v ∈ D := by
    intro g
    obtain ⟨b,hb,d⟩ := sc _ g.prop
    refine ⟨(Units.mk0 _ hb)⁻¹,fun v => ?_⟩
    rw [gl_smul_val, smul_mulVec, Units.val_inv_eq_inv_val, Units.val_mk0]
    simpa only [smul_sub, inv_smul_smul₀ hb] using D.smul_mem b⁻¹ (d v)
  choose a ha using this
  let s := Set.range fun g : Γ => a g • g.val
  have ess (S : Submodule ℂ (k → ℂ)) (ne : S ≠ ⊥)
      (h : ∀ f ∈ s, ∀ v ∈ S, f.val *ᵥ v ∈ S) : D ≤ S := by
    refine L.grabs ?_ (bot_lt_iff_ne_bot.mpr ne)
    intro g hg v hv
    have e := h _ ⟨⟨g,hg⟩,rfl⟩ v hv
    rw [gl_smul_val, smul_mulVec, Submodule.smul_mem_iff _ (Units.ne_zero _)] at e
    exact e
  have core : IsRigiditySubspace s D := by
    refine ⟨?_, ess, ?_⟩
    · rintro _ ⟨g,rfl⟩
      exact ha g
    · intro v hv
      by_contra nv
      apply L.width v
      rw [sup_bot_eq]
      apply ess _ (mt Submodule.span_singleton_eq_bot.mp nv)
      intro g hg
      have : MatStable g.val (ℂ ∙ v) := by
        rw [matStable_span_singleton_iff, hv _ hg]
        exact Submodule.mem_span_singleton_self _
      exact fun _ h => this h
  have test : StableOperatorSpace s D A (tested Γ A B) := by
    refine ⟨?_,?_,fun _ => L.calibrates sc db⟩
    · intro g hg v hv
      rw [one_mulVec]
      exact (glSub g).monotone ab hv
    · rintro _ ⟨g,rfl⟩ M hM
      rw [gl_smul_val, gl_smul_inv_val, smul_mul_assoc, smul_mul_assoc,
        Matrix.mul_smul, Units.val_inv_eq_inv_val, smul_inv_smul₀ (Units.ne_zero _)]
      exact tested_conj g.prop hM
  have : StructureTheory := StructureTheory.assemblyStep
  exact ScalarAction.actsByScalar_of_not_le core test ad _ t
