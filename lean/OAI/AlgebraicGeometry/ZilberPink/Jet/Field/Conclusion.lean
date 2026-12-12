module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Field.FineReturns
import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.Estimate
import OAI.AlgebraicGeometry.ZilberPink.Jet.Orbit.Bases
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Main
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# Conclusion via field
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace FieldMotion
open Availability IntermediateField

lemma up : ∀ᵂ M, ∀ {X : InternalSystem} [Finite X.index.E] {e} [Finite (IxOf X e)]
    {F : CField} {y A B}, PlaceIn (inc F) X y →
    TensorConnection (inc F) X e y A → TensorConnection (RingHom.id (★ ℂ)) X e y B →
    ∀ (d : Derivation ℚ F F) (L : Derivation ℚ (★ ℂ) (★ ℂ)),
      (∀ z : F, L z = (d z : ★ ℂ)) →
      ∀ z, covK B L (inc F ∘ z) = inc F ∘ covK A d z := by
  eventually M =>
  intro X _ e _ F y A B pl a b d L h z
  obtain ⟨v,p⟩ := ‡exists_tempo pl d
  have p' : DirectionData (RingHom.id (★ ℂ)) X L y v := by
    intro i
    obtain ⟨x,y1,v1⟩ := p i
    exact ⟨x,y1,v1.trans (h x).symm⟩
  have eq : B L = (A d).map (inc F) := (b L v p').trans (a d v p).symm
  rw [covK,eq]
  exact cov_map (inc F) h _ _

theorem day : ∀ᵂ M, ∀ [AutWorld M] [BandRules M], Mail M →
    ∀ X : InternalSystem, ☆(X.X.Good) → LimitedSize X → Availability.Available X → Rank X := by
  eventually M =>
  intro _ _ mail X good lim av u e G h i x π j r D y s t v w test _ B dot
  have := ‡finite_index lim
  obtain ⟨F,z,b,sap⟩ := ‡plant lim good test
  obtain ⟨H,f,P,k,large,pm,sun⟩ := ‡cup mail lim good test sap
  have adj {a} (g : Poly u a) : Poly k a :=
    g.trans (Poly.self.of_le large) test.scale.nonneg sun.huge
  have gz : FieldDatum k P e z v := by
    refine ⟨test.stock,adj test.v_small,?_⟩
    rw [sap.write]
    unfold center zComplex
    lin_transfer [pm,test.compare]
    rintro rfl eq; simpa using! eq
  have gb : FieldDatum k P e b w := by
    refine ⟨test.stock,adj test.w_small,?_⟩
    rw [sap.write']
    unfold center zComplex
    lin_transfer [pm,test.compare₂]
    rintro rfl eq; simpa using! eq
  obtain ⟨C,tin,fin,ext⟩ := sap.tied
  have dust : ∀ x ∈ ((inc F) ⁻¹' C), FieldCondition k x := by
    intro x hx
    obtain ⟨a,q,r⟩ := tin hx
    refine ⟨a, r.symm.trans (coeZC a), (adj q).of_le ?_⟩
    transfer; exact le_rfl
  obtain ⟨A,dotA⟩ := ‡exists_tensorConnection lim good sap.form sap.place test.stock
  obtain ⟨c,rule⟩ := OrderBound.rule av
  have orb : OrbitColumns M := by apply ‡orbiter
  obtain ⟨d,flat,dead,li⟩ := ‡refraction sun rule orb gz gb
    test.orbit test.invariant (fin.preimage (inc F).injective.injOn) dust dotA
  choose L hL using fun i => ext _ (dead i)
  have eq (i) := ‡up sap.place dotA dot (d i) ((L i).restrictScalars ℚ) (hL i)
  rw [← sap.write', ← sap.write]
  refine ⟨L, fun i => ?_,?_⟩
  · rw [eq,flat]
    exact funext fun _ => _root_.map_zero _
  simp only [eq]
  exact (linearIndependent_algebraMap_comp_iff (S := ★ ℂ)).mpr li

end FieldMotion
end OAI.AlgebraicGeometry.ZilberPink.Jet
