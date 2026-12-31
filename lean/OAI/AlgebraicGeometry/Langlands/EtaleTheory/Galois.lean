module

public import Mathlib.FieldTheory.KrullTopology
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.KStep
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Absolute
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location

/-!
# Continuity on Galois loops
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

open CategoryTheory Site NumberTheory.Langlands.AG Space Filter Topology

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

/-- Algebraic geometric probe of a field (when Ω/K is algebraic). -/
abbrev galoisProbe : etale.Pt (spec K) :=
  ⟨GeoFld.of Ω, sp (algebraMap K Ω)⟩

variable {K Ω}

/-- Galois step. -/
def galoisStep (σ : Gal(Ω/K)) :
    Pt.Step (galoisProbe K Ω) (galoisProbe K Ω) where
  σ := sp σ.toRingEquiv.toRingHom
  w := (sp_comp _ _).symm.trans (congrArg sp (RingHom.ext σ.commutes))

variable (K Ω)

def galJourney : Gal(Ω/K) →* Loop (galoisProbe K Ω) where
  toFun σ := (galoisStep σ).journey
  map_mul' σ τ := Pt.Step.journey_trans (galoisStep τ) (galoisStep σ)
  map_one' := Pt.Step.journey_refl

variable {K Ω} [Algebra.IsAlgebraic K Ω]

private lemma spec_stab {B : CommAlgCat.{0} ℤ}
    {u : Spec B ⟶ spec K} (hu : LocallyFiniteType u) (x : spec Ω ⟶ Spec B)
    (e : x ≫ u = sp (algebraMap K Ω)) :
    ∀ᶠ σ : Gal(Ω/K) in 𝓝 1, (galoisStep σ).σ ≫ x = x := by
  cases B using affCases with
  | ofAff R =>
    let := (ringOfSpec u).toAlgebra
    have : Algebra.FiniteType K R :=
      locally_spec.mp (show LocallyFiniteType (sp (ringOfSpec u)) by simpa)
    have v : (ringOfSpec x).comp (ringOfSpec u) = algebraMap K Ω := by
      rw [← ringOfSpec_comp,e,ringOfSpec_sp]
    let i : R →ₐ[K] Ω := {ringOfSpec x with commutes' := DFunLike.congr_fun v}
    obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := K) (A := R)
    have m : ∀ᶠ σ : Gal(Ω/K) in 𝓝 1, ∀ z : s, σ (i z) = i z :=
      eventually_all.mpr fun z =>
        (stabilizer_isOpen_of_isIntegral (K := K) (i z)).mem_nhds rfl
    filter_upwards [m] with σ h
    have a : σ.toAlgHom.comp i = i :=
      AlgHom.ext_of_adjoin_eq_top hs (fun z hz => h ⟨z,hz⟩)
    rw [← sp_ringOfSpec x]
    exact congrArg (fun y => sp y.toRingHom) a

lemma galois_stab {U : Spc} {u : U ⟶ spec K}
    (hu : LocallyFiniteType u) (x : spec Ω ⟶ U)
    (e : x ≫ u = sp (algebraMap K Ω)) :
    ∀ᶠ σ : Gal(Ω/K) in 𝓝 1, (galoisStep σ).σ ≫ x = x := by
  have := hu.representable.scheme
  have : Subsingleton (spec Ω).Pt := (ptSpec _).injective.subsingleton
  obtain ⟨B,b,hb,h⟩ := IsScheme.exists_chart (ptMap x ((ptSpec _).symm ⊥))
  let c : Chart U := ⟨B,b,hb⟩
  obtain ⟨t,rfl⟩ := c.openImm.exists_lift x (by
    rw [c.range_ptMap]
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z ((ptSpec _).symm ⊥)]
    exact h)
  have hc := c.openImm.etale.smooth.locallyFinitePresentation.locallyFiniteType
  filter_upwards [spec_stab (hc.comp hu) t e] with σ hσ
  rw [← Category.assoc,hσ]

lemma Sh.step_fixed_of_lifts {S : Site} {X : Spc} {I : Type*} (F : Sh S X)
    (l : Filter I) (p : S.Pt X) (x : F.pt p)
    (s : I → Pt.Step p p)
    (h : ∀ ⦃U⦄ (u : U ⟶ X), S.Chart u → ∀ v, v ≫ u = p.x →
      ∀ᶠ i in l, (s i).σ ≫ v = v) :
    ∀ᶠ i in l, F.step (s i) x = x := by
  revert p x
  refine F.induction_pt _ (fun u hu _ ht q s h => ?_)
  filter_upwards [h u hu q.x rfl] with i e
  exact F.step_section (show Pt.Step q q from ⟨_,e⟩) ht

lemma galois_fixed [Concrete] (A : Sh etale (spec K))
    (x : A.pt (galoisProbe K Ω)) :
    ∀ᶠ σ : Gal(Ω/K) in 𝓝 1, A.step (galoisStep σ) x = x := by
  refine A.step_fixed_of_lifts _ _ x galoisStep (fun _ u hu => ?_)
  exact galois_stab (Concrete.et hu).smooth.locallyFinitePresentation.locallyFiniteType

variable (K Ω)

theorem continuous_galJourney [Concrete] : Continuous (galJourney K Ω) := by
  rw [Journey.continuous_iff]
  intro A h σ
  have ht : Tendsto (fun τ => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    simpa [ContinuousAt] using (continuous_const.mul continuous_id).continuousAt
      (x := σ) (f := fun τ => σ⁻¹ * τ)
  have := h.finite (galoisProbe K Ω)
  have g : ∀ᶠ τ in 𝓝 1, ∀ x, (galJourney K Ω τ).map h x = x :=
    eventually_all.mpr (galois_fixed A)
  filter_upwards [ht.eventually g] with τ e
  rw [← mul_inv_cancel_left σ τ, map_mul]
  exact AddEquiv.ext (fun x => congrArg ((galJourney K Ω σ).map h) (e x))

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
