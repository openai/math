module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Pin
public import Mathlib.Topology.LocallyConstant.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.PlusAction

/-!
# Discreteness of Galois action
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Topology Filter

namespace BSD.Moon

variable {K : Type} [Field K]

private theorem ac_point_affine {R : CommRingCat.{0}}
    (f : Spec R ⟶ Spec (.of K)) (h : LocallyOfFiniteType f)
    (a : Spec (.of (AlgebraicClosure K)) ⟶ Spec R)
    (ha : a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K _))) :
    ∀ᶠ σ : Gabs K in 𝓝 1,
      Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ a = a := by
  obtain ⟨i, rfl⟩ : ∃ i, Spec.map i = f := ⟨_, Spec.map_preimage f⟩
  obtain ⟨j, rfl⟩ : ∃ j, Spec.map j = a := ⟨_, Spec.map_preimage a⟩
  let : Algebra K R := i.hom.toAlgebra
  have : Algebra.FiniteType K R :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h
  rw [← Spec.map_comp] at ha
  let v : R →ₐ[K] AlgebraicClosure K := ⟨j.hom, fun x => by
    have e := congrArg CommRingCat.Hom.hom (Spec.map_injective ha)
    exact DFunLike.congr_fun e x⟩
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := K) (A := (R : Type))
  have e : ∀ᶠ σ : Gabs K in 𝓝 1, ∀ x ∈ s, σ (v x) = v x :=
    s.eventually_all.mpr fun x _ =>
      (IsLocallyConstant.iff_eventually_eq _).mp (ac_lc (v x)) 1
  filter_upwards [e] with σ hσ
  have : σ.toAlgHom.comp v = v := AlgHom.ext_of_adjoin_eq_top hs (fun _ hx => hσ _ hx)
  rw [← Spec.map_comp]
  exact congrArg (fun w => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom w))) this

private theorem ac_point {Y : Scheme}
    (f : Y ⟶ Spec (.of K)) (h : LocallyOfFiniteType f)
    (a : Spec (.of (AlgebraicClosure K)) ⟶ Y)
    (ha : a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K _))) :
    ∀ᶠ σ : Gabs K in 𝓝 1,
      Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ a = a := by
  let x : Spec (.of (AlgebraicClosure K)) := IsLocalRing.closedPoint _
  obtain ⟨R, i, hi, mx⟩ :
      ∃ (R : CommRingCat) (i : Spec R ⟶ Y), IsOpenImmersion i ∧ a x ∈ Set.range i :=
    ⟨_, Y.affineCover.f (Y.affineCover.idx (a x)),
      inferInstanceAs (IsOpenImmersion (Y.affineCover.f (Y.affineCover.idx (a x)))), Y.affineCover.covers (a x)⟩
  have sub : Set.range a ⊆ Set.range i := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z x]
    exact mx
  obtain ⟨b, rfl⟩ : ∃ b, b ≫ i = a := ⟨_, IsOpenImmersion.lift_fac i a sub⟩
  exact (ac_point_affine (i ≫ f) inferInstance b ((Category.assoc ..).symm.trans ha)).mono
    (fun _ e => by rw [← Category.assoc, e])

/-- Lift the scheme part of a jet. -/
theorem Et.lift_jet {X Y : Land} {f : Y ⟶ X} (hf : Et f) (y : Y.Pt)
    (x : X.Pt) (t : Jet (f y) x) :
    ∃ a : Spec (.of t.R) ⟶ Y.scm, a ≫ f.scm = t.scm ∧
      Spec.map (CommRingCat.ofHom t.left) ≫ a = y.scm := by
  revert x t
  refine hf.jet_ind y _ fun z t => ⟨t.scm, rfl, t.left_eq⟩

namespace Box

variable [Countable K]

private theorem gal_germ {Y : Land} {f : Y ⟶ spec K} (hf : Et f) (y : Y.Pt)
    (u : AlgebraicClosure K →+* Ω y.color) (e : u.comp (algebraMap K _) = (f y).ring) :
    let p : Pin K := ⟨f y, u, e⟩
    ∀ᶠ σ in 𝓝 1, ∃ t : Jet y y, t.map f = p.jet p σ := by
  intro p
  obtain ⟨a, h, v⟩ := hf.lift_jet y _ (p.jet p 1)
  filter_upwards [ac_point f.scm inferInstance a h] with σ hσ
  refine Jet.over (p.jet p σ) a h v ?_
  change Spec.map (CommRingCat.ofHom (u.comp σ.toRingEquiv.toRingHom)) ≫ a = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp_assoc, hσ]
  exact v

theorem gal_lc (A : Box (spec K)) (p : Pin K) (α : A.stalk p.pt) :
    IsLocallyConstant (fun σ => A.gal p σ α) := by
  have h : ∀ᶠ σ in 𝓝 1, A.gal p σ α = α := by
    obtain ⟨x, u, e⟩ := p
    change A.stalk x at α
    revert u e
    induction x, α using A.germ_ind with
    | k _ hf _ hs y =>
      intro u e
      filter_upwards [gal_germ hf y u e] with σ hσ
      obtain ⟨t, ht⟩ := hσ
      rw [gal, ← ht]
      exact hs.fly t
  rw [IsLocallyConstant.iff_eventually_eq]
  intro τ
  have k : Tendsto (fun σ => τ⁻¹ * σ) (𝓝 τ) (𝓝 1) := by
    have : Continuous (fun σ => τ⁻¹ * σ) := continuous_const.mul continuous_id
    simpa using this.tendsto τ
  filter_upwards [k.eventually h] with σ e
  calc
    A.gal p σ α = A.gal p τ (A.gal p (τ⁻¹ * σ) α) := by rw [← gal_mul_apply, mul_inv_cancel_left]
    _ = _ := congrArg (A.gal p τ) e

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
