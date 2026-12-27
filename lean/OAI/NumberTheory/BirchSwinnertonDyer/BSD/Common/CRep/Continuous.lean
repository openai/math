module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.WeilCoind
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Coinduction along open embeddings

Pointwise topology suffices: joint continuity follows from the covariance rule and
openness of the subgroup.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
namespace CRep
open _root_.Representation Representation Topology CategoryTheory

variable {R H G : Type} [CommRing R] [Group H] [Group G]
  [TopologicalSpace H] [TopologicalSpace G]
variable (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ) (X : CRep R H)

variable [IsTopologicalGroup G]

include hφ in
lemma continuous_coind_eval :
    Continuous (fun p : coindV φ.toMonoidHom X.ρ × G => p.1.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨f, g⟩
  let j := Prod.map (id : coindV φ.toMonoidHom X.ρ → _) (fun h => φ h * g)
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.id.prodMap ((Homeomorph.mulRight g).isOpenEmbedding.comp hφ)
  have hp : j (f, 1) = (f, g) := by simp [j]
  have eqn : (fun p : coindV φ.toMonoidHom X.ρ × G => p.1.1 p.2) ∘ j =
      (fun p => X.ρ p.2 (p.1.1 g)) := funext fun p => p.1.2 p.2 g
  rw [← hp, ← hj.continuousAt_iff, eqn]
  exact (continuous_ρ continuous_snd
    ((continuous_apply g).comp (continuous_subtype_val.comp continuous_fst))).continuousAt

/-- Coinduce along an open embedding. -/
abbrev coind : CRep R G :=
  letI : ContinuousConstSMul R (coindV φ.toMonoidHom X.ρ) :=
    ⟨fun c => (continuous_induced_rng (f := Subtype.val)).mpr
      (continuous_subtype_val.const_smul c)⟩
  of (Representation.coind φ.toMonoidHom X.ρ) <|
    (continuous_induced_rng (f := Subtype.val)).mpr <| continuous_pi fun g =>
      (continuous_coind_eval φ hφ X).comp
        (continuous_snd.prodMk ((continuous_const (y := g)).mul continuous_fst))

/-- Evaluate at 1. -/
def coindEval : (X.coind φ hφ).res φ ⟶ X where
  hom := (LinearMap.proj 1).comp (coindV φ.toMonoidHom X.ρ).subtype
  comm h f := by
    change f.1 (1 * φ h) = X.ρ h (f.1 1)
    rw [one_mul, ← f.2, mul_one]
    rfl
  cont := (continuous_apply 1).comp continuous_subtype_val

variable {X}

/-- Map into a coinduction. -/
def coindLift {Y : CRep R G} (u : Y.res φ ⟶ X) : Y ⟶ X.coind φ hφ where
  hom := (LinearMap.pi (fun g => u.hom.comp (Y.ρ g))).codRestrict _ fun y h g => by
    change u (Y.ρ (_ * g) y) = _
    rw [map_mul, Module.End.mul_apply]
    exact u.comm h (Y.ρ g y)
  comm g y := by
    ext h
    change u (Y.ρ h (Y.ρ g y)) = u (Y.ρ (h * g) y)
    rw [map_mul, Module.End.mul_apply]
  cont := (continuous_induced_rng (f := Subtype.val)).mpr
    (continuous_pi fun g => continuous_hom u
      (continuous_ρ (X := Y) (continuous_const (y := g)) continuous_id'))

theorem coindLift_apply {Y : CRep R G} (u : Y.res φ ⟶ X) (y : Y) (g : G) :
    (coindLift φ hφ u y).1 g = u (Y.ρ g y) := rfl

def Hom.coind {X' : CRep R H} (u : X ⟶ X') :
    X.coind φ hφ ⟶ X'.coind φ hφ where
  hom := (u.hom.compLeft G).restrict fun f hf h g => by
    change u (f _) = _
    rw [hf]
    exact u.comm h (f g)
  comm _ _ := rfl
  cont := (continuous_induced_rng (f := Subtype.val)).mpr
    (continuous_pi fun g => continuous_hom u ((continuous_apply g).comp continuous_subtype_val))

theorem Hom.coind_apply {X' : CRep R H} (u : X ⟶ X') (f) (g) :
    (u.coind φ hφ f).1 g = u (f.1 g) := rfl

/-- Coinduction as a functor. -/
abbrev coindFunctor : CRep R H ⥤ CRep R G where
  obj X := coind φ hφ X
  map u := Hom.coind φ hφ u
  map_id _ := by exact hom_ext fun _ => rfl
  map_comp _ _ := by exact hom_ext fun _ => rfl

instance : (coindFunctor (R := R) φ hφ).Additive where
  map_add := by intros; exact hom_ext fun _ => rfl

variable (X)

/-- Product topology on a coset decomposition. -/
noncomputable def coindHomeo {ι : Type} {t : ι → G}
    (ht : IsTransversal φ.toMonoidHom t) : X.coind φ hφ ≃ₜ (ι → X) where
  toEquiv := (ht.equiv X.ρ hφ.injective).toEquiv
  continuous_toFun := continuous_pi fun i =>
    (continuous_apply (t i)).comp continuous_subtype_val
  continuous_invFun := by
    apply (continuous_induced_rng (f := Subtype.val)).mpr
    apply continuous_pi
    intro g
    obtain ⟨h, i, rfl⟩ := ht.cover g
    change Continuous (fun v => ((ht.equiv X.ρ hφ.injective).symm v).1 _)
    simp only [ht.equiv_symm_apply]
    exact continuous_ρ continuous_const (continuous_apply i)

theorem discrete_coind [CompactSpace G] [DiscreteTopology X] :
    DiscreteTopology (X.coind φ hφ) := by
  have := Subgroup.quotient_finite_of_isOpen φ.toMonoidHom.range hφ.isOpen_range
  exact (X.coindHomeo φ hφ (.standard _)).symm.discreteTopology

theorem finite_coind [CompactSpace G] [Finite X] : Finite (X.coind φ hφ) := by
  have := Subgroup.quotient_finite_of_isOpen φ.toMonoidHom.range hφ.isOpen_range
  exact (X.coindHomeo φ hφ (.standard _)).toEquiv.finite_iff.mpr inferInstance

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
