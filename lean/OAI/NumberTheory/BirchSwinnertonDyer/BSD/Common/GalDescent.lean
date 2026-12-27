module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Properties
public import Mathlib.FieldTheory.Galois.Infinite

/-!
# Galois descent for points

Here schemes and commutative group schemes are presented as in the
[definitions of Sch and GS](GeoBasic.lean).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter Topology

namespace BSD.Common

variable {R K L : Type} [CommRing R] [Field K] [Field L]

namespace Sch

private lemma spMap_inj {S T : Type} [CommRing S] [CommRing T] {f g : S →+* T}
    (h : spMap f = spMap g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_inj.mp h)

variable {X : Sch R}

set_option backward.isDefEq.respectTransparency false in
/-- A point over a local ring factors through an affine open. -/
lemma exists_factor_point (m : X.Model) {S : Type} [CommRing S] [IsLocalRing S]
    {f : R →+* S} (x : X.pt f) :
    ∃ (T : Type) (_ : CommRing T) (a : R →+* T) (ξ : X.pt a)
      (i : T →+* S) (hi : i.comp a = f),
      X.map i hi ξ = x ∧ IsOpenImmersion (m.equiv a ξ).left := by
  let u : Spec (.of S) ⟶ m.obj.left := (m.equiv f x).left
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⊤) (Set.mem_univ (u (IsLocalRing.closedPoint S)))
  have hrange : Set.range u ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨z, rfl⟩
    exact (Scheme.preimage_eq_top_of_closedPoint_mem u hxU).ge (Set.mem_univ z)

  let a := (Spec.preimage (hU.fromSpec ≫ m.obj.hom)).hom
  have ha : spMap a = hU.fromSpec ≫ m.obj.hom := Spec.map_preimage _
  let ξ : X.pt a := (m.equiv a).symm (Over.homMk hU.fromSpec ha.symm)
  have hξ : (m.equiv a ξ).left = hU.fromSpec :=
    congrArg (·.left) ((m.equiv a).apply_symm_apply _)
  let i := (Spec.preimage (IsOpenImmersion.lift _ _ hrange)).hom
  have hsp : spMap i ≫ hU.fromSpec = u :=
    calc
      _ = IsOpenImmersion.lift _ _ hrange ≫ _ :=
        congrArg (· ≫ _) (Spec.map_preimage _)
      _ = _ := IsOpenImmersion.lift_fac _ _ hrange
  have hi : i.comp a = f := by
    apply spMap_inj
    rw [spMap_comp, ha, ← Category.assoc, hsp]
    exact Over.w _
  refine ⟨_, _, a, ξ, i, hi, ?_, by rw [hξ]; infer_instance⟩
  apply (m.equiv f).injective
  rw [m.naturality]
  ext1
  exact (congrArg (spMap i ≫ ·) hξ).trans hsp

variable {S T : Type} [CommRing S] [CommRing T] {a : R →+* T}

set_option backward.isDefEq.respectTransparency false in
lemma point_finiteType (m : X.Model) [LocallyOfFiniteType m.obj.hom] (ξ : X.pt a)
    [IsOpenImmersion (m.equiv a ξ).left] : a.FiniteType := by
  refine (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
    (φ := CommRingCat.ofHom a)).mp ?_
  change LocallyOfFiniteType (spOver a).hom
  rw [← Over.w (m.equiv a ξ)]
  infer_instance

lemma injective_chart (m : X.Model) (ξ : X.pt a) [Mono (m.equiv a ξ).left]
    {f : R →+* S} {i j : T →+* S} {hi : i.comp a = f} {hj : j.comp a = f}
    (h : X.map i hi ξ = X.map j hj ξ) : i = j := by
  replace h := congrArg (m.equiv f) h
  rw [m.naturality, m.naturality] at h
  apply spMap_inj
  exact (cancel_mono (m.equiv a ξ).left).mp (congrArg (·.left) h)

section Galois

variable [Algebra K L]

lemma gal_eventually_smul (X : Sch K) (m : X.Model) [LocallyOfFiniteType m.obj.hom]
    [Algebra.IsIntegral K L] (x : X.pts L) : ∀ᶠ σ : Gal(L/K) in 𝓝 1, σ • x = x := by
  obtain ⟨T, _, a, ξ, i, hi, rfl, hopen⟩ := exists_factor_point m x
  let := a.toAlgebra
  have : Algebra.FiniteType K T := point_finiteType m ξ
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := K) (A := T)
  let j : T →ₐ[K] L := { i with commutes' := DFunLike.congr_fun hi }
  have : ∀ᶠ σ : Gal(L/K) in 𝓝 1, ∀ t : s, σ (j t) = j t :=
    eventually_all.mpr (fun t => (stabilizer_isOpen_of_isIntegral (K := K) (j t)).mem_nhds
      (show (1 : Gal(L/K)) ∈ MulAction.stabilizer _ (j t) from Subgroup.one_mem _))
  filter_upwards [this] with σ hσ
  have h : σ.toAlgHom.comp j = j := AlgHom.ext_of_adjoin_eq_top hs (fun t ht => hσ ⟨t, ht⟩)
  exact (X.mapPts_mapPts j σ.toAlgHom ξ).trans (congrArg (X.mapPts · ξ) h)

variable [Algebra R K] [Algebra R L] [IsScalarTower R K L]

/-- A point descends from its field of definition. -/
lemma exists_extend_eq_of_fixed (X : Sch R) (x : X.pts L)
    (h : ∀ z : L, (∀ σ : Gal(L/K), (σ.restrictScalars R) • x = x → σ z = z)
      → z ∈ Set.range (algebraMap K L)) :
    ∃ y, X.extend K L y = x := by
  obtain ⟨T, _, a, ξ, i, hi, rfl, hopen⟩ := exists_factor_point X.model x
  let := a.toAlgebra
  let j : T →ₐ[R] L := { i with commutes' := DFunLike.congr_fun hi }
  let f := IsScalarTower.toAlgHom R K L
  have hmem (t : T) : j t ∈ f.range := by
    apply h
    intro σ hx
    let g := (σ.restrictScalars R).toAlgHom
    have he := (X.mapPts_mapPts j g ξ).symm.trans hx
    exact DFunLike.congr_fun (injective_chart X.model ξ he) t
  let j' := j.codRestrict _ hmem
  let e := AlgEquiv.ofInjective f f.injective
  let k := e.symm.toAlgHom.comp j'
  have he : f.comp k = j :=
    AlgHom.ext (fun t => congrArg Subtype.val (e.apply_symm_apply (j' t)))
  exact ⟨X.mapPts k ξ, (X.mapPts_mapPts k f ξ).trans (congrArg (X.mapPts · ξ) he)⟩

lemma gal_descend_of_tower [IsGalois K L] (X : Sch R) (x : X.pts L)
    (hx : ∀ σ : Gal(L/K), (σ.restrictScalars R) • x = x) :
    ∃ y, X.extend K L y = x :=
  X.exists_extend_eq_of_fixed x (fun z h =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr fun σ => h σ (hx σ))

lemma gal_descend [IsGalois K L] (X : Sch K) (x : X.pts L)
    (hx : ∀ σ : Gal(L/K), σ • x = x) : ∃ y, X.extend K L y = x :=
  X.gal_descend_of_tower x fun σ => hx (σ.restrictScalars K)

end Galois

lemma map_injective_of_epi (X : Sch R) {f : R →+* S} {g : R →+* T}
    (i : S →+* T) (hi : i.comp f = g) [Epi (spMap i)] :
    Function.Injective (X.map i hi) := by
  intro x y h
  replace h := congrArg (X.model.equiv g) h
  rw [X.model.naturality, X.model.naturality] at h
  apply (X.model.equiv f).injective
  ext1
  exact (cancel_epi (spMap i)).mp (congrArg (·.left) h)

lemma map_injective (X : Sch R) [Nontrivial T] {f : R →+* K} {g : R →+* T}
    (i : K →+* T) (hi : i.comp f = g) : Function.Injective (X.map i hi) := by
  have : Flat (spMap i) := by infer_instance
  have : Surjective (spMap i) := by infer_instance
  have := Flat.epi_of_flat_of_surjective (spMap i)
  exact X.map_injective_of_epi i hi

lemma mapPts_injective (X : Sch R) [Algebra R K] [Algebra R T] [Nontrivial T]
    (i : K →ₐ[R] T) : Function.Injective (X.mapPts i) :=
  X.map_injective _ _

lemma extend_injective (X : Sch R) (K T : Type) [Field K] [CommRing T] [Nontrivial T]
    [Algebra R K] [Algebra R T] [Algebra K T] [IsScalarTower R K T] :
    Function.Injective (X.extend K T) :=
  X.mapPts_injective _

end Sch

namespace GS

variable {S T : Type} [CommRing S] [CommRing T] (G : GS R)

lemma map_injective_of_epi {f : R →+* S} {g : R →+* T}
    (i : S →+* T) (hi : i.comp f = g) [Epi (spMap i)] :
    Function.Injective (G.map i hi) :=
  G.space.map_injective_of_epi _ _

lemma map_injective [Nontrivial T] {f : R →+* K} {g : R →+* T}
    (i : K →+* T) (hi : i.comp f = g) : Function.Injective (G.map i hi) :=
  G.space.map_injective _ _

lemma mapPts_injective [Algebra R K] [Algebra R T] [Nontrivial T]
    (i : K →ₐ[R] T) : Function.Injective (G.mapPts i) :=
  G.space.mapPts_injective _

lemma extend_injective (K T : Type) [Field K] [CommRing T] [Nontrivial T]
    [Algebra R K] [Algebra R T] [Algebra K T] [IsScalarTower R K T] :
    Function.Injective (G.extend K T) :=
  G.space.extend_injective K T

variable [Algebra K L]

lemma gal_descend_of_tower [Algebra R K] [Algebra R L] [IsScalarTower R K L]
    [IsGalois K L] (x : G.pts L)
    (hx : ∀ σ : Gal(L/K), (σ.restrictScalars R) • x = x) :
    ∃ y, G.extend K L y = x :=
  G.space.gal_descend_of_tower x hx

lemma gal_descend (G : GS K) [IsGalois K L] (x : G.pts L)
    (hx : ∀ σ : Gal(L/K), σ • x = x) :
    ∃ y, G.extend K L y = x :=
  G.space.gal_descend x hx

lemma gal_eventually_smul (G : GS K) [h : G.LocallyFiniteType]
    [Algebra.IsIntegral K L] (x : G.pts L) : ∀ᶠ σ : Gal(L/K) in 𝓝 1, σ • x = x := by
  obtain ⟨m, hm⟩ := h.exists_model
  exact G.space.gal_eventually_smul m x

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
