module

public import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Geometry
import OAI.NumberTheory.Langlands.FinPlace.FrobProjection
import OAI.NumberTheory.Langlands.AbsGal.ResAlg
import OAI.NumberTheory.Langlands.FieldComponent

/-!
# Compatibility with finite Galois extensions

Project local Weil elements to any finite Galois quotient. Use the induced
place and the local inertia comparison (`FinPlace.Induces`).
-/

public noncomputable section

set_option autoImplicit false

open NumberField

namespace OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence

open LocalWeil WeilDegree GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [HasLoc K] [LocCompatible K]

private lemma finite_projection {E : Type} [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E]
    (i : E →ₐ[F] AlgClosure F) (v : FinPlace F) :
    ∃ w : FinPlace E, Above w v ∧
      Geometric v w (AbsGal.res i (ZF.gal K ι (phi K ι v))) ∧
      ∀ σ, Inertia w σ ↔ ∃ x ∈ ram K ι v, AbsGal.res i (ZF.gal K ι x) = σ := by
  obtain ⟨l, b, h⟩ := tuned K ι v
  let f := l.bar.comp i.toRingHom
  have hf (x) : f (algebraMap F E x) =
      algebraMap v.Comp _ (algebraMap F v.Comp x) := by
    change l.bar (i _) = _
    rw [i.commutes, l.commutes, b]
  obtain ⟨w, hw⟩ := FinPlace.exists_induces _ v.toPlace.denseRange f hf
  have above : w.restrict (algebraMap F E) = v :=
    Place.finite.inj <| Place.ext fun x =>
      (hw.norm_base x).symm.trans (v.toPlace.norm_algebraMap x)
  have eqn (wu) (x) :
      toGalois _ wu.1 (f x) = f (AbsGal.res i (ZF.gal K ι (locFin K ι v wu)) x) := by
    change toGalois _ _ (l.bar (i x)) = l.bar (i _)
    rw [h, AbsGal.map_res, l.bar_galMap]
  refine ⟨w, FinPlace.liesOver_iff.mpr above, ?_, ?_⟩
  · intro x
    have d : AbsGal.degree _ (toGalois _ ((step v)⁻¹).1) =
        Multiplicative.ofAdd (↑(1 : ℕ)) := by
      apply Multiplicative.toAdd.injective
      rw [degree_toGalois, ← deg_eq]
      simp [deg_step]
    have Fr := hw.frob_pow (eqn ((step v)⁻¹)) 1 d x
    rw [map_inv, map_inv, map_inv, above, pow_one] at Fr
    exact Fr
  · intro σ
    change σ ∈ w.inertia F ↔ _
    rw [hw.mem_inertia_iff]
    constructor
    · rintro ⟨t, ht, eqt⟩
      obtain ⟨a, rfl, da⟩ := exists_lift_na t 0 (by
        rw [(AbsGal.mem_inertia _ _).mp ht, toAdd_one, Int.cast_zero])
      exact ⟨_, (mem_ram K ι v _).mpr ⟨(a, 1), da, rfl⟩,
        AlgEquiv.ext fun x => f.injective ((eqn (a, 1) x).symm.trans (eqt x))⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨wu, d, rfl⟩ := (mem_ram K ι v x).mp hx
      exact ⟨_, (LocalWeil.mem_inertia _).mp d, eqn wu⟩

lemma compatible [ComponentArtin K] :
    Compatible (phi K ι) (ram K ι) (ZF.gal K ι) := by
  refine ⟨fun v => ⟨?_, ?_, ?_, ?_⟩, ZF.gal_surjective K ι, ?_, ?_⟩
  · rw [phi, time_fin, deg_step]
    simp
  · intro x hx
    obtain ⟨wu, d, rfl⟩ := (mem_ram K ι v x).mp hx
    apply Multiplicative.toAdd.injective
    rw [time_fin, d, Int.cast_zero, zero_mul, toAdd_one]
  · have h : IsCompact (degZero v : Set (LocalWeil v.Comp × SU2)) :=
      (WeilDegree.compact_ker).prod isCompact_univ
    exact h.image (locFin K ι v).continuous
  · apply Subgroup.le_normalizer_map (H := degZero v) (locFin K ι v).toMonoidHom
    refine ⟨step v, ?_, rfl⟩
    rw [degZero, Subgroup.normalizer_eq_top]
    trivial
  · intro x
    constructor
    · intro h
      exact (ZF.gal_ker_connected K ι).isPreconnected.subset_connectedComponent
        (Subgroup.one_mem _) h
    · intro h
      have h' : ZF.gal K ι x ∈ connectedComponent (ZF.gal K ι 1) :=
        (ZF.gal K ι).continuous.image_connectedComponent_subset 1 ⟨x, h, rfl⟩
      rwa [map_one, connectedComponent_eq_singleton] at h'
  · intro E _ _ _ _
    let i : E →ₐ[F] AlgClosure F := IsAlgClosed.lift
    exact ⟨i, AbsGal.res i, AbsGal.res_surjective i, AbsGal.map_res i,
      finite_projection K ι i⟩

end OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence
