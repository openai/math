module

public import OAI.AlgebraicGeometry.IdealSheaf.Stalk
public import OAI.AlgebraicGeometry.Resolution.Atlas.Basic
public import OAI.AlgebraicGeometry.Resolution.Atlas.FunctionField
import OAI.AlgebraicGeometry.IdealSheaf.Gluing
import OAI.RingTheory.CommonField.Denominators
import OAI.RingTheory.CommonField.Ideal

/-!
# Ideals on a birational atlas

Nonzero ideal sheaves on an integral scheme correspond to compatible
markings on the chart rings of its function field atlas. The construction
uses the affine gluing criterion `IdealSheaf.exists_of_stalks_agree`.
-/

open OAI.RingTheory.CommonField

noncomputable section

universe u

open OAI.AlgebraicGeometry.IdealSheaf

namespace OAI.AlgebraicGeometry.Resolution.Atlas.Realization

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} {k K ι : Type u} [Field k] [Field K] [Algebra k K]
  (D : Realization X k K ι)

/-- Passing from a chart ideal to its germ ideal corresponds to extending the
subspace from the coordinate algebra to the local ring in the function field. -/
private lemma ofIdeal_map_germ {i : ι} (I : Ideal Γ(X, D.chart i))
    {x : X} (hx : x ∈ (D.chart i).1) :
    ofIdeal ((I.map (X.presheaf.germ _ _ hx).hom).map (D.stalkEquiv x)) =
      extendSpan (D.localRing x) (ofIdeal (I.map (D.coordEquiv i))) := by
  let g := (X.presheaf.germ _ _ hx).hom
  let p := (Subalgebra.inclusion (D.localization hx).le).toRingHom
  have e : (D.stalkEquiv x).toRingHom.comp g = p.comp (D.coordEquiv i).toRingHom :=
    RingHom.ext (D.map_germ_eq_inclusion hx)
  have e' :
      (I.map g).map (D.stalkEquiv x).toRingHom = (I.map (D.coordEquiv i).toRingHom).map p := by
    rw [Ideal.map_map, Ideal.map_map, e]
  exact (congrArg ofIdeal e').trans (ofIdeal_map (D.localization hx).le _)

/-- Any nonzero ideal sheaf gives a marking on the birational atlas. -/
public theorem exists_marking [IsIntegral X] (I : X.IdealSheafData) (h : I ≠ ⊥) :
    ∃ a, IsMarking D.coordRing a ∧ ∀ i, (I.ideal (D.chart i)).map (D.coordEquiv i) = ideal (D.coordRing i) (a i) := by
  let a i := ofIdeal ((I.ideal (D.chart i)).map (D.coordEquiv i))
  refine ⟨a, {
    agree := ?_
    ne_zero := ?_
    stable := fun _ ↦ stable_ofIdeal _
    le := fun _ ↦ ofIdeal_le _
  }, fun _ ↦ (ideal_ofIdeal _).symm⟩
  · intro i j
    apply extendSpan_eq_of_localizationOf
    intro R _ hR
    obtain ⟨x, hx, rfl⟩ := D.exists_point ((D.overlap i j).localization R hR)
    have hx' : x ∈ (D.chart j).1 := D.mem_of_le (le_sup_right.trans hR.le)
    dsimp only [a]
    rw [← D.ofIdeal_map_germ _ hx, ← D.ofIdeal_map_germ _ hx',
      ← stalk_eq I hx, ← stalk_eq I hx']
  · intro i
    have := D.nonempty i
    dsimp only [a]
    rw [ofIdeal_ne_zero, Ne, Ideal.map_eq_bot_iff_of_injective (D.coordEquiv i).injective]
    exact IdealSheaf.ideal_ne_bot h _

/-- Any marking on the birational atlas comes from a nonzero ideal sheaf. -/
public theorem exists_idealSheaf [Nonempty ι] {a} (h : IsMarking D.coordRing a) :
    ∃ I : X.IdealSheafData, I ≠ ⊥ ∧
      ∀ i, (I.ideal (D.chart i)).map (D.coordEquiv i) = ideal (D.coordRing i) (a i) := by
  let J i := (ideal (D.coordRing i) (a i)).comap (D.coordEquiv i)
  have hJ (i) : (J i).map (D.coordEquiv i) = ideal (D.coordRing i) (a i) :=
    Ideal.map_comap_of_surjective _ (D.coordEquiv i).surjective _
  obtain ⟨I, hIJ⟩ := IdealSheaf.exists_of_stalks_agree D.chart D.cover J (by
    intro i j x hi hj
    have hinj : Function.Injective (Ideal.map (D.stalkEquiv x)) := by
      intro I I' e
      ext t
      rw [← Ideal.apply_mem_of_equiv_iff (f := D.stalkEquiv x), e, Ideal.apply_mem_of_equiv_iff]
    apply hinj
    apply ofIdeal_injective
    rw [D.ofIdeal_map_germ, D.ofIdeal_map_germ, hJ, hJ,
      (h.stable i).ofIdeal_ideal_eq (h.le i), (h.stable j).ofIdeal_ideal_eq (h.le j)]
    exact extendSpan_eq_of_le (sup_le (D.localization hi).le (D.localization hj).le) (h.agree i j))
  have hI (i) : (I.ideal (D.chart i)).map (D.coordEquiv i) = ideal (D.coordRing i) (a i) := by
    rw [hIJ, hJ]
  refine ⟨I, ?_, hI⟩
  rintro rfl
  obtain ⟨i⟩ := ‹Nonempty ι›
  apply (ideal_ne_bot (h.le i)).mpr (h.ne_zero i)
  rw [← hI]
  exact Ideal.map_bot

end OAI.AlgebraicGeometry.Resolution.Atlas.Realization
