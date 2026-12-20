module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FlatMono
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension

/-!
# Dimension of generic fiber

For irreducible finite type schemes and their generic fibers,
calculate dimension using residue transcendence degree.
-/

open _root_.AlgebraicGeometry CategoryTheory

variable {k K : Type} [Field k] [Field K] {X Y B : Scheme.{0}}

public lemma AlgebraicGeometry.Scheme.Hom.isPreimmersion_generic
    [IrreducibleSpace B] (η : Sp K ⟶ B) [Flat η] [Mono η] :
    IsPreimmersion η := by
  obtain ⟨_, rfl⟩ := η.exists_iso_generic_of_flat_mono
  infer_instance

public lemma AlgebraicGeometry.Scheme.height_genericPoint
    (X : Scheme.{0}) [IrreducibleSpace X] :
    (Order.height (genericPoint X) : WithBot ℕ∞) = Order.krullDim X := by
  rw [← X.topologicalKrullDim_eq]
  exact (dim_eq_height fun y => genericPoint_specializes y).symm

namespace CategoryTheory.IsPullback

variable [IrreducibleSpace B]
variable {η : Sp K ⟶ B} [Flat η] [Mono η] {p : Y ⟶ B}
variable [LocallyOfFiniteType p]
variable {i : X ⟶ Y} {f : X ⟶ Sp K}

public lemma height_generic (sq : IsPullback i f p η)
    (s : B ⟶ Sp k) [LocallyOfFiniteType s] (x : X) :
    Order.height (i x) = Order.height (genericPoint B) + Order.height x := by
  have := η.isPreimmersion_generic
  have := η.isDominant_of_flat
  have : IsPreimmersion i := MorphismProperty.of_isPullback sq.flip inferInstance
  have : LocallyOfFiniteType f := MorphismProperty.of_isPullback sq inferInstance
  have h : η (f x) = genericPoint B :=
    (congrArg η (Subsingleton.elim (f x) _)).trans η.apply_genericPoint
  have z : Order.height (f x) = 0 :=
    Order.height_eq_zero.mpr (fun _ _ => (Subsingleton.elim _ _).le)
  rw [(p ≫ s).height_eq_resTrdeg, ← i.resTrdeg_comp_of_isPreimmersion,
    sq.w_assoc, f.resTrdeg_comp, η.resTrdeg_comp_of_isPreimmersion, h,
    ← s.height_eq_resTrdeg, ← Scheme.Hom.height_add (𝟙 (Sp K)) f x, z, zero_add]

public lemma krullDim_generic (sq : IsPullback i f p η)
    (s : B ⟶ Sp k) [LocallyOfFiniteType s] [IrreducibleSpace X] [IrreducibleSpace Y] :
    Order.krullDim Y = Order.krullDim B + Order.krullDim X := by
  have : Flat i := MorphismProperty.of_isPullback sq.flip inferInstance
  have := i.isDominant_of_flat
  have e := sq.height_generic s (genericPoint X)
  rw [i.apply_genericPoint] at e
  simp only [← Scheme.height_genericPoint, ← WithBot.coe_add, e]

end CategoryTheory.IsPullback
