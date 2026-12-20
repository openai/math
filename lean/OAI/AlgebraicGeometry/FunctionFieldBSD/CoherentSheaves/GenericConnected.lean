module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FlatMono
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Geometric connectedness and generic fiber

If Y is irreducible and B geometrically irreducible, Y→B having
geometrically connected generic fiber implies Y is geometrically
connected. Similarly irreducible.
-/

open _root_.AlgebraicGeometry CategoryTheory Limits

variable {k K : Type} [Field k] [Field K] {X Y B : Scheme.{0}}

namespace AlgebraicGeometry.Scheme.Hom

public lemma irreducibleSpace_of_flat_mono (f : X ⟶ Y)
    [Flat f] [Mono f] [Nonempty X] [IrreducibleSpace Y] :
    IrreducibleSpace X := by
  have h (x : X) := Flat.generalizingMap f (genericPoint_specializes (f x))
  obtain ⟨y, _, e⟩ := h (Classical.ofNonempty : X)
  have hg : IsGenericPoint y Set.univ := by
    refine Set.eq_univ_of_forall (fun x => ?_)
    obtain ⟨z, hz, he⟩ := h x
    obtain rfl : y = z := f.injective (e.trans he.symm)
    exact hz.mem_closure
  exact (irreducibleSpace_def X).mpr hg.isIrreducible

public lemma irreducibleSpace_target (f : X ⟶ Y)
    [IsDominant f] [IrreducibleSpace X] : IrreducibleSpace Y := by
  have h := ((irreducibleSpace_def X).mp inferInstance).image _ f.continuous.continuousOn
  exact (irreducibleSpace_def Y).mpr (by simpa [f.denseRange.closure_range] using h.closure)

public lemma connectedSpace_target (f : X ⟶ Y)
    [IsDominant f] [ConnectedSpace X] : ConnectedSpace Y :=
  haveI := f.denseRange.preconnectedSpace f.continuous
  ⟨⟨f Classical.ofNonempty⟩⟩

public lemma geometricallyIrreducible_flat_mono
    (f : X ⟶ Y) [Nonempty X] [Flat f] [Mono f]
    (g : Y ⟶ Sp k) [GeometricallyIrreducible g] :
    GeometricallyIrreducible (f ≫ g) := by
  constructor
  intro K _ t Z a b sq
  let j := pullback.lift (a ≫ f) b (show (a ≫ f) ≫ g = b ≫ t from
    (Category.assoc ..).trans sq.w)
  have sq' : IsPullback a j f (pullback.fst g t) :=
    .of_bot (by simpa [j, pullback.lift_snd] using sq) (pullback.lift_fst ..).symm
      (.of_hasPullback g t)
  have : Flat j := MorphismProperty.of_isPullback sq' inferInstance
  have : Mono j := sq'.flip.mono_fst_of_mono inferInstance
  have : Surjective t := ⟨Function.surjective_to_subsingleton _⟩
  have : Surjective a := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Nonempty Z := ⟨(a.surjective Classical.ofNonempty).choose⟩
  exact j.irreducibleSpace_of_flat_mono

public lemma geomConnected_of_irreducible (f : X ⟶ Y) [GeometricallyIrreducible f] :
    GeometricallyConnected f := by
  constructor
  intro K _ t Z a b sq
  have : IrreducibleSpace Z :=
    GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _ sq
  exact inferInstanceAs (ConnectedSpace Z)

public lemma geomIrreducible_of_smooth (f : X ⟶ Y) [Smooth f] [GeometricallyConnected f] :
    GeometricallyIrreducible f := by
  constructor
  intro K _ t Z a b sq
  have : ConnectedSpace Z := GeometricallyConnected.geometrically_connectedSpace _ _ _ sq
  have : Smooth b := MorphismProperty.of_isPullback sq inferInstance
  have := b.isIntegral_of_smooth
  exact inferInstanceAs (IrreducibleSpace Z)

public lemma isDominant_baseChange_of_isOpenMap {Z : Scheme.{0}}
    {a : Z ⟶ X} {b : Z ⟶ Y} {f : X ⟶ B} {g : Y ⟶ B}
    (sq : IsPullback a b f g) [IsDominant f] (hg : IsOpenMap g) :
    IsDominant b := by
  refine ⟨(Dense.preimage f.denseRange hg).mono ?_⟩
  rintro y ⟨x, e⟩
  obtain ⟨z, _, hz⟩ := Scheme.exists_preimage_of_isPullback sq x y e
  exact ⟨z, hz⟩

private lemma geom_target (f : X ⟶ Y) [IsDominant f] (g : Y ⟶ Sp k)
    (P : Scheme.{0} → Prop)
    (tr : ∀ {Z T : Scheme.{0}} (i : Z ⟶ T), IsDominant i → P Z → P T)
    (h : geometrically P (f ≫ g)) :
    geometrically P g := by
  intro K _ t Z a b sq
  have : UniversallyOpen a := MorphismProperty.of_isPullback sq.flip inferInstance
  have pb := IsPullback.of_hasPullback f a
  exact tr _ (isDominant_baseChange_of_isOpenMap pb a.isOpenMap)
    (h _ _ _ (pb.paste_vert sq))

public lemma geomIrreducible_target (f : X ⟶ Y) [IsDominant f] (g : Y ⟶ Sp k)
    [GeometricallyIrreducible (f ≫ g)] : GeometricallyIrreducible g :=
  ⟨geom_target f g _ (fun i _ _ => i.irreducibleSpace_target)
    GeometricallyIrreducible.geometrically_irreducibleSpace⟩

public lemma geomConnected_target (f : X ⟶ Y) [IsDominant f] (g : Y ⟶ Sp k)
    [GeometricallyConnected (f ≫ g)] : GeometricallyConnected g :=
  ⟨geom_target f g _ (fun i _ _ => i.connectedSpace_target)
    GeometricallyConnected.geometrically_connectedSpace⟩

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.IsPullback

variable [IrreducibleSpace Y] {η : Sp K ⟶ B} [Flat η] [Mono η]
variable {f : X ⟶ Sp K} {i : X ⟶ Y} {p : Y ⟶ B}

public lemma geomIrreducible_generic (sq : IsPullback i f p η)
    [GeometricallyIrreducible f]
    (s : B ⟶ Sp k) [GeometricallyIrreducible s] : GeometricallyIrreducible (p ≫ s) := by
  have : Flat i := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Nonempty X := ⟨(f.surjective default).choose⟩
  have := i.isDominant_of_flat
  have := η.geometricallyIrreducible_flat_mono s
  have : GeometricallyIrreducible (i ≫ p ≫ s) :=
    (sq.w_assoc s).symm ▸ GeometricallyIrreducible.comp f (η ≫ s)
  exact i.geomIrreducible_target (p ≫ s)

public lemma geomConnected_generic (sq : IsPullback i f p η)
    [GeometricallyConnected f]
    (s : B ⟶ Sp k) [GeometricallyIrreducible s] : GeometricallyConnected (p ≫ s) := by
  have : Flat i := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Nonempty X := ⟨(f.surjective default).choose⟩
  have := i.isDominant_of_flat
  have := η.geometricallyIrreducible_flat_mono s
  have := (η ≫ s).geomConnected_of_irreducible
  have : GeometricallyConnected (i ≫ p ≫ s) :=
    (sq.w_assoc s).symm ▸ GeometricallyConnected.comp f (η ≫ s)
  exact i.geomConnected_target (p ≫ s)

end CategoryTheory.IsPullback
