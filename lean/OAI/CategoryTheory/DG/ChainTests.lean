import OAI.CategoryTheory.DG.DGModule.Cofibrations
import OAI.CategoryTheory.DG.StableAbelian.ExactPairs

/-!
Families of exact tests into complexes detect weak equivalences and short exact sequences.
-/

/-! A criterion for models tested pointwise on chains. The `StableAbelian` instance for
`Cochain`, and shifted lines as compact generators in its homotopy category. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive
open scoped ZeroObject

universe v v' u u'

open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat MonoidalCategory
  BigradedDG.Morita.ShiftedRepresentable

open CofiberCalculus StableAbelian

namespace StableAbelian

universe w
variable {C : Type u} [Category.{v} C] [Abelian C] [Relative C]
variable {I : Sort w}

/-- Pointwise exact chain modules, with homotopy tested pointwise. -/
structure ChainTests (ev : I → C ⥤ Cochain) : Prop where
  exactCocontinuous (i : I) : ExactCocontinuous (ev i)
  ext : ∀ ⦃x y : C⦄ (f g : x ⟶ y),
    (∀ i, (ev i).map f = (ev i).map g) → f = g
  weakEq : ∀ ⦃x y : C⦄ (f : x ⟶ y),
    (∀ i, WeakEq ((ev i).map f)) → WeakEq f

namespace ChainTests

variable {ev : I → C ⥤ Cochain} (G : ChainTests ev) {x y z : C}

include G

theorem mono (f : x ⟶ y) (h : ∀ i, Mono ((ev i).map f)) : Mono f :=
  ⟨fun a b e => G.ext a b fun i =>
    (cancel_mono ((ev i).map f)).mp (by rw [← Functor.map_comp, e, Functor.map_comp])⟩

theorem epi (f : x ⟶ y) (h : ∀ i, Epi ((ev i).map f)) : Epi f :=
  ⟨fun a b e => G.ext a b fun i =>
    (cancel_epi ((ev i).map f)).mp (by rw [← Functor.map_comp, e, Functor.map_comp])⟩

theorem isIso (f : x ⟶ y) (h : ∀ i, IsIso ((ev i).map f)) : IsIso f := by
  have := G.mono f fun _ => inferInstance
  have := G.epi f fun _ => inferInstance
  exact isIso_of_mono_of_epi _

theorem shortExact (f : x ⟶ y) (g : y ⟶ z)
    (h : ∀ i, ShortExact ((ev i).map f) ((ev i).map g)) : ShortExact f g := by
  have zero (i) := (G.exactCocontinuous i).preservesSES.zero
  have m := G.mono f fun i => (h i).mono
  refine ShortExact.of_lift m (G.epi g fun i => (h i).epi) ?_ ?_
  · exact G.ext _ _ fun i => by rw [Functor.map_comp, Functor.map_zero, (h i).zero]
  · intro w k hk
    refine (ShortExact.coker f).lift k (G.ext _ _ fun i => ?_)
    obtain ⟨l, hl⟩ := (h i).lift ((ev i).map k)
      (by rw [← Functor.map_comp, hk, Functor.map_zero])
    rw [Functor.map_zero, Functor.map_comp, ← hl, assoc, ← Functor.map_comp,
      cokernel.condition, Functor.map_zero, comp_zero]

theorem isSum {J : Type} {x : J → C} [HasCoproduct x] {a : ∀ j, x j ⟶ y}
    (h : ∀ i, IsSum (fun j => (ev i).map (a j))) : IsSum a :=
  .detect fun f hf => G.isIso f fun i =>
    IsSum.map_detect (ev i) (G.exactCocontinuous i).sums (h i) f hf

theorem exactCocontinuous_of_post [HasCoproducts.{0} C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [Relative D]
    (F : D ⥤ C) (h : ∀ i, ExactCocontinuous (F ⋙ ev i)) : ExactCocontinuous F :=
  ⟨fun _ _ _ hf => G.weakEq _ fun i => (h i).homotopical hf,
   fun _ _ _ _ _ s => G.shortExact _ _ fun i => (h i).preservesSES s,
   fun _ _ _ _ s => G.isSum fun i => (h i).sums s⟩

theorem saturated {f : x ⟶ y} (h : IsIso (ho f)) : WeakEq f := by
  refine G.weakEq _ fun i => ?_
  have : IsIso ((G.exactCocontinuous i).homotopical.lift.map (ho f)) := inferInstance
  rw [Homotopical.lift_map, Homotopical.map_ho] at this
  exact weakEq_of_ho_isIso _

theorem three {x' y' z' : C}
    {f : x ⟶ y} {g : y ⟶ z} {f' : x' ⟶ y'} {g' : y' ⟶ z'}
    (s : ShortExact f g) (s' : ShortExact f' g')
    (a : x ⟶ x') (b : y ⟶ y') (c : z ⟶ z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    TwoOutOfThree (WeakEq a) (WeakEq b) (WeakEq c) := by
  have we (i) := (G.exactCocontinuous i).homotopical
  have t (i) := (G.exactCocontinuous i).preservesSES s
  have t' (i) := (G.exactCocontinuous i).preservesSES s'
  let p (i) : ShortComplex.mk _ _ (t i).zero ⟶ ShortComplex.mk _ _ (t' i).zero :=
    ShortComplex.homMk ((ev i).map a) ((ev i).map b) ((ev i).map c)
      (by simpa using congrArg (ev i).map hf.symm)
      (by simpa using congrArg (ev i).map hg.symm)
  exact ⟨fun hb hc => G.weakEq _ fun i =>
        Chains.weakEq_left (p i) (t i).short (t' i).short (we i hb) (we i hc),
    fun ha hc => G.weakEq _ fun i =>
        Chains.weakEq_middle (p i) (t i).short (t' i).short (we i ha) (we i hc),
    fun ha hb => G.weakEq _ fun i =>
        Chains.weakEq_right (p i) (t i).short (t' i).short (we i ha) (we i hb)⟩

theorem sums {J : Type} {x y : J → C} {X Y : C}
    {a : ∀ j, x j ⟶ X} {b : ∀ j, y j ⟶ Y}
    (s : IsSum a) (t : IsSum b) (f : ∀ j, x j ⟶ y j) {g : X ⟶ Y}
    (h : ∀ j, a j ≫ g = f j ≫ b j) (hf : ∀ j, WeakEq (f j)) :
    WeakEq g := by
  refine G.weakEq _ fun i => ?_
  exact MorphismProperty.IsStableUnderColimitsOfShape.condition
    (W := equivs Cochain) _ _ _ _
    ((G.exactCocontinuous i).sums s).isColimit ((G.exactCocontinuous i).sums t).isColimit
    (Discrete.natTrans fun j => (ev i).map (f j.as))
    (fun j => (G.exactCocontinuous i).homotopical (hf j.as)) ((ev i).map g)
    (fun j => by simpa using congrArg (ev i).map (h j.as))

end ChainTests

open Chains

theorem acyclic_chain (X : Cochain) : StableAbelian.Acyclic X ↔ Chains.Acyclic X :=
  ⟨fun h => (weakEq_acyclic h).mpr (acyclic_of_zero (isZero_zero _)),
   fun h => weakEq_of_acyclic _ h (acyclic_of_zero (isZero_zero _))⟩

/-- Minimal right action data. No coherence required. -/
structure Action (T : C ⥤ Cochain ⥤ C) where
  unit : T.flip.obj (𝟙_ Cochain) ≅ 𝟭 C
  assoc (X Y : Cochain) : T.flip.obj X ⋙ T.flip.obj Y ≅ T.flip.obj (X ⊗ Y)
  exactCocontinuous (x : C) : ExactCocontinuous (T.obj x)

variable {T : C ⥤ Cochain ⥤ C}

def Action.shift (t : Action T) {i j k : Degree} (h : i + j = k) :
    T.flip.obj (lineComplex i) ⋙ T.flip.obj (lineComplex j) ≅ T.flip.obj (lineComplex k) :=
  t.assoc _ _ ≪≫ T.flip.mapIso (tensorSingle h)

theorem Action.equivalence (t : Action T) (i : Degree) :
    (T.flip.obj (lineComplex i)).IsEquivalence :=
  .mk' _ (t.shift (add_neg_cancel i) ≪≫ t.unit).symm
    (t.shift (neg_add_cancel i) ≪≫ t.unit)

theorem ShortExact.preIso {A : Type u} [Category.{v} A] [Abelian A]
    {x x' y z : A} {f : x ⟶ y} {g : y ⟶ z}
    (s : ShortExact f g) (e : x ≅ x') :
    ShortExact (e.inv ≫ f) g :=
  s.iso e (Iso.refl _) (Iso.refl _) (by simp) (by simp)

/-- Criterion for chain-valued models. -/
@[implicit_reducible]
def ChainTests.stableAbelian [HasCoproducts.{0} C] {ev : I → C ⥤ Cochain} (G : ChainTests ev)
    (t : Action T) : StableAbelian C where
  saturated _ _ _ h := G.saturated h
  three _ _ _ _ _ _ _ _ _ _ s s' := G.three s s'
  sums _ _ _ _ _ _ _ s s' f _ h := G.sums s s' f h
  suspension := T.flip.obj (lineComplex (-step))
  equivalence := t.equivalence _
  contractibleMiddle := T.flip.obj (disk 0)
  incl := t.unit.inv ≫ T.flip.map (disk.incl 0)
  proj := T.flip.map (disk.proj (zero_sub step).symm)
  seq x := ((t.exactCocontinuous x).preservesSES (disk.ses (zero_sub step).symm)).preIso (t.unit.app x)
  acyclic x := (t.exactCocontinuous x).preservesSES.acyclic (t.exactCocontinuous x).homotopical ((acyclic_chain _).mpr (acyclic_disk 0))

end StableAbelian

namespace Chains

theorem exactCocontinuous_tensorLeft (X : Cochain) : ExactCocontinuous (tensorLeft X) :=
  ⟨fun _ _ _ h => h.whiskerLeft X, preservesSES_of_preserves _, sums_of_preserves _⟩

def tensorAction : StableAbelian.Action (curriedTensor Cochain) where
  unit := NatIso.ofComponents (fun X => ρ_ X) (fun f => rightUnitor_naturality f)
  assoc Y Z := NatIso.ofComponents (fun X => α_ X Y Z)
    (fun f => associator_naturality_left f Y Z)
  exactCocontinuous := exactCocontinuous_tensorLeft

theorem identityTests : ChainTests (fun _ : Unit => 𝟭 Cochain) :=
  ⟨fun _ => ExactCocontinuous.id, fun _ _ _ _ h => h (), fun _ _ _ h => h ()⟩

instance : StableAbelian Cochain := identityTests.stableAbelian tensorAction

theorem suspends_single : Suspends (fun i => Ho.of (lineComplex i)) :=
  fun i => ⟨i + -step, ⟨(localizationFunctor Cochain).mapIso (tensorSingle (i := i)
          (j := -step) rfl)⟩⟩

end Chains

namespace StableAbelian

variable {C : Type u} [Category.{v} C] [Abelian C] [Relative C]
    [HasCoproducts.{0} C] [StableAbelian C]

/-- Surjectivity on maps from cofibrant sources. -/
theorem surjective_ho (x y : C)
    (llp : ∀ {x' : C} (s : x' ⟶ x), Epi s → WeakEq s → ∃ l, l ≫ s = 𝟙 _) :
    Function.Surjective (fun f : x ⟶ y => ho f) := by
  intro g
  obtain ⟨_, s, g', ws, es, e⟩ := roof g
  obtain ⟨l, hl⟩ := llp s es ws
  exact ⟨l ≫ g', by dsimp only; rw [ho_comp, ← e, ← assoc, ← ho_comp, hl, ho_id, id_comp]⟩

end StableAbelian

namespace Chains

variable {X Y : Cochain} {i : Degree}

theorem onto_ho (X Y : Cochain) : Function.Surjective (fun f : X ⟶ Y => ho f) := by
  refine surjective_ho _ _ fun {X'} s e w => ?_
  have := mono_llp (0 : 0 ⟶ X) s ⟨e, w⟩
  have sq : CommSq 0 (0 : 0 ⟶ X) s (𝟙 _) := ⟨Subsingleton.elim ..⟩
  exact ⟨sq.lift, sq.fac_right⟩

def pointClass (f : lineComplex i ⟶ X) : X.cx.Cohomology i :=
  X.cx.cycleClass _ (f.maps_cycles (oneCycle i))

theorem pointClass_comp (f : lineComplex i ⟶ X) (g : X ⟶ Y) :
    pointClass (f ≫ g) = g.cohomologyMap i (pointClass f) := rfl

theorem pointClass_ofCycle (x : X) (hx : x ∈ X.cx.cycles i) :
    pointClass (ofCycle x hx) = X.cx.cycleClass x hx := by
  unfold pointClass
  congr 1
  exact ofCycle_one _ _

theorem pointClass_zero_iff (f : lineComplex i ⟶ X) :
    pointClass f = 0 ↔ Null f := by
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := (X.cx.cycleClass_eq_zero_iff _).mp h
    exact ⟨disk i, disk.incl i, disk.of y hy,
      (acyclic_chain _).mpr (acyclic_disk _),
      single_ext ((disk.incl_of_one _ hy).trans e)⟩
  · rintro ⟨Z, l, r, h, rfl⟩
    have hz : pointClass l = 0 :=
      (Z.cx.cycleClass_eq_zero_iff _).mpr ((acyclic_chain _).mp h _ (l.maps_cycles (oneCycle _)))
    rw [pointClass_comp, hz, map_zero]

theorem pointClass_eq_iff (f g : lineComplex i ⟶ X) :
    pointClass f = pointClass g ↔ ho f = ho g := by
  have : pointClass (f - g) = pointClass f - pointClass g :=
    X.cx.cycleClass_sub (f.maps_cycles (oneCycle _)) (g.maps_cycles (oneCycle _))
  rw [← sub_eq_zero, ← this, pointClass_zero_iff, ho_eq_iff]

/-- Maps from a single-degree line are cohomology classes. -/
def fromSingle (i : Degree) (X : Cochain) : DerivedHom (lineComplex i) X ≃ X.cx.Cohomology i :=
  Equiv.ofBijective (fun f => pointClass (onto_ho (lineComplex i) X f).choose) (by
    constructor
    · intro f g h
      exact (onto_ho _ _ f).choose_spec.symm.trans
        (((pointClass_eq_iff _ _).mp h).trans (onto_ho _ _ g).choose_spec)
    · intro x
      obtain ⟨y, hy, rfl⟩ := X.cx.exists_representative _ x
      exact ⟨ho (ofCycle y hy), ((pointClass_eq_iff _ _).mpr
        (onto_ho _ _ _).choose_spec).trans (pointClass_ofCycle _ _)⟩)

theorem fromSingle_ho (f : lineComplex i ⟶ X) :
    fromSingle i X (ho f) = pointClass f :=
  (pointClass_eq_iff _ _).mpr (onto_ho _ _ _).choose_spec

theorem fromSingle_comp (f : DerivedHom (lineComplex i) X) (g : X ⟶ Y) :
    fromSingle i Y (f ≫ ho g) = g.cohomologyMap i (fromSingle i X f) := by
  obtain ⟨f, rfl⟩ := onto_ho _ _ f
  rw [← ho_comp, fromSingle_ho, fromSingle_ho, pointClass_comp]

section Finite

variable {J : Type} (x : J → Cochain)

/-- Any element fixed by sufficiently large finite truncation. -/
theorem finite_coprod [DecidableEq J] (y : (∐ x).V) :
    ∃ t : Finset J, ∀ s : Finset J, t ⊆ s →
      (∑ j ∈ s, Sigma.π x j ≫ Sigma.ι x j) y = y := by
  refine colimit_induction (colimit.isColimit _) y
    ⟨∅, fun _ _ => map_zero _⟩ ?_ ?_
  · rintro ⟨j⟩ z
    refine ⟨{j}, fun s hs => app_eq z
      (show Sigma.ι x j ≫ (∑ k ∈ s, Sigma.π x k ≫ Sigma.ι x k) = Sigma.ι x j from ?_)⟩
    rw [comp_sum, Finset.sum_eq_single_of_mem j (hs (Finset.mem_singleton_self _))]
    · simp
    · intro k _ h
      rw [← assoc, Sigma.ι_π_of_ne x h.symm, zero_comp]
  · rintro a b ⟨r, hr⟩ ⟨t, ht⟩
    refine ⟨r ∪ t, fun s h => ?_⟩
    obtain ⟨h₁, h₂⟩ := Finset.union_subset_iff.mp h
    rw [map_add, hr s h₁, ht s h₂]

private theorem finite_hom (f : DerivedHom (lineComplex i) (∐ x)) :
    ∃ (s : Finset J) (g : ∀ j, DerivedHom (lineComplex i) (x j)),
      f = ∑ j ∈ s, g j ≫ ho (Sigma.ι x j) := by
  classical
  obtain ⟨f, rfl⟩ := onto_ho _ _ f
  obtain ⟨s, hs⟩ := finite_coprod x (f (1 : ℂ))
  have e : f ≫ (∑ j ∈ s, Sigma.π x j ≫ Sigma.ι x j) = f :=
    single_ext (hs _ le_rfl)
  rw [comp_sum] at e
  refine ⟨s, fun j => ho (f ≫ Sigma.π x j), ?_⟩
  simp only [← ho_comp, assoc]
  exact (congrArg ho e.symm).trans ((localizationFunctor Cochain).map_sum _ _)

end Finite

theorem compact_single (i : Degree) : Compact (Ho.of (lineComplex i)) := by
  intro J x y a h f
  have s := ho_sum (IsSum.sigma (fun j => (x j).obj))
  obtain ⟨t, g, eq⟩ := finite_hom _ (f ≫ (s.iso h).inv)
  refine ⟨t, g, ?_⟩
  conv_lhs => rw [← comp_id f, ← (s.iso h).inv_hom_id, ← assoc, eq, sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [assoc, s.ι_iso h j]

/-- Single-degree lines give compact generators. -/
theorem compactGenerators_single : CompactGenerators (fun i => Ho.of (lineComplex i)) := by
  refine ⟨compact_single,
    fun i x => small_of_injective (fromSingle i x.obj).injective, ?_⟩
  rintro ⟨X⟩ ⟨Y⟩ f hf
  obtain ⟨f, rfl⟩ := onto_ho _ _ f
  refine WeakEq.isIso ?_
  rw [weakEq_chain]
  intro i
  convert (fromSingle i Y).bijective.comp ((hf i).comp
    (fromSingle i X).symm.bijective) using 1
  funext x
  rw [Function.comp_apply, Function.comp_apply, fromSingle_comp,
    Equiv.apply_symm_apply]

end Chains

end

end OAI.CategoryTheory.DG

/-! Compact generation for derived dg modules. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive
open scoped ZeroObject

universe v v' u u'

open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat MonoidalCategory
  BigradedDG.Morita.ShiftedRepresentable

open CofiberCalculus StableAbelian

namespace StableAbelian

section

variable {C : Type u} [Category.{v} C] [Relative C]
variable {D : Type u'} [Category.{v'} D]

def natFromHo (F G : Ho C ⥤ D)
    (t : ∀ x : C, F.obj (.of x) ⟶ G.obj (.of x))
    (h : ∀ {x y : C} (f : x ⟶ y), F.map (ho f) ≫ t y = t x ≫ G.map (ho f)) :
    F ⟶ G where
  app x := t x.obj
  naturality _ _ f := Ho.naturality F G t h f

variable [Relative D]

/-- Lift a homotopical adjunction. -/
def adjFromHo {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) (l : Homotopical L) (r : Homotopical R) :
    l.lift ⊣ r.lift where
  unit := natFromHo _ _ (fun x => ho (adj.unit.app x)) (by
    intro x y f
    simpa only [Functor.id_map, Functor.comp_map,
      Homotopical.lift_map, Homotopical.map_ho, ho_comp] using congrArg ho (adj.unit.naturality f))
  counit := natFromHo _ _ (fun x => ho (adj.counit.app x)) (by
    intro x y f
    simpa only [Functor.id_map, Functor.comp_map,
      Homotopical.lift_map, Homotopical.map_ho, ho_comp] using congrArg ho (adj.counit.naturality f))
  left_triangle_components x := by
    change l.map (ho (adj.unit.app x.obj)) ≫ ho (adj.counit.app _) = _
    rw [Homotopical.map_ho, ← ho_comp]
    exact (congrArg ho (adj.left_triangle_components x.obj)).trans (ho_id _)
  right_triangle_components y := by
    change ho (adj.unit.app _) ≫ r.map (ho (adj.counit.app y.obj)) = _
    rw [Homotopical.map_ho, ← ho_comp]
    exact (congrArg ho (adj.right_triangle_components y.obj)).trans (ho_id _)

end

theorem ChainTests.detect {C : Type u} [Category.{v} C] [Abelian C]
    [Relative C] [HasCoproducts.{0} C] [StableAbelian C]
    {I : Type} {ev : I → C ⥤ Cochain} (G : ChainTests ev)
    {x y : Ho C} (f : x ⟶ y)
    (h : ∀ i, IsIso ((G.exactCocontinuous i).homotopical.lift.map f)) : IsIso f :=
  StableAbelian.detect (fun i => (G.exactCocontinuous i).homotopical) (fun _ => True)
    (fun _ _ _ => trivial) (fun k _ _ => G.weakEq k) f trivial trivial h

end StableAbelian

namespace CofiberCalculus

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable {I J : Type} {k : J → C} {L : I → C ⥤ D} {R : I → D ⥤ C}

theorem CompactGenerators.family [HasCoproducts.{0} D] (s : CompactGenerators k)
    (adj : ∀ i, L i ⊣ R i) (sums : ∀ i, Sums (R i))
    (detect : ∀ {x y : D} (f : x ⟶ y), (∀ i, IsIso ((R i).map f)) → IsIso f) :
    CompactGenerators (fun p : I × J => (L p.1).obj (k p.2)) := by
  have ha (i) := (sums i).additive
  refine ⟨fun _ => (s.compact _).left (adj _) (sums _), ?_, ?_⟩
  · rintro ⟨i, j⟩ x
    have := s.small j ((R i).obj x)
    exact small_of_injective ((adj i).homEquiv (k j) x).injective
  · intro x y f hf
    refine detect _ fun i => s.detect _ fun j => ?_
    convert ((adj i).homEquiv (k j) y).bijective.comp ((hf (i, j)).comp
      ((adj i).homEquiv (k j) x).symm.bijective) using 1
    funext g
    simp only [Function.comp_apply, Adjunction.homEquiv_naturality_right,
      Equiv.apply_symm_apply]

theorem Suspends.family [CofiberCalculus C] [CofiberCalculus D] (s : Suspends k)
    (comm : ∀ i, CommutesSuspension (L i)) :
    Suspends (fun p : I × J => (L p.1).obj (k p.2)) := by
  rintro ⟨i, j⟩
  obtain ⟨j', e⟩ := s.map (comm i) j
  exact ⟨(i, j'), e⟩

end CofiberCalculus

namespace DGModule

variable {A B : DG.DGCat}

/-- Evaluate at an object. -/
theorem exactCocontinuous_ev (a : A.Obj) : ExactCocontinuous (ev a) :=
  ⟨fun _ _ _ h => h a, preservesSES_of_preserves _, sums_of_preserves _⟩

theorem evaluationFamily (A : DG.DGCat) : ChainTests (ev (A := A)) :=
  ⟨exactCocontinuous_ev, fun _ _ _ _ h => Hom.ext h, fun _ _ _ h => h⟩

theorem exactCocontinuous_pull (f : A ⟶ B) : ExactCocontinuous (pull f) :=
  (evaluationFamily A).exactCocontinuous_of_post _ fun a => exactCocontinuous_ev (f.obj a)

theorem exactCocontinuous_tensor (M : DGModule A) : ExactCocontinuous (tensored.obj M) :=
  (evaluationFamily A).exactCocontinuous_of_post _ fun a => Chains.exactCocontinuous_tensorLeft
    (M.C a)

theorem exactCocontinuous_free (a : A.Obj) : ExactCocontinuous (free a) :=
  exactCocontinuous_tensor (corep a)

private def rightUnitMap (M : DGModule A) : M.tensorChain DGCat.TensorUnit.scalarComplex ⟶ M where
  app a := (DGCat.TensorUnit.rightUnitorIso (M.C a)).hom
  linear f z := by
    induction z using Tensor.ind with
    | ha => simp [*]
    | hp => rw [tensorChain_act, DGCat.TensorUnit.rightUnitor_hom, DGCat.TensorUnit.rightUnitor_hom, map_smul]

open BigradedDG (tensor) in
private theorem assoc_calc {M N X Y : Cochain}
    (f : M →ₗ[ℂ] N)
    (g : tensor M X →ₗ[ℂ] tensor N X)
    (h : tensor (tensor M X) Y →ₗ[ℂ] tensor (tensor N X) Y)
    (k : tensor M (tensor X Y) →ₗ[ℂ] tensor N (tensor X Y))
    (hg : ∀ m x, g ((product _ _).e m x) = (product _ _).e (f m) x)
    (hh : ∀ z y, h ((product _ _).e z y) = (product _ _).e (g z) y)
    (hk : ∀ m w, k ((product _ _).e m w) = (product _ _).e (f m) w)
    (z) :
    (Tensor.assocIso N X Y).hom (h z) = k ((Tensor.assocIso M X Y).hom z) := by
  induction z using Tensor.ind with
  | ha _ _ h₁ h₂ => simp only [map_add, CochainMap.map_add, h₁, h₂]
  | hp v y _ _ hv _ =>
    clear hv
    induction v using Tensor.ind with
    | ha _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, CochainMap.map_add, h₁, h₂]
    | hp => rw [hh, hg, Tensor.assocIso_prod, Tensor.assocIso_prod, hk]

private def assocMap (M : DGModule A) (X Y : Cochain) :
    (M.tensorChain X).tensorChain Y ⟶ M.tensorChain (X ⊗ Y) where
  app a := (Tensor.assocIso (M.C a) X Y).hom
  linear {a b} f z := assoc_calc ((M.act a b).e f)
    (((M.tensorChain X).act a b).e f) _ _
    (tensorChain_act a b f) (tensorChain_act (M := M.tensorChain X) a b f)
    (tensorChain_act a b f) z

def tensorRightUnit (M : DGModule A) : M.tensorChain (𝟙_ Cochain) ≅ M :=
  have : IsIso (rightUnitMap M) :=
    (DGModule.iso_iff _).mpr fun a => (ρ_ (M.C a)).isIso_hom
  asIso (rightUnitMap M)

def tensorAssoc (M : DGModule A) (X Y : Cochain) :
    (M.tensorChain X).tensorChain Y ≅ M.tensorChain (X ⊗ Y) :=
  have : IsIso (assocMap M X Y) :=
    (DGModule.iso_iff _).mpr fun a => (α_ (M.C a) X Y).isIso_hom
  asIso (assocMap M X Y)

def tensorAction : StableAbelian.Action (tensored (A := A)) where
  unit := NatIso.ofComponents tensorRightUnit
    (fun f => Hom.ext fun a => rightUnitor_naturality ((ev a).map f))
  assoc X Y := NatIso.ofComponents (fun M => tensorAssoc M X Y)
    (fun f => Hom.ext fun a => associator_naturality_left ((ev a).map f) X Y)
  exactCocontinuous := exactCocontinuous_tensor

instance : StableAbelian (DGModule A) := (evaluationFamily A).stableAbelian tensorAction

/-- Free/evaluation on derived categories. -/
def freeAdjHo (a : A.Obj) : (homotopical_free a).lift ⊣ (exactCocontinuous_ev a).homotopical.lift :=
  adjFromHo (freeAdj a) _ _

/-- Standard generators. -/
def generators (A : DG.DGCat) : A.Obj × Degree → Ho (DGModule A) :=
  fun p => .of ((free p.1).obj (lineComplex p.2))

theorem generator (A : DG.DGCat) : CompactGenerators (generators A) :=
  Chains.compactGenerators_single.family freeAdjHo (fun _ => (exactCocontinuous_ev _).lift_sums)
    (evaluationFamily A).detect

theorem suspends (A : DG.DGCat) : Suspends (generators A) :=
  Chains.suspends_single.family
    (L := fun a : A.Obj => (exactCocontinuous_free a).homotopical.lift)
    fun a => (exactCocontinuous_free a).comm

end DGModule

end

end OAI.CategoryTheory.DG
