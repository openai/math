import OAI.CategoryTheory.DG.Multimap

/-!
Tensor products of a finite family can be split along a partition and transported along a
reindexing.
-/

namespace OAI.Geometry.Skein.VacuumPlacement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG

universe w v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {I J : Type} {X : I → C} {Y Z : C} {F : LaxLabels.{w} C} {R : SubsetDiagram J C}

structure MonoidalProperty (P : MorphismProperty C) : Prop where
  always {A B : C} (f : A ⟶ B) [IsIso f] : P f
  seq {A B D : C} {f : A ⟶ B} {g : B ⟶ D} : P f → P g → P (f ≫ g)
  tensor {A B D E : C} {f : A ⟶ B} {g : D ⟶ E} : P f → P g → P (f ⊗ₘ g)

namespace MonoidalProperty

variable {P : MorphismProperty C} (d : MonoidalProperty P)
include d

lemma pair {u : SupportedMap R Y} {v : SupportedMap R Z}
    (i : P u.map) (j : P v.map) (e : Disjoint u.support v.support)
    (a : R.Strong) : P (u.pair v e).map :=
  d.seq (@MonoidalProperty.always _ _ _ _ d _ _ _ (a _)) (d.tensor i j)

lemma cast {u : SupportedMap R Y} (i : P u.map) {s} (e : u.support = s) : P (u.atSupport e) :=
  d.seq (d.always _) i

lemma packedOn (a : R.Strong) (B : IndexedTensor X) {t : Set I}
    (q : ∀ i ∈ t, SupportedMap R (X i)) (p : ∀ i h, P (q i h).map) {s hs u}
    (k : B.PackedOn q s hs u) : P u.map := by
  induction k with
  | empty => exact d.seq (d.always R.unit.hom) (d.always _)
  | single i h => exact d.seq (p i h) (d.always _)
  | pair _ _ _ _ e i j => exact d.seq (d.pair i j e a) (d.always _)

lemma pack [Finite I] (a : R.Strong) (B : IndexedTensor X)
    (q : ∀ i, SupportedMap R (X i)) (h : SupportedMap.DisjointSupports q) (p : ∀ i, P (q i).map)
      (s : Set I) :
    P (B.pack q h s).map :=
  d.packedOn a B (fun i _ => q i) (fun i _ => p i) (B.packedOn ..)

end MonoidalProperty

omit [SymmetricCategory C] in
lemma monoidalPropertyIso : MonoidalProperty (fun {_X _Y : C} f => IsIso f) where
  always := by intros; assumption
  seq := by intros; infer_instance
  tensor := by intros; infer_instance

abbrev TensorObjects [Finite I] (X : I → C) := Multimap.tensorObj X

namespace TensorObjects

variable [Finite I]

abbrev enumeration (X : I → C) (F : LaxLabels.{w} C) (x : ∀ i, F.obj (X i)) :
    F.obj (TensorObjects X) :=
  ((IndexedTensor.choose X).input x).get Set.univ

lemma ext {f g : TensorObjects X ⟶ Y}
    (h : ∀ (F : LaxLabels.{v} C) (x : ∀ i, F.obj (X i)),
      F.map f (enumeration X F x) = F.map g (enumeration X F x)) : f = g :=
  Multimap.top_ext _ h

def single (X : Unit → C) : TensorObjects X ≅ X () :=
  Multimap.single X ()

lemma single_enumeration {X : Unit → C} (F : LaxLabels.{w} C) (x : ∀ i, F.obj (X i)) :
    F.map (single X).hom (enumeration X F x) = x () :=
  Multimap.single_hom_eval () x

def none (X : Empty → C) : TensorObjects X ≅ 𝟙_ C :=
  eqToIso (congrArg (IndexedTensor.choose X).diagram.obj
    (show Set.univ = (∅ : Set Empty) from by ext z; cases z)) ≪≫
    (IndexedTensor.choose X).diagram.unit

lemma none_enumeration {X : Empty → C} (F : LaxLabels.{w} C) (x : ∀ i, F.obj (X i)) :
    F.map (none X).hom (enumeration X F x) = F.unit :=
  ((SupportedMap.unit (IndexedTensor.choose X).diagram).eval_atSupport
      (s := Set.univ) (by ext z; cases z) ((IndexedTensor.choose X).input x)).symm.trans
    (SupportedMap.unit_eval _)

variable [Finite J] {T : J → C}
variable (q : ∀ j, SupportedMap (IndexedTensor.choose X).diagram (T j))
  (h : SupportedMap.DisjointSupports q) (a : ∀ i, ∃ j, i ∈ (q j).support)

include a in
lemma used : ((IndexedTensor.choose T).pack q h Set.univ).support = Set.univ := by
  rw [IndexedTensor.pack_support]
  simpa using Set.eq_univ_of_forall (fun i => Set.mem_iUnion.mpr (a i))

def mapOnInputs : TensorObjects X ⟶ TensorObjects T :=
  SupportedMap.atSupport _ (used q h a)

lemma mapOnInputs_enumeration (F : LaxLabels.{w} C) (x : ∀ i, F.obj (X i)) :
    F.map (mapOnInputs q h a) (enumeration X F x) =
      enumeration T F (fun j => (q j).eval ((IndexedTensor.choose X).input x)) :=
  (SupportedMap.eval_atSupport _ (used q h a) ((IndexedTensor.choose X).input x)).symm.trans
    (IndexedTensor.pack_eval ..)

lemma mapOnInputs_preservesProperty {P : MorphismProperty C} (d : MonoidalProperty P)
    (p : ∀ j, P (q j).map) :
    P (mapOnInputs q h a) :=
  d.cast (d.pack (IndexedTensor.choose X).strong _ q h p _) _

variable {U : I → C} (f : ∀ i, X i ⟶ U i)

def map : TensorObjects X ⟶ TensorObjects U :=
  mapOnInputs (fun i => ((IndexedTensor.choose X).var i).post (f i))
    (IndexedTensor.var_decompose (IndexedTensor.choose X))
    (fun i => ⟨i, rfl⟩)

lemma map_preservesProperty {P : MorphismProperty C} (d : MonoidalProperty P) (p : ∀ i, P (f i)) :
    P (map f) :=
  mapOnInputs_preservesProperty _ _ _ d (fun i => d.seq
      (d.always ((IndexedTensor.choose X).singletonIso i).hom) (p i))

lemma map_enumeration (F : LaxLabels.{w} C) (x : ∀ i, F.obj (X i)) :
    F.map (map f) (enumeration X F x) = enumeration U F (fun i => F.map (f i) (x i)) := by
  simp [map, mapOnInputs_enumeration]

lemma map_comp {W : I → C} (g : ∀ i, U i ⟶ W i) :
    map (fun i => f i ≫ g i) = map f ≫ map g := by
  apply ext; intros; simp [map_enumeration, LaxLabels.map_comp]

variable (X) (r : J → I) (d : Function.Injective r)

def slice : SupportedMap (IndexedTensor.choose X).diagram (TensorObjects (X ∘ r)) :=
  (IndexedTensor.choose (X ∘ r)).pack (fun j => (IndexedTensor.choose X).var (r j))
    (fun _ _ n => (IndexedTensor.choose X).var_decompose (fun e => n (d e))) Set.univ

lemma slice_iso : IsIso (slice X r d).map :=
  monoidalPropertyIso.pack (IndexedTensor.choose X).strong _ _ _
    (fun j => inferInstanceAs (IsIso ((IndexedTensor.choose X).singletonIso (r j)).hom)) _

lemma slice_scope : (slice X r d).support = Set.range r := by
  ext; simp [slice, eq_comm]

lemma slice_eval (F : LaxLabels.{w} C) (x : ∀ i, F.obj (X i)) :
    (slice X r d).eval ((IndexedTensor.choose X).input x) =
    enumeration (X ∘ r) F (fun j => x (r j)) := by
  simp [slice, enumeration]

variable [Finite (I ⊕ J)] (D : I ⊕ J → C)

def half :
    SupportedMap (IndexedTensor.choose D).diagram (TensorObjects (D ∘ Sum.inl) ⊗
        TensorObjects (D ∘ Sum.inr)) :=
  (slice D Sum.inl Sum.inl_injective).pair (slice D Sum.inr Sum.inr_injective) (by
    rw [slice_scope, slice_scope]
    exact Set.disjoint_left.mpr (by rintro _ ⟨i,rfl⟩ ⟨j,e⟩; cases e))

lemma half_scope : (half D).support = Set.univ := by
  rw [half, SupportedMap.pair_support, slice_scope, slice_scope]
  apply Set.eq_univ_of_forall; rintro (_|_)
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

def split : TensorObjects D ≅ TensorObjects (D ∘ Sum.inl) ⊗ TensorObjects (D ∘ Sum.inr) :=
  @asIso _ _ _ _ ((half D).atSupport (half_scope D))
    (monoidalPropertyIso.cast (monoidalPropertyIso.pair (slice_iso ..) (slice_iso ..)
      _ (IndexedTensor.choose D).strong) _)

lemma split_enumeration (F : LaxLabels.{w} C) (x : ∀ i, F.obj (D i)) :
    F.map (split D).hom (enumeration D F x) =
      F.pair (enumeration (D ∘ Sum.inl) F (fun i => x (.inl i)))
        (enumeration (D ∘ Sum.inr) F (fun i => x (.inr i))) := by
  refine ((half D).eval_atSupport (half_scope D) ((IndexedTensor.choose D).input x)).symm.trans ?_
  rw [half, SupportedMap.pair_eval, slice_eval, slice_eval]

end TensorObjects

end

end OAI.Geometry.Skein.VacuumPlacement
