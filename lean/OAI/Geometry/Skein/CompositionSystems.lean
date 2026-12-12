import OAI.CategoryTheory.DG.CohomologyTensor
import OAI.CategoryTheory.DG.IndexedTensor

/-!
Composition on cohomology categories comes with unit constraints and a notion of equivalence of
boundary objects.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Geometry.Skein.DiskEnhancement
open OAI.CategoryTheory.DG
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)
open MonoidalCategory OAI.CategoryTheory.DG.ArrowMonoid OAI.CategoryTheory.DG.ArrowUnit
universe u

structure CompositionSystem (N : Type u) where
  cell (x y : N) : CohomologyCat
  mul (x y z : N) : cell x y ⊗ cell y z ⟶ cell x z
  assoc {x y z w : N} (a : (cell x y).Obj) (b : (cell y z).Obj)
    (c : (cell z w).Obj) : ArrowUnit (cell x w).dg
  assoc_via (x y z w : N) : CohomologyCat.Comparison
    ((mul x y z ⊗ₘ 𝟙 (cell z w)) ≫ mul x z w)
    ((α_ _ _ _).hom ≫ (𝟙 (cell x y) ⊗ₘ mul y z w) ≫ mul x y w)
    (fun i => assoc i.1.1 i.1.2 i.2)

namespace CompositionSystem

open OAI.CategoryTheory.DG.CohomologyCat

variable {N M P Q : Type*} (L : CompositionSystem N) (R : CompositionSystem M)
    (S : CompositionSystem P) (T : CompositionSystem Q)
variable {x y z w : N}

abbrev Label (x y : N) := (L.cell x y).Obj

def stack (a : L.Label x y) (b : L.Label y z) : L.Label x z :=
  (L.mul x y z).obj (a, b)

lemma assoc_says (a : L.Label x y) (b : L.Label y z) (c : L.Label z w) :
    RepresentsIso (L.stack (L.stack a b) c) (L.stack a (L.stack b c)) (L.assoc a b c) :=
  (L.assoc_via x y z w).representsIso ((a, b), c)

/-- Optional unit elements with multiplication unitors. -/
structure UnitConstraints where
  unit (x : N) : L.Label x x
  left {x y : N} (a : L.Label x y) : ArrowUnit (L.cell x y).dg
  right {x y : N} (a : L.Label x y) : ArrowUnit (L.cell x y).dg
  left_via (x y : N) :
    Comparison (factorR (unit x) _ ≫ L.mul x x y) (𝟙 _) left
  right_via (x y : N) :
    Comparison (factorL _ (unit y) ≫ L.mul x y y) (𝟙 _) right

lemma UnitConstraints.left_says {L} (U : UnitConstraints L) (a : L.Label x y) :
    RepresentsIso (L.stack (U.unit x) a) a (U.left a) :=
  (U.left_via x y).representsIso a

lemma UnitConstraints.right_says {L} (U : UnitConstraints L) (a : L.Label x y) :
    RepresentsIso (L.stack a (U.unit y)) a (U.right a) :=
  (U.right_via x y).representsIso a

structure Map (f : N → M) where
  cell (x y : N) : L.cell x y ⟶ R.cell (f x) (f y)
  mul (x y z : N) :
    L.mul x y z ≫ cell x z = (cell x y ⊗ₘ cell y z) ≫ R.mul (f x) (f y) (f z)
  assoc {x y z w : N} (a : L.Label x y) (b : L.Label y z) (c : L.Label z w) :
    (cell x w).arrowUnit (L.assoc a b c) =
      R.assoc ((cell x y).obj a) ((cell y z).obj b) ((cell z w).obj c)

def identity : Map L L id where
  cell _ _ := 𝟙 _
  mul := by simp
  assoc _ _ _ := id_arrowUnit _

variable {L R S T}
variable {f : N → M} {g : M → P} {h : P → Q}

namespace Map

variable (F : L.Map R f) (G : R.Map S g) (H : S.Map T h)

lemma stack (a : L.Label x y) (b : L.Label y z) :
    (F.cell x z).obj (L.stack a b) =
      R.stack ((F.cell x y).obj a) ((F.cell y z).obj b) :=
  congrArg (fun k => k.obj (a, b)) (F.mul x y z)

lemma ext {F G : L.Map R f} (e : ∀ x y, F.cell x y = G.cell x y) :
    F = G := by
  cases F; cases G
  congr; funext x y; exact e x y

def seq : L.Map S (fun x => g (f x)) where
  cell x y := F.cell x y ≫ G.cell _ _
  mul x y z := by
    rw [← Category.assoc, F.mul, Category.assoc, G.mul,
      ← Category.assoc, tensorHom_comp_tensorHom]
  assoc a b c := by rw [comp_arrowUnit,F.assoc,G.assoc]; rfl

structure Preserves (U : L.UnitConstraints) (V : R.UnitConstraints) : Prop where
  unit (x : N) : (F.cell x x).obj (U.unit x) = V.unit (f x)
  left {x y : N} (a : L.Label x y) : (F.cell x y).arrowUnit (U.left a) =
    V.left ((F.cell x y).obj a)
  right {x y : N} (a : L.Label x y) : (F.cell x y).arrowUnit (U.right a) =
    V.right ((F.cell x y).obj a)

variable {U : L.UnitConstraints} {V : R.UnitConstraints} {W : S.UnitConstraints}

lemma Preserves.identity : (identity L).Preserves U U :=
  ⟨fun _ => rfl, fun _ => id_arrowUnit _, fun _ => id_arrowUnit _⟩

def Full : Prop := ∀ x y, QuasiFullyFaithful (F.cell x y)

def FullyFaithful : Prop := ∀ x y, DKEquivalence (F.cell x y)

variable {F G}

lemma FullyFaithful.full (r : F.FullyFaithful) : F.Full := fun x y => (r x y).qff

lemma FullyFaithful.identity : (identity L).FullyFaithful := fun _ _ => dk_of_iso (𝟙 _)

lemma FullyFaithful.seq (r : F.FullyFaithful) (s : G.FullyFaithful) : (F.seq G).FullyFaithful :=
  fun _ _ => (r ..).comp (s ..)

end Map

/-- Reindex nodes. -/
def along (R : CompositionSystem M) (f : N → M) : CompositionSystem N where
  cell x y := R.cell (f x) (f y)
  mul _ _ _ := R.mul ..
  assoc a b c := R.assoc a b c
  assoc_via _ _ _ _ := R.assoc_via ..

def UnitConstraints.along (V : R.UnitConstraints) (f : N → M) : (R.along f).UnitConstraints where
  unit x := V.unit (f x)
  left a := V.left a
  right a := V.right a
  left_via _ _ := V.left_via ..
  right_via _ _ := V.right_via ..

def Map.localize (F : L.Map R f) : L.Map (R.along f) (fun x => x) where
  cell := F.cell
  mul := F.mul
  assoc := F.assoc

end CompositionSystem

universe v w

lemma laxLabels_ext {C : Type w} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    {X Y : C} {f g : X ⟶ Y}
    (h : ∀ (F : LaxLabels.{v} C) (a : F.obj X), F.map f a = F.map g a) :
    f = g := by
  let B := IndexedTensor.choose (fun _ : Unit => X)
  apply (cancel_epi (B.singletonIso ()).hom).mp
  apply SubsetDiagram.ext_eval
  intro F e
  simp only [LaxLabels.map_comp, h]

end Geometry.Skein.DiskEnhancement

namespace CategoryTheory.DG.CohomologyCat

universe u

open _root_.CategoryTheory Category MonoidalCategory ArrowUnit

variable {X Y : CohomologyCat} {x : X.Obj} {y : Y.Obj}
variable (F : LaxLabels.{u} CohomologyCat)

def labelOfObj (x : X.Obj) : F.obj X :=
  F.map (state x) F.unit

lemma map_labelOfObj (f : X ⟶ Y) (x : X.Obj) :
    F.map f (labelOfObj F x) = labelOfObj F (f.obj x) := by
  rw [labelOfObj, ← LaxLabels.map_comp, state_map, labelOfObj]

lemma map_factorL (y : Y.Obj) (a : F.obj X) :
    F.map (factorL X y) a = F.pair a (labelOfObj F y) := by simp [factorL,labelOfObj]

lemma map_factorR (x : X.Obj) (b : F.obj Y) :
    F.map (factorR x Y) b = F.pair (labelOfObj F x) b := by simp [factorR,labelOfObj]

lemma labelOfObj_pair (x : X.Obj) (y : Y.Obj) :
    labelOfObj F (X := X ⊗ Y) (x, y) = F.pair (labelOfObj F x) (labelOfObj F y) := by
  rw [← map_factorR, map_labelOfObj, factorR_obj]

def IsoObj (x y : X.Obj) : Prop :=
  ∃ p : ArrowUnit X.dg, RepresentsIso x y p

lemma IsoObj.refl (x : X.Obj) : IsoObj x x :=
  ⟨1, representsIso_one.mpr rfl⟩

lemma IsoObj.symm {x x' : X.Obj} : IsoObj x x' → IsoObj x' x :=
  fun ⟨_, a⟩ => ⟨_, a.inv⟩

lemma IsoObj.trans {x x' x'' : X.Obj} : IsoObj x x' → IsoObj x' x'' → IsoObj x x'' :=
  fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩

lemma IsoObj.map {x x' : X.Obj} : IsoObj x x' → ∀ f : X ⟶ Y, IsoObj (f.obj x) (f.obj x') :=
  fun ⟨_, a⟩ f => ⟨_, f.representsIso a⟩

lemma QuasiFullyFaithful.isoObj_iff {f : X ⟶ Y} (h : QuasiFullyFaithful f) (x x' : X.Obj) :
    IsoObj (f.obj x) (f.obj x') ↔ IsoObj x x' :=
  ⟨fun ⟨_, a⟩ => let ⟨_, p, _⟩ := h.arrowUnit_surj a; ⟨_, p⟩,
   fun a => a.map f⟩

lemma IsoObj.pair {x x' : X.Obj} {y y' : Y.Obj} :
    IsoObj x x' → IsoObj y y' → IsoObj (X := X ⊗ Y) (x, y) (x', y') :=
  fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.tensorCode b⟩

lemma IsoObj.factorL {y y' : Y.Obj} (e : IsoObj y y') (X : CohomologyCat) :
    ∃ p, Comparison (factorL X y) (factorL X y') p := by
  obtain ⟨t, h⟩ := e
  have v : Comparison (state y) (state y') (fun _ => t) := comparison_unit h
  exact ⟨_, ((Comparison.refl (𝟙 X)).tensor v).pre (ρ_ X).inv⟩

lemma IsoObj.factorR {x x' : X.Obj} (e : IsoObj x x') (Y : CohomologyCat) :
    ∃ p, Comparison (factorR x Y) (factorR x' Y) p := by
  obtain ⟨t, h⟩ := e
  have v : Comparison (state x) (state x') (fun _ => t) := comparison_unit h
  exact ⟨_, (v.tensor (Comparison.refl (𝟙 Y))).pre (λ_ Y).inv⟩

lemma DKEquivalence.of_pair {f : X ⟶ Y} {g : Y ⟶ X}
    (l : DKEquivalence (f ≫ g)) (r : DKEquivalence (g ≫ f)) : DKEquivalence f where
  qff i j := by
    constructor
    · exact Function.Injective.of_comp (l.qff i j).injective
    · intro y
      obtain ⟨x, h⟩ := (l.qff i j).surjective (g.map y)
      refine ⟨x, ?_⟩
      apply (r.qff ..).injective
      rw [comp_map, comp_map, ← comp_map f g x, h]
  cover y := by
    obtain ⟨x, p, h⟩ := r.cover y
    exact ⟨g.obj x, p, h⟩

end CategoryTheory.DG.CohomologyCat

namespace Geometry.Skein.DiskEnhancement.CompositionSystem

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.CohomologyCat _root_.CategoryTheory Category
  MonoidalCategory

universe u

variable {N M : Type*} (L : CompositionSystem N)
variable {x y z w : N}

def prefixBy (a : L.Label x y) (z : N) : L.cell y z ⟶ L.cell x z :=
  factorR a _ ≫ L.mul ..

def appendBy (x : N) (b : L.Label y z) : L.cell x y ⟶ L.cell x z :=
  factorL _ b ≫ L.mul ..

lemma laxLabels_prefix (F : LaxLabels.{u} CohomologyCat) (a : L.Label x y)
    (s : F.obj (L.cell y z)) :
    F.map (L.prefixBy a z) s =
      F.map (L.mul ..) (F.pair (labelOfObj F a) s) := by
  rw [prefixBy, LaxLabels.map_comp, map_factorR]

lemma laxLabels_append (F : LaxLabels.{u} CohomologyCat) (b : L.Label y z)
    (s : F.obj (L.cell x y)) :
    F.map (L.appendBy x b) s =
      F.map (L.mul ..) (F.pair s (labelOfObj F b)) := by
  rw [appendBy, LaxLabels.map_comp, map_factorL]

lemma lit_stack (F : LaxLabels.{u} CohomologyCat) (a : L.Label x y) (b : L.Label y z) :
    labelOfObj F (L.stack a b) =
      F.map (L.mul ..) (F.pair (labelOfObj F a) (labelOfObj F b)) := by
  rw [← labelOfObj_pair, map_labelOfObj]; rfl

private lemma slide {X Y : CohomologyCat} {f g f' g' : X ⟶ Y} {p}
    (v : Comparison f g p) (a : f = f') (b : g = g') : ∃ q, Comparison f' g' q := by
  subst f'; subst g'; exact ⟨_, v⟩

lemma prefix_stack (a : L.Label x y) (b : L.Label y z) (w) :
    ∃ p, Comparison (L.prefixBy (L.stack a b) w)
      (L.prefixBy b w ≫ L.prefixBy a w) p := by
  let ab : (L.cell x y ⊗ L.cell y z).Obj := (a, b)
  apply slide ((L.assoc_via ..).pre (factorR ab _))
  all_goals apply laxLabels_ext; intros
  all_goals simp [map_factorR, ab, labelOfObj_pair, laxLabels_prefix, lit_stack]

lemma append_stack (x) (b : L.Label y z) (c : L.Label z w) :
    ∃ p, Comparison (L.appendBy x b ≫ L.appendBy x c)
      (L.appendBy x (L.stack b c)) p := by
  let bc : (L.cell y z ⊗ L.cell z w).Obj := (b, c)
  apply slide ((L.assoc_via ..).pre (factorL _ bc ≫ (α_ _ _ _).inv))
  all_goals apply laxLabels_ext; intros
  all_goals simp [map_factorL, bc, labelOfObj_pair, laxLabels_append, lit_stack]

lemma stack_near {a a' : L.Label x y} {b b' : L.Label y z}
    (ha : IsoObj a a') (hb : IsoObj b b') : IsoObj (L.stack a b) (L.stack a' b') :=
  (ha.pair hb).map (L.mul x y z)

variable {L} (U : L.UnitConstraints)

namespace UnitConstraints

lemma stack_unit (a : L.Label x y) : IsoObj (L.stack a (U.unit y)) a :=
  ⟨_, U.right_says ..⟩

lemma unit_stack (a : L.Label x y) : IsoObj (L.stack (U.unit x) a) a :=
  ⟨_, U.left_says ..⟩

private lemma dk_pre {a : L.Label x y} {b : L.Label y x}
    (h : IsoObj (L.stack a b) (U.unit x)) (z) :
    DKEquivalence (L.prefixBy b z ≫ L.prefixBy a z) := by
  obtain ⟨p, v⟩ := L.prefix_stack a b z
  obtain ⟨q, e⟩ := h.factorR (L.cell x z)
  exact v.dk ((e.post (L.mul ..)).symm.dk ((U.left_via x z).symm.dk (dk_of_iso _)))

private lemma dk_app {a : L.Label x y} {b : L.Label y x}
    (h : IsoObj (L.stack a b) (U.unit x)) (z) :
    DKEquivalence (L.appendBy z a ≫ L.appendBy z b) := by
  obtain ⟨p, v⟩ := L.append_stack z a b
  obtain ⟨q, e⟩ := h.factorL (L.cell z x)
  exact v.symm.dk ((e.post (L.mul ..)).symm.dk ((U.right_via z x).symm.dk (dk_of_iso _)))

def Invertible (a : L.Label x y) : Prop :=
  ∃ b : L.Label y x, IsoObj (L.stack a b) (U.unit x) ∧ IsoObj (L.stack b a) (U.unit y)

/-- Nodes connected by an arm. -/
def EquivalentBoundary (x y : N) : Prop :=
  ∃ a : L.Label x y, U.Invertible a

variable {U}

lemma Invertible.prefix_dk {a : L.Label x y} (h : U.Invertible a) (z) :
    DKEquivalence (L.prefixBy a z) :=
  let ⟨_, p, q⟩ := h
  .of_pair (U.dk_pre q z) (U.dk_pre p z)

lemma Invertible.append_dk {a : L.Label x y} (h : U.Invertible a) (z) :
    DKEquivalence (L.appendBy z a) :=
  let ⟨_, p, q⟩ := h
  .of_pair (U.dk_app p z) (U.dk_app q z)

lemma Invertible.congr {a b : L.Label x y} (ha : U.Invertible a) (h : IsoObj a b) :
    U.Invertible b :=
  let ⟨c, p, q⟩ := ha
  ⟨c, (L.stack_near h.symm (.refl _)).trans p,
    (L.stack_near (.refl _) h.symm).trans q⟩

lemma invertible_unit (U : L.UnitConstraints) (x : N) : U.Invertible (U.unit x) :=
  ⟨U.unit x, U.stack_unit _, U.stack_unit _⟩

lemma EquivalentBoundary.refl (x : N) : U.EquivalentBoundary x x := ⟨_, U.invertible_unit x⟩

lemma EquivalentBoundary.symm (h : U.EquivalentBoundary x y) : U.EquivalentBoundary y x :=
  let ⟨a, b, p, q⟩ := h; ⟨b, a, q, p⟩

/-- Node subset testing all nodes. -/
def EssentiallySurjective {I : Type*} (U : L.UnitConstraints) (i : I → N) : Prop :=
  ∀ x, ∃ j, U.EquivalentBoundary (i j) x

end UnitConstraints

namespace Map.Preserves

variable {R : CompositionSystem M} {f : N → M} {V : R.UnitConstraints}
variable {U} {F : L.Map R f}
variable (p : F.Preserves U V)
include p

lemma arm {a : L.Label x y} (h : U.Invertible a) : V.Invertible ((F.cell x y).obj a) := by
  obtain ⟨b, r, s⟩ := h
  refine ⟨(F.cell y x).obj b, ?_, ?_⟩
  · rw [← F.stack, ← p.unit]
    exact r.map _
  · rw [← F.stack, ← p.unit]
    exact s.map _

lemma reach (h : U.EquivalentBoundary x y) : V.EquivalentBoundary (f x) (f y) :=
  let ⟨_, h⟩ := h; ⟨_, p.arm h⟩

variable (rich : F.FullyFaithful)
include rich

lemma arm_iff (a : L.Label x y) :
    U.Invertible a ↔ V.Invertible ((F.cell x y).obj a) := by
  refine ⟨p.arm, ?_⟩
  rintro ⟨c, r, s⟩
  obtain ⟨b, nb⟩ := (rich y x).cover c
  change IsoObj _ _ at nb

  refine ⟨b, ?_, ?_⟩
  · apply ((rich x x).qff.isoObj_iff ..).mp
    rw [F.stack, p.unit]
    exact (R.stack_near (.refl _) nb.symm).trans r
  · apply ((rich y y).qff.isoObj_iff ..).mp
    rw [F.stack, p.unit]
    exact (R.stack_near nb.symm (.refl _)).trans s

lemma reach_iff : U.EquivalentBoundary x y ↔ V.EquivalentBoundary (f x) (f y) := by
  refine ⟨p.reach, ?_⟩
  rintro ⟨c, h⟩
  obtain ⟨a, na⟩ := (rich x y).cover c
  exact ⟨a, (p.arm_iff rich a).mpr (h.congr na)⟩

end Map.Preserves
end Geometry.Skein.DiskEnhancement.CompositionSystem

end

end OAI
