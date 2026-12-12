import Mathlib.Data.Set.Card
import OAI.CategoryTheory.DG.SubsetDiagram

/-!
A supported map has source the tensor associated to a subset of the input slots. Maps with disjoint
supports admit a tensor product.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
universe w v u

variable {I J K : Type} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C] {R : SubsetDiagram I C}
  {X : I → C} {Y Z : C}

/-- Strong decomposition. -/
def SubsetDiagram.Strong (R : SubsetDiagram I C) : Prop :=
  ∀ ⦃x a b⦄ (p : DisjointUnion x a b), IsIso (R.decompose p)

structure IndexedTensor (X : I → C) where
  diagram : SubsetDiagram I C
  strong : diagram.Strong
  singletonIso (i : I) : diagram.obj {i} ≅ X i

/-- Linear expression. -/
structure SupportedMap (R : SubsetDiagram I C) (Y : C) where
  support : Set I
  map : R.obj support ⟶ Y

namespace SupportedMap

def atSupport (q : SupportedMap R Y) {s} (h : q.support = s) : R.obj s ⟶ Y :=
  eqToHom (congrArg _ h.symm) ≫ q.map

@[simp]
theorem atSupport_rfl (q : SupportedMap R Y) : q.atSupport rfl = q.map := by
  simp [atSupport]

theorem ext {q r : SupportedMap R Y} (h : q.support = r.support)
    (m : q.atSupport h = r.map) : q = r := by
  rcases q with ⟨s, f⟩
  rcases r with ⟨t, g⟩
  change s = t at h
  subst t
  simpa using m

def unit (R : SubsetDiagram I C) : SupportedMap R (𝟙_ C) := ⟨∅, R.unit.hom⟩

@[simp]
theorem unit_support : (unit R).support = ∅ := rfl

def var (R : SubsetDiagram I C) (s : Set I) : SupportedMap R (R.obj s) := ⟨s, 𝟙 _⟩

def post (q : SupportedMap R Y) (f : Y ⟶ Z) : SupportedMap R Z :=
  ⟨q.support, q.map ≫ f⟩

@[simp]
theorem post_support (q : SupportedMap R Y) (f : Y ⟶ Z) : (q.post f).support = q.support := rfl

def pairAt (q : SupportedMap R Y) (r : SupportedMap R Z) {s}
    (p : DisjointUnion s q.support r.support) : SupportedMap R (Y ⊗ Z) :=
  ⟨s, R.decompose p ≫ (q.map ⊗ₘ r.map)⟩

def pair (q : SupportedMap R Y) (r : SupportedMap R Z) (h : Disjoint q.support r.support) :
    SupportedMap R (Y ⊗ Z) :=
  pairAt q r ⟨h, rfl⟩

@[simp]
theorem pair_support (q : SupportedMap R Y) (r : SupportedMap R Z)
    (h : Disjoint q.support r.support) :
    (q.pair r h).support = q.support ∪ r.support := rfl

theorem pairAt_eq (q : SupportedMap R Y) (r : SupportedMap R Z) {s}
    (p : DisjointUnion s q.support r.support) :
    q.pairAt r p = q.pair r p.disj := by
  obtain rfl := p.union_eq
  rfl

end SupportedMap

def IndexedTensor.var (B : IndexedTensor X) (i : I) : SupportedMap B.diagram (X i) :=
  ⟨{i}, (B.singletonIso i).hom⟩

@[simp]
theorem IndexedTensor.var_support (B : IndexedTensor X) (i : I) :
    (B.var i).support = {i} := rfl

structure LaxLabels (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] where
  obj : C → Type w
  map {X Y : C} (f : X ⟶ Y) : obj X → obj Y
  map_id {X : C} (x : obj X) : map (𝟙 X) x = x
  map_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (x : obj X) :
    map (f ≫ g) x = map g (map f x)

  unit : obj (𝟙_ C)
  pair {X Y : C} : obj X → obj Y → obj (X ⊗ Y)
  map_tensor {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') (x : obj X) (y : obj Y) :
    map (f ⊗ₘ g) (pair x y) = pair (map f x) (map g y)
  assoc {X Y Z : C} (x : obj X) (y : obj Y) (z : obj Z) :
    map (α_ _ _ _).hom (pair (pair x y) z) = pair x (pair y z)
  left {X : C} (x : obj X) : map (λ_ _).hom (pair unit x) = x
  right {X : C} (x : obj X) : map (ρ_ _).hom (pair x unit) = x
  flip {X Y : C} (x : obj X) (y : obj Y) :
    map (β_ _ _).hom (pair x y) = pair y x

variable {F : LaxLabels.{w} C}

namespace LaxLabels

attribute [simp] map_id map_comp map_tensor assoc left right flip

@[simp]
theorem map_hom_inv (F : LaxLabels.{w} C) (e : Y ≅ Z) (y : F.obj Y) :
    F.map e.inv (F.map e.hom y) = y := by
  rw [← F.map_comp]; simp

@[simp]
theorem map_inv_hom (F : LaxLabels.{w} C) (e : Y ≅ Z) (z : F.obj Z) :
    F.map e.hom (F.map e.inv z) = z := by
  rw [← F.map_comp]; simp

theorem map_injective (F : LaxLabels.{w} C) (f : Y ⟶ Z) [IsIso f] :
    Function.Injective (F.map f) :=
  Function.LeftInverse.injective (F.map_hom_inv (asIso f))

/-- Coherent input values. -/
structure Input (F : LaxLabels.{w} C) (R : SubsetDiagram I C) where
  get (s : Set I) : F.obj (R.obj s)
  unit : F.map R.unit.hom (get ∅) = F.unit
  decompose {s a b} (p : DisjointUnion s a b) :
    F.map (R.decompose p) (get s) = F.pair (get a) (get b)

attribute [simp] Input.unit Input.decompose

@[ext]
theorem Input.ext {a b : F.Input R} (h : ∀ s, a.get s = b.get s) : a = b := by
  cases a
  cases b
  simp only [Input.mk.injEq]
  funext s
  exact h s

end LaxLabels

namespace SupportedMap

def eval (q : SupportedMap R Y) (a : F.Input R) : F.obj Y :=
  F.map q.map (a.get q.support)

theorem eval_atSupport (q : SupportedMap R Y) {s} (h : q.support = s) (a : F.Input R) :
    q.eval a = F.map (q.atSupport h) (a.get s) := by
  subst s
  rw [atSupport_rfl]; rfl

@[simp]
theorem unit_eval (a : F.Input R) : (unit R).eval a = F.unit :=
  a.unit

@[simp]
theorem var_eval (s : Set I) (a : F.Input R) :
    (var R s).eval a = a.get s :=
  F.map_id _

@[simp]
theorem post_eval (q : SupportedMap R Y) (f : Y ⟶ Z) (a : F.Input R) :
    (q.post f).eval a = F.map f (q.eval a) :=
  F.map_comp q.map f _

@[simp]
theorem pairAt_eval (q : SupportedMap R Y) (r : SupportedMap R Z) {s}
    (p : DisjointUnion s q.support r.support) (a : F.Input R) :
    (q.pairAt r p).eval a = F.pair (q.eval a) (r.eval a) := by
  simp [eval, pairAt]

@[simp]
theorem pair_eval (q : SupportedMap R Y) (r : SupportedMap R Z)
    (h : Disjoint q.support r.support) (a : F.Input R) :
    (q.pair r h).eval a = F.pair (q.eval a) (r.eval a) :=
  pairAt_eval _ _ _ _

end SupportedMap

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
universe w v u

variable {I J K : Type} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C] {R : SubsetDiagram I C}
  {X : I → C} {Y Z : C}

namespace SubsetDiagram

open Classical

private def postOption (f : Y ⟶ Z) (q : Option (SupportedMap R Y)) :=
  q.map (·.post f)

private def optionalPair :
    Option (SupportedMap R Y) → Option (SupportedMap R Z) → Option (SupportedMap R (Y ⊗ Z))
  | none, _ => none
  | _, none => none
  | some q, some r =>
    if h : Disjoint q.support r.support then some (q.pair r h) else none

private theorem optionalPair_some (q : SupportedMap R Y) (r : SupportedMap R Z) {s}
    (p : DisjointUnion s q.support r.support) :
    optionalPair (some q) (some r) = some (q.pairAt r p) := by
  rw [optionalPair, dite_eq_left p.disj, q.pairAt_eq r p]

private theorem optionalPair_assoc {W : C}
    (q : Option (SupportedMap R W)) (r : Option (SupportedMap R Y))
      (s : Option (SupportedMap R Z)) :
    postOption (α_ _ _ _).hom (optionalPair (optionalPair q r) s) = optionalPair q
      (optionalPair r s) := by
  have bn {U V : C} (u : Option (SupportedMap R U)) :
      optionalPair u (none : Option (SupportedMap R V)) = none := by cases u <;> rfl
  rcases q with _ | q
  · rfl
  rcases r with _ | r
  · rfl
  rcases s with _ | s
  · rw [bn, bn]; rfl

  by_cases h₁ : Disjoint q.support r.support
  swap
  · by_cases h₂ : Disjoint r.support s.support <;>
      simp [optionalPair, h₁, h₂, Set.disjoint_union_right, postOption]
  by_cases h₂ : Disjoint r.support s.support
  swap
  · simp [optionalPair, h₁, h₂, Set.disjoint_union_left, postOption]
  by_cases h₃ : Disjoint q.support s.support
  swap
  · simp [optionalPair, h₁, h₂, h₃, Set.disjoint_union_left, Set.disjoint_union_right, postOption]
  have p : DisjointUnion _ _ _ := ⟨h₁, rfl⟩
  have t : DisjointUnion _ _ _ := ⟨h₂, rfl⟩
  have p' : DisjointUnion _ (q.support ∪ r.support) s.support :=
    ⟨Set.disjoint_union_left.mpr ⟨h₃, h₂⟩, rfl⟩
  have t' : DisjointUnion _ q.support (r.support ∪ s.support) :=
    ⟨Set.disjoint_union_right.mpr ⟨h₁, h₃⟩, (Set.union_assoc ..).symm⟩
  rw [optionalPair_some q r p, optionalPair_some r s t, optionalPair_some (q.pairAt r p) s p',
      optionalPair_some q (r.pairAt s t) t']
  simp only [postOption, Option.map_some, Option.some.injEq,
    SupportedMap.pairAt, SupportedMap.post, SupportedMap.mk.injEq, true_and, heq_eq_eq]
  rw [assoc, ← whiskerRight_comp_tensorHom_assoc, associator_naturality,
    R.decompose_coassoc_assoc p' t' p t, whiskerLeft_comp_tensorHom]

def partialLabel (R : SubsetDiagram I C) : LaxLabels.{v} C where
  obj Y := Option (SupportedMap R Y)
  map := postOption
  map_id := by rintro X (_|⟨s,f⟩) <;> simp [postOption, SupportedMap.post]
  map_comp := by rintro X Y Z f g (_|q) <;> simp [postOption, SupportedMap.post]
  unit := some (SupportedMap.unit R)
  pair := optionalPair
  map_tensor := by
    rintro X X' Y Y' f g (_|q) (_|r)
    · rfl
    · rfl
    · rfl
    by_cases h : Disjoint q.support r.support <;>
      simp [optionalPair, h, postOption, SupportedMap.post, SupportedMap.pair, SupportedMap.pairAt,
        tensorHom_comp_tensorHom]
  assoc := optionalPair_assoc
  left := by
    rintro Y (_|q)
    · rfl
    rw [optionalPair_some (SupportedMap.unit R) q (.emptyLeft _)]
    change some _ = _
    congr 1
    refine SupportedMap.ext rfl ?_
    refine (SupportedMap.atSupport_rfl _).trans ?_
    change (R.decompose (.emptyLeft _) ≫ (R.unit.hom ⊗ₘ q.map)) ≫ _ = _
    rw [tensorHom_def, assoc, assoc, R.decompose_emptyLeft_assoc]
    monoidal
  right := by
    rintro Y (_|q)
    · rfl
    rw [optionalPair_some q (SupportedMap.unit R) (.emptyRight _)]
    change some _ = _
    congr 1
    refine SupportedMap.ext rfl ?_
    refine (SupportedMap.atSupport_rfl _).trans ?_
    change (R.decompose (.emptyRight _) ≫ (q.map ⊗ₘ R.unit.hom)) ≫ _ = _
    rw [tensorHom_def', assoc, assoc, R.decompose_emptyRight_assoc]
    monoidal

  flip := by
    rintro X Y (_|q) (_|r)
    · rfl
    · rfl
    · rfl
    by_cases h : Disjoint q.support r.support
    · have p : DisjointUnion _ _ _ := ⟨h, rfl⟩
      rw [optionalPair_some q r p, optionalPair_some r q p.flip]
      simp only [postOption, Option.map_some, Option.some.injEq,
        SupportedMap.pairAt, SupportedMap.post, SupportedMap.mk.injEq, true_and, heq_eq_eq]
      rw [R.decompose_flip p, assoc, assoc, BraidedCategory.braiding_naturality]
    · have h' : ¬Disjoint r.support q.support := fun d => h d.symm
      simp [optionalPair, h, h', postOption]

def noneLabel (R : SubsetDiagram I C) (Y : C) : R.partialLabel.obj Y := none

@[simp]
theorem map_noneLabel (f : Y ⟶ Z) :
    R.partialLabel.map f (R.noneLabel Y) = R.noneLabel Z := rfl

@[simp]
theorem pair_noneLabel (y : R.partialLabel.obj Y) :
    R.partialLabel.pair y (R.noneLabel Z) = R.noneLabel (Y ⊗ Z) := by cases y <;> rfl

end SubsetDiagram

namespace SupportedMap

def partialLabel (q : SupportedMap R Y) : R.partialLabel.obj Y := some q

@[elab_as_elim]
theorem partialLabel_cases {motive : R.partialLabel.obj Y → Prop} (y : R.partialLabel.obj Y)
    (alive : ∀ q : SupportedMap R Y, motive q.partialLabel) (dead : motive (R.noneLabel Y)) :
    motive y := by
  rcases y with _|q
  · exact dead
  · exact alive q

@[simp]
theorem partialLabel_inj (q r : SupportedMap R Y) : q.partialLabel = r.partialLabel ↔ q = r :=
  ⟨fun h => Option.some.inj h, by rintro rfl; rfl⟩

@[simp]
theorem partialLabel_ne_noneLabel (q : SupportedMap R Y) : q.partialLabel ≠ R.noneLabel Y :=
  Option.some_ne_none _

@[simp]
theorem noneLabel_ne_partialLabel (q : SupportedMap R Y) : R.noneLabel Y ≠ q.partialLabel :=
  (partialLabel_ne_noneLabel q).symm

theorem partialLabel_unit : R.partialLabel.unit = (unit R).partialLabel := rfl

theorem partialLabel_map (q : SupportedMap R Y) (f : Y ⟶ Z) :
    R.partialLabel.map f q.partialLabel = (q.post f).partialLabel := rfl

theorem partialLabel_pairAt (q : SupportedMap R Y) (r : SupportedMap R Z) {s}
    (p : DisjointUnion s q.support r.support) :
    R.partialLabel.pair q.partialLabel r.partialLabel = (q.pairAt r p).partialLabel :=
  SubsetDiagram.optionalPair_some _ _ _

theorem partialLabel_pair (q : SupportedMap R Y) (r : SupportedMap R Z)
    (h : Disjoint q.support r.support) :
    R.partialLabel.pair q.partialLabel r.partialLabel = (q.pair r h).partialLabel :=
  partialLabel_pairAt _ _ _

theorem partialLabel_pair_noneLabel (q : SupportedMap R Y) (r : SupportedMap R Z)
    (h : ¬ Disjoint q.support r.support) :
    R.partialLabel.pair q.partialLabel r.partialLabel = R.noneLabel _ := by
  change SubsetDiagram.optionalPair (some q) (some r) = none
  rw [SubsetDiagram.optionalPair, dite_eq_right h]

end SupportedMap

namespace SubsetDiagram
open SupportedMap

def generic (R : SubsetDiagram I C) : R.partialLabel.Input R where
  get s := (var R s).partialLabel
  unit := by
    rw [partialLabel_map, partialLabel_unit, partialLabel_inj]
    simp [post, var, SupportedMap.unit]
  decompose := by
    intro s a b p
    rw [partialLabel_map, partialLabel_pairAt (var R a) (var R b) p, partialLabel_inj]
    simp [post, var, pairAt]

theorem generic_get (s : Set I) :
    R.generic.get s = (var R s).partialLabel := rfl

end SubsetDiagram

namespace SupportedMap

theorem eval_generic (q : SupportedMap R Y) : q.eval R.generic = q.partialLabel := by
  rw [eval, SubsetDiagram.generic_get, partialLabel_map, partialLabel_inj]
  cases q
  simp [var, post]

theorem ext_eval {q r : SupportedMap R Y}
    (h : ∀ (F : LaxLabels.{v} C) (a : F.Input R), q.eval a = r.eval a) :
    q = r := by
  simpa only [eval_generic, partialLabel_inj] using h _ R.generic

end SupportedMap

theorem SubsetDiagram.ext_eval {s} {f g : R.obj s ⟶ Y}
    (h : ∀ (F : LaxLabels.{v} C) (a : F.Input R),
      F.map f (a.get s) = F.map g (a.get s)) : f = g := by
  have : (⟨s, f⟩ : SupportedMap R Y) = ⟨s, g⟩ := SupportedMap.ext_eval h
  simpa using this

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
universe w v u

variable {I J K : Type} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C] {R : SubsetDiagram I C}
  {X : I → C} {Y Z : C}

variable {s a b : Set J}

theorem DisjointUnion.preimage (p : DisjointUnion s a b) (f : I → J) :
    DisjointUnion (f ⁻¹' s) (f ⁻¹' a) (f ⁻¹' b) :=
  ⟨p.disj.preimage f, by rw [← p.union_eq]; rfl⟩

namespace SubsetDiagram

def pushforward (R : SubsetDiagram I C) (f : I → J) : SubsetDiagram J C where
  obj s := R.obj (f ⁻¹' s)
  unit := R.unit
  split p := R.decompose (p.toDisjointUnion.preimage f)
  flip p := R.decompose_flip (p.toDisjointUnion.preimage f)
  coassoc _ _ _ _ := R.decompose_coassoc _ _ _ _

theorem pushforward_decompose (R : SubsetDiagram I C) (f : I → J) (p : DisjointUnion s a b) :
    (R.pushforward f).decompose p = R.decompose (p.preimage f) := by
  induction p using DisjointUnion.byParts with
  | head =>
    exact ((R.pushforward f).decompose_emptyLeft_eq s).trans
      (R.decompose_emptyLeft_eq (f ⁻¹' s)).symm
  | tail =>
    exact ((R.pushforward f).decompose_emptyRight_eq s).trans
      (R.decompose_emptyRight_eq (f ⁻¹' s)).symm
  | parts p => exact (R.pushforward f).decompose_parts p

theorem Strong.pushforward (h : R.Strong) (f : I → J) :
    (R.pushforward f).Strong := by
  intro s a b p
  rw [pushforward_decompose]
  apply h

theorem strong_of_split (R : SubsetDiagram I C)
    (h : ∀ ⦃s a b⦄ (p : ProperSplit s a b), IsIso (R.split p)) :
    R.Strong := by
  intro s a b p
  induction p using DisjointUnion.byParts with
  | head => rw [decompose_emptyLeft_eq]; infer_instance
  | tail => rw [decompose_emptyRight_eq]; infer_instance
  | parts p => rw [R.decompose_parts p]; apply h

theorem Strong.split {s a b} (h : R.Strong) (p : ProperSplit s a b) :
    IsIso (R.split p) := by
  rw [← R.decompose_parts p]
  apply h

theorem Strong.product {S : SubsetDiagram I C} (h : R.Strong) (k : S.Strong) :
    (R.product S).Strong := by
  apply strong_of_split
  intro s a b p
  have := h.split p
  have := k.split p
  have := tensorμ_iso (R.obj a) (R.obj b) (S.obj a) (S.obj b)
  change IsIso ((R.split p ⊗ₘ S.split p) ≫ tensorμ _ _ _ _)
  infer_instance

end SubsetDiagram

theorem ProperSplit.false_of_subsingleton [Subsingleton I] {s a b : Set I}
    (p : ProperSplit s a b) : False := by
  obtain ⟨i, hi⟩ := p.left
  obtain ⟨j, hj⟩ := p.right
  obtain rfl := Subsingleton.elim i j
  exact Set.disjoint_left.mp p.disj hi hj

namespace SubsetDiagram

variable (I : Type) [Subsingleton I]
open Classical

private def singletonDiagram (Y : C) : SubsetDiagram I C where
  obj s := if s.Nonempty then Y else 𝟙_ C
  unit := eqToIso (by simp)
  split p := p.false_of_subsingleton.elim
  flip p := p.false_of_subsingleton.elim
  coassoc p _ _ _ := p.false_of_subsingleton.elim

theorem strong_of_subsingleton (R : SubsetDiagram I C) : R.Strong :=
  R.strong_of_split (fun _ _ _ p => p.false_of_subsingleton.elim)

end SubsetDiagram

namespace IndexedTensor

private theorem realize (X : I → C) (s : Set I) (hs : s.Finite) :
    ∃ R : SubsetDiagram I C, R.Strong ∧
      (∀ i ∈ s, Nonempty (R.obj {i} ≅ X i)) ∧
      (∀ i ∉ s, Nonempty (R.obj {i} ≅ 𝟙_ C)) := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    let A := SubsetDiagram.singletonDiagram Empty (𝟙_ C)
    let f : Empty → I := Empty.elim
    refine ⟨A.pushforward f, (SubsetDiagram.strong_of_subsingleton _ A).pushforward f, by simp, ?_⟩
    intro i _
    have : f ⁻¹' {i} = ∅ := by ext z; cases z
    exact ⟨eqToIso (congrArg A.obj this) ≪≫ A.unit⟩
  | @insert i s hi _ ih =>
    obtain ⟨R, h, yes, no⟩ := ih
    let A := SubsetDiagram.singletonDiagram Unit (X i)
    let f : Unit → I := fun _ => i
    let S := A.pushforward f
    have pos : S.obj {i} = X i :=
      ite_eq_left (show (f ⁻¹' {i}).Nonempty from ⟨(), rfl⟩)
    have neg (j : I) (n : j ≠ i) : S.obj {j} = 𝟙_ C :=
      ite_eq_right (show ¬ (f ⁻¹' {j}).Nonempty from fun ⟨_, h⟩ => n (Eq.symm h))

    refine ⟨R.product S, h.product ((SubsetDiagram.strong_of_subsingleton _ A).pushforward f), ?_,
        ?_⟩
    · intro j hj
      rcases hj with e|hj
      · subst j
        exact ⟨tensorIso (no i hi).some (eqToIso pos) ≪≫ λ_ _⟩
      · have n : j ≠ i := by rintro rfl; contradiction
        exact ⟨tensorIso (yes j hj).some (eqToIso (neg j n)) ≪≫ ρ_ _⟩
    · intro j hj
      have n : j ≠ i := fun e => hj (.inl e)
      exact ⟨tensorIso (no j (fun m => hj (.inr m))).some
        (eqToIso (neg j n)) ≪≫ ρ_ _⟩

theorem exists_indexedTensor [Finite I] (X : I → C) : Nonempty (IndexedTensor X) := by
  obtain ⟨R, h, yes, _⟩ := realize X Set.univ (Set.toFinite _)
  exact ⟨⟨R, h, fun i => (yes i trivial).some⟩⟩

def choose [Finite I] (X : I → C) : IndexedTensor X := (exists_indexedTensor X).some

end IndexedTensor

end

end OAI.CategoryTheory.DG
