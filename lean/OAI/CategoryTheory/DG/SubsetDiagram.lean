import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import OAI.CategoryTheory.DG.RelativeCategory

/-!
Subsets index objects with coherent tensor decompositions along disjoint unions. The multifork of
proper decompositions defines the matching object.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

set_option backward.isDefEq.respectTransparency false

open MonoidalCategory Limits

variable {I : Type}

structure DisjointUnion (x a b : Set I) : Prop where
  disj : Disjoint a b
  union_eq : a ∪ b = x

structure ProperSplit (x a b : Set I) : Prop extends DisjointUnion x a b where
  left : a.Nonempty
  right : b.Nonempty

section

variable {x a b : Set I}

theorem DisjointUnion.flip (p : DisjointUnion x a b) : DisjointUnion x b a :=
  ⟨p.disj.symm, (Set.union_comm ..).trans p.union_eq⟩

theorem DisjointUnion.left_sub (p : DisjointUnion x a b) : a ⊆ x := by
  rw [← p.union_eq]
  exact Set.subset_union_left

theorem DisjointUnion.right_sub (p : DisjointUnion x a b) : b ⊆ x := p.flip.left_sub

theorem ProperSplit.flip (p : ProperSplit x a b) : ProperSplit x b a :=
  ⟨p.toDisjointUnion.flip, p.right, p.left⟩

theorem ProperSplit.left_ssub (p : ProperSplit x a b) : a ⊂ x := by
  obtain ⟨i, hi⟩ := p.right
  exact ⟨p.left_sub, fun h => Set.disjoint_left.mp p.disj (h (p.right_sub hi)) hi⟩

theorem ProperSplit.right_ssub (p : ProperSplit x a b) : b ⊂ x :=
  p.flip.left_ssub

theorem ProperSplit.nonempty (p : ProperSplit x a b) : x.Nonempty :=
  p.left.mono p.left_sub

end

structure SubsetDiagram (I : Type) (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] where
  obj (x : Set I) : C
  unit : obj ∅ ≅ 𝟙_ C
  split {x a b} (p : ProperSplit x a b) : obj x ⟶ obj a ⊗ obj b
  flip {x a b} (p : ProperSplit x a b) :
    split p.flip = split p ≫ (β_ _ _).hom
  coassoc {x a b c ab bc} (p : ProperSplit x ab c) (q : ProperSplit x a bc)
      (r : ProperSplit ab a b) (s : ProperSplit bc b c) :
    split p ≫ split r ▷ obj c ≫ (α_ _ _ _).hom =
      split q ≫ obj a ◁ split s

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

namespace SubsetDiagram

attribute [reassoc] flip coassoc

variable (R S : SubsetDiagram I C)

@[ext]
structure Hom where
  app (x) : R.obj x ⟶ S.obj x
  unit : app ∅ ≫ S.unit.hom = R.unit.hom
  split {x a b} (p : ProperSplit x a b) :
    app x ≫ S.split p = R.split p ≫ (app a ⊗ₘ app b)

attribute [reassoc] Hom.unit Hom.split

instance : Category.{v} (SubsetDiagram I C) where
  Hom := Hom
  id X := {
    app := fun _ => 𝟙 _
    unit := by simp
    split := by simp
  }
  comp f g := {
    app := fun x => f.app x ≫ g.app x
    unit := by rw [assoc, g.unit, f.unit]
    split := by intros; rw [assoc, g.split, f.split_assoc, tensorHom_comp_tensorHom]
  }

@[simp]
theorem id_app (x) : (𝟙 R : R ⟶ R).app x = 𝟙 _ := rfl

@[simp]
theorem comp_app {R S T : SubsetDiagram I C} (f : R ⟶ S) (g : S ⟶ T) (x) :
    (f ≫ g).app x = f.app x ≫ g.app x := rfl

@[simps]
def ev (x : Set I) : SubsetDiagram I C ⥤ C where
  obj R := R.obj x
  map f := f.app x

instance [Relative C] : Relative (SubsetDiagram I C) := Relative.detect ev

structure Two (x : Set I) where
  a : Set I
  b : Set I
  p : ProperSplit x a b

structure Triple (x : Set I) where
  a : Set I
  b : Set I
  c : Set I
  ab : Set I
  bc : Set I
  p : ProperSplit x ab c
  q : ProperSplit x a bc
  r : ProperSplit ab a b
  s : ProperSplit bc b c

def shape (x : Set I) : MulticospanShape where
  L := Two x
  R := Two x ⊕ Triple x
  fst
    | .inl t => ⟨_, _, t.p.flip⟩
    | .inr t => ⟨_, _, t.p⟩
  snd
    | .inl t => t
    | .inr t => ⟨_, _, t.q⟩

def index (x : Set I) : MulticospanIndex (shape x) C where
  left t := R.obj t.a ⊗ R.obj t.b
  right
    | .inl t => R.obj t.b ⊗ R.obj t.a
    | .inr t => R.obj t.a ⊗ R.obj t.b ⊗ R.obj t.c
  fst
    | .inl _ => 𝟙 _
    | .inr t => R.split t.r ▷ R.obj t.c ≫ (α_ _ _ _).hom
  snd
    | .inl _ => (β_ _ _).hom
    | .inr t => R.obj t.a ◁ R.split t.s

variable [HasLimitsOfSize.{0, 0} C]

def matching (x : Set I) : C := multiequalizer (R.index x)

variable {x a b : Set I}

def leg (p : ProperSplit x a b) : R.matching x ⟶ R.obj a ⊗ R.obj b :=
  Multiequalizer.ι (R.index x) ⟨_, _, p⟩

@[reassoc]
theorem leg_flip (p : ProperSplit x a b) :
    R.leg p.flip = R.leg p ≫ (β_ _ _).hom := by
  rw [← comp_id (R.leg p.flip)]
  exact Multiequalizer.condition (R.index x) (.inl ⟨_, _, p⟩)

@[reassoc]
theorem leg_assoc {c ab bc} (p : ProperSplit x ab c) (q : ProperSplit x a bc)
    (r : ProperSplit ab a b) (s : ProperSplit bc b c) :
    R.leg p ≫ R.split r ▷ R.obj c ≫ (α_ _ _ _).hom =
      R.leg q ≫ R.obj a ◁ R.split s :=
  Multiequalizer.condition (R.index x) (.inr ⟨_, _, _, _, _, p, q, r, s⟩)

@[ext]
theorem hom_ext {Z : C} {f g : Z ⟶ R.matching x}
    (h : ∀ {a b} (p : ProperSplit x a b), f ≫ R.leg p = g ≫ R.leg p) : f = g :=
  Multiequalizer.hom_ext (R.index x) f g (fun t => h t.p)

structure Family (x : Set I) (Z : C) where
  val {a b : Set I} (p : ProperSplit x a b) : Z ⟶ R.obj a ⊗ R.obj b
  flip {a b : Set I} (p : ProperSplit x a b) :
    val p.flip = val p ≫ (β_ _ _).hom
  coassoc {a b c ab bc : Set I} (p : ProperSplit x ab c) (q : ProperSplit x a bc)
      (r : ProperSplit ab a b) (s : ProperSplit bc b c) :
    val p ≫ R.split r ▷ R.obj c ≫ (α_ _ _ _).hom =
      val q ≫ R.obj a ◁ R.split s

variable {Z : C}

def lift (f : R.Family x Z) : Z ⟶ R.matching x :=
  Multiequalizer.lift (R.index x) _ (fun t => f.val t.p) (by
    rintro (t | t)
    · exact (comp_id _).trans (f.flip _)
    · exact f.coassoc _ _ _ _)

@[reassoc (attr := simp)]
theorem lift_leg (f : R.Family x Z) (p : ProperSplit x a b) :
    R.lift f ≫ R.leg p = f.val p := by
  unfold lift leg
  rw [Multiequalizer.lift_ι]

def toMatching (x : Set I) : R.obj x ⟶ R.matching x :=
  R.lift {
    val := R.split
    flip := R.flip
    coassoc := R.coassoc
  }

@[reassoc (attr := simp)]
theorem toMatching_leg (p : ProperSplit x a b) :
    R.toMatching x ≫ R.leg p = R.split p := by
  unfold toMatching
  rw [lift_leg]

namespace Hom
variable {R S}

def matching (f : R ⟶ S) (x : Set I) : R.matching x ⟶ S.matching x :=
  S.lift {
    val := fun p => R.leg p ≫ (f.app _ ⊗ₘ f.app _)
    flip := by
      intro a b p
      rw [R.leg_flip p]
      simp only [assoc, BraidedCategory.braiding_naturality]
    coassoc := by
      intro a b c ab bc p q r s

      rw [assoc, assoc, tensorHom_comp_whiskerRight_assoc,
        tensorHom_comp_whiskerLeft, f.split r, f.split s,
        ← whiskerRight_comp_tensorHom_assoc, associator_naturality,
        R.leg_assoc_assoc p q r s, whiskerLeft_comp_tensorHom]
  }

@[reassoc (attr := simp)]
theorem matching_leg (f : R ⟶ S) (p : ProperSplit x a b) :
    f.matching x ≫ S.leg p = R.leg p ≫ (f.app a ⊗ₘ f.app b) := by
  unfold Hom.matching
  rw [lift_leg]

@[reassoc]
theorem toMatching_naturality (f : R ⟶ S) (x : Set I) :
    R.toMatching x ≫ f.matching x = f.app x ≫ S.toMatching x := by
  apply S.hom_ext
  intro _ _ p
  simp [f.split p]

def relMatching (f : R ⟶ S) (x : Set I) :
    R.obj x ⟶ pullback (f.matching x) (S.toMatching x) :=
  pullback.lift (R.toMatching x) (f.app x) (f.toMatching_naturality x)

@[reassoc (attr := simp)]
theorem relMatching_fst (f : R ⟶ S) (x : Set I) :
    f.relMatching x ≫ pullback.fst _ _ = R.toMatching x :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem relMatching_snd (f : R ⟶ S) (x : Set I) :
    f.relMatching x ≫ pullback.snd _ _ = f.app x :=
  pullback.lift_snd _ _ _

end Hom

@[simp]
theorem id_matching (x : Set I) :
    (𝟙 R : R ⟶ R).matching x = 𝟙 _ := by
  apply R.hom_ext
  intro _ _ p
  simp

@[simp]
theorem comp_matching {R S T : SubsetDiagram I C} (f : R ⟶ S) (g : S ⟶ T) (x : Set I) :
    (f ≫ g).matching x = f.matching x ≫ g.matching x := by
  apply T.hom_ext
  intro _ _ p
  simp

@[simps]
def matchingFunctor (x : Set I) : SubsetDiagram I C ⥤ C where
  obj R := R.matching x
  map f := f.matching x

def AcyclicMatching [HasCofFactorization C] : Prop :=
  ∀ ⦃x : Set I⦄, x.Nontrivial → trivialFib C (R.toMatching x)

end SubsetDiagram

class MatchingAcyclicity (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [HasLimitsOfSize.{0, 0} C] [HasCofFactorization C] : Prop where
  trivialFib_matching : ∀ {I : Type} [Finite I] {R S : SubsetDiagram I C} (f : R ⟶ S) (x : Set I),
    (∀ y, y ⊂ x → y.Nonempty → trivialFib C (f.relMatching y)) →
    trivialFib C (f.matching x)

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits MonoidalCategory
universe v u

variable {I : Type} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C]
variable {x a b : Set I}

namespace DisjointUnion

theorem emptyLeft (x : Set I) : DisjointUnion x ∅ x := ⟨by simp, by simp⟩

theorem emptyRight (x : Set I) : DisjointUnion x x ∅ := (emptyLeft x).flip

theorem emptyRight_eq (p : DisjointUnion x ∅ b) : b = x := by simpa using p.union_eq

theorem emptyLeft_eq (p : DisjointUnion x a ∅) : a = x := p.flip.emptyRight_eq

/-- Check separately on left/right degenerate cuts and proper cuts. -/
@[elab_as_elim]
theorem byParts {motive : ∀ {a b : Set I}, DisjointUnion x a b → Prop}
    (p : DisjointUnion x a b)
    (head : motive (emptyLeft x)) (tail : motive (emptyRight x))
    (parts : ∀ {a b} (q : ProperSplit x a b), motive q.toDisjointUnion) :
    motive p := by
  rcases Set.eq_empty_or_nonempty a with rfl | ha
  · obtain rfl := p.emptyRight_eq
    exact head
  rcases Set.eq_empty_or_nonempty b with rfl | hb
  · obtain rfl := p.emptyLeft_eq
    exact tail
  exact parts ⟨p, ha, hb⟩

end DisjointUnion

namespace SubsetDiagram
variable (R : SubsetDiagram I C)

open Classical in
def decompose (p : DisjointUnion x a b) : R.obj x ⟶ R.obj a ⊗ R.obj b :=
  if ha : a = ∅ then
    (λ_ _).inv ≫ R.unit.inv ▷ _ ≫ eqToHom (by
      subst a
      rw [p.emptyRight_eq])
  else if hb : b = ∅ then
    (ρ_ _).inv ≫ _ ◁ R.unit.inv ≫ eqToHom (by
      subst b
      rw [p.emptyLeft_eq])
  else
    R.split ⟨p, Set.nonempty_iff_ne_empty.mpr ha, Set.nonempty_iff_ne_empty.mpr hb⟩

@[reassoc]
theorem decompose_parts (p : ProperSplit x a b) :
    R.decompose p.toDisjointUnion = R.split p := by
  rw [decompose, dite_eq_right p.left.ne_empty, dite_eq_right p.right.ne_empty]

@[reassoc]
theorem decompose_emptyLeft_eq (x : Set I) :
    R.decompose (.emptyLeft x) = (λ_ _).inv ≫ R.unit.inv ▷ _ := by
  simp only [decompose, dite_true, eqToHom_refl, comp_id]

@[reassoc]
theorem decompose_emptyRight_eq (x : Set I) :
    R.decompose (.emptyRight x) = (ρ_ _).inv ≫ _ ◁ R.unit.inv := by
  by_cases hx : x = ∅
  · subst x
    rw [decompose_emptyLeft_eq R ∅, ← cancel_epi R.unit.inv,
      ← leftUnitor_inv_comp_tensorHom, ← rightUnitor_inv_comp_tensorHom]
    monoidal
  simp only [decompose, hx, dite_false, dite_true, eqToHom_refl, comp_id]

@[reassoc]
theorem decompose_emptyLeft (x : Set I) :
    R.decompose (.emptyLeft x) ≫ R.unit.hom ▷ _ = (λ_ _).inv := by
  simp [decompose_emptyLeft_eq R x]

@[reassoc]
theorem decompose_emptyRight (x : Set I) :
    R.decompose (.emptyRight x) ≫ _ ◁ R.unit.hom = (ρ_ _).inv := by
  simp [decompose_emptyRight_eq R x]

@[reassoc]
theorem decompose_flip (p : DisjointUnion x a b) :
    R.decompose p.flip = R.decompose p ≫ (β_ _ _).hom := by
  induction p using DisjointUnion.byParts with
  | head =>
    rw [decompose_emptyRight_eq R x, decompose_emptyLeft_eq R x, assoc,
      BraidedCategory.braiding_naturality_left, leftUnitor_inv_braiding_assoc]
  | tail =>
    rw [decompose_emptyLeft_eq R x, decompose_emptyRight_eq R x, assoc,
      BraidedCategory.braiding_naturality_right, rightUnitor_inv_braiding_assoc]
  | parts q =>
    rw [decompose_parts R q.flip, decompose_parts R q, R.flip]

@[reassoc]
theorem decompose_coassoc {c ab bc : Set I} (p : DisjointUnion x ab c) (q : DisjointUnion x a bc)
    (r : DisjointUnion ab a b) (s : DisjointUnion bc b c) :
    R.decompose p ≫ R.decompose r ▷ R.obj c ≫ (α_ _ _ _).hom =
      R.decompose q ≫ R.obj a ◁ R.decompose s := by
  rcases Set.eq_empty_or_nonempty a with rfl | ha
  · have := r.emptyRight_eq
    subst ab
    have := q.emptyRight_eq
    subst bc
    rw [decompose_emptyLeft_eq R b, decompose_emptyLeft_eq R x, assoc, ← whisker_exchange]
    monoidal
  rcases Set.eq_empty_or_nonempty b with rfl | hb
  · have := r.emptyLeft_eq
    subst ab
    have := s.emptyRight_eq
    subst bc
    rw [decompose_emptyRight_eq R a, decompose_emptyLeft_eq R c]
    monoidal
  rcases Set.eq_empty_or_nonempty c with rfl | hc
  · have := p.emptyLeft_eq
    subst ab
    have := s.emptyLeft_eq
    subst bc
    rw [decompose_emptyRight_eq R x, decompose_emptyRight_eq R b, assoc, whisker_exchange_assoc]
    monoidal
  let r' : ProperSplit ab a b := ⟨r, ha, hb⟩
  let s' : ProperSplit bc b c := ⟨s, hb, hc⟩
  let p' : ProperSplit x ab c := ⟨p, r'.nonempty, hc⟩
  let q' : ProperSplit x a bc := ⟨q, ha, s'.nonempty⟩
  rw [decompose_parts R p', decompose_parts R q', decompose_parts R r', decompose_parts R s']
  exact R.coassoc p' q' r' s'

variable {R} {S : SubsetDiagram I C}

@[reassoc]
theorem Hom.unit_inv_app (f : R ⟶ S) :
    R.unit.inv ≫ f.app ∅ = S.unit.inv := by
  rw [← cancel_mono S.unit.hom, assoc, f.unit]
  simp

@[reassoc]
theorem Hom.decompose (f : R ⟶ S) (p : DisjointUnion x a b) :
    f.app x ≫ S.decompose p = R.decompose p ≫ (f.app a ⊗ₘ f.app b) := by
  induction p using DisjointUnion.byParts with
  | head =>
    rw [decompose_emptyLeft_eq S x, decompose_emptyLeft_eq R x, assoc,
      whiskerRight_comp_tensorHom, f.unit_inv_app, leftUnitor_inv_comp_tensorHom]
  | tail =>
    rw [decompose_emptyRight_eq S x, decompose_emptyRight_eq R x, assoc,
      whiskerLeft_comp_tensorHom, f.unit_inv_app, rightUnitor_inv_comp_tensorHom]
  | parts q =>
    rw [decompose_parts S q, decompose_parts R q]
    exact f.split q

end SubsetDiagram

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits MonoidalCategory
universe v u

variable {I : Type} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C]
variable {x a b : Set I}

namespace SubsetDiagram

section braid
variable (A B C' D : C)

lemma tensorμ_iso : IsIso (tensorμ A B C' D) :=
  ⟨tensorδ A B C' D, tensorμ_tensorδ .., tensorδ_tensorμ ..⟩

lemma tensorμ_flip :
    tensorμ A B C' D ≫ (β_ _ _).hom =
      ((β_ A B).hom ⊗ₘ (β_ C' D).hom) ≫ tensorμ B A D C' := by
  simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding C' B, tensorHom_def]

end braid

section product

variable (R S : SubsetDiagram I C)

def tensorSplit (p : ProperSplit x a b) :
    R.obj x ⊗ S.obj x ⟶ (R.obj a ⊗ S.obj a) ⊗ (R.obj b ⊗ S.obj b) :=
  (R.split p ⊗ₘ S.split p) ≫ tensorμ _ _ _ _

lemma tensorSplit_flip (p : ProperSplit x a b) :
    tensorSplit R S p.flip = tensorSplit R S p ≫ (β_ _ _).hom := by
  rw [tensorSplit, tensorSplit, R.flip, S.flip, assoc, tensorμ_flip, tensorHom_comp_tensorHom_assoc]

@[reassoc]
lemma μ_left {A B X Y : C} (f : A ⟶ X) (g : B ⟶ Y) (D E : C) :
    tensorμ A D B E ≫ (f ⊗ₘ g) ▷ (D ⊗ E) =
      (f ▷ D ⊗ₘ g ▷ E) ≫ tensorμ X D Y E := by
  simpa using (tensorμ_natural f (𝟙 D) g (𝟙 E)).symm

@[reassoc]
lemma μ_right (D E : C) {A B X Y : C} (f : A ⟶ X) (g : B ⟶ Y) :
    tensorμ D A E B ≫ (D ⊗ E) ◁ (f ⊗ₘ g) =
      (D ◁ f ⊗ₘ E ◁ g) ≫ tensorμ D X E Y := by
  simpa using (tensorμ_natural (𝟙 D) f (𝟙 E) g).symm

lemma tensorSplit_assoc {c ab bc : Set I} (p : ProperSplit x ab c) (q : ProperSplit x a bc)
    (r : ProperSplit ab a b) (s : ProperSplit bc b c) :
    tensorSplit R S p ≫ tensorSplit R S r ▷ _ ≫ (α_ _ _ _).hom =
      tensorSplit R S q ≫ _ ◁ tensorSplit R S s := by
  simp only [tensorSplit, comp_whiskerRight, whiskerLeft_comp, assoc]
  rw [μ_left_assoc, μ_right_assoc, associator_monoidal]
  simp only [tensorHom_comp_tensorHom_assoc]
  rw [R.coassoc p q r s, S.coassoc p q r s]

def product : SubsetDiagram I C where
  obj x := R.obj x ⊗ S.obj x
  unit := tensorIso R.unit S.unit ≪≫ λ_ _
  split := tensorSplit R S
  flip := tensorSplit_flip R S
  coassoc := tensorSplit_assoc R S

@[reassoc]
lemma product_split (p : ProperSplit x a b) :
    (product R S).split p = (R.split p ⊗ₘ S.split p) ≫ tensorμ _ _ _ _ := rfl

end product

variable (R : SubsetDiagram I C)
variable {c d ab cd ac bd bcd bc : Set I}

def reassociate (A B C' D : C) : (A ⊗ B) ⊗ C' ⊗ D ⟶ A ⊗ (B ⊗ C') ⊗ D :=
  (α_ _ _ _).hom ≫ A ◁ (α_ _ _ _).inv

@[reassoc]
lemma decompose_reassociate (p : DisjointUnion x ab cd) (l : DisjointUnion ab a b)
    (r : DisjointUnion cd c d)
    (e : DisjointUnion x a bcd) (f : DisjointUnion bcd bc d)
    (g : DisjointUnion bc b c) (h : DisjointUnion bcd b cd) :
    R.decompose p ≫ (R.decompose l ⊗ₘ R.decompose r) ≫ reassociate _ _ _ _ =
      R.decompose e ≫ _ ◁ (R.decompose f ≫ R.decompose g ▷ R.obj d) := by
  rw [reassociate, tensorHom_def, assoc, associator_naturality_right_assoc,
    R.decompose_coassoc_assoc p e l h,
    ← whiskerLeft_comp, ← whiskerLeft_comp, ← R.decompose_coassoc_assoc f h g r]
  simp only [Iso.hom_inv_id, comp_id]

lemma μ_reassociate (A B C' D : C) :
    tensorμ A B C' D ≫ reassociate A C' B D =
      reassociate A B C' D ≫ A ◁ (β_ B C').hom ▷ D := by
  dsimp only [tensorμ, reassociate]
  monoidal

lemma decompose_square_aux (p : DisjointUnion x ab cd) (l : DisjointUnion ab a b)
    (r : DisjointUnion cd c d)
    (q : DisjointUnion x ac bd) (u : DisjointUnion ac a c) (v : DisjointUnion bd b d)
    (e : DisjointUnion x a bcd) (f : DisjointUnion bcd bc d)
    (g : DisjointUnion bc b c) (h : DisjointUnion bcd b cd) (h' : DisjointUnion bcd c bd) :
    R.decompose p ≫ (R.decompose l ⊗ₘ R.decompose r) ≫ tensorμ _ _ _ _ =
      R.decompose q ≫ (R.decompose u ⊗ₘ R.decompose v) := by
  have : IsIso (reassociate (R.obj a) (R.obj c) (R.obj b) (R.obj d)) := by
    unfold reassociate
    infer_instance
  rw [← cancel_mono (reassociate (R.obj a) (R.obj c) (R.obj b) (R.obj d))]
  simp only [assoc]
  rw [μ_reassociate, R.decompose_reassociate_assoc p l r e f g h,
    R.decompose_reassociate q u v e f g.flip h', R.decompose_flip g,
    comp_whiskerRight, ← assoc (R.decompose f), ← whiskerLeft_comp]

end SubsetDiagram

lemma DisjointUnion.reassoc {c ab : Set I} (p : DisjointUnion x ab c) (q : DisjointUnion ab a b) :
    DisjointUnion x a (b ∪ c) ∧ DisjointUnion (b ∪ c) b c := by
  obtain ⟨dp, rfl⟩ := p
  obtain ⟨dq, rfl⟩ := q
  rw [Set.disjoint_union_left] at dp
  exact ⟨⟨Set.disjoint_union_right.mpr ⟨dq, dp.1⟩, (Set.union_assoc ..).symm⟩, ⟨dp.2, rfl⟩⟩

namespace SubsetDiagram

@[reassoc]
lemma decompose_square (R : SubsetDiagram I C) {c d ab cd ac bd : Set I}
    (p : DisjointUnion x ab cd) (l : DisjointUnion ab a b) (r : DisjointUnion cd c d)
    (q : DisjointUnion x ac bd) (u : DisjointUnion ac a c) (v : DisjointUnion bd b d) :
    R.decompose p ≫ (R.decompose l ⊗ₘ R.decompose r) ≫ tensorμ _ _ _ _ =
      R.decompose q ≫ (R.decompose u ⊗ₘ R.decompose v) := by
  obtain ⟨e, h⟩ := p.reassoc l
  obtain ⟨f, g⟩ := h.flip.reassoc r.flip
  refine R.decompose_square_aux p l r q u v e f.flip g.flip h ?_
  rw [show b ∪ cd = c ∪ bd from by rw [← r.union_eq, ← v.union_eq, Set.union_left_comm]]
  exact (q.reassoc u).2

end SubsetDiagram

end

end OAI.CategoryTheory.DG
