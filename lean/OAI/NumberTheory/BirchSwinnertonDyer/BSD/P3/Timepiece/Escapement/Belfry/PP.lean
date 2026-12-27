module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic


noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Belfry

open CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] {W : C}
  (T : Set (End W))

@[expose] public section

/-- A single premise of our pp-formula.
The variables are `x a` for `a` ranging over endomorphisms of `W`. This is
just an indexing convenience; **the formula can only apply test operators**. -/
inductive Premise
  /-- `x (a+b) = x a + x b` -/
  | add (a b : End W)
  /-- `x (a≫t) = t (x a)` -/
  | test (a : End W) (t : T)

variable {T} (F : C ⥤ AddCommGrpCat.{v})

def Premise.holds (x : End W → F.obj W) : Premise T → Prop
  | .add a b => x (a+b) = x a + x b
  | .test a t => x (a ≫ t.1) = F.map t.1 (x a)

variable (T)

/-- **Finite pp presentation**, valid under all additive functors to abelian groups.

The formula is:
* introduce variables from the stock `(x a)`,
* equate input and output to `x id` and `x m` resp.,
* impose the finite conjunction of premises.

This is a genuine pp-formula: only finitely many variables occur; these are the only
ones that need existential quantification (extend to other variables by zero). -/
def PP (m : End W) : Prop :=
  ∃ s : Finset (Premise T), ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive] (u v : F.obj W),
    F.map m u = v ↔ ∃ x, x (𝟙 W) = u ∧ x m = v ∧ ∀ p ∈ s, p.holds F x

end

namespace PP

variable {T} {m : End W}

/-- A pp-presented endomorphism is in the bicommutant, after any additive evaluation. -/
public theorem commute_eval (h : PP T m) (F : C ⥤ AddCommGrpCat.{v}) [F.Additive]
    (θ : End (F.obj W)) (hθ : ∀ t ∈ T, Commute θ (F.map t)) :
    Commute θ (F.map m) := by
  obtain ⟨s, hs⟩ := h
  change F.map m ≫ θ = θ ≫ F.map m
  ext u
  symm
  change F.obj W ⟶ F.obj W at θ
  change F.map m (θ u) = θ (F.map m u)
  apply (hs F ..).mpr
  obtain ⟨x, hx, hy, hz⟩ := (hs F u _).mp rfl
  refine ⟨fun a => θ (x a), by simp only [hx], by simp only [hy], fun p hp => ?_⟩
  specialize hz p hp
  cases p with
  | add a b => simp only [Premise.holds] at hz ⊢; rw [hz, map_add]
  | test a t =>
    simp only [Premise.holds] at hz ⊢
    rw [hz]
    have : F.map t.1 ≫ θ = θ ≫ F.map t.1 := hθ _ t.2
    exact ConcreteCategory.congr_hom this (x a)

public theorem commute (h : PP T m) (θ : End W) (hθ : ∀ t ∈ T, Commute θ t) :
    Commute θ m := by
  let F := preadditiveCoyoneda.obj (Opposite.op W)
  have hs : F.map m ≫ F.map θ = F.map θ ≫ F.map m := by
    refine h.commute_eval F (F.map θ) (fun t ht => ?_)
    change F.map t ≫ F.map θ = F.map θ ≫ F.map t
    simpa using congrArg F.map (show t ≫ θ = θ ≫ t from hθ t ht)
  have : (𝟙 _ ≫ m) ≫ θ = (𝟙 _ ≫ θ) ≫ m := ConcreteCategory.congr_hom hs (𝟙 W)
  rw [Category.id_comp, Category.id_comp] at this
  exact this

/-! ## Universal tester

At each `X` take the formal finite sums of variables, with coefficients in
`Hom(W,X)`. Declare sums negligible if they vanish *already by a finite
list of premises*. In particular, the quotient satisfies all the premises,
hence contains an additive image of `End(W)`, intertwining all the
tests. Transpose this to a commutation problem, by taking a direct sum with
`Hom(W,-)`.

This is akin to a tensor product construction for the dominion in a ring.
-/

variable {X Y Z : C}

section

private abbrev Stock (W X : C) := End W →₀ (W ⟶ X)

private abbrev base (W : C) : C ⥤ AddCommGrpCat.{v} :=
  preadditiveCoyoneda.obj (Opposite.op W)

private def shift (f : X ⟶ Y) : Stock W X →+ Stock W Y :=
  Finsupp.mapRange.addMonoidHom ((base W).map f).hom

private lemma shift_at (f : X ⟶ Y) (u : Stock W X) (a : End W) :
    shift f u a = u a ≫ f := rfl

private lemma shift_single (f : X ⟶ Y) (a : End W) (g : W ⟶ X) :
    shift f (Finsupp.single a g) = Finsupp.single a (g ≫ f) := by
  classical
  ext b
  rw [shift_at]
  simp only [Finsupp.single_apply]
  split <;> simp

private lemma shift_id (u : Stock W X) : shift (𝟙 X) u = u := by
  ext; rw [shift_at, Category.comp_id]

private lemma shift_comp (u : Stock W X) (f : X ⟶ Y) (g : Y ⟶ Z) :
    shift (f ≫ g) u = shift g (shift f u) := by
  ext; rw [shift_at, shift_at, shift_at, Category.assoc]

private lemma shift_add (u : Stock W X) (f g : X ⟶ Y) :
    shift (f+g) u = shift f u + shift g u := by
  ext; rw [shift_at, Preadditive.comp_add]; rfl

section

variable (F : C ⥤ AddCommGrpCat.{v}) [F.Additive] (x : End W → F.obj W)

private def val : Stock W X →+ F.obj X :=
  Finsupp.liftAddHom fun a =>
    { toFun := fun f => F.map f (x a)
      map_zero' := by simp
      map_add' := by simp }

private lemma val_single (a : End W) (g : W ⟶ X) :
    val F x (Finsupp.single a g) = F.map g (x a) := by
  rw [val, Finsupp.liftAddHom_apply_single]; rfl

private lemma val_shift (u : Stock W X) (f : X ⟶ Y) :
    val F x (shift f u) = F.map f (val F x u) := by
  induction u using Finsupp.induction with
  | zero => simp
  | single_add a g v _ _ ih => simp [shift_single, val_single, ih]

end

variable (T)

private def negligible (X : C) : AddSubgroup (Stock W X) where
  carrier := {u | ∃ s : Finset (Premise T),
    ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive] (x : End W → F.obj W),
      (∀ p ∈ s, p.holds F x) → val F x u = 0}
  add_mem' := by
    classical
    rintro u v ⟨s, hs⟩ ⟨t, ht⟩
    use s ∪ t
    intro F _ x hx
    rw [map_add, hs F x (fun p hp => hx p (Finset.mem_union_left _ hp)),
      ht F x (fun p hp => hx p (Finset.mem_union_right _ hp)), add_zero]
  zero_mem' := ⟨∅, by simp⟩
  neg_mem' := by
    rintro u ⟨s, hs⟩
    use s
    intro F _ x hx
    rw [map_neg, hs F x hx, neg_zero]

private abbrev U (X : C) := Stock W X ⧸ negligible T X

private def run (f : X ⟶ Y) : U T X →+ U T Y :=
  QuotientAddGroup.map _ _ (shift f) <| by
    rintro u ⟨s, hs⟩
    change shift f u ∈ negligible T Y
    use s
    intro F _ x hx
    rw [val_shift, hs F x hx, map_zero]

private def mk : Stock W X →+ U T X := QuotientAddGroup.mk' _

private lemma mk_surj : Function.Surjective (mk (X := X) T) :=
  QuotientAddGroup.mk_surjective

private lemma run_mk (u : Stock W X) (f : X ⟶ Y) :
    run T f (mk T u) = mk T (shift f u) := rfl

private lemma mk_eq (u v : Stock W X) :
    mk T u = mk T v ↔ u - v ∈ negligible T X :=
  QuotientAddGroup.eq_iff_sub_mem

private lemma run_id (u : U T X) : run T (𝟙 X) u = u := by
  obtain ⟨u, rfl⟩ := mk_surj T u
  rw [run_mk, shift_id]

private lemma run_comp (u : U T X) (f : X ⟶ Y) (g : Y ⟶ Z) :
    run T (f ≫ g) u = run T g (run T f u) := by
  obtain ⟨u, rfl⟩ := mk_surj T u
  rw [run_mk, shift_comp, run_mk, run_mk]

private lemma run_add (u : U T X) (f g : X ⟶ Y) :
    run T (f+g) u = run T f u + run T g u := by
  obtain ⟨u, rfl⟩ := mk_surj T u
  rw [run_mk, shift_add, map_add, run_mk, run_mk]

private def da (a : W ⟶ W) : U T W :=
  mk T (Finsupp.single a (𝟙 W))

private lemma da_add (a b : End W) : da T (a+b) = da T a + da T b := by
  simp only [da, ← map_add, mk_eq]
  use {.add a b}
  intro F _ x hx
  have ha : x (a+b) = x a + x b := hx (.add a b) (by simp)
  simp [val_single, ha]

private lemma da_test (a : End W) (t : End W) (ht : t ∈ T) :
    da T (a ≫ t) = run T t (da T a) := by
  rw [da, da, run_mk, shift_single, Category.id_comp, mk_eq]
  use {.test a ⟨t, ht⟩}
  intro F _ x hx
  have ha : x (a ≫ t) = F.map t (x a) := hx (.test a ⟨t, ht⟩) (by simp)
  simp [val_single, ha]

private lemma of_da (h : run T m (da T (𝟙 W)) = da T m) : PP T m := by
  rw [da, da, run_mk, shift_single, Category.id_comp, mk_eq] at h
  obtain ⟨s, hs⟩ := h
  use s
  intro F _ u v
  constructor
  · rintro rfl
    refine ⟨fun a => F.map a u, by simp, rfl, fun p _ => ?_⟩
    cases p with
    | test => simp [Premise.holds]
    | add a b =>
      rw [Premise.holds]
      exact ConcreteCategory.congr_hom (F.map_add (f := a) (g := b)) u
  · rintro ⟨x, rfl, rfl, hx⟩
    simpa [val_single, sub_eq_zero] using hs F x hx

private def tester : C ⥤ AddCommGrpCat.{v} where
  obj X := .of ((W ⟶ X) × U T X)
  map f := AddCommGrpCat.ofHom (((base W).map f).hom.prodMap (run T f))
  map_id X := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, u⟩
    exact Prod.ext (Category.comp_id a) (run_id T u)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, u⟩
    exact Prod.ext (Category.assoc a f g).symm (run_comp T u f g)

private instance : (tester T).Additive where
  map_add := by
    intro X Y f g
    apply ConcreteCategory.hom_ext
    rintro ⟨a, u⟩
    exact Prod.ext (Preadditive.comp_add _ _ _ a f g) (run_add T u f g)

private def sensor : End ((tester T).obj W) :=
  let A := (W ⟶ W) × U T W
  let f : A →+ A :=
    AddMonoidHom.mk' (fun v => (0, da T v.1))
      (fun a b => Prod.ext (zero_add _).symm (da_add T a.1 b.1))
  AddCommGrpCat.ofHom f

private lemma sensor_criterion (t : End W) :
    Commute (sensor T) ((tester T).map t) ↔
      ∀ a : End W, da T (a ≫ t) = run T t (da T a) := by
  change ((tester T).map t ≫ sensor T = sensor T ≫ (tester T).map t) ↔ _
  constructor
  · intro h a
    exact congrArg Prod.snd (ConcreteCategory.congr_hom h (a, 0))
  · intro h
    apply ConcreteCategory.hom_ext
    rintro ⟨a, u⟩
    exact Prod.ext (show (0 : W ⟶ W) ≫ t = 0 from Limits.zero_comp).symm (h a)

/-- One universal additive evaluator with one endomorphism commuting with all
tests, to detect finite pp presentability from `T`. -/
public theorem universal :
    ∃ (F : C ⥤ AddCommGrpCat.{v}) (θ : End (F.obj W)),
      F.Additive ∧
      (∀ t ∈ T, Commute θ (F.map t)) ∧
      ∀ m : End W, Commute θ (F.map m) → PP T m := by
  refine ⟨tester T, sensor T, inferInstance, fun t ht => ?_, fun m hm => ?_⟩
  · exact (sensor_criterion T t).mpr fun a => da_test T a t ht
  · apply of_da
    have := (sensor_criterion T m).mp hm (𝟙 W)
    rw [Category.id_comp] at this
    exact this.symm

end

end PP

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Belfry
