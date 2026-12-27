module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Control


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open CategoryTheory P3.Stars

namespace Word

variable {α : Type*} {E : α → α → Type*} {a b : α}
    {C : Type*} [Category* C]
    (X : α → C) (f : ∀ {i j : α}, E i j → (X i ⟶ X j))

/-- Compose right-associatively with one final continuation. -/
def follow {z : C} : {b : α} → Word E a b → (X b ⟶ z) → (X a ⟶ z)
  | _,.nil,g => g
  | _,.snoc w e,g => follow w (f e ≫ g)

/-- Evaluation (full arrows). Computes with the convention that a nonempty
word yields a right-associated composite with no extra identities. -/
def perform : {b : α} → Word E a b → (X a ⟶ X b)
  | _,.nil => 𝟙 _
  | _,.snoc w e => w.follow X f (f e)

lemma follow_eq {z : C} (w : Word E a b) (g : X b ⟶ z) :
    w.follow X f g = w.eval (.total X f) ≫ g := by
  induction w with
  | nil => exact (Category.id_comp _).symm
  | snoc w e ih => rw [follow, ih, eval, Category.assoc]; rfl

lemma perform_eq (w : Word E a b) :
    w.perform X f = w.eval (.total X f) := by
  cases w with
  | nil => rfl
  | snoc => rw [perform, follow_eq, eval]; rfl

end Word

variable {ι M : Type} [DecidableEq ι]
    {p : Aster ι Unit → Prop} {W : M → Window}
    {C : Type*} [Category* C]

namespace Pond

@[instance_reducible] def val (X : Pond p W C) : Word.Val (Step p W) C :=
  .total X.obj X.step

@[reassoc]
lemma Hom.word {X Y : Pond p W C} (f : X ⟶ Y) {a b : Slice.Test p}
    (w : Word (Step p W) a b) :
    w.eval X.val ≫ f.app b = f.app a ≫ w.eval Y.val := by
  induction w with
  | nil =>
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    rw [Category.id_comp,Category.comp_id]
  | snoc w e ih =>
    change (_ ≫ X.step e) ≫ _ = _ ≫ _ ≫ Y.step e
    rw [Category.assoc, f.naturality, ← Category.assoc, ih, Category.assoc]


lemma map_word (X : Pond p W C) {a b : Slice.Test p} (w : Word (Step p W) a b)
    {D : Type*} [Category* D] (F : C ⥤ D) :
    F.map (w.eval X.val) = w.eval (X.map F).val := by
  induction w with
  | nil => exact F.map_id _
  | snoc w e ih =>
    change F.map (_ ≫ X.step e) = _ ≫ (X.map F).step e
    rw [F.map_comp,ih,X.map_step]

end Pond

namespace Slice.Test

omit [DecidableEq ι] in
/-- All leaf windows belong to S. -/
def ColoredBy (a : Test p) (S : Set Window) : Prop :=
  ∀ j, a.Leaf j → a.wind j ∈ S

variable {S S' : Set Window} {a : Test p}

omit [DecidableEq ι] in
lemma ColoredBy.mono (h : a.ColoredBy S) (le : S ⊆ S') : a.ColoredBy S' :=
  fun j hj => le (h j hj)

omit [DecidableEq ι] in
lemma ColoredBy.rename (h : a.ColoredBy S) {κ : Type} {q : Aster κ Unit → Prop}
    (R : Renaming p q) : (a.rename R).ColoredBy S := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := a.val.exists_of_rename_leaf _ hj
  rw [wind_rename]
  exact h i hi

end Slice.Test

namespace Rope

/-- Word formulas for Rope removals using Pond operations. -/
structure Bridge (P : Config) (R : Renaming (short P) p) (W : M → Window) where
  direct {a b : Test P} {j} : a.Direct b j →
    Word (Pond.Step p W) (b.rename R) (a.rename R)
  branch {a b : Test P} {j r k} : a.Branch b j r k →
    Word (Pond.Step p W) (b.rename R) (a.rename R)

namespace Bridge

variable {P : Config} {R : Renaming (short P) p} (B : Bridge P R W)
    {a b : Test P}

/-- Extension stepwise, using single letters for Slice steps. -/
@[simp] def word : Step P a b → Word (Pond.Step p W) (a.rename R) (b.rename R)
  | .direct _ h => B.direct h
  | .branch _ _ _ h => B.branch h
  | .arr h => .single (Pond.Step.rename R (.arr h))
  | .cut s h => .single (Pond.Step.rename R (.cut s h))
  | .inv s h => .single (Pond.Step.rename R (.inv s h))

@[instance_reducible] def sys (X : Pond p W C) : Sys P C where
  toSlice := X.toSlice.rename R
  direct h := (B.direct h).perform X.obj X.step
  branch h := (B.branch h).perform X.obj X.step

lemma step (X : Pond p W C) (e : Step P a b) :
    (B.sys X).step e = (B.word e).eval X.val := by
  have h : (B.sys X).step e = (B.word e).perform X.obj X.step := by cases e <;> rfl
  exact h.trans ((B.word e).perform_eq ..)

lemma map_step {D : Type*} [Category* D] (F : C ⥤ D) (X : Pond p W C) (e : Step P a b) :
    F.map ((B.sys X).step e) = (B.sys (X.map F)).step e := by
  rw [B.step,B.step]
  exact X.map_word _ _

@[instance_reducible] def hom {X Y : Pond p W C} (f : X ⟶ Y) : B.sys X ⟶ B.sys Y where
  app a := f.app (a.rename R)
  naturality e := by rw [B.step,B.step]; exact f.word _

@[instance_reducible] def functor : Pond p W C ⥤ Sys P C where
  obj := B.sys
  map := B.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Short word along a fixed center. -/
structure Short (S : Set Window) (n : ℕ) {x y : Slice.Test p}
    (w : Word (Pond.Step p W) x y) : Prop where
  center : w.All (fun {x y} _ => x.center = y.center)
  simple : w.All Pond.Step.Simple
  windows : w.On (fun x => x.ColoredBy S)
  card : w.On (fun x => x.face.card ≤ n)
  length : w.length ≤ 4

/-- The removal formulas on tests in palette S are short,
adding at most one to the arity, and landing within palette S'. -/
structure ShortOn (S S' : Set Window) : Prop where
  sub : S ⊆ S'
  direct {a b : Test P} {j} (h : a.Direct b j) :
    a.ColoredBy S → b.ColoredBy S → Short S' (b.face.card + 1) (B.direct h)
  branch {a b : Test P} {j r k} (h : a.Branch b j r k) :
    a.ColoredBy S → b.ColoredBy S → Short S' (b.face.card + 1) (B.branch h)

/-- Palette-wise goodness for estimates. This suffices at any single
horizon, not uniformly in varying horizons. -/
def Quality : Prop :=
  ∀ S : Set Window, S.Finite → ∃ S', S'.Finite ∧ B.ShortOn S S'

abbrev Valid [Preadditive C] (X : Pond p W C) : Prop :=
  (B.sys X).Laws

/-! ## Atomic case -/

section

variable (P R) (m : M) (hw : W m = P.F)

/-- Direct interpretation when the removal window is among W. -/
@[instance_reducible] def atomic : Bridge P R W where
  direct h := .single (.remove m _ _ ((h.cover hw).rename R))
  branch h := .single (.remove m _ _ ((h.cover hw).rename R))

lemma sys_atomic (X : Pond p W C) :
    (atomic P R m hw).sys X = (X.rename R).rope m hw := rfl

lemma valid_atomic [Preadditive C] {X : Pond p W C} (l : X.Laws) :
    (atomic P R m hw).Valid X :=
  (l.rename R).rope m hw

private lemma short_atomic {S : Set Window} {a b : Test P} {j r}
    (h : a.Cover b j r (W m)) (ha : a.ColoredBy S) (hb : b.ColoredBy S) :
    Short (W := W) S (b.face.card+1) (.single (.remove m _ _ (h.rename R))) where
  center := by rw [Word.all_single]; exact (h.rename R).center
  simple := by simp
  windows := (Word.on_single ..).mpr ⟨hb.rename R,ha.rename R⟩
  card := by simp [h.face,h.fresh]; omega
  length := by simp

lemma quality_atomic : (atomic P R m hw).Quality :=
  fun S hS => ⟨S,hS,Set.Subset.rfl,
    fun h => short_atomic _ _ _ (h.cover hw),
    fun h => short_atomic _ _ _ (h.cover hw)⟩

end

end Bridge
end Rope
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
