module

public import OAI.NumberTheory.Langlands.SpacePullback
public import Mathlib.Data.Fintype.BigOperators

/-!
# Explicit wide fiber products
-/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Space

variable {k : Type} [CommRing k] {X T : Space k}
variable {ι κ : Type} {Y : ι → Space k} (f : ∀ i, Y i ⟶ X)
variable {A B : CommAlgCat.{0} k}

@[ext]
structure WidePoint (A : CommAlgCat.{0} k) where
  base : X A
  val : ∀ i, Y i A
  over : ∀ i, (f i).app (val i) = base

def wide : Space k where
  obj := WidePoint f
  map φ x := ⟨X.map φ x.base, fun i => (Y i).map φ (x.val i),
    fun i => by rw [Hom.naturality, x.over]⟩
  map_id _ := WidePoint.ext (map_id ..) (funext fun _ => map_id ..)
  map_comp _ _ _ := WidePoint.ext (map_comp ..) (funext fun _ => map_comp ..)

namespace wide

open Langlands

def π : wide f ⟶ X where
  app x := x.base
  naturality _ _ := rfl

def proj (i : ι) : wide f ⟶ Y i where
  app x := x.val i
  naturality _ _ := rfl

lemma proj_app (i : ι) (x : wide f A) : (proj f i).app x = x.val i := rfl
lemma π_app (x : wide f A) : (π f).app x = x.base := rfl

@[reassoc (attr := simp)]
lemma proj_over (i : ι) : proj f i ≫ f i = π f :=
  hom_ext fun _ x => x.over i

lemma ext {a b : T ⟶ wide f} (h : a ≫ π f = b ≫ π f)
    (hp : ∀ i, a ≫ proj f i = b ≫ proj f i) : a = b :=
  hom_ext fun _ x => WidePoint.ext (congrArg (·.app x) h)
    (funext fun i => congrArg (·.app x) (hp i))

section
variable (b : T ⟶ X) (a : ∀ i, T ⟶ Y i) (h : ∀ i, a i ≫ f i = b)

def lift (h : ∀ i, a i ≫ f i = b) : T ⟶ wide f where
  app x := ⟨b.app x, fun i => (a i).app x, fun i => congrArg (·.app x) (h i)⟩
  naturality φ x := WidePoint.ext (b.naturality φ x) (funext fun i => (a i).naturality φ x)

@[reassoc (attr := simp)]
lemma lift_π : lift f b a h ≫ π f = b := rfl

@[reassoc (attr := simp)]
lemma lift_proj (i : ι) : lift f b a h ≫ proj f i = a i := rfl
end

def rest (r : κ → ι) : wide f ⟶ wide (fun j => f (r j)) :=
  lift _ (π f) (fun j => proj f (r j)) (fun _ => proj_over ..)

@[reassoc (attr := simp)]
lemma rest_π (r : κ → ι) : rest f r ≫ π _ = π f := rfl

@[reassoc (attr := simp)]
lemma rest_proj (r : κ → ι) (j : κ) :
    rest f r ≫ proj _ j = proj f (r j) := rfl

instance [IsEmpty ι] : IsIso (π f) :=
  ⟨lift _ (𝟙 X) (fun i => isEmptyElim i) (fun i => isEmptyElim i),
    ext f rfl (fun i => isEmptyElim i), rfl⟩

abbrev Tail (i : ι) := {j : ι // j ≠ i}

abbrev tail (i : ι) : wide f ⟶ wide (fun j : Tail i => f j) :=
  rest f Subtype.val

lemma isPullback (i : ι) : IsPullback (proj f i) (tail f i) (f i) (π _) := by
  classical
  refine isPullback_of_app (proj_over ..) ?_ ?_
  · intro A x y h h'
    refine WidePoint.ext (congrArg (·.base) h') (funext fun j => ?_)
    by_cases e : j = i
    · subst j; exact h
    · exact congrArg (·.val ⟨j,e⟩) h'
  · intro A y x e
    let a (j : ι) : Y j A := if h : j = i then h.symm ▸ y else x.val ⟨j,h⟩
    have ai : a i = y := dite_eq_left rfl
    have aj (j : Tail i) : a j = x.val j := dite_eq_right j.property
    refine ⟨⟨x.base, a, fun j => ?_⟩, ai, WidePoint.ext rfl (funext aj)⟩
    by_cases h : j = i
    · subst j; rw [ai]; exact e
    · rw [show a j = _ from aj ⟨j,h⟩]; exact x.over ⟨j,h⟩

section Base
variable {X' : Space k} {Y' : ι → Space k} (f' : ∀ i, Y' i ⟶ X')
  (a : X ⟶ X') (b : ∀ i, Y i ⟶ Y' i)

def map (h : ∀ i, b i ≫ f' i = f i ≫ a) : wide f ⟶ wide f' :=
  lift _ (π f ≫ a) (fun i => proj f i ≫ b i) (fun i => by
    rw [Category.assoc, h, ← Category.assoc, proj_over])

@[reassoc (attr := simp)]
lemma map_π (h) : map f f' a b h ≫ π f' = π f ≫ a := rfl
@[reassoc (attr := simp)]
lemma map_proj (h) (i : ι) : map f f' a b h ≫ proj f' i = proj f i ≫ b i := rfl

variable {f f' a b}

lemma map_isPullback (sq : ∀ i, IsPullback (b i) (f i) (f' i) a) :
    IsPullback (map f f' a b (fun i => (sq i).w)) (π f) (π f') a := by
  refine isPullback_of_app rfl ?_ ?_
  · intro A x y h h'
    refine WidePoint.ext h' (funext fun i => ?_)
    exact (sq i).app_ext (congrArg (·.val i) h) (by rw [x.over, y.over]; exact h')
  · intro A x y e
    choose z h h' using fun i => (sq i).exists_app _ _ ((x.over i).trans e)
    exact ⟨⟨y, z, h'⟩, WidePoint.ext e.symm (funext h), rfl⟩
end Base
end wide
end OAI.NumberTheory.Langlands.AG.Space

end

/-!
# Finite wide products
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Space.wide

lemma tail_lt {ι : Type} [Finite ι] (i : ι) : Nat.card (Tail i) < Nat.card ι := by
  classical
  let := Fintype.ofFinite ι
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem (b := i) Subtype.val Subtype.val_injective
    (by rintro ⟨j,e⟩; exact j.property e)

/-- Induction on a finite type by repeatedly removing a point. -/
theorem induction
    {P : (ι : Type) → [Finite ι] → Prop}
    (empty : ∀ ι [Finite ι] [IsEmpty ι], P ι)
    (step : ∀ ι [Finite ι] [Nonempty ι], (∀ i : ι, P (Tail i)) → P ι)
    (ι : Type) (hi : Finite ι) : P ι := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact empty ι
  | inr h =>
    exact step ι (fun i => induction empty step (Tail i) inferInstance)
termination_by Nat.card ι
decreasing_by exact tail_lt i

variable {k : Type} [CommRing k] {X : Space k}

lemma stable (P : ∀ {X Y : Space k}, (Y ⟶ X) → Prop)
    (iso : ∀ {X Y} (f : Y ⟶ X) [IsIso f], P f)
    (comp : ∀ {X Y Z} {f : Z ⟶ Y} {g : Y ⟶ X}, P f → P g → P (f ≫ g))
    (base : ∀ {X Y Z W} {f : Y ⟶ X} {g : Z ⟶ X} {a : W ⟶ Y} {b : W ⟶ Z},
       P f → IsPullback a b f g → P b)
    {ι : Type} [fi : Finite ι] {Y : ι → Space k} (f : ∀ i, Y i ⟶ X)
    (h : ∀ i, P (f i)) : P (π f) := by
  induction ι, fi using Space.wide.induction with
  | empty => exact iso _
  | step ι ih =>
    let i : ι := Classical.ofNonempty
    exact comp (base (h i) (isPullback f i)) (ih i _ (fun j => h j))

open Classical in
/-- Fintype version, using classical decidability to supply subtype fintype.
For arbitrary subtype instances, keep them quantified after using
`induction` instead. -/
theorem inductionF
    {P : (ι : Type) → [Fintype ι] → Prop}
    (empty : ∀ ι [Fintype ι] [IsEmpty ι], P ι)
    (step : ∀ ι [Fintype ι] [Nonempty ι], (∀ i : ι, P (Tail i)) → P ι)
    (ι : Type) (hi : Fintype ι) : P ι := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact empty ι
  | inr h => exact step ι (fun i => inductionF empty step (Tail i) inferInstance)
termination_by Nat.card ι
decreasing_by exact tail_lt i

end OAI.NumberTheory.Langlands.AG.Space.wide
