module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Pi
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Tokens in a symmetric monoidal category

A `Token X` is a kind of formal element of an object `X`.
It supports

* action by morphisms (`Token.ap`)
* tensoring (`Token.tensor`)
* a unit (`Token.unit`)
* indexed tensor products (`Token.pi`),

with the expected compatibilities with the symmetric monoidal structure.
The key property is *detection*: maps out of a tensor product can be tested
for equality on **pure tensors** of tokens. Thus, for example, symmetric
coherence equations can be proved by testing on tokens.

## Construction

A token is either blank or consists of a list of labelled objects, its
"source list", with a map out of the tensor product of the list.
Tensor product merges the lists by priority (labels are natural numbers),
with the evident action on the maps. A tie gives the blank token; tensoring
with blank also gives blank.

We prove directly the needed compatibility of these merges, so the argument
does not require an external symmetric coherence theorem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u}

namespace Token

variable (C) in
/-- A source list. -/
abbrev Src := List (ℕ × C)

namespace Src

/-- Head test, vacuously true on the empty list. -/
def Ahead (i : ℕ) : Src C → Prop
  | [] => True
  | a :: _ => i < a.1

/-- A successful merge by priority. -/
inductive Merge : Src C → Src C → Src C → Type u where
  | nil : Merge [] [] []
  | left {a : ℕ × C} {s t r} (h : Ahead a.1 t) (m : Merge s t r) :
      Merge (a::s) t (a::r)
  | right {a : ℕ × C} {s t r} (h : Ahead a.1 s) (m : Merge s t r) :
      Merge s (a::t) (a::r)

namespace Merge

variable {s t r : Src C}

theorem ahead (i : ℕ) (m : Merge s t r) :
    Ahead i r ↔ Ahead i s ∧ Ahead i t := by
  have aux {i j : ℕ} {t : Src C} (h : Ahead j t) (h' : i < j) : Ahead i t := by
    cases t with
    | nil => trivial
    | cons => exact lt_trans h' h
  cases m with
  | nil => simp [Ahead]
  | left h => exact ⟨fun h' => ⟨h', aux h h'⟩, And.left⟩
  | right h => exact ⟨fun h' => ⟨aux h h', h'⟩, And.right⟩

theorem output_eq (m : Merge s t r) {r'} (m' : Merge s t r') : r = r' := by
  induction m generalizing r' with
  | nil => cases m'; rfl
  | left h _ ih =>
    cases m' with
    | left _ m' => rw [ih m']
    | right h' => exact (lt_asymm h h').elim
  | right h _ ih =>
    cases m' with
    | left h' => exact (lt_asymm h h').elim
    | right _ m' => rw [ih m']

instance : Subsingleton (Merge s t r) := ⟨by
  intro m m'
  induction m with
  | nil => cases m'; rfl
  | left h _ ih =>
    cases m' with
    | left _ m' => rw [ih m']
    | right h' => exact (lt_asymm h h').elim
  | right h _ ih =>
    cases m' with
    | left h' => exact (lt_asymm h h').elim
    | right _ m' => rw [ih m']⟩

/-- Exchange the inputs. -/
def flip {s t r : Src C} : Merge s t r → Merge t s r
  | .nil => .nil
  | .left h m => .right h (flip m)
  | .right h m => .left h (flip m)

/-- The trivial merge against an empty list. -/
def trivialRight (s : Src C) : Merge s [] s := match s with
  | [] => .nil
  | _::t => .left (by trivial) (trivialRight t)

end Merge

variable [Category.{v} C] [MonoidalCategory C]

/-- Object associated to a source list. -/
def obj : Src C → C
  | [] => 𝟙_ C
  | a :: s => a.2 ⊗ obj s

variable [SymmetricCategory C]

namespace Merge

/-- Move an outer factor inside by one slot. -/
def hop (A X Y : C) : A ⊗ X ⊗ Y ≅ X ⊗ A ⊗ Y :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) _ ≪≫ α_ _ _ _

/-- The wiring of a merge. -/
def wire {s t r : Src C} : Merge s t r → (obj r ≅ obj s ⊗ obj t)
  | .nil => (ρ_ _).symm
  | .left (a := a) _ m => whiskerLeftIso a.2 (wire m) ≪≫ (α_ _ _ _).symm
  | .right (a := a) _ m => whiskerLeftIso a.2 (wire m) ≪≫ hop _ _ _

variable {s t r : Src C}

theorem wire_trivialRight (s : Src C) :
    (trivialRight s).wire.hom = (ρ_ _).inv := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [trivialRight, wire, Iso.trans_hom, whiskerLeftIso_hom, ih, Iso.symm_hom]
    monoidal

open BraidedCategory

theorem hop_braid (A X Y : C) :
    (α_ A X Y).inv ≫ (β_ _ _).hom = A ◁ (β_ X Y).hom ≫ (hop A Y X).hom := by
  rw [braiding_tensor_left_hom]
  simp [hop]

theorem wire_flip (m : Merge s t r) :
    m.flip.wire.hom = m.wire.hom ≫ (β_ _ _).hom := by
  induction m with
  | nil =>
    simp only [obj, flip, wire, braiding_tensorUnit_left, Iso.symm_hom]
    monoidal
  | left h m ih =>
    simp only [obj, flip, wire, Iso.trans_hom, whiskerLeftIso_hom, ih, Iso.symm_hom]
    rw [Category.assoc, hop_braid, whiskerLeft_comp, Category.assoc]
  | right h m ih =>
    rw [← cancel_mono (β_ _ _).hom, Category.assoc, SymmetricCategory.symmetry, Category.comp_id]
    simp only [obj, flip, wire, Iso.trans_hom, whiskerLeftIso_hom, ih, Iso.symm_hom]
    rw [Category.assoc, hop_braid, ← whiskerLeft_comp_assoc]
    simp only [Category.assoc, SymmetricCategory.symmetry, Category.comp_id]

section

variable {X Y Z U V R : C}

/-- Associativity equation for wirings. -/
def Square (m : U ⟶ X ⊗ Y) (n : R ⟶ U ⊗ Z)
    (p : V ⟶ Y ⊗ Z) (q : R ⟶ X ⊗ V) : Prop :=
  n ≫ m ▷ Z ≫ (α_ X Y Z).hom = q ≫ X ◁ p

namespace Square

variable {m : U ⟶ X ⊗ Y} {n : R ⟶ U ⊗ Z} {p : V ⟶ Y ⊗ Z} {q : R ⟶ X ⊗ V}

omit [SymmetricCategory C] in
theorem first (h : Square m n p q) (A : C) :
    Square (A ◁ m ≫ (α_ _ _ _).inv) (A ◁ n ≫ (α_ _ _ _).inv)
      p (A ◁ q ≫ (α_ _ _ _).inv) := by
  unfold Square at *
  calc
    _ = A ◁ (n ≫ m ▷ Z ≫ (α_ X Y Z).hom) ≫ (α_ _ _ _).inv := by monoidal
    _ = _ := by rw [h]; monoidal

@[reassoc]
theorem hop_natural (A X : C) (f : Y ⟶ Z) :
    A ◁ X ◁ f ≫ (hop _ _ _).hom = (hop _ _ _).hom ≫ X ◁ A ◁ f := by
  simp [hop]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right]

@[reassoc]
theorem hop_natural' (A Z : C) (f : X ⟶ Y) :
    (hop A X Z).hom ≫ f ▷ _ = A ◁ (f ▷ _) ≫ (hop _ _ _).hom := by
  simp [hop]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, braiding_naturality_right]

theorem second (h : Square m n p q) (A : C) :
    Square (A ◁ m ≫ (hop _ _ _).hom) (A ◁ n ≫ (α_ _ _ _).inv)
      (A ◁ p ≫ (α_ _ _ _).inv) (A ◁ q ≫ (hop _ _ _).hom) := by
  unfold Square at *
  calc
    _ = A ◁ (n ≫ m ▷ Z ≫ (α_ X Y Z).hom) ≫ (hop _ _ _).hom ≫
        X ◁ (α_ _ _ _).inv := by
      simp only [hop, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
      monoidal
    _ = _ := by
      rw [h, whiskerLeft_comp, Category.assoc, hop_natural_assoc, whiskerLeft_comp,
        Category.assoc]

theorem hop_tensor (A X Y Z : C) :
    (hop A (X ⊗ Y) Z).hom ≫ (α_ _ _ _).hom =
      A ◁ (α_ _ _ _).hom ≫ (hop _ _ _).hom ≫ X ◁ (hop _ _ _).hom := by
  simp only [hop, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    braiding_tensor_right_hom]
  monoidal

theorem third (h : Square m n p q) (A : C) :
    Square m (A ◁ n ≫ (hop _ _ _).hom)
      (A ◁ p ≫ (hop _ _ _).hom) (A ◁ q ≫ (hop _ _ _).hom) := by
  unfold Square at *
  rw [Category.assoc, hop_natural'_assoc, hop_tensor,
    ← whiskerLeft_comp_assoc _ (m ▷ _), ← whiskerLeft_comp_assoc, h,
    whiskerLeft_comp, Category.assoc, hop_natural_assoc, whiskerLeft_comp, Category.assoc]

end Square

end

theorem assoc (m : Merge s t r) {u v} (n : Merge r u v) :
    ∃ w, ∃ p : Merge t u w, ∃ q : Merge s w v,
      Square m.wire.hom n.wire.hom p.wire.hom q.wire.hom := by
  induction n generalizing s t with
  | nil =>
    cases m with
    | nil =>
      refine ⟨_, .nil, .nil, ?_⟩
      simp only [wire, Square, obj, Iso.symm_hom]
      monoidal
  | @left a _ _ _ h n ih =>
    cases m with
    | left h' m =>
      obtain ⟨_, p, q, w⟩ := ih m
      exact ⟨_, p, .left ((p.ahead _).mpr ⟨h', h⟩) q, w.first a.2⟩
    | right h' m =>
      obtain ⟨_, p, q, w⟩ := ih m
      exact ⟨_, .left h p, .right h' q, w.second a.2⟩
  | @right a _ _ _ h n ih =>
    obtain ⟨_, p, q, w⟩ := ih m
    obtain ⟨h₁, h₂⟩ := (m.ahead _).mp h
    exact ⟨_, .right h₂ p, .right h₁ q, w.third a.2⟩

end Merge
end Src
end Token

open Token

variable [Category.{v} C] [MonoidalCategory C]

/-- Tokens belonging to an object in a symmetric monoidal category.
See the module docstring. -/
inductive Token (X : C) where
  | blank
  | mk (s : Src C) (val : s.obj ⟶ X)

namespace Token

variable {W X Y Z : C}

/-- Action of a morphism on tokens. -/
def ap (f : X ⟶ Y) : Token X → Token Y
  | .blank => .blank
  | .mk s v => .mk s (v ≫ f)

@[simp] theorem ap_blank (f : X ⟶ Y) : ap f blank = blank := rfl

@[simp] theorem ap_mk (f : X ⟶ Y) (s : Src C) (v : s.obj ⟶ X) :
    ap f (mk s v) = mk s (v ≫ f) := rfl

@[simp] theorem ap_id (x : Token X) : ap (𝟙 X) x = x := by
  cases x <;> simp

@[simp] theorem ap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Token X) :
    ap (f ≫ g) x = ap g (ap f x) := by
  cases x <;> simp

@[simp] theorem ap_inv_hom (e : X ≅ Y) (x : Token X) :
    ap e.inv (ap e.hom x) = x := by rw [← ap_comp, Iso.hom_inv_id, ap_id]

@[simp] theorem ap_hom_inv (e : X ≅ Y) (y : Token Y) :
    ap e.hom (ap e.inv y) = y := by rw [← ap_comp, Iso.inv_hom_id, ap_id]

theorem ap_injective (f : X ⟶ Y) [Mono f] : Function.Injective (ap f) := by
  intro x y h
  cases x <;> cases y
  · rfl
  · cases h
  · cases h
  · rw [ap_mk, ap_mk, mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [(cancel_mono f).mp (eq_of_heq h)]

theorem ap_inv_eq_iff (e : X ≅ Y) {y : Token Y} {x : Token X} :
    ap e.inv y = x ↔ y = ap e.hom x := by
  constructor <;> rintro rfl <;> simp

theorem ap_hom_eq_iff (e : X ≅ Y) {x : Token X} {y : Token Y} :
    ap e.hom x = y ↔ x = ap e.inv y :=
  ap_inv_eq_iff e.symm

/-- Token of the tensor unit. -/
def unit : Token (𝟙_ C) := mk [] (𝟙 _)

open Src
variable [SymmetricCategory C]

open Classical in
/-- Tensor product of tokens. -/
protected def tensor : Token X → Token Y → Token (X ⊗ Y)
  | mk s v, mk t w =>
    if h : Nonempty (Σ r, Merge s t r) then
      mk _ (h.some.2.wire.hom ≫ (v ⊗ₘ w))
    else blank
  | _, _ => blank

@[simp] theorem blank_tensor (y : Token Y) :
    (blank : Token X).tensor y = blank := rfl

@[simp] theorem tensor_blank (x : Token X) :
    x.tensor (blank : Token Y) = blank := by
  cases x <;> rfl

variable {s t : Src C}

theorem tensor_mk {r : Src C} (m : Merge s t r)
    (v : s.obj ⟶ X) (w : t.obj ⟶ Y) :
    (mk s v).tensor (mk t w) = mk r (m.wire.hom ≫ (v ⊗ₘ w)) := by
  have h : Nonempty (Σ r, Merge s t r) := ⟨_, m⟩
  rw [Token.tensor, _root_.dite_eq_left h]
  obtain ⟨r', m'⟩ := h.some
  obtain rfl := m.output_eq m'
  rw [Subsingleton.elim m m']

theorem tensor_mk_of_no_merge (h : ¬ Nonempty (Σ r, Merge s t r))
    (v : s.obj ⟶ X) (w : t.obj ⟶ Y) :
    (mk s v).tensor (mk t w) = blank := by
  rw [Token.tensor, _root_.dite_eq_right h]

attribute [irreducible] Token.tensor

@[simp]
theorem ap_tensorHom (f : W ⟶ X) (g : Y ⟶ Z) (x : Token W) (y : Token Y) :
    ap (f ⊗ₘ g) (x.tensor y) = (ap f x).tensor (ap g y) := by
  cases x with
  | blank => simp
  | mk s v =>
    cases y with
    | blank => simp
    | mk t w =>
      by_cases h : Nonempty (Σ r, Merge s t r)
      · obtain ⟨_, m⟩ := h
        rw [tensor_mk m, ap_mk, ap_mk, ap_mk, tensor_mk m, Category.assoc,
          tensorHom_comp_tensorHom]
      · rw [tensor_mk_of_no_merge h, ap_blank, ap_mk, ap_mk, tensor_mk_of_no_merge h]

@[simp]
theorem ap_whiskerLeft (f : Y ⟶ Z) (x : Token X) (y : Token Y) :
    ap (X ◁ f) (x.tensor y) = x.tensor (ap f y) := by
  simpa using ap_tensorHom (𝟙 X) f x y

@[simp]
theorem ap_whiskerRight (f : X ⟶ Y) (x : Token X) (z : Token Z) :
    ap (f ▷ Z) (x.tensor z) = (ap f x).tensor z := by
  simpa using ap_tensorHom f (𝟙 Z) x z

open BraidedCategory

@[simp]
theorem ap_braiding_hom (x : Token X) (y : Token Y) :
    ap (β_ _ _).hom (x.tensor y) = y.tensor x := by
  cases x with
  | blank => simp
  | mk s v =>
    cases y with
    | blank => simp
    | mk t w =>
      by_cases h : Nonempty (Σ r, Merge s t r)
      · obtain ⟨_, m⟩ := h
        rw [tensor_mk m, tensor_mk m.flip, ap_mk, m.wire_flip,
          Category.assoc, Category.assoc, braiding_naturality]
      · have h' : ¬ Nonempty (Σ r, Merge t s r) := by
          rintro ⟨_, m⟩
          exact h ⟨_, m.flip⟩
        rw [tensor_mk_of_no_merge h, ap_blank, tensor_mk_of_no_merge h']

@[simp]
theorem ap_braiding_inv (x : Token X) (y : Token Y) :
    ap (β_ _ _).inv (x.tensor y) = y.tensor x := by
  rw [ap_inv_eq_iff, ap_braiding_hom]

@[simp]
theorem ap_rightUnitor_hom (x : Token X) :
    ap (ρ_ _).hom (x.tensor unit) = x := by
  cases x with
  | blank => simp
  | mk s v =>
    rw [unit, tensor_mk (Merge.trivialRight _), ap_mk, Merge.wire_trivialRight]
    simp [obj]

@[simp]
theorem ap_rightUnitor_inv (x : Token X) :
    ap (ρ_ _).inv x = x.tensor unit := by
  rw [ap_inv_eq_iff, ap_rightUnitor_hom]

@[simp]
theorem ap_leftUnitor_hom (x : Token X) :
    ap (λ_ _).hom (unit.tensor x) = x := by
  rw [← ap_braiding_hom, ← ap_comp, braiding_tensorUnit_right, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, ap_rightUnitor_hom]

@[simp]
theorem ap_leftUnitor_inv (x : Token X) :
    ap (λ_ _).inv x = unit.tensor x := by
  rw [ap_inv_eq_iff, ap_leftUnitor_hom]

private theorem blank_of_not {r : Src C}
    (u : s.obj ⟶ X) (v : t.obj ⟶ Y) (w : r.obj ⟶ Z)
    (h : ¬ ∃ a b, Nonempty (Merge s t a) ∧ Nonempty (Merge a r b)) :
    (mk s u |>.tensor (mk t v) |>.tensor (mk r w)) = blank := by
  by_cases h' : Nonempty (Σ a, Merge s t a)
  · obtain ⟨_, m⟩ := h'
    rw [tensor_mk m, tensor_mk_of_no_merge]
    rintro ⟨_, n⟩
    exact h ⟨_, _, ⟨m⟩, ⟨n⟩⟩
  · rw [tensor_mk_of_no_merge h', blank_tensor]

@[simp]
theorem ap_associator_hom (x : Token X) (y : Token Y) (z : Token Z) :
    ap (α_ _ _ _).hom ((x.tensor y).tensor z) = x.tensor (y.tensor z) := by
  rcases x with _ | ⟨s, u⟩
  · simp
  rcases y with _ | ⟨t, v⟩
  · simp
  rcases z with _ | ⟨r, w⟩
  · simp
  by_cases h : ∃ a b, Nonempty (Merge s t a) ∧ Nonempty (Merge a r b)
  · obtain ⟨a, b, ⟨m⟩, ⟨n⟩⟩ := h
    obtain ⟨c, p, q, e⟩ := m.assoc n
    unfold Merge.Square at e
    rw [tensor_mk m, tensor_mk n, tensor_mk p, tensor_mk q, ap_mk]
    congr 1
    rw [← whiskerRight_comp_tensorHom, Category.assoc, Category.assoc,
      associator_naturality, reassoc_of% e, whiskerLeft_comp_tensorHom]
  · rw [blank_of_not u v w h, ap_blank]
    have k : ¬ ∃ a b, Nonempty (Merge r t a) ∧ Nonempty (Merge a s b) := by
      rintro ⟨_, _, ⟨m⟩, ⟨n⟩⟩
      obtain ⟨_, p, q, _⟩ := m.assoc n
      exact h ⟨_, _, ⟨p.flip⟩, ⟨q.flip⟩⟩
    rw [← ap_braiding_hom, ← ap_braiding_hom (mk r w), ← ap_whiskerRight,
      blank_of_not w v u k, ap_blank, ap_blank]

@[simp]
theorem ap_associator_inv (x : Token X) (y : Token Y) (z : Token Z) :
    ap (α_ _ _ _).inv (x.tensor (y.tensor z)) = (x.tensor y).tensor z := by
  rw [ap_inv_eq_iff, ap_associator_hom]

@[simp]
theorem ap_tensorμ (w : Token W) (x : Token X) (y : Token Y) (z : Token Z) :
    ap (tensorμ _ _ _ _) ((w.tensor x).tensor (y.tensor z)) =
      (w.tensor y).tensor (x.tensor z) := by
  simp only [tensorμ, ap_comp, ap_associator_hom, ap_whiskerLeft, ap_associator_inv,
    ap_whiskerRight, ap_braiding_hom]

@[simp]
theorem ap_tensorδ (w : Token W) (x : Token X) (y : Token Y) (z : Token Z) :
    ap (tensorδ _ _ _ _) ((w.tensor x).tensor (y.tensor z)) =
      (w.tensor y).tensor (x.tensor z) := by
  simp only [tensorδ, ap_comp, ap_associator_hom, ap_whiskerLeft, ap_associator_inv,
    ap_whiskerRight, ap_braiding_inv]

variable {ι : Type*} {A B : ι → C}

/-- Tensor tokens along a list of indices. -/
def list (x : ∀ i, Token (A i)) : (s : List ι) → Token (tensorList A s)
  | [] => unit
  | i :: s => (x i).tensor (list x s)

@[simp]
theorem ap_tensorList_map (f : ∀ i, A i ⟶ B i) (x : ∀ i, Token (A i)) (s : List ι) :
    ap (tensorList.map f s) (list x s) = list (fun i => ap (f i) (x i)) s := by
  induction s with
  | nil => exact ap_id _
  | cons i s ih =>
    simp only [tensorList.map, tensorList, list, ap_tensorHom, ih]

theorem list_congr {x y : ∀ i, Token (A i)} {s : List ι}
    (h : ∀ i ∈ s, x i = y i) : list x s = list y s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [list, list, h.1, ih h.2]

/-- Indexed tensor product of tokens. -/
def pi [Finite ι] (x : ∀ i, Token (A i)) : Token (tensorPi A) :=
  list x (tensorPi.indices ι)

@[simp]
theorem ap_tensorPi_map [Finite ι] (f : ∀ i, A i ⟶ B i) (x : ∀ i, Token (A i)) :
    ap (tensorPi.map f) (pi x) = pi (fun i => ap (f i) (x i)) :=
  ap_tensorList_map ..

section Fresh

omit [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] in
theorem Src.merge_append (h : ∀ a ∈ s, ∀ b ∈ t, a.1 < b.1) :
    Nonempty (Merge s t (s ++ t)) := by
  induction s with
  | nil => exact ⟨(Merge.trivialRight t).flip⟩
  | cons a s ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨m⟩ := ih h.2
    refine ⟨.left ?_ m⟩
    cases t with
    | nil => trivial
    | cons => exact h.1 _ (by simp)

/-- The token is represented by an iso with labels in a given interval. -/
def Fresh (x : Token X) (lo hi : ℕ) : Prop :=
  ∃ s : Src C, (∀ a ∈ s, lo ≤ a.1 ∧ a.1 < hi) ∧
    ∃ e : s.obj ≅ X, x = mk s e.hom

theorem Fresh.tensor {x : Token X} {y : Token Y} {lo mid hi : ℕ}
    (hx : x.Fresh lo mid) (hy : y.Fresh mid hi)
    (hl : lo ≤ mid) (hr : mid ≤ hi) :
    (x.tensor y).Fresh lo hi := by
  obtain ⟨s, hs, e, rfl⟩ := hx
  obtain ⟨t, ht, f, rfl⟩ := hy
  obtain ⟨m⟩ := Src.merge_append (s := s) (t := t)
    (fun a ha b hb => lt_of_lt_of_le (hs a ha).2 (ht b hb).1)
  refine ⟨_, ?_, m.wire ≪≫ tensorIso e f, tensor_mk m _ _⟩
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact ⟨(hs a ha).1, lt_of_lt_of_le (hs a ha).2 hr⟩
  · exact ⟨hl.trans (ht a ha).1, (ht a ha).2⟩

end Fresh

variable {P Q : Type*}

/-- A family of tokens sufficiently rich to detect maps even after tensoring
with other such families. -/
def Generates (x : P → Token X) : Prop :=
  ∀ lo : ℕ, ∃ hi ≥ lo, ∃ p : P, (x p).Fresh lo hi

namespace Generates

omit [SymmetricCategory C] in
theorem atom : Generates (fun x : Token X => x) := by
  intro lo
  refine ⟨lo+1, by omega, mk [(lo, X)] (ρ_ X).hom, [(lo, X)], ?_, ρ_ X, rfl⟩
  simp

omit [SymmetricCategory C] in
theorem unit : Generates (fun _ : Unit => Token.unit (C := C)) := by
  intro lo
  exact ⟨lo, le_rfl, (), [], by simp, Iso.refl _, rfl⟩

theorem tensor {x : P → Token X} {y : Q → Token Y}
    (hx : Generates x) (hy : Generates y) :
    Generates (fun p : P × Q => (x p.1).tensor (y p.2)) := by
  intro lo
  obtain ⟨mid, hl, p, hp⟩ := hx lo
  obtain ⟨hi, hr, q, hq⟩ := hy mid
  exact ⟨hi, hl.trans hr, (p, q), hp.tensor hq hl hr⟩

omit [SymmetricCategory C] in
theorem of_forall_exists {x : P → Token X} {y : Q → Token X}
    (hx : Generates x) (h : ∀ p, ∃ q, y q = x p) : Generates y := by
  intro lo
  obtain ⟨hi, hle, p, hp⟩ := hx lo
  obtain ⟨q, hq⟩ := h p
  exact ⟨hi, hle, q, hq.symm ▸ hp⟩

variable {R : ι → Type*}

theorem list {x : ∀ i, R i → Token (A i)} (hx : ∀ i, Generates (x i))
    {s : List ι} (hs : s.Nodup) :
    Generates (fun p : ∀ i, R i => Token.list (fun i => x i (p i)) s) := by
  classical
  induction s with
  | nil =>
    choose _ _ p _ using (fun i => hx i 0)
    exact unit.of_forall_exists (fun _ => ⟨p, rfl⟩)
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.mp hs
    refine ((hx i).tensor (ih hs)).of_forall_exists ?_
    rintro ⟨p, q⟩
    refine ⟨Function.update q i p, ?_⟩
    rw [Token.list, Function.update_self]
    congr 1
    exact list_congr fun j hj => by
      rw [Function.update_of_ne (show j ≠ i from by rintro rfl; exact hi hj)]

theorem pi [Finite ι] {x : ∀ i, R i → Token (A i)} (hx : ∀ i, Generates (x i)) :
    Generates (fun p : ∀ i, R i => Token.pi (fun i => x i (p i))) :=
  list hx tensorPi.indices_nodup

omit [SymmetricCategory C] in
theorem ext {x : P → Token X} (hx : Generates x) {f g : X ⟶ Y}
    (h : ∀ p, ap f (x p) = ap g (x p)) : f = g := by
  obtain ⟨_, _, p, s, _, e, hp⟩ := hx 0
  specialize h p
  simpa [hp] using h

end Generates

omit [SymmetricCategory C] in
/-- Test maps on tokens. -/
theorem ext {f g : X ⟶ Y} (h : ∀ x, ap f x = ap g x) : f = g :=
  Generates.atom.ext h

/-- Test maps on pure tensors. -/
theorem ext_tensor {f g : X ⊗ Y ⟶ Z}
    (h : ∀ (x : Token X) (y : Token Y), ap f (x.tensor y) = ap g (x.tensor y)) :
    f = g :=
  (Generates.atom.tensor Generates.atom).ext (fun _ => h _ _)

/-- Test maps on pure tensors. -/
theorem ext_pi [Finite ι] {f g : tensorPi A ⟶ X}
    (h : ∀ x, ap f (pi x) = ap g (pi x)) : f = g :=
  (Generates.pi (fun _ => Generates.atom)).ext h

theorem forall_unit {p : Unit → Prop} (h : p ()) : ∀ x, p x := fun _ => h

syntax "token_curry" : tactic

macro_rules
  | `(tactic| token_curry) => `(tactic|
      first
      | (refine forall_unit ?_; token_curry)
      | (refine Prod.forall.mpr ?_; token_curry)
      | (intro a; token_curry; revert a)
      | skip)

/-- Prove a goal of the form `Generates ?x` by building a family of pure
tensors recursively from the (known) object type. -/
macro "token_gen" : tactic => `(tactic|
  focus with_reducible
    repeat'
      first
      | apply Generates.unit
      | apply Generates.tensor
      | (apply Generates.pi; intro)
      | apply Generates.atom)

/-- See `token_ext`. Like it, but does not curry the parameters of the
tokens into separate variables. -/
macro "token_ext_raw" : tactic => `(tactic|
  (apply Generates.ext
   · token_gen))

/-- To show equality of two morphisms, changes the goal to showing they
agree on pure tensors of tokens. Decomposes the source recursively at
tensor products, tensor units, and `tensorPi`, at reducible transparency.

The new goal is universally quantified over:

* for a tensor product, the parameters for each factor
* for the unit, nothing (the token `unit` is used)
* for a `tensorPi`, a dependent function returning the parameters
  (packed with `Prod`/`Unit` if necessary)
* otherwise, a token.

Then typically use `intro` and `simp`.

See also `Token.Generates.ext`, `Token.ext`, `Token.ext_pi`,
`Token.ext_tensor` for more control.
-/
macro "token_ext" : tactic => `(tactic| (token_ext_raw; token_curry))

end Token
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
