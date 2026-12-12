module

public import Mathlib.Data.Set.Finite.Lattice
public import OAI.NumberTheory.Transcendence.Tensor.Layout.Basic

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- A system of site-local views, specified by the equivalence relation
of having the same local data. -/
structure View (S X : Type) where
  /-- At each site, agreement of the available information. -/
  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  fin : Set.Finite {s | ∃ x y, ¬ rel s x y}

namespace View

variable {S S' X Y : Type} {A : Type*}

@[ext]
theorem ext {V W : View S X} (h : ∀ s x y, V.rel s x y ↔ W.rel s x y) : V = W := by
  have e : V.rel = W.rel := by funext s x y; exact propext (h ..)
  cases V; cases W; cases e; rfl

/-- Sites with some information. -/
def supp (V : View S X) : Set S := {s | ∃ x y, ¬ V.rel s x y}

theorem finite_supp (V : View S X) : V.supp.Finite := V.fin

theorem rel_of_notMem (V : View S X) {s : S} (h : s ∉ V.supp) (x y : X) :
    V.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x, y, hn⟩

@[refl, simp]
theorem refl (V : View S X) (s : S) (x : X) : V.rel s x x :=
  (V.equivalence s).refl x

@[symm]
theorem symm (V : View S X) {s : S} {x y : X} (h : V.rel s x y) : V.rel s y x :=
  (V.equivalence s).symm h

theorem trans (V : View S X) {s : S} {x y z : X}
    (h : V.rel s x y) (k : V.rel s y z) : V.rel s x z :=
  (V.equivalence s).trans h k

/-- The value is available at `s`: a function of the local data. -/
def Has (V : View S X) (s : S) (f : X → A) : Prop :=
  ∀ ⦃x y⦄, V.rel s x y → f x = f y

/-- Knowing the views at all sites recovers the original data. -/
def Separates (V : View S X) : Prop :=
  ∀ ⦃x y⦄, (∀ s, V.rel s x y) → x = y

/-- Weak to strong information order. -/
instance : PartialOrder (View S X) where
  le V W := ∀ ⦃s x y⦄, W.rel s x y → V.rel s x y
  le_refl _ _ _ _ := id
  le_trans _ _ _ h k _ _ _ l := h (k l)
  le_antisymm _ _ h k := ext fun _ _ _ => ⟨fun l => k l, fun l => h l⟩

theorem le_def {V W : View S X} :
    V ≤ W ↔ ∀ ⦃s x y⦄, W.rel s x y → V.rel s x y := Iff.rfl

/-- Bottom: no information. -/
instance : OrderBot (View S X) where
  bot :=
    { rel := fun _ _ _ => True
      equivalence := fun _ => ⟨fun _ => ⟨⟩, fun _ => ⟨⟩, fun _ _ => ⟨⟩⟩
      fin := by simp }
  bot_le _ _ _ _ _ := trivial

@[simp]
theorem rel_bot (s : S) (x y : X) : (⊥ : View S X).rel s x y := trivial

instance : Inhabited (View S X) := ⟨⊥⟩

/-- Supremum: combined information. -/
instance : SemilatticeSup (View S X) where
  sup V W :=
    { rel := fun s x y => V.rel s x y ∧ W.rel s x y
      equivalence := fun _ =>
        ⟨fun x => ⟨V.refl _ x, W.refl _ x⟩,
         fun h => ⟨V.symm h.1, W.symm h.2⟩,
         fun h k => ⟨V.trans h.1 k.1, W.trans h.2 k.2⟩⟩
      fin := (V.fin.union W.fin).subset (by
        rintro s ⟨x, y, h⟩
        rcases not_and_or.mp h with h | h
        · exact Or.inl ⟨x, y, h⟩
        · exact Or.inr ⟨x, y, h⟩) }
  le_sup_left _ _ _ _ _ := And.left
  le_sup_right _ _ _ _ _ := And.right
  sup_le _ _ _ h k _ _ _ l := ⟨h l, k l⟩

@[simp]
theorem rel_sup (V W : View S X) (s : S) (x y : X) :
    (V ⊔ W).rel s x y ↔ V.rel s x y ∧ W.rel s x y := Iff.rfl

/-- Supremum over a finite type. The local relation reduces definitionally
to `∀ i, ...`. -/
def join {I : Sort*} [Finite I] (V : I → View S X) : View S X where
  rel s x y := ∀ i, (V i).rel s x y
  equivalence _ :=
    ⟨fun _ i => (V i).refl ..,
     fun h i => (V i).symm (h i),
     fun h k i => (V i).trans (h i) (k i)⟩
  fin := (Set.finite_iUnion fun i => (V i).fin).subset (by
    rintro s ⟨x, y, h⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Set.mem_iUnion.mpr ⟨i, x, y, hi⟩)

@[simp]
theorem rel_join {I : Sort*} [Finite I] (V : I → View S X) (s : S) (x y : X) :
    (join V).rel s x y ↔ ∀ i, (V i).rel s x y := Iff.rfl

/-- A single site gets a signal. -/
def copy (s : S) (f : X → A) : View S X where
  rel t x y := t = s → f x = f y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  fin := (Set.finite_singleton s).subset (by
    rintro t ⟨x, y, h⟩
    exact (Classical.not_imp.mp h).1)

@[simp]
theorem rel_copy (s : S) (f : X → A) (t : S) (x y : X) :
    (copy s f).rel t x y ↔ (t = s → f x = f y) := Iff.rfl

/-- A finite set of sites all get a signal. -/
def copies (s : Finset S) (f : X → A) : View S X where
  rel t x y := t ∈ s → f x = f y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  fin := s.finite_toSet.subset (by
    rintro t ⟨x, y, h⟩
    exact (Classical.not_imp.mp h).1)

@[simp]
theorem rel_copies (s : Finset S) (f : X → A) (t : S) (x y : X) :
    (copies s f).rel t x y ↔ (t ∈ s → f x = f y) := Iff.rfl

/-- A single site gets the whole label. -/
def atom (s : S) (X : Type) : View S X := copy s id

@[simp]
theorem rel_atom (s t : S) (x y : X) :
    (atom s X).rel t x y ↔ (t = s → x = y) := Iff.rfl

/-- Also give the whole label at zero. -/
def center [Zero S] (V : View S X) : View S X := V ⊔ atom 0 X

@[simp]
theorem rel_center [Zero S] (V : View S X) (s : S) (x y : X) :
    V.center.rel s x y ↔ V.rel s x y ∧ (s = 0 → x = y) := Iff.rfl

/-- Relabel the data via a function. -/
def comap (V : View S X) (f : Y → X) : View S Y where
  rel s x y := V.rel s (f x) (f y)
  equivalence _ :=
    ⟨fun _ => V.refl .., fun h => V.symm h, fun h k => V.trans h k⟩
  fin := V.fin.subset (by
    rintro s ⟨x, y, h⟩
    exact ⟨_, _, h⟩)

@[simp]
theorem rel_comap (V : View S X) (f : Y → X) (s : S) (x y : Y) :
    (V.comap f).rel s x y ↔ V.rel s (f x) (f y) := Iff.rfl

/-- Rename/merge sites. -/
def map (V : View S X) (f : S → S') : View S' X where
  rel t x y := ∀ s, f s = t → V.rel s x y
  equivalence _ :=
    ⟨fun _ _ _ => V.refl .., fun h s e => V.symm (h s e),
     fun h k s e => V.trans (h s e) (k s e)⟩
  fin := (V.fin.image f).subset (by
    rintro t ⟨x, y, h⟩
    obtain ⟨s, hs⟩ := not_forall.mp h
    obtain ⟨e, n⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x, y, n⟩, e⟩)

@[simp]
theorem rel_map (V : View S X) (f : S → S') (t : S') (x y : X) :
    (V.map f).rel t x y ↔ ∀ s, f s = t → V.rel s x y := Iff.rfl

/-- Product labels. -/
def prod (V : View S X) (W : View S Y) : View S (X × Y) :=
  V.comap Prod.fst ⊔ W.comap Prod.snd

@[simp]
theorem rel_prod (V : View S X) (W : View S Y) (s : S) (x y : X × Y) :
    (V.prod W).rel s x y ↔ V.rel s x.1 y.1 ∧ W.rel s x.2 y.2 := Iff.rfl

/-- Product labels indexed by a finite type. -/
def pi {I : Type} [Finite I] {B : I → Type} (V : ∀ i, View S (B i)) :
    View S (∀ i, B i) :=
  join fun i => (V i).comap (· i)

@[simp]
theorem rel_pi {I : Type} [Finite I] {B : I → Type} (V : ∀ i, View S (B i)) (s : S)
    (x y : ∀ i, B i) :
    (pi V).rel s x y ↔ ∀ i, (V i).rel s (x i) (y i) := Iff.rfl

/-- Power labels. -/
def pow (V : View S X) (n : ℕ) : View S (Fin n → X) :=
  pi fun _ => V

@[simp]
theorem rel_pow (V : View S X) (n : ℕ) (s : S) (x y : Fin n → X) :
    (V.pow n).rel s x y ↔ ∀ i, V.rel s (x i) (y i) := Iff.rfl

/-- A factor computable as a product of local factors. -/
def Pure (V : View S X) {K : Type} [CommMonoid K] (T : X → K) : Prop :=
  ∃ (s : Finset S) (c : K) (f : S → X → K),
    (∀ i, V.Has i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S X : Type}

/-- Every finite layout gives a view. -/
def view [Finite X] (L : Layout S X) : OAI.NumberTheory.ExtendedRiemannHypothesis.View S X where
  rel := L.rel
  equivalence := L.equivalence
  fin := L.finite_supp

@[simp]
theorem rel_view [Finite X] (L : Layout S X) (s : S) (x y : X) :
    L.view.rel s x y ↔ L.rel s x y := Iff.rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout
