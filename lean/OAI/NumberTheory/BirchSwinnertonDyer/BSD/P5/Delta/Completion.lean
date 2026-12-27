module
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Formal completion

Suppose in a category each object has a sequence of prefix projections,
and every morphism is continuous in the sense that the projection of
the output depends only on a prefix of the input. For any realization
in a category with inverse sequence limits we have a completion functor,
the inverse system of (realized) prefixes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Opposite

namespace BSD.P5.Delta

/-- Prefix projections. -/
structure PrefixSystem (C : Type*) [Category C] where
  p (X : C) (n : ℕ) : X ⟶ X
  step (X : C) {n m : ℕ} : n ≤ m → p X m ≫ p X n = p X n
  continuous {X Y : C} (f : X ⟶ Y) (n : ℕ) : ∃ m, p X m ≫ f ≫ p Y n = f ≫ p Y n

namespace PrefixSystem

attribute [reassoc] step

variable {C D : Type*} [Category C] [Category D]
  (s : PrefixSystem C) (F : C ⥤ D)
  {X Y Z : C} {A : D}

lemma step' (X : C) (n : ℕ) : s.p X n ≫ s.p X n = s.p X n :=
  s.step _ le_rfl

@[instance_reducible]
def diagram (X : C) : ℕᵒᵖ ⥤ D where
  obj _ := F.obj X
  map {m n} _ := if m.unop = n.unop then 𝟙 _ else F.map (s.p X n.unop)
  map_id := by simp
  map_comp {k m n} f g := by
    have hk := leOfHom f.unop
    have hm := leOfHom g.unop
    by_cases h : k.unop = m.unop
    · rw [_root_.ite_eq_left h, Category.id_comp, h]
    by_cases h' : m.unop = n.unop
    · rw [_root_.ite_eq_left h', Category.comp_id, h']
    have h'' : k.unop ≠ n.unop := by omega
    rw [_root_.ite_eq_right h, _root_.ite_eq_right h', _root_.ite_eq_right h'', ← F.map_comp, s.step X hm]

def cone (X : C) (u : ℕ → (A ⟶ F.obj X))
    (hu : ∀ ⦃n m : ℕ⦄, n ≤ m → u m ≫ F.map (s.p X n) = u n) :
    Cone (s.diagram F X) where
  pt := A
  π := {
    app n := u n.unop
    naturality m n g := by
      change 𝟙 _ ≫ u n.unop =
        u m.unop ≫ if m.unop = n.unop then 𝟙 _ else F.map (s.p X n.unop)
      rw [Category.id_comp]
      split
      · next h => rw [Category.comp_id, h]
      · exact (hu (leOfHom g.unop)).symm
  }

variable [HasLimitsOfShape ℕᵒᵖ D]

@[instance_reducible]
def obj (X : C) : D := limit (s.diagram F X)

def π (X : C) (n : ℕ) : s.obj F X ⟶ F.obj X :=
  limit.π (s.diagram F X) (op n)

def lift (X : C) (u : ℕ → (A ⟶ F.obj X))
    (hu : ∀ ⦃n m : ℕ⦄, n ≤ m → u m ≫ F.map (s.p X n) = u n) :
    A ⟶ s.obj F X :=
  limit.lift _ (s.cone F X u hu)

@[reassoc (attr := simp)]
lemma lift_π (X : C) (u : ℕ → (A ⟶ F.obj X)) (hu) (n : ℕ) :
    s.lift F X u hu ≫ s.π F X n = u n :=
  limit.lift_π (s.cone F X u hu) (op n)

lemma hom_ext {u v : A ⟶ s.obj F X}
    (h : ∀ n, u ≫ s.π F X n = v ≫ s.π F X n) : u = v :=
  limit.hom_ext (fun n => h n.unop)

lemma π_p_of_lt (X : C) {n m : ℕ} (h : n < m) :
    s.π F X m ≫ F.map (s.p X n) = s.π F X n := by
  have he : (s.diagram F X).map (homOfLE h.le).op = F.map (s.p X n) :=
    _root_.ite_eq_right h.ne'
  rw [← he]
  exact limit.w _ _

@[reassoc]
lemma π_p (X : C) {n m : ℕ} (h : n ≤ m) :
    s.π F X m ≫ F.map (s.p X n) = s.π F X n := by
  rw [← s.π_p_of_lt F X (Nat.lt_succ_self m), Category.assoc, ← F.map_comp,
      s.step _ h, π_p_of_lt s F X (by omega)]

/-- Dense comparison to the completion. -/
def ι (X : C) : F.obj X ⟶ s.obj F X :=
  s.lift F X (fun n => F.map (s.p X n)) fun _ _ h => by
    rw [← F.map_comp, s.step _ h]

@[reassoc (attr := simp)]
lemma ι_π (X : C) (n : ℕ) :
    s.ι F X ≫ s.π F X n = F.map (s.p X n) :=
  lift_π ..

/-! ### Finite observations -/

def FiniteObs (f : s.obj F X ⟶ A) : Prop :=
  ∃ (n : ℕ) (g : F.obj X ⟶ A), f = s.π F X n ≫ g

lemma finiteObs_π (X : C) (n : ℕ) : s.FiniteObs F (s.π F X n) :=
  ⟨n, 𝟙 _, by simp⟩

variable {s F} in
lemma FiniteObs.post {B : D} {f : s.obj F X ⟶ A} (hf : s.FiniteObs F f)
    (g : A ⟶ B) : s.FiniteObs F (f ≫ g) := by
  obtain ⟨n, f', rfl⟩ := hf
  exact ⟨n, _, Category.assoc ..⟩

variable {s F} in
/-- Cancel the dense map on finite observations. -/
lemma FiniteObs.ext {f g : s.obj F X ⟶ A} (hf : s.FiniteObs F f)
    (hg : s.FiniteObs F g) (h : s.ι F X ≫ f = s.ι F X ≫ g) : f = g := by
  obtain ⟨n, f', rfl⟩ := hf
  obtain ⟨m, g', rfl⟩ := hg
  have h' := s.π F X (max n m) ≫= h
  rwa [ι_π_assoc, ι_π_assoc, π_p_assoc _ _ _ (le_max_left ..),
       π_p_assoc _ _ _ (le_max_right ..)] at h'

/-! ### Map to a completion -/

def row (f : X ⟶ Y) (n : ℕ) : s.obj F X ⟶ F.obj Y :=
  s.π F X (s.continuous f n).choose ≫ F.map (f ≫ s.p Y n)

lemma finiteObs_row (f : X ⟶ Y) (n : ℕ) : s.FiniteObs F (s.row F f n) :=
  (s.finiteObs_π F _ _).post _

@[reassoc]
lemma ι_row (f : X ⟶ Y) (n : ℕ) :
    s.ι F X ≫ s.row F f n = F.map (f ≫ s.p Y n) := by
  rw [row, ι_π_assoc, ← F.map_comp, (s.continuous f n).choose_spec]

def map (f : X ⟶ Y) : s.obj F X ⟶ s.obj F Y :=
  s.lift F Y (s.row F f) fun _ _ h =>
    ((s.finiteObs_row F _ _).post _).ext (s.finiteObs_row F _ _) (by
      rw [ι_row_assoc, ι_row, ← F.map_comp, Category.assoc, s.step _ h])

@[reassoc]
lemma map_π (f : X ⟶ Y) (n : ℕ) :
    s.map F f ≫ s.π F Y n = s.row F f n :=
  lift_π ..

variable {s F} in
lemma FiniteObs.pre {g : s.obj F Y ⟶ A} (hg : s.FiniteObs F g) (f : X ⟶ Y) :
    s.FiniteObs F (s.map F f ≫ g) := by
  obtain ⟨n, g', rfl⟩ := hg
  rw [map_π_assoc]
  exact (s.finiteObs_row F f n).post _

@[reassoc]
lemma ι_map (f : X ⟶ Y) :
    s.ι F X ≫ s.map F f = F.map f ≫ s.ι F Y := by
  apply hom_ext
  intro n
  rw [Category.assoc, map_π, ι_row, F.map_comp, Category.assoc, ι_π]

/-- Completion functor. -/
@[instance_reducible, simps]
def completion : C ⥤ D where
  obj := s.obj F
  map := s.map F
  map_id X := by
    apply hom_ext
    intro n
    rw [Category.id_comp]
    exact ((s.finiteObs_π F X n).pre _).ext (s.finiteObs_π F X n)
      (by rw [ι_map_assoc, F.map_id, Category.id_comp])
  map_comp {X Y Z} f g := by
    apply hom_ext
    intro n
    rw [Category.assoc]
    refine ((s.finiteObs_π F Z n).pre _).ext (((s.finiteObs_π F Z n).pre g).pre f) ?_
    rw [ι_map_assoc, ι_map_assoc, ι_map_assoc, F.map_comp, Category.assoc]

@[simps]
def comparison : F ⟶ s.completion F :=
  ⟨s.ι F, fun _ _ f => (s.ι_map F f).symm⟩

@[reassoc]
lemma map_π_of_factor (f : X ⟶ Y) (n m : ℕ)
    (g : F.obj X ⟶ F.obj Y)
    (h : F.map (f ≫ s.p Y n) = F.map (s.p X m) ≫ g) :
    s.map F f ≫ s.π F Y n = s.π F X m ≫ g :=
  ((s.finiteObs_π F Y n).pre _).ext ((s.finiteObs_π F X m).post _)
    (by rw [map_π, ι_row, h, ι_π_assoc])

@[reassoc]
lemma map_p (X : C) (n : ℕ) :
    s.map F (s.p X n) = s.π F X n ≫ s.ι F X := by
  apply hom_ext
  intro m
  rw [Category.assoc, ι_π]
  exact map_π_of_factor _ _ _ _ _ _ (F.map_comp ..)

/-! ### Linearity -/

variable [Preadditive D]

variable {s F} in
lemma FiniteObs.add {f g : s.obj F X ⟶ A} (hf : s.FiniteObs F f)
    (hg : s.FiniteObs F g) : s.FiniteObs F (f + g) := by
  obtain ⟨n, f', rfl⟩ := hf
  obtain ⟨m, g', rfl⟩ := hg
  rw [← s.π_p F X (le_max_left n m), ← s.π_p F X (le_max_right n m),
      Category.assoc, Category.assoc, ← Preadditive.comp_add]
  exact ⟨_, _, rfl⟩

instance [Preadditive C] [F.Additive] : (s.completion F).Additive where
  map_add {X Y} f g := by
    change s.map F (f + g) = s.map F f + s.map F g
    apply hom_ext
    intro n
    rw [Preadditive.add_comp]
    have h := s.finiteObs_π F Y n
    refine (h.pre _).ext ((h.pre _).add (h.pre _)) ?_
    rw [Preadditive.comp_add, ι_map_assoc, ι_map_assoc, ι_map_assoc,
        F.map_add, Preadditive.add_comp]

end BSD.P5.Delta.PrefixSystem

end OAI.NumberTheory.BirchSwinnertonDyer
