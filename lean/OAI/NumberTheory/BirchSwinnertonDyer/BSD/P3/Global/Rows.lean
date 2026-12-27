module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite arrays

Coordinate decompositions of the arrays which occur in polarization,
packing, etc. This will let us attach new coordinates without flattening,
and compare the two grid directions when we need to.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

variable {C : Type*} [Category* C] [Preadditive C]

/-- A coordinate decomposition of X as an array of copies of V. -/
structure Rows (ι : Type) [Fintype ι] (X V : C) where
  π : ι → (X ⟶ V)
  ι' : ι → (V ⟶ X)
  ι_π (i : ι) : ι' i ≫ π i = 𝟙 _
  ι_π_ne {i j : ι} (h : i ≠ j) : ι' i ≫ π j = 0
  total : ∑ i, π i ≫ ι' i = 𝟙 _

namespace Rows

attribute [reassoc (attr := simp)] ι_π ι_π_ne
attribute [simp] total

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
variable {X Y Z V W U : C} (r : Rows ι X V)

theorem hom_ext {f g : Y ⟶ X} (h : ∀ i, f ≫ r.π i = g ≫ r.π i) : f = g := by
  calc
    f = f ≫ ∑ i, r.π i ≫ r.ι' i := by simp
    _ = g ≫ ∑ i, r.π i ≫ r.ι' i := by
      simp only [Preadditive.comp_sum, ← Category.assoc, h]
    _ = g := by simp

def lift (f : ι → (Y ⟶ V)) : Y ⟶ X := ∑ i, f i ≫ r.ι' i

@[reassoc (attr := simp)] theorem lift_π (f : ι → (Y ⟶ V)) (i : ι) :
    r.lift f ≫ r.π i = f i := by
  unfold lift
  rw [Preadditive.sum_comp, Fintype.sum_eq_single i]
  · simp
  · intro j h
    simp [h]

theorem hom_ext' {f g : X ⟶ Y} (h : ∀ i, r.ι' i ≫ f = r.ι' i ≫ g) : f = g := by
  calc
    f = (∑ i, r.π i ≫ r.ι' i) ≫ f := by simp
    _ = (∑ i, r.π i ≫ r.ι' i) ≫ g := by
      simp only [Preadditive.sum_comp, Category.assoc, h]
    _ = g := by simp

theorem ι_π_if [DecidableEq ι] (i j : ι) :
    r.ι' i ≫ r.π j = if i = j then 𝟙 _ else 0 := by
  by_cases h : i = j <;> simp [h]

/-- Diagonal morphism criterion. -/
structure Matches (r : Rows ι X V) (s : Rows ι Y W) (f : X ⟶ Y) (g : V ⟶ W) : Prop where
  π (i : ι) : f ≫ s.π i = r.π i ≫ g

theorem matches_id : r.Matches r (𝟙 _) (𝟙 _) := by constructor; intro i; simp

/-- Diagonal morphism on arrays. -/
def diag (s : Rows ι Y W) (g : V ⟶ W) : X ⟶ Y := s.lift fun i => r.π i ≫ g

theorem matches_diag (s : Rows ι Y W) (g : V ⟶ W) :
    r.Matches s (r.diag s g) g := ⟨fun _ => s.lift_π ..⟩

namespace Matches

variable {r} {s : Rows ι Y W} {t : Rows ι Z U}
  {f f' : X ⟶ Y} {g : V ⟶ W}

theorem ext (h : r.Matches s f g) (h' : r.Matches s f' g) : f = f' :=
  s.hom_ext (fun i => (h.π i).trans (h'.π i).symm)

theorem eq_diag (h : r.Matches s f g) : f = r.diag s g := h.ext (r.matches_diag ..)

attribute [reassoc] π

@[reassoc] theorem ι' (h : r.Matches s f g) (i : ι) :
    r.ι' i ≫ f = g ≫ s.ι' i := by
  refine s.hom_ext (fun j => ?_)
  rw [Category.assoc, h.π, Category.assoc]
  by_cases e : i = j <;> simp [e]

theorem comp {f' : Y ⟶ Z} {g' : W ⟶ U}
    (h : r.Matches s f g) (h' : s.Matches t f' g') :
    r.Matches t (f ≫ f') (g ≫ g') := by
  constructor
  intro i
  rw [Category.assoc, h'.π, h.π_assoc]

theorem mono (h : r.Matches s f g) [Mono g] : Mono f :=
  ⟨fun _ _ e => r.hom_ext (fun i => by
    rw [← cancel_mono g, Category.assoc, Category.assoc, ← h.π, ← Category.assoc, e,
      Category.assoc])⟩

theorem epi (h : r.Matches s f g) [Epi g] : Epi f :=
  ⟨fun _ _ e => s.hom_ext' (fun i => by
    rw [← cancel_epi g, ← h.ι'_assoc, ← h.ι'_assoc, e])⟩

end Matches

theorem matches_iff : ∀ {s : Rows ι Y W} {f : X ⟶ Y} {g : V ⟶ W},
    r.Matches s f g ↔ ∀ i, f ≫ s.π i = r.π i ≫ g :=
  ⟨fun h => h.π, Matches.mk⟩

/-- Coordinate identification. -/
def iso (s : Rows ι Y V) : X ≅ Y where
  hom := r.diag s (𝟙 _)
  inv := s.diag r (𝟙 _)
  hom_inv_id := (r.matches_diag ..).comp (s.matches_diag ..) |>.ext (by
    simpa using r.matches_id)
  inv_hom_id := (s.matches_diag ..).comp (r.matches_diag ..) |>.ext (by
    simpa using s.matches_id)

theorem matches_iso (s : Rows ι Y V) :
    r.Matches s (r.iso s).hom (𝟙 _) :=
  r.matches_diag ..

@[reassoc (attr := simp)] theorem iso_hom_π (s : Rows ι Y V) (i : ι) :
    (r.iso s).hom ≫ s.π i = r.π i := by rw [(r.matches_iso _).π, Category.comp_id]

@[reassoc (attr := simp)] theorem iso_inv_π (s : Rows ι Y V) (i : ι) :
    (r.iso s).inv ≫ r.π i = s.π i :=
  s.iso_hom_π _ _

/-- Flatten a grid. -/
def prod (s : Rows κ V W) : Rows (ι × κ) X W where
  π i := r.π i.1 ≫ s.π i.2
  ι' i := s.ι' i.2 ≫ r.ι' i.1
  ι_π i := by simp
  ι_π_ne {i j} h := by
    obtain ⟨i,k⟩ := i; obtain ⟨j,l⟩ := j
    by_cases e : i = j
    · subst j
      simp at h
      simp [h]
    · simp [e]
  total := by
    rw [Fintype.sum_prod_type]
    convert r.total using 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    calc
      _ = r.π i ≫ (∑ j, s.π j ≫ s.ι' j) ≫ r.ι' i := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      _ = _ := by simp

theorem prod_π (s : Rows κ V W) (i) :
    (r.prod s).π i = r.π i.1 ≫ s.π i.2 := rfl

theorem prod_ι (s : Rows κ V W) (i) :
    (r.prod s).ι' i = s.ι' i.2 ≫ r.ι' i.1 := rfl

theorem Matches.prod {r} {s : Rows ι Y W} {f : X ⟶ Y} {g : V ⟶ W}
    {r' : Rows κ V U} {s' : Rows κ W Z} {h : U ⟶ Z}
    (e : Matches r s f g) (e' : Matches r' s' g h) :
    Matches (r.prod r') (s.prod s') f h := by
  refine ⟨fun i => ?_⟩
  rw [prod_π, e.π_assoc, e'.π, prod_π, Category.assoc]

/-- Biproduct coordinates. -/
def standard (ι : Type) [Fintype ι] (V : C) [HasFiniteBiproducts C] :
    Rows ι (⨁ fun _ : ι => V) V where
  π := biproduct.π _
  ι' := biproduct.ι _
  ι_π := biproduct.ι_π_self _
  ι_π_ne := biproduct.ι_π_ne _
  total := biproduct.total

/-- One coordinate. -/
def unit (V : C) : Rows Unit V V where
  π _ := 𝟙 _
  ι' _ := 𝟙 _
  ι_π _ := by simp
  ι_π_ne h := (h (Subsingleton.elim ..)).elim
  total := by simp

theorem matches_unit (f : X ⟶ Y) : Matches (unit X) (unit Y) f f :=
  ⟨fun _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩

@[simp] theorem unit_π (i) : (unit V).π i = 𝟙 _ := rfl

@[simp] theorem unit_ι (i) : (unit V).ι' i = 𝟙 _ := rfl

section
variable {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]

/-- Coordinates are preserved by an additive functor. -/
def fmap : Rows ι (F.obj X) (F.obj V) where
  π i := F.map (r.π i)
  ι' i := F.map (r.ι' i)
  ι_π i := by simp [← F.map_comp]
  ι_π_ne h := by simp [← F.map_comp, h]
  total := by simp only [← F.map_comp, ← F.map_sum, total, F.map_id]

theorem fmap_π (i) : (r.fmap F).π i = F.map (r.π i) := rfl

theorem fmap_ι (i) : (r.fmap F).ι' i = F.map (r.ι' i) := rfl

theorem Matches.fmap {r} {s : Rows ι Y W} {f : X ⟶ Y} {g : V ⟶ W}
    (h : Matches r s f g) :
    Matches (r.fmap F) (s.fmap F) (F.map f) (F.map g) := by
  refine ⟨fun i => ?_⟩
  simp only [fmap_π, ← F.map_comp, h.π]

end

/-- Comparison of nested arrays.
The rows of `r` repeat a smaller array with coordinates `s`, the whole
grid giving coordinates `t` up to reindexing. -/
def Refines (t : Rows μ X W) (s : Rows κ V W) : Prop :=
  ∃ e : ι × κ ≃ μ, ∀ i j, r.π i ≫ s.π j = t.π (e (i,j))

theorem refines_prod (s : Rows κ V W) : r.Refines (r.prod s) s :=
  ⟨Equiv.refl _, fun _ _ => rfl⟩

theorem refines_unit : r.Refines r (unit V) :=
  ⟨Equiv.prodUnique _ _, fun _ _ => Category.comp_id _⟩

variable {r} {s : Rows κ V W} {t : Rows μ X W}

theorem Refines.fmap (h : r.Refines t s)
    {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    (r.fmap F).Refines (t.fmap F) (s.fmap F) := by
  obtain ⟨e,he⟩ := h
  exact ⟨e, fun i j => (F.map_comp ..).symm.trans (congrArg F.map (he i j))⟩

theorem Refines.card (h : r.Refines t s) :
    Fintype.card μ = Fintype.card ι * Fintype.card κ := by
  obtain ⟨e,_⟩ := h
  rw [← Fintype.card_congr e, Fintype.card_prod]

/-- Matching endomorphisms with the same base action. -/
theorem Refines.matches (h : r.Refines t s)
    {f : X ⟶ X} {g : V ⟶ V} {u : W ⟶ W}
    (ht : t.Matches t f u) (hs : s.Matches s g u) :
    r.Matches r f g := by
  obtain ⟨e,h⟩ := h
  refine ⟨fun i => s.hom_ext (fun j => ?_)⟩
  rw [Category.assoc, h, ht.π, Category.assoc, hs.π, ← Category.assoc, h]

end Rows

/-- A functor making finite arrays with fixed natural coordinates. -/
structure Tray (C : Type*) [Category* C] [Preadditive C] extends C ⥤ C where
  ι : Type
  [fintype : Fintype ι]
  rows (V) : Rows ι (obj V) V
  uniform {V W} (f : V ⟶ W) : (rows V).Matches (rows W) (map f) f

namespace Tray

attribute [instance] fintype

variable (a b : Tray C) {X Y V W : C}

instance : a.toFunctor.Additive where
  map_add {V W f g} := (a.rows W).hom_ext fun i => by
    rw [(a.uniform _).π, Preadditive.comp_add, Preadditive.add_comp,
      (a.uniform _).π, (a.uniform _).π]

/-- Number of coordinates. -/
abbrev n := Fintype.card a.ι

/-- One coordinate. -/
@[instance_reducible]
def unit (C : Type*) [Category* C] [Preadditive C] : Tray C where
  toFunctor := 𝟭 _
  ι := Unit
  rows := Rows.unit
  uniform := Rows.matches_unit

@[simp] theorem n_unit : (unit C).n = 1 := Fintype.card_unit

/-- Compose with another array (b-coordinate on the outside). -/
@[instance_reducible]
def comp : Tray C where
  toFunctor := a.toFunctor ⋙ b.toFunctor
  ι := b.ι × a.ι
  rows V := (b.rows _).prod (a.rows V)
  uniform f := (b.uniform _).prod (a.uniform f)

@[simp] theorem n_comp : (a.comp b).n = b.n * a.n := Fintype.card_prod ..

/-- Rows of the composite array, each an a-array. -/
theorem refines_left (V : C) :
    (b.rows (a.obj V)).Refines ((a.comp b).rows V) (a.rows V) :=
  Rows.refines_prod ..

/-- Columns, each a b-array. -/
theorem refines_right (V : C) :
    ((a.rows V).fmap b.toFunctor).Refines ((a.comp b).rows V) (b.rows V) :=
  ⟨Equiv.prodComm _ _, fun _ _ => (b.uniform _).π _⟩

variable [HasFiniteBiproducts C]

/-- Standard arrays. -/
@[instance_reducible]
def of (ι : Type) [Fintype ι] : Tray C where
  obj V := ⨁ fun _ : ι => V
  map f := biproduct.map (fun _ => f)
  ι := ι
  rows V := Rows.standard ι V
  uniform f := by exact ⟨fun _ => biproduct.map_π (fun _ : ι => f) _⟩

@[simp] theorem n_of (ι : Type) [Fintype ι] :
    (of (C := C) ι).n = Fintype.card ι := rfl

/-- Add an outer coordinate. -/
abbrev next (κ : Type) [Fintype κ] : Tray C := a.comp (of κ)

theorem n_next (κ : Type) [Fintype κ] :
    (a.next κ).n = Fintype.card κ * a.n := n_comp ..

end Tray

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
