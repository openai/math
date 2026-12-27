module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Token
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Comparison

/-!
# Tokens and monoidal functors

A lax monoidal functor `F` acts on tokens by a function `Token.map F`,
compatible with tensoring in the symmetric case. Moreover, the mapped tokens
still detect morphism equality. This gives a variant `token_map_ext`
of `token_ext` that also decomposes its source through the action of functors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  (F : C ⥤ D) (G : D ⥤ E)
  {ι : Type*}

namespace Token

namespace Src

section

variable {C D : Type*} (f : C → D)

/-- Apply a function to a source list. -/
def fmap (s : Src C) : Src D := s.map fun a => (a.1, f a.2)

theorem ahead_fmap (i : ℕ) (s : Src C) :
    Ahead i (fmap f s) ↔ Ahead i s := by
  cases s <;> rfl

/-- Apply a function to a merge. -/
def Merge.fmap {s t r : Src C} :
    Merge s t r → Merge (fmap f s) (fmap f t) (fmap f r)
  | .nil => .nil
  | .left (a := a) h m => .left (a := (a.1, f a.2)) ((ahead_fmap ..).mpr h) (Merge.fmap m)
  | .right (a := a) h m => .right (a := (a.1, f a.2)) ((ahead_fmap ..).mpr h) (Merge.fmap m)

theorem merge_of_fmap {s t : Src C}
    (h : Nonempty (Σ r, Merge (fmap f s) (fmap f t) r)) :
    Nonempty (Σ r, Merge s t r) := by
  induction s generalizing t with
  | nil => exact ⟨_, (Merge.trivialRight _).flip⟩
  | cons a s ih =>
    induction t with
    | nil => exact ⟨_, Merge.trivialRight _⟩
    | cons b t ih' =>
      obtain ⟨_, m⟩ := h
      change Merge ((a.1, _) :: _) ((b.1, _) :: _) _ at m
      cases m with
      | left h m =>
        obtain ⟨_, m'⟩ := ih (t := b::t) ⟨_, m⟩
        exact ⟨_, .left h m'⟩
      | right h m =>
        obtain ⟨_, m'⟩ := ih' ⟨_, m⟩
        exact ⟨_, .right h m'⟩

end

/-- Comparison map for an object associated to a source list. -/
def cmp [F.LaxMonoidal] : (s : Src C) → ((fmap F.obj s).obj ⟶ F.obj s.obj)
  | [] => ε F
  | a::s => F.obj a.2 ◁ cmp s ≫ μ F _ _

instance [F.Monoidal] (s : Src C) : IsIso (cmp F s) := by
  induction s with
  | nil => change IsIso (ε F); infer_instance
  | cons a s =>
    change IsIso (F.obj a.2 ◁ cmp F s ≫ μ F _ _)
    infer_instance

variable [SymmetricCategory C] [SymmetricCategory D] [F.LaxBraided]

namespace Merge

variable {s t r : Src C}

/-- Compatibility of the wiring with the functor. -/
def Compat (m : Merge s t r) : Prop :=
  cmp F r ≫ F.map m.wire.hom = (m.fmap F.obj).wire.hom ≫
    (cmp F s ⊗ₘ cmp F t) ≫ μ F _ _

theorem compat_nil : Compat F .nil := by
  change ε F ≫ F.map (ρ_ _).inv = (ρ_ _).inv ≫ (ε F ⊗ₘ ε F) ≫ μ F _ _
  rw [tensorHom_ε_comp_μ, rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]

variable {F}

theorem Compat.flip {m : Merge s t r} (h : Compat F m) :
    Compat F m.flip := by
  unfold Compat at *
  rw [wire_flip, F.map_comp, reassoc_of% h,
    Functor.LaxBraided.braided, BraidedCategory.braiding_naturality_assoc,
    Subsingleton.elim (m.flip.fmap F.obj) (m.fmap F.obj).flip,
    wire_flip, Category.assoc]

theorem Compat.left {m : Merge s t r} (h : Compat F m)
    {a : ℕ × C} (ha : Ahead a.1 t) : Compat F (m.left ha (a := a)) := by
  unfold Compat at *
  change (F.obj a.2 ◁ cmp F r ≫ μ F _ _) ≫
    F.map (a.2 ◁ m.wire.hom ≫ (α_ _ _ _).inv) =
    (F.obj a.2 ◁ (m.fmap F.obj).wire.hom ≫ (α_ _ _ _).inv) ≫
    ((F.obj a.2 ◁ cmp F s ≫ μ F _ _) ⊗ₘ cmp F t) ≫ μ F _ _
  rw [F.map_comp, Category.assoc, ← μ_natural_right_assoc,
    ← whiskerLeft_comp_assoc, h, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
    Functor.LaxMonoidal.associativity_inv]
  rw [← id_tensorHom _ (_ ⊗ₘ _), associator_inv_naturality_assoc,
    tensorHom_comp_whiskerRight_assoc, id_tensorHom, Category.assoc]

variable (F)

theorem compat (m : Merge s t r) : Compat F m := by
  induction m with
  | nil => exact compat_nil F
  | left h _ ih => exact ih.left h
  | @right a _ _ _ h m ih =>
    rw [Subsingleton.elim (m.right (a := a) h) (m.flip.left (a := a) h).flip]
    exact (ih.flip.left h).flip

end Merge
end Src

open Src
variable {X Y : C} {A : ι → C}

section Lax
variable [F.LaxMonoidal]

/-- Apply a lax monoidal functor to a token. -/
def map : Token X → Token (F.obj X)
  | blank => blank
  | mk s v => mk (fmap F.obj s) (cmp F s ≫ F.map v)

@[simp] theorem map_blank : map F (blank : Token X) = blank := rfl

theorem map_mk (s : Src C) (v : s.obj ⟶ X) :
    map F (mk s v) = mk (fmap F.obj s) (cmp F s ≫ F.map v) := rfl

@[simp]
theorem ap_map (f : X ⟶ Y) (x : Token X) :
    ap (F.map f) (map F x) = map F (ap f x) := by
  cases x <;> simp [map_mk]

@[simp]
theorem ap_ε : ap (ε F) unit = map F unit := by
  change mk [] (𝟙 _ ≫ ε F) = mk [] (ε F ≫ F.map (𝟙 _))
  simp

/-- For a lax monoidal functor, mapping atomic tokens generates. -/
theorem Generates.map_atom : Generates (fun x : Token X => Token.map F x) := by
  intro lo
  refine ⟨lo+1, by omega, mk [(lo, X)] (ρ_ X).hom, [(lo, F.obj X)], by simp, ρ_ _, ?_⟩
  change mk [(lo, F.obj X)] ((F.obj X ◁ ε F ≫ μ F _ _) ≫ F.map (ρ_ X).hom) = _
  rw [Category.assoc]
  exact congrArg (mk [(lo, F.obj X)]) (Functor.LaxMonoidal.right_unitality F X).symm

end Lax

theorem Generates.map [F.Monoidal] {P : Type*} {x : P → Token X} (hx : Generates x) :
    Generates (fun p => Token.map F (x p)) := by
  intro lo
  obtain ⟨hi, hle, p, s, hs, e, he⟩ := hx lo
  refine ⟨hi, hle, p, _, ?_, asIso (cmp F s) ≪≫ F.mapIso e, congrArg (Token.map F) he⟩
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact hs b hb

@[simp]
theorem ap_η [F.Monoidal] : ap (η F) (map F unit) = unit := by
  rw [← ap_ε, ← ap_comp, Functor.Monoidal.ε_η, ap_id]

section Braided
variable [SymmetricCategory C] [SymmetricCategory D]

@[simp]
theorem ap_μ [F.LaxBraided] (x : Token X) (y : Token Y) :
    ap (μ F _ _) ((map F x).tensor (map F y)) = map F (x.tensor y) := by
  rcases x with _ | ⟨s, v⟩
  · simp
  rcases y with _ | ⟨t, w⟩
  · simp
  by_cases h : Nonempty (Σ r, Merge s t r)
  · obtain ⟨_, m⟩ := h
    have hc := m.compat F
    unfold Merge.Compat at hc
    rw [map_mk, map_mk, tensor_mk (m.fmap _), tensor_mk m, map_mk, ap_mk,
      F.map_comp, reassoc_of% hc, ← tensorHom_comp_tensorHom, Category.assoc,
      Category.assoc, μ_natural]
  · rw [tensor_mk_of_no_merge h, map_mk, map_mk, tensor_mk_of_no_merge
      (mt (merge_of_fmap F.obj) h), map_blank, ap_blank]

@[simp]
theorem ap_δ [F.Braided] (x : Token X) (y : Token Y) :
    ap (δ F _ _) (map F (x.tensor y)) = (map F x).tensor (map F y) := by
  rw [← ap_μ, ← ap_comp, Functor.Monoidal.μ_δ, ap_id]

@[simp]
theorem ap_tensorList_μ [F.LaxBraided] (x : ∀ i, Token (A i)) (s : List ι) :
    ap (tensorList.μ F A s) (list (fun i => map F (x i)) s) = map F (list x s) := by
  induction s with
  | nil => exact ap_ε _
  | cons => simp [tensorList.μ, list, tensorList, *]

@[simp]
theorem ap_tensorPi_μ [F.LaxBraided] [Finite ι] (x : ∀ i, Token (A i)) :
    ap (tensorPi.μ F A) (pi (fun i => map F (x i))) = map F (pi x) :=
  ap_tensorList_μ ..

@[simp]
theorem ap_tensorPi_δ [F.Braided] [Finite ι] (x : ∀ i, Token (A i)) :
    ap (tensorPi.δ F A) (map F (pi x)) = pi (fun i => map F (x i)) := by
  rw [← ap_tensorPi_μ, ← ap_comp, tensorPi.μ_δ, ap_id]

end Braided

section Composition

/-- Add a labelled object to the front of a token. -/
def cons (i : ℕ) (X : C) : Token Y → Token (X ⊗ Y)
  | blank => blank
  | mk s v => mk ((i,X)::s) (X ◁ v)

theorem map_cons [F.LaxMonoidal] (i : ℕ) (X : C) (y : Token Y) :
    map F (cons i X y) = ap (μ F X Y) (cons i (F.obj X) (map F y)) := by
  cases y with
  | blank => rfl
  | mk s v =>
    have h : (F.obj X ◁ cmp F s ≫ μ F _ _) ≫ F.map (X ◁ v) =
        F.obj X ◁ (cmp F s ≫ F.map v) ≫ μ F _ _ := by simp
    exact congrArg (mk ((i, F.obj X)::fmap F.obj s)) h

/-- The universal token for a source list. -/
def universal (s : Src C) : Token (s.obj) := mk s (𝟙 _)

theorem mk_eq (s : Src C) (v : s.obj ⟶ X) : mk s v = ap v (universal s) := by
  simp [universal]

theorem universal_cons (i : ℕ) (X : C) (s : Src C) :
    universal ((i, X)::s) = cons i X (universal s) :=
  congrArg (mk _) (whiskerLeft_id X s.obj).symm

@[simp]
theorem map_id (x : Token X) : map (𝟭 C) x = x := by
  rcases x with _ | ⟨s, v⟩
  · rfl
  rw [mk_eq, ← ap_map, Functor.id_map]
  congr 1
  clear v
  induction s with
  | nil =>
    change map _ unit = _
    rw [← ap_ε]
    exact ap_id _
  | cons a s ih =>
    obtain ⟨i, X⟩ := a
    erw [universal_cons, map_cons, ih]
    exact ap_id _

@[simp]
theorem map_comp [F.LaxMonoidal] [G.LaxMonoidal] (x : Token X) :
    map (F ⋙ G) x = map G (map F x) := by
  rcases x with _ | ⟨s, v⟩
  · rfl
  rw [mk_eq, ← ap_map, ← ap_map, ← ap_map, Functor.comp_map]
  congr 1
  clear v
  induction s with
  | nil =>
    change map (F ⋙ G) unit = map G (map F unit)
    rw [← ap_ε, ← ap_ε, ← ap_map, ← ap_ε, ← ap_comp]
    rfl
  | cons a s ih =>
    obtain ⟨i, X⟩ := a
    erw [universal_cons, map_cons, map_cons, ← ap_map, map_cons, ih, ← ap_comp]
    rfl

end Composition

/-- See `token_map_ext`. -/
macro "token_map_gen" : tactic => `(tactic|
  focus with_reducible
    repeat'
      first
      | apply Generates.unit
      | apply Generates.tensor
      | (apply Generates.pi; intro)
      | apply Generates.map
      | apply Generates.map_atom
      | apply Generates.atom)

/-- Like `token_ext`, also decomposing through monoidal functors.
For a strong monoidal functor, decomposes recursively under the functor.
For a lax monoidal functor, maps an arbitrary token. -/
macro "token_map_ext" : tactic => `(tactic|
  (apply Generates.ext
   · token_map_gen
   token_curry))

end Token
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
