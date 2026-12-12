import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
A correspondence between monoidal categories records compatible pairs of objects and arrows.
-/

/-! Checking monoidal coherence after tests. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory

universe s t

section
variable (C : Type*) (D : Type*) [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]

structure MonoidalCorrespondence where
  ObjectWitness : C → D → Type s
  compatible : ∀ {x y u v}, (x ⟶ y) → ObjectWitness x u → ObjectWitness y v → (u ⟶ v) → Prop
  unit : ObjectWitness (𝟙_ C) (𝟙_ D)
  tensor : ∀ {x y u v}, ObjectWitness x u → ObjectWitness y v → ObjectWitness (x ⊗ y) (u ⊗ v)
  comp : ∀ {x y z u v w} {a : ObjectWitness x u} {b : ObjectWitness y v} {c : ObjectWitness z w}
    {f g φ ψ}, compatible f a b φ → compatible g b c ψ → compatible (f ≫ g) a c (φ ≫ ψ)
  left : ∀ {x y z u v w} {b : ObjectWitness y v} {c : ObjectWitness z w}
    (a : ObjectWitness x u) {g ψ}, compatible g b c ψ → compatible (x ◁ g) (tensor a b) (tensor a c) (u ◁ ψ)

  right : ∀ {x y z u v w} {a : ObjectWitness x u} {b : ObjectWitness y v}
    (c : ObjectWitness z w) {f φ}, compatible f a b φ → compatible (f ▷ z) (tensor a c) (tensor b c) (φ ▷ w)
  assoc : ∀ {x y z u v w} (a : ObjectWitness x u) (b : ObjectWitness y v) (c : ObjectWitness z w),
    compatible (α_ x y z).hom (tensor (tensor a b) c) (tensor a (tensor b c)) (α_ u v w).hom
  lu : ∀ {x u} (a : ObjectWitness x u), compatible (λ_ x).hom (tensor unit a) a (λ_ u).hom
  ru : ∀ {x u} (a : ObjectWitness x u), compatible (ρ_ x).hom (tensor a unit) a (ρ_ u).hom
  braid : ∀ {x y u v} (a : ObjectWitness x u) (b : ObjectWitness y v),
    compatible (β_ x y).hom (tensor a b) (tensor b a) (β_ u v).hom

end

namespace MonoidalCorrespondence
variable {C : Type*} {D : Type*} {C' : Type*} {D' : Type*}
    [Category* C] [Category* D] [Category* C'] [Category* D']
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory C'] [MonoidalCategory D']
    [BraidedCategory C] [BraidedCategory D] [BraidedCategory C'] [BraidedCategory D']

structure Patch (F : C ⥤ D) where
  one : 𝟙_ D ≅ F.obj (𝟙_ C)
  pair : ∀ x y, F.obj x ⊗ F.obj y ≅ F.obj (x ⊗ y)

abbrev Test (D : Type*) [Category* D] := ∀ {x y : D}, (x ⟶ y) → (x ⟶ y) → Prop

variable {F : C ⥤ D}

structure Coherent (P : Patch F) (ok : Test D) : Prop where
  left : ∀ {x y} (f : x ⟶ y) z, ok
    (F.map f ▷ F.obj z ≫ (P.pair y z).hom)
    ((P.pair x z).hom ≫ F.map (f ▷ z))
  right : ∀ x {y z} (g : y ⟶ z), ok
    (F.obj x ◁ F.map g ≫ (P.pair x z).hom)
    ((P.pair x y).hom ≫ F.map (x ◁ g))
  assoc : ∀ x y z, ok
    ((P.pair x y).hom ▷ F.obj z ≫ (P.pair (x ⊗ y) z).hom ≫ F.map (α_ x y z).hom)
    ((α_ (F.obj x) (F.obj y) (F.obj z)).hom ≫ F.obj x ◁ (P.pair y z).hom ≫
      (P.pair x (y ⊗ z)).hom)
  lu : ∀ x, ok
    (λ_ (F.obj x)).hom
    (P.one.hom ▷ F.obj x ≫ (P.pair (𝟙_ C) x).hom ≫ F.map (λ_ x).hom)
  ru : ∀ x, ok
    (ρ_ (F.obj x)).hom
    (F.obj x ◁ P.one.hom ≫ (P.pair x (𝟙_ C)).hom ≫ F.map (ρ_ x).hom)
  braid : ∀ x y, ok
    ((P.pair x y).hom ≫ F.map (β_ x y).hom)
    ((β_ (F.obj x) (F.obj y)).hom ≫ (P.pair y x).hom)

variable {P : Patch F}

theorem combine {a b c : Test D} (h : Coherent P a) (i : Coherent P b)
    (d : ∀ {x y} {f g : x ⟶ y}, a f g → b f g → c f g) : Coherent P c where
  left f z := d (h.left f z) (i.left f z)
  right x _ _ g := d (h.right x g) (i.right x g)
  assoc x y z := d (h.assoc x y z) (i.assoc x y z)
  lu x := d (h.lu x) (i.lu x)
  ru x := d (h.ru x) (i.ru x)
  braid x y := d (h.braid x y) (i.braid x y)

abbrev Patch.monoidal (P : Patch F) (h : Coherent P (fun f g => f = g)) : F.Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := P.one
    μIso := P.pair
    μIso_hom_natural_left := h.left
    μIso_hom_natural_right _ _ := h.right ..
    associativity := h.assoc
    left_unitality := h.lu
    right_unitality := h.ru
  }

abbrev Patch.braided (P : Patch F) (h : Coherent P (fun f g => f = g)) :
    F.Braided :=
  letI := P.monoidal h
  { braided := h.braid }

def compare (T : MonoidalCorrespondence D D') {x y : D} (f g : x ⟶ y) : Prop :=
  ∀ {u} (a : T.ObjectWitness x u), ∃ v, ∃ b : T.ObjectWitness y v, ∃ φ, T.compatible f a b φ ∧
    T.compatible g a b φ

open Functor.LaxMonoidal

structure Compatible (S : MonoidalCorrespondence C C') (T : MonoidalCorrespondence D D')
    (G : C' ⥤ D') [G.Braided]
    (P : Patch F) where
  cast : ∀ {x u}, S.ObjectWitness x u → T.ObjectWitness (F.obj x) (G.obj u)
  map : ∀ {x y u v} {a : S.ObjectWitness x u} {b : S.ObjectWitness y v} {f φ}, S.compatible f a b φ →
    T.compatible (F.map f) (cast a) (cast b) (G.map φ)
  one : T.compatible P.one.hom T.unit (cast S.unit) (ε G)
  pair : ∀ {x y u v} (a : S.ObjectWitness x u) (b : S.ObjectWitness y v),
    T.compatible (P.pair x y).hom (T.tensor (cast a) (cast b)) (cast (S.tensor a b)) (μ G u v)
  transport : ∀ {x y u} (f : x ⟶ y) (a : S.ObjectWitness x u),
    ∃ v, ∃ b : S.ObjectWitness y v, ∃ φ, S.compatible f a b φ
  ind : ∀ {x} (p : ∀ {u}, T.ObjectWitness (F.obj x) u → Prop),
    (∀ {u} (a : S.ObjectWitness x u), p (cast a)) → ∀ {u} a, @p u a
  unit : ∀ (p : ∀ {u}, T.ObjectWitness (𝟙_ D) u → Prop), p T.unit → ∀ {u} a, @p u a
  tensor : ∀ {x y} (p : ∀ {u}, T.ObjectWitness (x ⊗ y) u → Prop),
    (∀ {u v} (a : T.ObjectWitness x u) (b : T.ObjectWitness y v), p (T.tensor a b)) → ∀ {u} a, @p u a

variable {S : MonoidalCorrespondence C C'} {T : MonoidalCorrespondence D D'} {G : C' ⥤ D'}
  [G.Braided]

private lemma witness {x y u v} {f g : x ⟶ y} {a : T.ObjectWitness x u} {b : T.ObjectWitness y v}
    {φ ψ} (s : T.compatible f a b φ) (t : T.compatible g a b ψ) (e : φ = ψ) :
    ∃ w, ∃ c : T.ObjectWitness y w, ∃ τ, T.compatible f a c τ ∧ T.compatible g a c τ := by
  subst ψ; exact ⟨_, _, _, s, t⟩

theorem Compatible.coherent (c : Compatible S T G P) : Coherent P T.compare where
  left f z := by
    intro _ a
    induction a using c.tensor with | _ a b =>
    induction a using c.ind with | _ a =>
    induction b using c.ind with | _ b =>
    obtain ⟨_, a', φ, t⟩ := c.transport f a
    exact witness
      (T.comp (T.right _ (c.map t)) (c.pair a' b))
      (T.comp (c.pair a b) (c.map (S.right _ t)))
      (μ_natural_left G φ _)
  right x _ _ g := by
    intro _ a
    induction a using c.tensor with | _ a b =>
    induction a using c.ind with | _ a =>
    induction b using c.ind with | _ b =>
    obtain ⟨_, b', ψ, t⟩ := c.transport g b
    exact witness
      (T.comp (T.left _ (c.map t)) (c.pair a b'))
      (T.comp (c.pair a b) (c.map (S.left _ t)))
      (μ_natural_right G _ ψ)
  assoc x y z := by
    intro _ a
    induction a using c.tensor with | _ a d =>
    induction a using c.tensor with | _ a b =>
    induction a using c.ind with | _ a =>
    induction b using c.ind with | _ b =>
    induction d using c.ind with | _ d =>
    exact witness
      (T.comp (T.right _ (c.pair a b)) (T.comp (c.pair _ d) (c.map (S.assoc a b d))))
      (T.comp (T.assoc _ _ _) (T.comp (T.left _ (c.pair b d)) (c.pair a _)))
      (associativity G _ _ _)

  lu x := by
    intro _ a
    induction a using c.tensor with | _ e a =>
    induction a using c.ind with | _ a =>
    induction e using c.unit
    exact witness
      (T.lu _)
      (T.comp (T.right _ c.one) (T.comp (c.pair _ a) (c.map (S.lu a))))
      (left_unitality G _)
  ru x := by
    intro _ a
    induction a using c.tensor with | _ a e =>
    induction a using c.ind with | _ a =>
    induction e using c.unit
    exact witness
      (T.ru _)
      (T.comp (T.left _ c.one) (T.comp (c.pair a _) (c.map (S.ru a))))
      (right_unitality G _)
  braid x y := by
    intro _ a
    induction a using c.tensor with | _ a b =>
    induction a using c.ind with | _ a =>
    induction b using c.ind with | _ b =>
    exact witness
      (T.comp (c.pair a b) (c.map (S.braid a b)))
      (T.comp (T.braid _ _) (c.pair b a))
      (Functor.LaxBraided.braided (F := G) _ _)

inductive Same {α : Type*} (x : α) : α → Type
  | here : Same x x

noncomputable def ident (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] :
    MonoidalCorrespondence C C where
  ObjectWitness := Same
  compatible f _ _ g := HEq f g
  unit := .here
  tensor a b := by cases a; cases b; exact .here
  comp := by
    intro _ _ _ _ _ _ a b c f g φ ψ r s
    cases a; cases b; cases c; cases r; cases s; rfl
  left := by
    intro _ _ _ _ _ _ b c a g ψ r
    cases a; cases b; cases c; cases r; rfl
  right := by
    intro _ _ _ _ _ _ a b c f φ r
    cases a; cases b; cases c; cases r; rfl
  assoc a b c := by cases a; cases b; cases c; rfl
  lu a := by cases a; rfl
  ru a := by cases a; rfl
  braid a b := by cases a; cases b; rfl

end MonoidalCorrespondence

end

end OAI.CategoryTheory.DG
