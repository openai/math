module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Display

/-!
# Displays of sheaves

Given maps from A on X to a family Bᵢ over fᵢ:Yᵢ→X of fixed
degree k, we say they **display** A if on each x they identify Aₓ
with the product of stalks of Bᵢ at all points over x.

In practice, used with a finite family of closed embeddings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Sheaf
open Filter
open scoped Topology
section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {f : CMap Y X} {A : Sheaf X} {B : Sheaf Y} {x : X} {y : Y} {i j k : ℤ}

/-- Evaluating a map at a point y above x, already transported on the source. -/
def Map.above (u : A.Map f B k) (y) (e : f y = x) :
    (A.stalk x).Hom (B.stalk y) k :=
  (u y).composeRight (A.move e.symm)

@[simp] theorem Map.above_rfl (u : A.Map f B k) (y) :
    u.above y (x := no_index (f y)) rfl = u y :=
  DG.Hom.ext fun _ => rfl

theorem Map.above_apply (u : A.Map f B k) (y) (e : f y = x) (s : ∀ x, A.stalk x) :
    u.above y e (s x) = u y (s (f y)) := by
  subst x; rfl

theorem Map.Semilinear.above {R S : Type} [CommRing R] [CommRing S]
    [∀ x, Module R (A.stalk x)] [∀ y, Module S (B.stalk y)]
    {u : A.Map f B k} {σ : R →+* S}
    (h : u.Semilinear σ) (y) (e : f y = x) :
    (u.above y e).Semilinear σ := by
  subst x; rw [above_rfl]; exact h y

end

variable {X : Type} [TopologicalSpace X] {I : Type} {Y : I → Type}
  [∀ i, TopologicalSpace (Y i)] {f : ∀ i, CMap (Y i) X} {x : X}
  {A A' : Sheaf X} {B B' : ∀ i, Sheaf (Y i)}
  {k l n : ℤ}

/-- Points above x, for a family of maps to X. -/
abbrev InReach (f : ∀ i, CMap (Y i) X) (x : X) :=
  Σ i, { y : Y i // f i y = x }

namespace InReach

abbrev i (w : InReach f x) : I := w.1
abbrev y (w : InReach f x) : Y w.i := w.2.1
theorem eq (w : InReach f x) : f w.i w.y = x := w.2.2

theorem inj (h : ∀ i, Function.Injective (f i)) :
    Function.Injective (i : InReach f x → I) := by
  rintro ⟨i, y, ey⟩ ⟨j, z, ez⟩ e
  change i = j at e
  subst j
  have := h i (ey.trans ez.symm)
  subst z; rfl

theorem ne (h : ∀ i, Function.Injective (f i)) {w w' : InReach f x}
    (e : w ≠ w') : w.i ≠ w'.i :=
  (inj h).ne e

theorem finite [Finite I] (h : ∀ i, Function.Injective (f i)) :
    Finite (InReach f x) :=
  Finite.of_injective _ (inj h)

end InReach

/-- Map of a family at w above x. -/
def see (u : ∀ i, A.Map (f i) (B i) k) (w : InReach f x) :
    (A.stalk x).Hom ((B w.i).stalk w.y) k :=
  (u w.i).above w.y w.eq

@[simp] theorem see_rfl (u : ∀ i, A.Map (f i) (B i) k) (i y) :
    see u (x := no_index (f i y)) ⟨i, y, rfl⟩ = u i y :=
  Map.above_rfl ..

theorem see_apply (u : ∀ i, A.Map (f i) (B i) k) (w : InReach f x)
    (s : ∀ x, A.stalk x) :
    see u w (s x) = u w.i w.y (s (f w.i w.y)) :=
  Map.above_apply ..

/-- A family displays the source if it identifies each stalk with the
product, up to shift, of the stalks of the targets above the given point. -/
def Display (u : ∀ i, A.Map (f i) (B i) k) : Prop :=
  ∀ x, DG.Display (fun w : InReach f x => see u w)

/-- Weaker, only requiring identification on stalk cohomology. -/
def DisplayQI (u : ∀ i, A.Map (f i) (B i) k) : Prop :=
  ∀ x, DG.Display (fun w : InReach f x => (see u w).H)

variable {u : ∀ i, A.Map (f i) (B i) k}

theorem Display.stalk (h : Display u) (x) :
    DG.Display (fun w : InReach f x => see u w) := h x

theorem DisplayQI.stalk (h : DisplayQI u) (x) :
    DG.Display (fun w : InReach f x => (see u w).H) := h x

theorem Display.qi (h : Display u) : DisplayQI u :=
  fun x => (h x).H

theorem see_semilinear {R S : Type} [CommRing R] [CommRing S]
    [∀ x, Module R (A.stalk x)] [∀ i y, Module S ((B i).stalk y)]
    {σ : R →+* S}
    (h : ∀ i, (u i).Semilinear σ) (w : InReach f x) :
    (see u w).Semilinear σ :=
  (h _).above _ w.eq

theorem see_congr {m} {v : ∀ i, A'.Map (f i) (B' i) l}
    {p : A.Hom A' n} {q : ∀ i, (B i).Hom (B' i) m}
    (e : ∀ i y a, q i y (u i y a) = v i y (p (f i y) a))
    (w : InReach f x) (a) : q w.i w.y (see u w a) = see v w (p x a) := by
  rcases w with ⟨i, y, hy⟩
  subst x
  exact e i y a

theorem Display.change {m} {v : ∀ i, A'.Map (f i) (B' i) l}
    (h : Display u) (p : A.Hom A' n) (q : ∀ i, (B i).Hom (B' i) m)
    (hp : p.Bijective) (hq : ∀ i, (q i).Bijective)
    (e : ∀ i y a, q i y (u i y a) = v i y (p (f i y) a)) :
    Display v :=
  fun x => (h x).change (p x) (fun w => q w.i w.y)
    (hp x) (fun _ => hq _ _) (see_congr e)

theorem DisplayQI.change {m} {v : ∀ i, A'.Map (f i) (B' i) l}
    (h : DisplayQI u) (p : A.Hom A' n) (q : ∀ i, (B i).Hom (B' i) m)
    (hp : ∀ x, (p x).QI) (hq : ∀ i y, (q i y).QI)
    (e : ∀ i y a, q i y (u i y a) = v i y (p (f i y) a)) :
    DisplayQI v :=
  fun x => (h x).change (p x).H (fun w => (q w.i w.y).H)
    (hp x) (fun _ => hq _ _) (fun w => DG.Hom.H_comm (see_congr e w))

theorem DisplayQI.post {v : ∀ i, A.Map (f i) (B' i) l}
    (h : DisplayQI u) (q : ∀ i, (B i).Hom (B' i) n)
    (hq : ∀ i y, (q i y).QI)
    (e : ∀ i y a, q i y (u i y a) = v i y a) :
    DisplayQI v :=
  h.change A.id q (fun _ => DG.Hom.qi_id _) hq e

theorem DisplayQI.pre_iff {v : ∀ i, A'.Map (f i) (B i) l}
    (h : DisplayQI u) (p : A'.Hom A n)
    (e : ∀ i y a, u i y (p (f i y) a) = v i y a) :
    DisplayQI v ↔ ∀ x, (p x).QI := by
  refine forall_congr' fun x => (h x).pre_iff (p x).H ?_
  rintro ⟨i, y, hy⟩ a
  subst x
  obtain ⟨b, cb, rfl⟩ := DG.exists_cl _ a
  simp [e]

section Single
variable {Z : Type} [TopologicalSpace Z] {g : CMap Z X} {C : Sheaf Z}

private theorem display_above (q : A.Map g C)
    (ig : Function.Injective g) (bq : q.Bijective)
    (support : ∀ x, x ∉ Set.range g → ∀ a : A.stalk x, a = 0) (x) :
    DG.Display (fun z : { z // g z = x } => q.above z.1 z.2) := by
  by_cases h : x ∈ Set.range g
  · have : Subsingleton { z // g z = x } :=
      ⟨fun z z' => Subtype.ext (ig (z.2.trans z'.2.symm))⟩
    obtain ⟨z, rfl⟩ := h
    exact DG.Display.of_subsingleton ⟨z, rfl⟩ (bq z)
  · have : IsEmpty { z // g z = x } :=
      ⟨fun z => h ⟨z.1, z.2⟩⟩
    exact DG.Display.of_empty (support x h)
end Single

/-- A finite product of sheaves displays a family if each factor
identifies with its target on the support and is zero off it. -/
theorem pi.display [Finite I] {P : I → Sheaf X} (q : ∀ i, (P i).Map (f i) (B i))
    (hf : ∀ i, Function.Injective (f i)) (hq : ∀ i, (q i).Bijective)
    (support : ∀ i x, x ∉ Set.range (f i) → ∀ a : (P i).stalk x, a = 0) :
    Display (fun i => (q i).comp (pi.eval P i)) := by
  intro x
  refine (DG.Display.refine (fun i => pi.eval P i x)
    (fun i y => (q i).above y.1 y.2)
    (fun i => display_above _ (hf i) (hq i) (support i) x) ?_).mpr Function.bijective_id
  rintro i ⟨y, hy⟩ a
  subst x; rfl

end Sheaf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
