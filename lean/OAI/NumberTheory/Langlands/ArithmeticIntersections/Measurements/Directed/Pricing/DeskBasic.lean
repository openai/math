module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Agent
public import OAI.NumberTheory.Langlands.Shape.Row

/-!
# Desks (arrangements of ordinary agents)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {I X Y : Type} {L K : Label I}

structure Desk (X : Type) (L : Label I) where
  shape : Shape
  site : shape.pos → X
  see : shape.pos → Info L

namespace Desk

abbrev pos (D : Desk X L) := D.shape.pos

abbrev one : Desk X L :=
  ⟨.one,Empty.elim,Empty.elim⟩

abbrev leaf (x : X) (p : Info L) : Desk X L :=
  ⟨.leaf,fun _ => x,fun _ => p⟩

abbrev pair (D E : Desk X L) : Desk X L :=
  ⟨D.shape.pair E.shape, Sum.rec (motive := fun _ => X) D.site E.site,
    Sum.rec (motive := fun _ => Info L) D.see E.see⟩

theorem induction {motive : Desk X L → Prop}
    (one : motive one)
    (leaf : ∀ x p, motive (leaf x p))
    (pair : ∀ D E, motive D → motive E → motive (pair D E))
    (D : Desk X L) : motive D := by
  obtain ⟨s,x,p⟩ := D
  induction s with
  | one =>
    have e : x = Empty.elim := funext fun i => by cases i
    have f : p = Empty.elim := funext fun i => by cases i
    subst x p; exact one
  | leaf => exact leaf (x ()) (p ())
  | pair s t ih ik =>
    let D : Desk X L := ⟨s, fun i => x (.inl i), fun i => p (.inl i)⟩
    let E : Desk X L := ⟨t, fun i => x (.inr i), fun i => p (.inr i)⟩
    have e : mk _ x p = D.pair E := by
      exact congrArg₂ (mk _) (funext fun i => by cases i <;> rfl)
        (funext fun i => by cases i <;> rfl)
    rw [e]
    exact pair D E (ih ..) (ik ..)

variable (D : Desk X L)

abbrev pull (f : K.Arr L) : Desk X K :=
  ⟨D.shape,D.site, fun j => (D.see j).pull f⟩

abbrev place (f : X → Y) : Desk Y L :=
  ⟨D.shape,f ∘ D.site,D.see⟩

/-- Combined ticket information at a site. -/
abbrev hear (x : X) : Info L := fun i =>
  ⟨fun l m => ∀ j, D.site j = x → (D.see j i).r l m,
   fun _ j _ => (D.see j i).refl _,
   fun h j e => (D.see j i).symm (h j e),
   fun h g j e => (D.see j i).trans (h j e) (g j e)⟩

theorem hear_iff {x i l m} :
    (D.hear x i).r l m ↔ ∀ j, D.site j = x → (D.see j i).r l m := Iff.rfl

theorem hear_le (j : D.pos) : D.hear (D.site j) ≤ D.see j :=
  fun _ _ _ h => h j rfl

theorem hear_pull (f : K.Arr L) (x) : (D.pull f).hear x = (D.hear x).pull f := rfl

theorem hear_place (f : X → Y) {y i l m} :
    ((D.place f).hear y i).r l m ↔ ∀ x, f x = y → (D.hear x i).r l m :=
  ⟨fun h _ e j hj => h j ((congrArg f hj).trans e),
   fun h j hj => h _ hj j rfl⟩

theorem hear_one (x : X) : one.hear x = (⊤ : Info L) :=
  top_unique fun _ _ _ _ j => by cases j

theorem hear_leaf_iff {x y : X} {p : Info L} {i l m} :
    ((leaf x p).hear y i).r l m ↔ (x = y → (p i).r l m) :=
  ⟨fun h => h (), fun h _ => h⟩

theorem hear_leaf (x : X) (p : Info L) : (leaf x p).hear x = p :=
  le_antisymm (hear_le _ ()) (fun _ _ _ h _ _ => h)

theorem hear_leaf_ne {x y : X} (h : x ≠ y) (p : Info L) :
    (leaf x p).hear y = ⊤ :=
  top_unique fun _ _ _ _ _ e => (h e).elim

theorem hear_pair (E : Desk X L) (x) :
    (D.pair E).hear x = D.hear x ⊓ E.hear x := by
  apply le_antisymm
  · exact fun _ _ _ h => ⟨fun j => h (.inl j),fun j => h (.inr j)⟩
  · rintro _ _ _ ⟨a,b⟩ (j|j)
    · exact a j
    · exact b j

/-! ## A fixed layout on a finite set -/

abbrev spanShape (U : Finset X) := Shape.row (Fintype.card U)
def spanIndex (U : Finset X) : (spanShape U).pos ≃ U :=
  (Shape.rowEquiv _).trans (Fintype.equivFin _).symm
abbrev seat (U : Finset X) (j : (spanShape U).pos) : X :=
  spanIndex U j

theorem seat_mem (U : Finset X) (j) : seat U j ∈ U := (spanIndex U j).property

theorem seat_surj {U : Finset X} {x} (h : x ∈ U) : ∃ j, seat U j = x := by
  obtain ⟨j,hj⟩ := (spanIndex U).surjective ⟨x,h⟩
  exact ⟨j,congrArg Subtype.val hj⟩

abbrev span (U : Finset X) (p : X → Info L) : Desk X L :=
  ⟨spanShape U,seat U,p ∘ seat U⟩

theorem hear_span_iff {U : Finset X} {p : X → Info L} {x i l m} :
    ((span U p).hear x i).r l m ↔ (x ∈ U → (p x i).r l m) := by
  constructor
  · intro h hx
    obtain ⟨_,rfl⟩ := seat_surj hx
    exact h _ rfl
  · rintro h j rfl
    exact h (seat_mem ..)

theorem hear_span {U : Finset X} {p : X → Info L}
    (hp : ∀ x, x ∉ U → p x = ⊤) : (span U p).hear = p := by
  apply le_antisymm
  · intro x
    by_cases hx : x ∈ U
    · exact fun _ _ _ h => hear_span_iff.mp h hx
    · rw [hp x hx]
      exact le_top
  · exact fun _ _ _ _ h => hear_span_iff.mpr fun _ => h

/-! ## Desk player -/

end Desk

variable {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
variable {w : World I C H}

namespace Player

abbrev fold (s : Shape) (p : s.pos → Player w L) : Player w L :=
  s.fold 1 (· * ·) p

theorem fold_pull (s : Shape) (p : s.pos → Player w L) (f : K.Arr L) :
    (fold s p).pull f = fold s (fun j => (p j).pull f) := by
  induction s with
  | one => exact pull_one _
  | leaf => rfl
  | pair s t a b =>
    change (fold _ _ * fold _ _).pull f = _
    rw [pull_mul, a, b]

theorem Sim.fold (s : Shape) {p q : s.pos → Player w L} (h : ∀ j, (p j).Sim (q j)) :
    (fold s p).Sim (fold s q) := by
  induction s with
  | one => exact .refl _
  | leaf => exact h ()
  | pair s t a b =>
    exact (a (fun j => h (.inl j))).mul (b fun j => h (.inr j))

theorem Ahead.fold (s : Shape) {p q : s.pos → Player w L} (h : ∀ j, (p j).Ahead (q j)) :
    (fold s p).Ahead (fold s q) := by
  induction s with
  | one => exact .refl _
  | leaf => exact h ()
  | pair s t a b =>
    exact (a (fun j => h (.inl j))).mul (b fun j => h (.inr j))

end Player

namespace Desk

variable (w) (D E : Desk (H × ℝ) L)

abbrev play : Player w L :=
  Player.fold D.shape fun j => agent w (D.site j) (D.see j)

theorem play_one : (one : Desk _ L).play w = 1 := rfl

theorem play_leaf (x) (p : Info L) : (leaf x p).play w = agent w x p := rfl

theorem play_pair : (D.pair E).play w = D.play w * E.play w := rfl

theorem play_pull (f : K.Arr L) : (D.play w).pull f = (D.pull f).play w := by
  rw [play,Player.fold_pull]
  exact congrArg (Player.fold D.shape) (funext fun _ => agent_pull ..)

theorem pad : (1 : Player w L).Sim (D.play w) := by
  induction D using Desk.induction with
  | one => exact .refl _
  | leaf => exact agent_one ..
  | pair _ _ a b => exact (Player.Sim.pad _).trans (a.mul b)

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
