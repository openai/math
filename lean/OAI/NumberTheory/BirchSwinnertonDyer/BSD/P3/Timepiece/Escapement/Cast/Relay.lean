module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Cast.Show

/-!
# Intertwining at sequence level
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

namespace Cast

open Category Preadditive Ramp

universe v u v' u'

/-- Additive functor on families (will also specialize to ordinary single values). -/
structure Relay (N : Type) (C : Type u) [Category.{v} C] [Preadditive C]
    (D : Type u') [Category.{v'} D] [Preadditive D] where
  obj : (N → C) → D
  map : ∀ {X Y : N → C}, (∀ n, X n ⟶ Y n) → (obj X ⟶ obj Y)
  add : ∀ {X Y : N → C} (f g : ∀ n, X n ⟶ Y n), map (f + g) = map f + map g
  id : ∀ X : N → C, map (fun n ↦ 𝟙 (X n)) = 𝟙 _
  comp : ∀ {X Y Z : N → C} (f : ∀ n, X n ⟶ Y n) (g : ∀ n, Y n ⟶ Z n),
    map (fun n ↦ f n ≫ g n) = map f ≫ map g

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable {N : Type}

namespace Relay

variable (R : Relay N C D) {X Y Z : N → C}

def single (C : Type u) [Category.{v} C] [Preadditive C] : Relay Unit C C where
  obj X := X ()
  map f := f ()
  add _ _ := rfl
  id _ := rfl
  comp _ _ := rfl

theorem sub (f g : ∀ n, X n ⟶ Y n) : R.map (f - g) = R.map f - R.map g := by
  rw [eq_sub_iff_add_eq, ← R.add, sub_add_cancel]

theorem zero : R.map (X := X) (Y := Y) 0 = 0 := by
  simpa using R.sub (X := X) (Y := Y) 0 0

theorem hits (f : ∀ n, X n ⟶ Z n) (g : ∀ n, Y n ⟶ Z n)
    (h : ∀ n, Hits (f n) (g n)) : Hits (R.map f) (R.map g) := by
  choose p q h using h
  refine ⟨R.map p, R.map q, ?_⟩
  rw [← R.comp, ← R.comp, ← R.add, ← R.id]
  exact congrArg R.map (funext h)

def troupe (F : N → Player C) : Troupe C D where
  obj u := R.obj (fun n ↦ (F n).obj u)
  map f := R.map (fun n ↦ (F n).play f)
  zero := R.zero
  sub _ _ := R.sub _ _
  comp _ _ := R.comp _ _
  hits _ _ h := R.hits _ _ (fun n ↦ h (F n))

variable {I : Type} {W V : N → C}

structure Mix (F : ∀ n, Show (W n) I) (G : ∀ n, Show (V n) I)
    (θ : R.obj W ⟶ R.obj V) where
  atCube x : R.obj (fun n ↦ (F n).obj x) ⟶ R.obj (fun n ↦ (G n).obj x)
  natural : ∀ {x y} (f : x ≤ y),
    R.map (fun n ↦ (F n).arr f) ≫ atCube y =
      atCube x ≫ R.map (fun n ↦ (G n).arr f)
  home : R.map (fun n ↦ (F n).iso.hom) ≫ atCube (lull I) =
    θ ≫ R.map (fun n ↦ (G n).iso.hom)

namespace Mix

variable {R} {F : ∀ n, Show (W n) I} {G : ∀ n, Show (V n) I} {θ : R.obj W ⟶ R.obj V}
variable (U : R.Mix F G θ)

theorem back :
    R.map (fun n ↦ (F n).iso.inv) ≫ θ =
      U.atCube (lull I) ≫ R.map (fun n ↦ (G n).iso.inv) := by
  calc
    _ = R.map (fun n ↦ (F n).iso.inv) ≫ θ ≫ R.map (fun n ↦ (G n).iso.hom)
        ≫ R.map (fun n ↦ (G n).iso.inv) := by
          rw [← R.comp]
          simp [R.id]
    _ = _ := by
      rw [← assoc θ, ← U.home, assoc, ← assoc, ← R.comp]
      simp [R.id]

variable [Fintype I]

theorem fire {x y : I → Act} (f : Dance C x y) :
    R.map (fun n ↦ (F n).fire f) ≫ U.atCube y =
      U.atCube x ≫ R.map (fun n ↦ (G n).fire f) := by
  induction f using dance_induction with
  | walk h =>
      simp only [Stage.fire_walk]
      exact U.natural h
  | solo v i a =>
      simp only [Stage.fire_solo]
      exact Troupe.nat (R.troupe fun n ↦ (F n).line v i)
        (R.troupe fun n ↦ (G n).line v i) (fun t ↦ U.atCube (put v i t))
        (fun h ↦ U.natural (put_le i le_rfl h)) a
  | comp f g hf hg =>
      simp only [← Stage.fire_comp]
      rw [R.comp, R.comp, assoc, hg, ← assoc, hf, assoc]

theorem read (s : I → Seg) (j : I → ℤ) :
    R.map (fun n ↦ (F n).read s j) ≫ θ =
      U.atCube (screen s) ≫ R.map (fun n ↦ (G n).read s j) := by
  unfold Show.read
  rw [R.comp, assoc, U.back, ← assoc, U.fire, assoc, ← R.comp]

theorem send (s : I → Seg) (j : I → ℤ) :
    R.map (fun n ↦ (F n).send s j) ≫ U.atCube (screen s) =
      θ ≫ R.map (fun n ↦ (G n).send s j) := by
  unfold Show.send
  rw [R.comp, assoc, U.fire, ← assoc, U.home, assoc, ← R.comp]

theorem pane (s : I → Seg) (i : I) (a b : ℝ) :
    R.map (fun n ↦ (F n).pane s i a b) ≫ U.atCube (screen s) =
      U.atCube (screen s) ≫ R.map (fun n ↦ (G n).pane s i a b) :=
  U.fire _

include U in
theorem run (f : Dance C (lull I) (lull I)) :
    R.map (fun n ↦ (F n).run f) ≫ θ =
      θ ≫ R.map (fun n ↦ (G n).run f) := by
  unfold Show.run
  rw [R.comp, R.comp, assoc, assoc, U.back,
    ← assoc _ (U.atCube _), U.fire, assoc, ← assoc, U.home, assoc, ← R.comp, ← R.comp]

include U in
theorem play (i : I) (f : End (mark C passive)) :
    R.map (fun n ↦ (F n).play i f) ≫ θ = θ ≫ R.map (fun n ↦ (G n).play i f) :=
  U.run (spin _ i f)

end Mix
end Relay
end Cast

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
