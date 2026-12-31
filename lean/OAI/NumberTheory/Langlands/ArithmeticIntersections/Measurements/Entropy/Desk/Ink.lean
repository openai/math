module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.View
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Basic

/-!
# Writing additions on a stage

A stage will be an open K recipe. Slots from m onward are reserved for the
ordered tail, and earlier slots accommodate the inputs. This file
describes certificates to write proposed additions using the tail.
Tail length stays flexible right until the step is closed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Desk

variable {lens : Unit} [Observer lens]

open Thin Filter _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal NumberField Multiset
open Real (log)
open scoped Topology

set_option autoImplicit false

/-- Tail of length n+1, occupying slots m through m+n. -/
def slot (m : ℕ) {n : ℕ} (i : Fin (n+1)) := m + i.val

def TailClock (m : ℕ) (d : Clock) :=
  ∀ᶠ n : ℕ in atTop, ∃ t : Dial (Fin (n+1)), Dial.clock (slot m) t = d

namespace TailClock

variable {m j : ℕ} {d e : Clock}

lemma zero : TailClock m 0 :=
  Eventually.of_forall fun _ => ⟨0,rfl⟩

lemma add (h : TailClock m d) (k : TailClock m e) : TailClock m (d+e) := by
  filter_upwards [h,k]
  rintro n ⟨x,rfl⟩ ⟨y,rfl⟩
  exact ⟨x+y,rfl⟩

lemma sub (h : TailClock m d) (k : TailClock m e) : TailClock m (d-e) := by
  filter_upwards [h,k]
  rintro n ⟨x,rfl⟩ ⟨y,rfl⟩
  exact ⟨x-y,rfl⟩

lemma smul (h : TailClock m d) (r : ℝ) : TailClock m (r • d) := by
  filter_upwards [h]
  rintro n ⟨x,rfl⟩
  exact ⟨r • x,rfl⟩

lemma exists_slot (hj : m ≤ j) :
    ∀ᶠ n in atTop, ∃ i : Fin (n+1), slot m i = j := by
  filter_upwards [eventually_ge_atTop j] with n hn
  exact ⟨⟨j-m,by omega⟩,Nat.add_sub_of_le hj⟩

lemma tick (hj : m ≤ j) : TailClock m (Clock.tick j) := by
  filter_upwards [exists_slot hj]
  rintro n ⟨i,rfl⟩
  exact ⟨Dial.tick i,rfl⟩

lemma next {b : Post} (h : TailClock m b.clock) (hj : m ≤ j) :
    TailClock m (b.next j).clock :=
  h.add ((tick hj).smul _)

end TailClock

variable [VerticalSystem] {V : Venue} {L M : Type} [Finite L] [Finite M]

/-- Addition with a cap bound, reading only the specified code. -/
def Ink (m : ℕ) (x : Code L) (s : Raster V L) (C : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ q : Quiver V (Fin (n+1)) L, q.Reads x ∧ q.cost ≤ C ∧
    ∀ σ, q.board (σ ∘ slot m) = s σ

namespace Ink
variable {m : ℕ} {x : Code L} {s t : Raster V L} {C D : ℝ}

lemma bot : Ink m x (⊥ : Raster V L) 0 :=
  Eventually.of_forall fun _ => ⟨0,fun _ h => ((notMem_zero _) h).elim,le_rfl,fun _ => rfl⟩

lemma reads (h : Ink m x s C) {y} (le : x ≤ y) : Ink m y s C := by
  filter_upwards [h]
  rintro _ ⟨q,g,k,e⟩
  exact ⟨q,fun _ z => (g _ z).trans le,k,e⟩

lemma cost (h : Ink m x s C) (le : C ≤ D) : Ink m x s D := by
  filter_upwards [h]
  rintro _ ⟨q,g,k,e⟩
  exact ⟨q,g,k.trans le,e⟩

lemma sup (h : Ink m x s C) (k : Ink m x t D) :
    Ink m x (s ⊔ t) (C+D) := by
  filter_upwards [h,k]
  rintro _ ⟨a,u,b,e⟩ ⟨d,v,f,g⟩
  refine ⟨a+d,fun _ z => (mem_add.mp z).elim (u _) (v _),
    by rw [Quiver.cost_add]; exact add_le_add b f,?_⟩
  simp [e,g]

lemma pull (h : Ink m x s C) (f : M → L) :
    Ink m (x.pull f) (s.pull f) C := by
  filter_upwards [h]
  rintro _ ⟨q,g,k,e⟩
  refine ⟨_,g.send id f 0,by simpa,?_⟩
  simp [Quiver.board_send,e,Raster.pull]

lemma rod (h : ∀ᶠ n in atTop, ∃ r : Rod V (Fin (n+1)) L,
    r.code ≤ x ∧ r.cost ≤ C ∧ ∀ σ, r.board (σ ∘ slot m) = s σ) :
    Ink m x s C := by
  filter_upwards [h]
  rintro _ ⟨r,g,k,e⟩
  exact ⟨{r},by simpa [Quiver.Reads], by simpa, by simp [e]⟩

lemma post {d y} (h : TailClock m d) (le : y ≤ x) :
    Ink m x (fun σ => axis (V := V) y (d.read σ)) 0 := by
  apply rod
  filter_upwards [h]
  rintro _ ⟨t,rfl⟩
  exact ⟨Rod.post t y,le,le_rfl,fun _ => Rod.board_post ..⟩

end Ink

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
