module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deck
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenRange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful

/-!
# Relational presentation of Decks
-/

@[expose] public section

noncomputable section

open Set Function Filter Cardinal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeckBridge
open scoped Ac

variable {R S : Arith}

structure Witness (R : Arith) where
  P : R.G
  A : R.Bundle
  Y : R.G
  i : Mor Y A.gen
  p : Mor Y P
  hi : i.Monic
  hp : p.Epic

namespace Witness

variable (w : Witness R)

def frame : CardFrame w.P :=
  .span w.A.obj (w.i ≫ₐ w.A.iso.inv) w.p (w.hi.seq w.A.iso.inv_monic) w.hp

def push (m : Map R S) : Witness S :=
  ⟨m.g w.P, m.bundle w.A, m.g w.Y, m.g.map w.i, m.g.map w.p,
    m.exactG.map_monic w.hi, m.exactG.map_epic w.hp⟩

theorem frame_push (m : Map R S) : m.card w.frame = (w.push m).frame := by
  unfold frame
  rw [m.card_span]
  simp [push, AddMap.bundle]

theorem presenting (a : Deck R) (P : R.G) : ∃ w : Witness R, w.P = P ∧ w.frame = a w.P := by
  let c := a P
  refine ⟨⟨P, ⟨c.X, _, .refl _, inferInstance⟩, _, _, _, c.sq.hi.incl_monic,
    c.sq.proj_epic⟩, rfl, ?_⟩
  simpa [frame] using c.span_proj

def code : Fin 5 → R.Token :=
  ![.obj .g w.P, w.A.token, .obj .g w.Y, .arr .g w.i, .arr .g w.p]

theorem code_push (m : Map R S) : (w.push m).code = m.token ∘ w.code := by
  funext j; fin_cases j <;> rfl

theorem code_injective : Injective (code (R := R)) := by
  rintro ⟨_, A, _, _, _, _, _⟩ ⟨_, B, _, _, _, _, _⟩ e
  cases congrFun e 0
  cases Bundle.token_injective (congrFun e 1 : A.token = B.token)
  cases congrFun e 2
  cases congrFun e 3
  cases congrFun e 4
  rfl

theorem lift (m : Map R S) (j : Injective m.token) (v : Witness S)
    (h : ∀ i, v.code i ∈ range m.token) : ∃ w : Witness R, w.push m = v := by
  obtain ⟨P, A, Y, i, p, hi, hp⟩ := v
  obtain ⟨P, rfl⟩ := (m.obj_mem_range_iff .g P).mp (h 0)
  obtain ⟨A, rfl⟩ := (m.bundle_mem_range_iff A).mpr (h 1)
  obtain ⟨Y, rfl⟩ := (m.obj_mem_range_iff .g Y).mp (h 2)
  obtain ⟨i, rfl⟩ := (m.arr_mem_range_iff j .g (Y := A.gen) i).mp (h 3)
  obtain ⟨p, rfl⟩ := (m.arr_mem_range_iff j .g p).mp (h 4)
  exact ⟨⟨P, A, Y, i, p, m.faithfulG.of_map_monic hi, m.faithfulG.of_map_epic hp⟩, rfl⟩

end Witness

/-- Atomic predicate: these five tokens present the chosen frame on the first. -/
def Displays (a : Deck R) (x : Fin 5 → R.Token) : Prop :=
  ∃ w : Witness R, w.frame = a w.P ∧ w.code = x

variable (m : Map R S) {a : Deck R} {b : Deck S}

theorem displays_decked :
    (∀ x, Displays a x → Displays b (m.token ∘ x)) ↔ m.Decked a b := by
  constructor
  · intro h P
    obtain ⟨w, rfl, e⟩ := Witness.presenting a P
    obtain ⟨v, ev, eq⟩ := h _ ⟨w, e, rfl⟩
    cases Witness.code_injective ((w.code_push m).trans eq.symm)
    rw [← e, w.frame_push]
    exact ev
  · rintro d x ⟨w, e, rfl⟩
    refine ⟨w.push m, ?_, w.code_push m⟩
    exact (w.frame_push m).symm.trans (e.symm ▸ d w.P)

theorem displays_reflect (d : m.Decked a b) (j : Injective m.token)
    {x} (h : Displays b (m.token ∘ x)) : Displays a x := by
  obtain ⟨v, e, eq⟩ := h
  obtain ⟨w, rfl⟩ := Witness.lift m j v <| by rw [eq]; exact fun i => mem_range_self _
  rw [Witness.code_push] at eq
  refine ⟨w, m.card_injective (m.obj_inj j .c) ?_, funext fun i => j (congrFun eq i)⟩
  rw [d, w.frame_push]
  exact e

def Rich (b : Deck S) (X : Set S.Token) : Prop :=
  ∀ P, .obj .g P ∈ X → ∃ w : Witness S, w.P = P ∧ w.frame = b w.P ∧ ∀ i, w.code i ∈ X

theorem descend (j : Injective m.token) (h : Rich b (range m.token)) : ∃ a, m.Decked a b := by
  unfold Map.Decked
  apply Classical.axiom_of_choice (r := fun P c => m.card c = b (m.g P))
  intro P
  obtain ⟨v, eq, e, t⟩ := h (m.g P) ⟨.obj .g P, rfl⟩
  obtain ⟨w, rfl⟩ := Witness.lift m j v t
  cases (m.obj_inj j .g eq : w.P = P)
  exact ⟨_, (w.frame_push m).trans e⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeckBridge
