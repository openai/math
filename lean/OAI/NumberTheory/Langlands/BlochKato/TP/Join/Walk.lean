module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Stock
import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Walk.Cargo

/-!
# All axes: from Join Stock to United

Iterate the unary step.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join

open ArithmeticGeometry.Langlands

noncomputable section
open TP.Script Twist ArithmeticGeometry.Langlands.Script

variable {P α μ : Type} [DecidableEq α] [AddCommGroup P] [Lattice P]
  {C : Ac.{0}} [Abel C] {A : Anch}

section

namespace Walk

structure State (R : LAND.Region) (b : Piers P) (k : Beacon P A)
    (r : Recipe μ) (Y : Grid C (α → P)) (s : Finset α) where
  D : StageCat
  reg : R D.cat
  m : Source A r D
  W : Grid D.cat (Scene P α μ)
  meet : W.Meet
  length (p) : len D.cat (W.obj p) = yard b s p
  twin (i) : i ∉ s → ∀ p I,
    Twin b k (W.reindex _ (mono_thread i p)) (window m.B I)
  cargo : Cargo b r Y s W id

variable {R : LAND.Region} {b : Piers P} {k : Beacon P A}
  {Y : Grid C (α → P)} {r : Recipe μ} {s : Finset α}
  (w : State R b k r Y s)

theorem step_twin {i : α} (t : Trip b k w.m (crop w.W i) R)
    (j) (hj : j ∉ insert i s) (p : Scene P α μ) (I) :
    Twin b k
      ((t.g.reindex _ (mono_shelve i)).reindex _ (mono_thread j p))
      (window t.src.B I) := by
  have hjs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
  refine t.twin (shelve i ∘ thread j p)
    ((mono_shelve i).comp (mono_thread j p)) (p.2 i) (fun _ => rfl) I ?_
  let mf := (mono_focus i).comp (monotone_fst.comp ((mono_shelve i).comp (mono_thread j p)))
  change Twin b k (w.W.reindex _ mf) _
  rw [w.W.reindex_eq _ mf (mono_thread j _) (focus_thread i p j)]
  exact w.twin _ hjs _ _

include w in
theorem step [Serre.Available.{0}] [Fintype α] [Finite μ] [IsOrderedAddMonoid P]
    (hr : R.Closed) (v : k.Valid b) (tr : Translations b Y)
    (i : α) (hi : i ∉ s) :
    Nonempty (State R b k r Y (insert i s)) := by
  obtain ⟨wt, vol⟩ := yard_focus (μ := μ) i b s
  obtain ⟨t⟩ := trip w.m v (crop w.W i)
    (w.meet.reindex _ _ (focus_inf i))
    ⟨wt, fun p => (w.length _).trans (vol p)⟩
    (w.cargo.crop_move i tr)
    (fun j I => w.twin i hi j I)
    hr w.reg
  obtain ⟨c⟩ := w.cargo.shelved t hi
  refine ⟨{
    D := t.D
    reg := t.region
    m := t.src
    W := t.g.reindex _ (mono_shelve i)
    meet := t.meet.reindex _ _ (shelve_inf i)
    length := ?_
    twin := step_twin w t
    cargo := c
  }⟩
  intro p
  rw [yard_ins i b s hi]
  exact (t.length _).trans (congrArg₂ _ (w.length _) rfl)

variable {D : StageCat}

theorem start (m : Source A r D) (stock : Stock R b k Y D m.B) :
    Nonempty (State R b k r Y ∅) := by
  obtain ⟨o⟩ := stock
  have c : Nonempty (Cargo b r Y ∅ o.W Prod.fst) :=
    ⟨{ word := o.word
       sends := fun h _ => o.sends h
       mark := fun i hi => False.elim ((Finset.notMem_empty i) hi)
       moves := by simp
       commute := by simp
       central := by simp }⟩
  obtain ⟨a⟩ := c
  exact ⟨{
    D := D
    reg := o.region
    m := m
    W := o.W.reindex _ monotone_fst
    meet := o.meet.reindex _ _ (fun _ _ => rfl)
    length := fun p => (o.length p.1).trans (by simp [yard])
    twin := fun i _ p I => o.twin p.1 i I
    cargo := a.restrict _
  }⟩

variable {B : Grid D.cat (Context A μ)} (ink : Actors B)

def strict : Recipe μ where
  S := ink.R
  fee x := Shift (ink.act x)
  bounded := ink.bounded

theorem finish [Fintype α] (w : State R b k (strict ink) Y Finset.univ) :
    Nonempty (Union R b Y μ) :=
  ⟨{
    A := A
    Bcat := D
    B := B
    ink := ink
    D := w.D
    region := w.reg
    W := w.W
    meet := w.meet
    length := fun p => (w.length p).trans (yard_end b p)
    word := w.cargo.word
    word_sends := w.cargo.sends
    mark := fun i => w.cargo.mark i (Finset.mem_univ _)
    mark_shifts := fun i _ _ h => w.cargo.moves i _ h
    commute := fun _ _ _ _ => w.cargo.commute ..
    commute_word := fun i x => w.cargo.central i _ x
  }⟩

end Walk
end

open Walk

/-- Iterated join. -/
public theorem Stock.union [Serre.Available.{0}] [Finite α] [Finite μ] [IsOrderedAddMonoid P]
    {R : LAND.Region} {b : Piers P} {k : Beacon P A} {Y : Grid C (α → P)}
    {D : StageCat} {B : Grid D.cat (Context A μ)}
    (stock : Stock R b k Y D B) (hr : R.Closed)
    (v : k.Valid b) (tr : Translations b Y)
    (rect : Rect B 1) (ink : Actors B) :
    Nonempty (Union R b Y μ) := by
  let := Fintype.ofFinite α
  let m : Source A (strict ink) D := ⟨B, rect, ink.act, fun h => h⟩
  have all (s) : Nonempty (State R b k (strict ink) Y s) := by
    induction s using Finset.induction_on with
    | empty => exact start m stock
    | @insert i s hi ih =>
      obtain ⟨w⟩ := ih
      exact step w hr v tr i hi
  obtain ⟨w⟩ := all Finset.univ
  exact finish ink w

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Join
