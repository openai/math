module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Focus

/-!
# Iteration: transporting the actor collections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join

open Script Twist ArithmeticGeometry.Langlands.Script
open scoped Ac

namespace Walk

variable {P α μ : Type} [DecidableEq α] [AddCommGroup P] [Lattice P]
  {C : Ac.{0}} [Abel C]

section

variable {Q : Type} [Nonempty Q] [SemilatticeSup Q]
  {D : Ac.{0}} [Abel D]
  (b : Piers P) (r : Recipe μ) (Y : Grid C (α → P))

structure Cargo (s : Finset α) (g : Grid D Q) (j : Scene P α μ → Q) where
  word : Y.Actor →+* g.Actor
  sends {a p q} : Grid.Actor.Sends a p q → ∀ I, (word a).Sends (j (p, I)) (j (q, I))
  mark (i) : i ∈ s → r.S →+* g.Actor
  moves (i h) {x t} : r.fee x t → ∀ p, (mark i h x).Sends (j p) (j (p + flash b i t))
  commute (i hi x j hj y) : Commute (mark i hi x) (mark j hj y)
  central (i hi x) {a t} : Grid.Actor.Shifts a t → Commute (mark i hi x) (word a)

namespace Cargo

variable {b r Y} {s : Finset α} {g : Grid D Q} {j : Scene P α μ → Q}
  (c : Cargo b r Y s g j)

def restrict (m : Monotone j) : Cargo b r Y s (g.reindex j m) id where
  word := g.reindexHom j m c.word (by
    rintro a ⟨p, I⟩
    obtain ⟨q, h⟩ := a.exists_sends p
    exact ⟨_, c.sends h I⟩)
  sends h I := (g.reindexHom_sends ..).mpr (c.sends h I)
  mark i hi := g.reindexHom j m (c.mark i hi) (by
    intro x p
    obtain ⟨_, h⟩ := r.bounded x
    exact ⟨_, c.moves i hi h p⟩)
  moves i hi _ _ h p := (g.reindexHom_sends ..).mpr (c.moves i hi h p)
  commute _ _ _ _ _ _ := g.reindexHom_commute _ _ _ _ _ _ (c.commute ..)
  central i hi x _ _ h := g.reindexHom_commute _ _ _ _ _ _ (c.central i hi x h)

theorem insert_one (i : α) (f : r.S →+* g.Actor)
    (moves : ∀ x t, r.fee x t → ∀ p, (f x).Sends (j p) (j (p + flash b i t)))
    (comm : ∀ x j hj y, Commute (f x) (c.mark j hj y))
    (cent : ∀ x (a : Y.Actor) t, a.Shifts t → Commute (f x) (c.word a)) :
    Nonempty (Cargo b r Y (insert i s) g j) := by
  refine ⟨{
    word := c.word
    sends := c.sends
    mark := fun j hj => if e : j = i then f else c.mark j ((Finset.mem_insert.mp hj).resolve_left e)
    moves := ?_
    commute := ?_
    central := ?_
  }⟩
  · intro j _ x t h p
    split
    · subst j; exact moves _ _ h _
    · exact c.moves _ _ h _
  · intro j _ x k _ y
    split <;> split
    · exact (Commute.all _ _).map f
    · exact comm ..
    · exact (comm ..).symm
    · exact c.commute ..
  · intro j _ x a t h
    split
    · exact cent _ _ _ h
    · exact c.central _ _ _ h

end Cargo
end

variable {D : StageCat} {A : Anch}
  {b : Piers P} {k : Beacon P A} {r : Recipe μ}
  {Y : Grid C (α → P)} {s : Finset α}
  (W : Grid D.cat (Scene P α μ)) (i : α)

@[instance_reducible] def crop :=
  W.reindex _ (mono_focus i)

def through : W.Actor →+* (crop W i).Actor :=
  W.along _ (mono_focus i) (surj_focus i)

namespace Cargo

open ArithmeticGeometry.Langlands

variable {W} (c : Cargo b r Y s W id)

theorem shifts {a : Y.Actor} {p} (h : a.Shifts p) :
    (c.word a).Shifts (p, 0) := by
  rintro ⟨q, I⟩
  change (c.word a).Sends _ (q+p, I+0)
  rw [add_zero]
  exact c.sends (h q) I

include c in
theorem crop_move (h : Translations b Y) (p : P) (hp : b.mass p = 0) :
    ∃ x y : (crop W i).Actor, x*y = 1 ∧ y*x = 1 ∧ x.Shifts (p, 0) ∧ y.Shifts (-(p, 0)) := by
  obtain ⟨a, d, ad, da, ha, hd⟩ := h i p hp
  refine ⟨through W i (c.word a), through W i (c.word d), ?_, ?_, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, ad, map_one, map_one]
  · rw [← map_mul, ← map_mul, da, map_one, map_one]
  · apply W.along_shifts _ _ _ (focus_add i)
    rw [focus_here]
    exact c.shifts ha

  · apply W.along_shifts _ _ _ (focus_add i)
    rw [Prod.neg_mk, neg_zero, focus_here, Pi.single_neg]
    exact c.shifts hd

variable {R : LAND.Region} {m : Source A r D} {i}
  (t : Trip b k m (crop W i) R)

private def relay : W.Actor →+* t.g.Actor :=
  t.lift.comp (through W i)

private theorem send {a : W.Actor} (p q : Desk P α μ)
    (h : a.Sends (focus i p.1) (focus i q.1)) (e : p.2 = q.2) :
    (relay t a).Sends p q := by
  rcases p with ⟨p, I⟩
  rcases q with ⟨q, J⟩
  cases e
  exact t.sends (W.along_sends _ _ _ h) _

private theorem comm (x) {a : W.Actor} {p} (h : a.Shifts p) :
    Commute (t.mark x) (relay t a) := by
  obtain ⟨q, rfl⟩ := surj_focus i p
  exact t.commute x (W.along_shifts _ _ _ (focus_add i) h)

private def relayCargo (hi : i ∉ s) : Cargo b r Y s t.g (shelve i) where
  word := (relay t).comp c.word
  mark j h := (relay t).comp (c.mark j h)
  commute _ _ _ _ _ _ := (c.commute ..).map (relay t)
  central _ _ _ _ _ h := (c.central _ _ _ h).map (relay t)
  sends h I := send t _ _ (by
    rw [focus_shelve, focus_shelve]
    exact c.sends h _) rfl

  moves j hj x u h p := by
    obtain ⟨e, z⟩ := flash_old i b (ne_of_mem_of_not_mem hj hi) u
    rw [shelve_add]
    refine send t _ _ ?_ ?_
    · rw [Prod.fst_add, focus_add, e]
      exact c.moves j hj h _
    · rw [Prod.snd_add, z, add_zero]

include c in
theorem shelved (hi : i ∉ s) :
    Nonempty (Cargo b r Y (insert i s) (t.g.reindex _ (mono_shelve i)) id) := by
  have step := (c.relayCargo t hi).insert_one i t.mark
    (fun x u h p => by
      rw [shelve_add, shelve_flash]
      exact t.shift h _)
    (fun x j hj y => by
      obtain ⟨u, h⟩ := r.bounded y
      have move : (c.mark j hj y).Shifts (flash b j u) := fun p => c.moves j hj h p
      exact comm t x move)
    (fun x a p h => comm t x (c.shifts h))
  exact step.map fun z => z.restrict _

end Cargo
end Walk
end OAI.NumberTheory.Langlands.BlochKato.TP.Join
