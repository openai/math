module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridPlays
public import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Actors on quotient grids

Restrict cells and quotient simultaneously.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join
noncomputable section

open Script Grid
open scoped Ac

variable {C : Ac.{0}} [Abel C]
  {P Q : Type} [SemilatticeSup P] [SemilatticeSup Q] [Nonempty P] [Nonempty Q]

structure Mask (g : Grid C Q) (j : P → Q) where
  mono : Monotone j
  N (p) : Sb (g.obj (j p))
  pull {p q} (h : p ≤ q) : (g.inc (mono h)).pull (N q) = N p

namespace Mask

variable {g : Grid C Q} {j : P → Q} (m : Mask g j) {p q r : P}

omit [Nonempty P] in
theorem sends (h : p ≤ q) : (g.inc (m.mono h)).Sends (m.N p) (m.N q) :=
  Mor.sends_iff_pull.mpr (m.pull h).ge

@[instance_reducible] def grid : Grid C P where
  obj p := (m.N p).quot
  inc h := (m.sends h).onQuot
  monic {p q} h := by
    rw [Mor.monic_iff]
    intro x
    obtain ⟨y,rfl⟩ := (m.N p).proj_epic x
    rw [Mor.Sends.proj_onQuot_apply, Sb.proj_eq_zero, Sb.proj_eq_zero]
    exact fun hy => (m.pull h) ▸ (show y ∈ (g.inc (m.mono h)).pull _ from hy)
  trans {p q r} h k := by
    apply (m.N p).proj_epic.cancel.mp
    rw [← Mor.seq_assoc, Mor.Sends.proj_onQuot, Mor.seq_assoc, Mor.Sends.proj_onQuot,
      ← Mor.seq_assoc, Grid.trans, Mor.Sends.proj_onQuot]

@[instance_reducible] def proj (p) : Mor (g.obj (j p)) (m.grid.obj p) :=
  (m.N p).proj

theorem natural (h : p ≤ q) :
    m.proj p ≫ₐ m.grid.inc h = g.inc (m.mono h) ≫ₐ m.proj q :=
  (m.sends h).proj_onQuot

def Moves (a : g.Actor) (p q : P) : Prop :=
  ∃ f : Mor (g.obj (j p)) (g.obj (j q)), a.Plays f ∧ f.Sends (m.N p) (m.N q)

namespace Moves

omit [Nonempty P]

variable {m} {a b : g.Actor}

theorem inc (h : p ≤ q) : m.Moves 1 p q := ⟨_, .inc _, m.sends h⟩

theorem zero : m.Moves 0 p q := by
  refine ⟨_, .zero, fun _ _ => ?_⟩
  simp

theorem mul (h : m.Moves a q r) (k : m.Moves b p q) : m.Moves (a*b) p r := by
  obtain ⟨_,f,u⟩ := h
  obtain ⟨_,i,v⟩ := k
  exact ⟨_, f.mul i, v.seq u⟩

theorem widen (h : m.Moves a p q) (k : q ≤ r) : m.Moves a p r := by
  simpa using (inc k).mul h

theorem add (h : m.Moves a p q) (k : m.Moves b p q) : m.Moves (a+b) p q := by
  obtain ⟨_,f,u⟩ := h
  obtain ⟨_,i,v⟩ := k
  exact ⟨_, f.add i, fun _ x => by simpa using (m.N q).add_mem (u x) (v x)⟩

theorem neg (h : m.Moves a p q) : m.Moves (-a) p q := by
  obtain ⟨_,f,u⟩ := h
  exact ⟨_, f.neg, fun _ x => by simpa using (m.N q).neg_mem (u x)⟩

end Moves

def sub : Subring g.Actor where
  carrier := {a | ∀ p, ∃ q, m.Moves a p q}
  zero_mem' p := ⟨p,.zero⟩
  one_mem' _ := ⟨_,.inc le_rfl⟩
  neg_mem' h p := (h p).imp fun _ e => e.neg
  mul_mem' h k p := by
    obtain ⟨q,i⟩ := k p
    obtain ⟨r,f⟩ := h q
    exact ⟨r,f.mul i⟩
  add_mem' h k p := by
    obtain ⟨q,f⟩ := h p
    obtain ⟨r,i⟩ := k p
    exact ⟨q ⊔ r,(f.widen le_sup_left).add (i.widen le_sup_right)⟩

def score : Score m.sub m.grid where
  edge a p q f := ∃ i, a.val.Plays i ∧ m.proj p ≫ₐ f = i ≫ₐ m.proj q
  total a p := by
    obtain ⟨q,i,h,k⟩ := a.property p
    exact ⟨q,k.onQuot,_,h,k.proj_onQuot⟩
  unique := by
    rintro _ p _ _ _ ⟨_,h,e⟩ ⟨_,k,d⟩
    have epi : (m.proj p).Epic := (m.N p).proj_epic
    exact epi.cancel.mp (by rw [e,d,h.unique k])
  inc h := ⟨_, .inc _, m.natural h⟩
  add := by
    rintro _ _ _ _ _ _ ⟨_,h,e⟩ ⟨_,k,d⟩
    exact ⟨_,h.add k,by rw [Mor.seq_add,e,d,Mor.add_seq]⟩
  mul := by
    rintro _ _ _ _ _ _ _ ⟨_,h,e⟩ ⟨_,k,d⟩
    exact ⟨_,h.mul k,by rw [← Mor.seq_assoc,d,Mor.seq_assoc,e,Mor.seq_assoc]⟩

/-- Every actor respecting the mask descends. -/
def descend : m.sub →+* m.grid.Actor :=
  m.score.play

theorem descend_plays (a : m.sub) {i : Mor (g.obj (j p)) (g.obj (j q))}
    (h : a.val.Plays i) (k : i.Sends (m.N p) (m.N q)) :
    (m.descend a).Plays (p := p) (q := q) k.onQuot :=
  m.score.plays ⟨_,h,k.proj_onQuot⟩

omit [Nonempty P] in
theorem compatible (a : m.sub) {i : Mor (g.obj (j p)) (g.obj (j q))}
    (h : a.val.Plays i) :
    i.Sends (m.N p) (m.N q) := by
  obtain ⟨r,k⟩ := a.property p
  obtain ⟨_,e,w⟩ := k.widen (le_sup_right (a := q))
  rw [e.unique (h.widen (m.mono le_sup_left))] at w
  rwa [Mor.sends_iff_pull, Mor.seq_pull, m.pull le_sup_left, ← Mor.sends_iff_pull] at w

theorem descend_square (a : m.sub) {i : Mor (g.obj (j p)) (g.obj (j q))}
    (h : a.val.Plays i) :
    ∃ f, (m.descend a).Plays f ∧ m.proj p ≫ₐ f = i ≫ₐ m.proj q :=
  ⟨_,m.descend_plays a h (m.compatible a h),Mor.Sends.proj_onQuot _⟩

theorem descend_sends (a : m.sub) (h : a.val.Sends (j p) (j q)) :
    (m.descend a).Sends p q := by
  obtain ⟨_,e,_⟩ := m.descend_square a h.plays
  exact e.sends

end Mask
end
end OAI.NumberTheory.Langlands.BlochKato.TP.Join
