module

public import OAI.NumberTheory.Langlands.BT.Frame

/-!
# Restriction to a family of compatible subwindows (definitions)

Paper 7, r8-11 lemma scan:restriction. The data contain compatible embeddings
at positive widths. They define a restriction from the whole BT lattice.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BT

variable {X Y : Type*} [Lattice X] [Ranked X] [BT X] [Lattice Y] [Ranked Y] [BT Y]

structure Dimmer (o : X) (p : Y) where
  emb (w : PosReal) : BTWin p w → BTWin o w
  le_iff {w} {u v} : emb w u ≤ emb w v ↔ u ≤ v
  onto {w} {x} : x ≤ emb w ⊤ → ∃ y, emb w y = x
  rk_emb {w} (u) : rk (emb w u) = rk u
  layer_emb {w a v} (h : Fits w a v) (u) : BTWin.layer a v (emb w u) = emb v (BTWin.layer a v u)

namespace Dimmer

variable {o : X} {p : Y} (d : Dimmer o p)

def projects (f : Frame) (x : X) (y : Y) : Prop :=
  f.Has p y ∧ d.emb f.w (f.view p y) = f.view o x ⊓ d.emb f.w ⊤

structure IsRestriction (g : X → Y) : Prop where
  projects (f : Frame) (x : X) : f.Has o x → d.projects f x (g x)
  dist_le (x z : X) : d₂ (g x) (g z) ≤ d₂ x z

def restrict : X → Y := letI : Inhabited Y := ⟨p⟩; Classical.epsilon d.IsRestriction

end OAI.NumberTheory.Langlands.BT.Dimmer
