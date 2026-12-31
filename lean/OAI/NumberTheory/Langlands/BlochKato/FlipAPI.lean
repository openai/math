module

public import OAI.NumberTheory.Langlands.BlochKato.Flip
public import OAI.NumberTheory.Langlands.BlochKato.Swap
public import OAI.NumberTheory.Langlands.EN.SplitDefs
public import OAI.NumberTheory.Langlands.Concave

/-!
# Flip and projection results for a replica

For projection improvement, our version uses an asymptotic invariance
criterion instead of explicitly averaging over flip groups. Paper 9
SW-R1, SW-R2.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN Filter
open scoped Topology

class FlipAPI : Prop where
  repTo_flip {K} {d : PosReal} {G : Geo K} {A} (k) {u : RepSeq G A} {x} :
    RepTo (d := d) u x → RepTo (fun n => push (repFlipGate k A n) (u n)) (repFlip k x)
  repTo_flipLeft {K} {d : PosReal} {G : Geo K} {A B} (k) {u : RepSeq G (prod A B)} {x} :
    RepTo (d := d) u x → RepTo (fun n => push (repFlipLeftGate k A B n) (u n)) (repFlipLeft k x)
  repFlip_embed {K} {d : PosReal} {G : Geo K} {A} {k n} (x : State G (rep n A)) :
    repFlip k (repEmbed d x) = repEmbed d (push (repFlipGate k A n) x)
  repFlipLeft_embed {K} {d : PosReal} {G : Geo K} {A B} {k n} (h : k < n) (x : State G (rep n (prod A B))) :
    repFlipLeft k (repEmbed d x) = repEmbed d (push (repFlipLeftGate k A B n) x)
  repFlipLeft_invol {K} {d : PosReal} {G : Geo K} {A B} (k) (x : State (replica d G) (prod A B)) :
    repFlipLeft k (repFlipLeft k x) = x
  dist_repFlipLeft {K} {d : PosReal} {G : Geo K} {A B} (k) (x y : State (replica d G) (prod A B)) :
    dist (repFlipLeft k x) (repFlipLeft k y) = dist x y
  repFlipLeft_push {K} {d : PosReal} {G : Geo K} {A B C D} (k)
      (g : Gate A C) (h : Gate B D) (x : State (replica d G) (prod A B)) :
    repFlipLeft k (push (g.prod h) x) = push (g.prod h) (repFlipLeft k x)
  repFlipLeft_tens {K} {d : PosReal} {G : Geo K} {A B} (k) (x : State (replica d G) A) (y : State (replica d G) B) :
    repFlipLeft k (x ⊗ₑ y) = repFlip k x ⊗ₑ y
  tendsto_repFlip {K} {d : PosReal} {G : Geo K} {A} (x : State (replica d G) A) :
    Tendsto (fun k => repFlip k x) atTop (𝓝 x)
  tends_of_split {K} {d : PosReal} {G : Geo K} {A B} {x : State (replica d G) (prod A B)} :
    IsSplit x → Tendsto (fun k => repFlipLeft k x) atTop (𝓝 x)
  split_of_tends {K} {d : PosReal} {G : Geo K} (h : Swap G) {A B} {x : State (replica d G) (prod A B)} :
    Tendsto (fun k => repFlipLeft k x) atTop (𝓝 x) → IsSplit x
  improved {K} {d : PosReal} {G : Geo K} (h : Swap G) {A B}
      (f : Concave (State (replica d G) (prod A B)))
      (hf : ∀ x ∈ f.dom, ∀ a < f x, ∀ᶠ k in atTop, repFlipLeft k x ∈ f.dom ∧ a ≤ f (repFlipLeft k x)) :
    ∀ x ∈ f.dom, splitProj x ∈ f.dom ∧ f x ≤ f (splitProj x)
  replica_split {K} {d : PosReal} {G : Geo K} (h : Swap G) : Split (replica d G)

end OAI.NumberTheory.Langlands.BlochKato
