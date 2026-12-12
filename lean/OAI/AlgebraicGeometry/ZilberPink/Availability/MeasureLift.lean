module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Width
public import OAI.AlgebraicGeometry.ZilberPink.Availability.TransportIdentities
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Stabilization

/-!
# Reduction of residue rules

To make all split-mono and split-epi residues hold, it's enough to prove
one inequality for a coordinate summand. The boosts avoid lattice-basis
choices.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups
open Nonstandard Grid

variable [M : World] [Arith M] [BandRules M]

variable {k β : ★ℝ} {v n m : ℕ} {N : ℕ → ℕ} {J K : Band}
variable {b : ValuedLattice (sLog k)}

variable {i j t : Type} [DecidableEq i] [Fintype i] [FrameIx i]
  [DecidableEq j] [Fintype j] [FrameIx j]
  [DecidableEq t] [Fintype t] [FrameIx t]
variable {X : Case i} {Y : Case j} {Z : Case t}
open ValuedLattice Matrix

namespace BandSelector

variable (d : BandSelector k β v N b)

lemma token {Y : Case i} (w : Valid k J) (a : X.Good k) (c : Y.Good k) {f}
    (h : Case.Token k X Y f) :
    Along (J.zMap f) (d.run J X) (d.run J Y) := by
  obtain ⟨h,r,g,n,p,s,l,t⟩ := h
  have hf := d.arr w a c h
  have hg := d.arr w c a s
  have m := Band.zMap_mass_scalar i d.huge J r n p
  exact Along.both hf hg (.self (hg.comp hf) (by rw [← Band.zMap_mul,t]; exact m))
    (.self (hf.comp hg) (by rw [← Band.zMap_mul,l]; exact m))

/-- Required residual inequality. -/
def Rooted : Prop :=
  ∀ {i : Type} [DecidableEq i] [Fintype i] [FrameIx i]
    {j : Type} [DecidableEq j] [Fintype j] [FrameIx j]
    {m J} {X : Case i} {H : Case (i ⊕ j)} {Y D},
    Wide k (N m) J → H.Costs k m → Case.Block k β X H Y D →
    pull (J.inl (ixOf i) (ixOf j)) (d.run J H) ≤ d.run J X

namespace Rooted

variable {d} {H : Case (i ⊕ j)}

lemma left (r : d.Rooted) (w : Wide k (N m) J) (c : H.Costs k m)
    (h : X.Into k β H (matInl i j _)) :
    pull (J.zMap (matInl i j _)) (d.run J H) = d.run J X := by
  have := d.giant
  have := d.swell_giant
  obtain ⟨_,_,s⟩ := h.block
  refine le_antisymm ?_ (le_pull.mpr (d.arr w.valid (s.costs c).1.good c.good ?_))
  · rw [Band.zMap_matInl]; exact r w c s
  · rw [map_matInl]; exact h.carries

lemma right (r : d.Rooted) (w : Wide k (N m) J) (c : H.Costs k m)
    (h : H.Onto k β Y (matSnd i j _)) :
    push (J.zMap (matSnd i j _)) (d.run J H) = d.run J Y := by
  have := d.giant
  have := d.swell_giant
  obtain ⟨X,_,s⟩ := h.block
  obtain ⟨a,b⟩ := s.costs c
  apply eq_of_size_le (push_le.mpr (d.arr w.valid c.good b.good (by
    rw [map_matSnd]; exact h.carries)))
  have g := size_grade (J.ses_inl_snd (ixOf i) (ixOf j)) (d.run J H)
  rw [← Band.zMap_matInl, r.left w c s.left,d.size w c,d.size w a,
    s.score_eq c.good,Fintype.card_sum,Nat.cast_add] at g
  rw [Band.zMap_matSnd,d.size w b]
  linarith only [g]

lemma into (r : d.Rooted) (w : Wide k (N m) J)
    (a : X.Costs k m) (c : Y.Costs k m) {f : Matrix j i (★ℤ)}
    (h : X.Into k β Y (f.map zReal)) :
    pull (J.zMap f) (d.run J Y) = d.run J X := by
  have := d.giant
  have := d.swell_giant
  obtain ⟨H,e,l,R,t,p⟩ := h.boost d.gap a c
  have g := r.left w e l
  rw [← (d.token w.valid e.good (a.sum c).good t).pull,← pull_comp,← Band.zMap_mul,
    p,Band.zMap_mul,pull_comp,Band.zMap_matInr,d.sum w.valid a.good c.good,pull_inr_pair] at g
  exact g

lemma onto (r : d.Rooted) (w : Wide k (N m) J)
    (a : X.Costs k m) (c : Y.Costs k m) {f : Matrix j i (★ℤ)}
    (h : X.Onto k β Y (f.map zReal)) :
    push (J.zMap f) (d.run J X) = d.run J Y := by
  have := d.giant
  have := d.swell_giant
  obtain ⟨H,e,l,R,t,p⟩ := h.boost d.gap a c
  have g := r.right w e l
  rw [← (d.token w.valid (a.sum c).good e.good t).push,← push_comp,← Band.zMap_mul,
    p,Band.zMap_mul,push_comp,Band.zMap_matFst,d.sum w.valid a.good c.good,push_fst_pair] at g
  exact g

def enrich (r : d.Rooted) : Measure k β v N b where
  toBandSelector := d
  into w a c := r.into w a c
  onto w a c := r.onto w a c

end Rooted

end BandSelector
end OAI.AlgebraicGeometry.ZilberPink.Availability
