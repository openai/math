module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.DropTrip

/-!
# Fused generators

A generator at `x` is built using two principal parts, for seams to
catalytic axes `y` and `z`. This file mainly proves the mutation inequality:
how these generators transform under movement `x'` ← `x`. Inputs can be
transported by a pair of PP pushes. These pushes involve no movement
themselves—we can use them in any of the three fabrics.

Purely algebraic here. Application with geometry comes later.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX
open Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path Trip

variable {I : ℕ → Type} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {R : Type} [Ring R] {D ι : Type}
variable {U F : Fabric R (HD I G)}
variable {x y z x' : ℕ} {K L : Set (HD I G)} {fee : HD I G}


-- Use stable degree notation through strings of residues so
-- that rewrites can run at low transparency.
abbrev d1 : ℤ := 0+1
abbrev d2 : ℤ := d1+1

variable (I G) in
structure Fuse (x y z : ℕ) where
  /-- Catalytic. -/
  b : Trip I G x y
  /-- Winding. -/
  g : Trip I G z x

namespace Fuse

abbrev both (s : Fuse I G x y z) (K) := s.g.add (s.b.add K)

theorem both_mono (s : Fuse I G x y z) (h : K ⊆ L) : s.both K ⊆ s.both L :=
  s.g.add_mono (s.b.add_mono h)

variable {s : Fuse I G x y z}

structure Good (s : Fuse I G x y z) (F : Fabric R (HD I G)) (K) : Prop where
  b : s.b.Clear F K
  g : s.g.Clear F (s.b.add K)

variable [Fintype ι] (r : Roll F (D × ι)) (w : Roll F MonoT)

/-- The two principal parts. -/
def chain (s : Fuse I G x y z) (K) :=
  (s.g.dose w (s.b.add K) 0).pow ι ≫ₛ s.b.pop r K d1

@[simp] theorem chain_fee (s : Fuse I G x y z) (K) :
    (s.chain r w K).fee = s.g.fee - s.g.flag + (s.b.fee - s.b.flag) := by simp [chain]

theorem chain_cut (c : s.Good F K) (c' : s.Good F L) (h : K ⊆ L) :
    s.chain r w K ≫ₛ (cut F h d2).pow _ =
    (cut F (s.both_mono h) 0).pow ι ≫ₛ s.chain r w L :=
  square_join (pop_cut r c.b c'.b h d1)
    (pow_pair (dose_cut w c.g c'.g (s.b.add_mono h) 0) _)

variable {r w}
variable {can : Admit I G}

/-- Wind decomposition. Post-compose with a trial (cut and move);
upstairs the two T-moves are adjacent on the intersection. -/
theorem chain_test {h : Trip I G x z}
    (comm : r.Pass w can) (ne : s.b.pair ≠ h.pair)
    (cb : s.b.Ok can) (ch : h.Ok can)
    (c : s.Good F K) (c' : s.Good F L)
    (k : K ⊆ L) (l : h.Board F L) :
    s.chain r w K ≫ₛ (cut F k d2 ≫ₛ h.atom w L d2).pow _ =
    (cut F (s.both_mono k) 0).pow ι ≫ₛ
    ((s.g.atom w (s.both L) 0 ≫ₛ h.atom w (s.both L) 0) ≫ₛ
      drop F (s.b.add L) (s.both L) s.g.flag 0).pow ι ≫ₛ s.b.pop r L d1 := by
  rw [seq_pow, postSeq₂_eq _ (chain_cut r w c c' k), chain, Path.seq_assoc,
    pop_atom comm cb ch ne c'.b l, ← Path.seq_assoc ((dose ..).pow _), ← seq_pow,
    dose, Path.seq_assoc]
  rw [← atom_drop w c'.g (l.trans (F.covers_subset (s.b.sub L))) 0, Path.seq_assoc]

/-- Geometry for two slides. -/
structure Cross (s : Fuse I G x y z) (t : Fuse I G x' y z)
    (F : Fabric R (HD I G)) (K) : Prop where
  pop : Slides F K s.b t.b
  high : F.Div (s.g.add K) (s.both K) (s.g.add (t.b.add K)) s.b.flag t.b.flag
  old : s.g.Clear F (s.b.add K)
  dose : Slides F (t.b.add K) s.g t.g

/-- Push inputs from s to t. -/
def switch (s : Fuse I G x y z) (t : Fuse I G x' y z)
    (F : Fabric R (HD I G)) (K) :=
  push F (s.g.add K) (s.both K) (s.g.add (t.b.add K)) s.b.flag t.b.flag 0 ≫ₛ
  slide F (t.b.add K) s.g t.g 0

structure Budgets (can : Admit I G)
    (s : Fuse I G x y z) (t : Fuse I G x' y z) (f : Trip I G x' x) : Prop where
  sb : s.b.Ok can
  sg : s.g.Ok can
  tb : t.b.Thick can
  tg : t.g.Thick can
  cf : f.Ok can
  rev : f.rev.Ok can
  plus : (f.plus f.fee).Ok can
  b : t.b.fee ≤ s.b.fee + f.fee
  g : t.g.fee ≤ f.rev.fee + s.g.fee
  ne₁ : s.g.pair ≠ f.rev.pair
  ne₂ : t.b.pair ≠ f.rev.pair

variable {t : Fuse I G x' y z} {f : Trip I G x' x}

theorem mutate [Fintype D] [DecidableEq D] [DecidableEq ι]
    {v : Roll F (D × ι)}
    (gr : r.Glides can) (gw : w.Glides can)
    (pass : r.Pass w can) (self : w.Pass w can) (fac : r.Factors w v can)
    (b : Budgets can s t f) (c : Cross s t F K) (h : f.Board F K)
    (tri : r.Triangle can x' x y f.line s.b.line t.b.line)
    (tri' : w.Triangle can z x x' s.g.line f.rev.line t.g.line) :
    (switch s t F K).pow ι ≫ₛ t.chain r w K ≤
    s.chain r w K ≫ₛ (f.plus f.fee).ride (v.right D) K d2 := by
  -- The two short mutation inequalities
  have k := board_rev.mpr h
  have bMove := pop_mutate gr tri b.sb b.cf b.tb b.b c.pop h d1
  have gMove := dose_mutate gw self b.ne₁ tri' b.sg b.rev b.tg b.g c.dose
    (k.trans (F.covers_subset (t.b.sub K))) 0
  -- Commute around them
  have swap := pow_pair (dose_push w c.pop c.high c.old c.dose.pa 0) ι
  have drift := pop_atom pass b.tb.ok b.rev b.ne₂ c.pop.pb k d1

  rw [ride_split fac D b.cf b.rev b.plus h, chain, chain, switch, seq_pow]
  simp only [Path.seq_assoc]
  have gStep := pow_le (ι := ι) gMove
  rw [seq_pow, seq_pow] at gStep
  refine le_trans (preSeq _ (postSeq₂ _ gStep)) ?_
  rw [← drift, postSeq₂_eq _ swap.symm]
  exact preSeq _ (postSeq₂ _ bMove)

end Fuse

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
