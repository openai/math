module

public import OAI.NumberTheory.EllipticRank.Inv.Lock.Mint

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

namespace Tower

variable {C : P.Cabinet} {μ : P.Mask} {x : State W} {d : ℝ}

/-- Mint each requested task, leaving single stamps certified throughout radius u.
Stabilize blueprints on radius r = d/F³ (include kernel side for projection prices).
Mint loop within that ball: steps small relative to r, but could be too big for
stocks of size 2u. Thus also compose exact preservation at radius 2u through the
remaining loop; a final transition of cost u still leaves abundance u. -/
theorem round (t : Tower C μ x d)
    (s : Finset P.Task) (small : s.card ≤ P.s.T^4)
    (feed : ∀ q ∈ s, Feed C q.1)
    (pair : ∀ q ∈ s, (q.1,false) ∈ s)
    (low : x.pot + d ≤ (P.s.R : ℝ)^100)
    (u : ℕ) (big : P.s.T^300 ≤ u) (room : u * (P.s.F : ℝ)^5 ≤ d) :
    ∃ z, x.Below (d/2) z ∧
      ∀ q ∈ s, ∃ a, ∀ v, z.Below u v → Certified μ q.1 q.2 v u a := by
  classical
  obtain ⟨y,c,calm⟩ := t.stabilize (s.image fun q => printBlock q.1 q.2)
    (Finset.card_image_le.trans (by pay [small]))
    (by intro _ h; obtain ⟨q,m,rfl⟩ := Finset.mem_image.mp h; exact (feed q m).probe _)
  let r := d / (P.s.F : ℝ)^3
  have score (q) (m : q ∈ s) : Calm μ y r (printBlock q.1 q.2) :=
    calm _ (Finset.mem_image_of_mem _ m)
  have cost_le (n : ℕ) (hn : n ≤ s.card) :
      n * (u * (P.s.T : ℝ)) ≤ r/2 := by
    unfold r
    pay (products := 2) [room, hn.trans small]

  have half : u * (P.s.T : ℝ) ≤ r/2 := by unfold r; pay [room]
  have tiny : r ≤ d/8 := by unfold r; pay [room]
  have loop (l : Finset P.Task) (sub : l ⊆ s) :
      ∃ z, y.Below (l.card * (u * (P.s.T : ℝ))) z ∧
        ∀ q ∈ l, ∃ a, ∀ v, y.Below r v → z.w.Preserves (2*u) v.w u →
          Certified μ q.1 q.2 v u a := by
    induction l using Finset.induction with
    | empty => exact ⟨y,y.below_refl.mono (by pay),by simp⟩
    | @insert q l hq ih =>
      obtain ⟨m,sub⟩ := Finset.insert_subset_iff.mp sub
      obtain ⟨z,b,saved⟩ := ih sub
      have mid := b.mono (cost_le _ (Finset.card_le_card sub))
      have below : x.Below d z := (c.trans mid).mono (by pay [tiny,half])
      obtain ⟨z',b',p,a,cert⟩ := (t.below below).mint
        (feed q m) q.2 (below.pot.trans low) u
        (by pay [big]) (by pay [half,tiny])
        (by pay [half,tiny,low,x.nn]) ((score q m).sub mid (by pay [half]))
      rw [Finset.card_insert_of_notMem hq]
      refine ⟨z',(b.trans b').mono (by pay),?_⟩
      intro q' h'
      rcases Finset.mem_insert.mp h' with h|h

      · subst q'
        refine ⟨a, fun v cv pv => cert v pv ?_⟩
        have calm₀ : Calm μ y r (printBlock q.1 false) := score _ (pair q m)
        have cz : y.Below r z := mid.mono (by pay [half])
        pay [calm₀ cz cv,calm₀ cv cz]
      · obtain ⟨a',old⟩ := saved q' h
        exact ⟨a',fun v cv pv => old v cv (p.trans pv)⟩
  obtain ⟨z,b,saved⟩ := loop s (by rfl)
  have mid := b.mono (cost_le _ le_rfl)
  refine ⟨z,(c.trans mid).mono (by pay [tiny,half]),?_⟩
  intro q h
  obtain ⟨a,cert⟩ := saved q h
  exact ⟨a,fun v cv => cert v ((mid.trans cv).mono (by pay [half]))
    (cv.gap.preserves (by pay))⟩

end Tower

end OAI.NumberTheory.EllipticRank.Inv.Palette
