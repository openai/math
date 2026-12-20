module
public import OAI.NumberTheory.EllipticRank.Gate.Hinge.Open
public import OAI.NumberTheory.EllipticRank.LEX.Thaw

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

namespace Hinge
variable {p : Pile t r a} (h : Hinge p)

abbrev DuoPile := Pile t r (a.prod a)

/-- Cash specification: in particular, retain at least total rate but drop
ramp by at least gain; compare test entropies to pre-peel hinge. -/
structure Loot (q : DuoPile (a := a)) : Prop where
  cost : q.ht ≤ 2*p.ht
  rate : 2*p.e ≤ q.e
  drop : q.ramp ≤ 2*p.ramp - h.gain
  fee {s} {A B : Type} {g : t.Ω r → B} {b : Flow.Deck t.P.flow B}
    (showed : Display s g b) (d : Disjoint h.roots s) (k : (a.prod a).Label × B → A) :
    ((q.pile.prod b).push k).ent / t.E r ≤ H₀ (h.roots ∪ s) (fun u => k (h.pair.sig u,g u))

/-- Peel and cash. -/
lemma collect : ∃ q, h.Loot q := by
  obtain ⟨q,m⟩ := Matched.obtain h.jewel
  refine ⟨q,⟨?_,?_,?_,?_⟩⟩
  · rw [two_mul,← h.sum_ht]
    exact m.cost_le
  · rw [m.entropy]
    exact h.value
  · apply (Matched.run (τ := h.openFrame.τ) (z := h.pair.sig) m).trans
    exact h.drop
  · intro _ _ _ _ _ showed d k
    exact (m.fee showed d k).trans
      ((good_wings h.openFrame.good d).H_start
        (Live.map (Live.pair (left_Lw h.jewel.live) (right_Lw showed.live)) k))
