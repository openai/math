module
public import OAI.NumberTheory.EllipticRank.Gate.Bridge.Link
public import OAI.NumberTheory.EllipticRank.ANG.Inherit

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

variable {F : t.Frame r} {A B : Type}

/-- Pile cashing a track via the LEX coin relation. -/
abbrev Matched (x : F.Track a) (p : Pile t r a) :=
  Share F.τ F.deck x.sig p.packet

namespace Matched

lemma obtain (x : F.Track a) : ∃ p, Matched x p := by
  obtain ⟨_,y,c,h⟩ := (F.good.mint_range x.live).exists
  refine ⟨⟨rangePacket y,fun i z => ?_⟩,rangePacket_share y c⟩
  exact Typed.tint (E := t.space r)
    (f := wrap x.sig) (g := t.pitch r (a := a) i z ∘ Subtype.val) (x.tune (i,z)) h

variable {x : F.Track a} {p : Pile t r a} (h : Matched x p)
include h

lemma entropy : p.e = x.H :=
  (packet_rate ..).symm.trans h.rate

lemma cost (s) :
    p.ht + wt t.K * (∑ v ∈ s, F.τ.earned v) ≤ ∑ r ∈ F.τ.roots, r.ht := by
  rw [Pile.ht,← packet_ht]
  exact h.ht s

lemma cost_le : p.ht ≤ ∑ r ∈ F.τ.roots, r.ht := by simpa using h.cost ∅

/-- Compare with fresh noise. Minting the track doesn't increase
normalized test entropy compared to frame entropy. -/
lemma fee {s} {g : t.Ω r → B} {b : Flow.Deck t.P.flow B}
    (showed : Display s g b) (d : Disjoint F.τ.roots s) (k : a.Label × B → A) :
    ((p.pile.prod b).push k).ent / t.E r ≤
      Hw F.τ F.deck s (fun u => k (x.sig u,g u)) := by
  rw [div_eq_mul_inv,← t.DZ]
  exact h.joint showed d k
