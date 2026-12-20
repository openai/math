module
public import OAI.NumberTheory.EllipticRank.Gate.Voice

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv

namespace Cast

variable {t : Script} {r : Shard} (x : Cast t r)

/-- Additional commitments for Inventory. -/
def extra (m : x.Meets) : (x.palette m).Extra :=
  fun _ => {p | x.Direct p ∧ t.Voice r p}

abbrev keySlot (k : t.Key) : (t.cat r).Slot := .key k

/-- Cast requirements, including sector typing, mask tags, rates and
costs. -/
structure Quality : Prop where
  tone (k : t.Key) : t.Tone r _ (x.packet (.key k))
  side (a) : x.packet (.aux a) = (t.side r).packet a
  fresh_rate : x.rate (.key (.mark (.mask none))) = (t.Pair r).vol
  fresh_cost : x.cost (.key (.mark (.mask none))) = 0
  gate_rate (a) : x.rate (.key (.mark (.gate a))) = (t.S r).vol
  gate_cost (a) : x.cost (.key (.mark (.gate a))) = 0
  mask (u : t.U) :
    t.Tuned r (t.item u) (x.packet (.key (.mark (.mask (some u)))))
  mask_rate (u : t.U) :
    (t.item u).e ≤ x.rate (.key (.mark (.mask (some u)))) + (t.N : ℝ)⁻¹
  mask_cost (u : t.U) :
    x.cost (.key (.mark (.mask (some u)))) ≤ (t.item u).h + (t.N : ℝ)⁻¹

end Cast

/-- Gate delivery for the given script: shards, Cast and Inventory
contract. Request prices by small ticket portfolios (`contract`); menu
guarantees include more via `Cast.unwrap` (Gate/Unwrap.lean). -/
structure Show (t : Script) where
  r : Shard
  x : Cast t r
  quality : x.Quality
  meets : x.Meets
  contract : (x.palette meets).Contract (x.extra meets)

/-- Target under world hypotheses (Kit Estate etc.): any script has a show. -/
def Booking (t : Script) : Prop := Nonempty (Show t)
