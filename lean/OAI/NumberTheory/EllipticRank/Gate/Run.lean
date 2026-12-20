module
public import OAI.NumberTheory.EllipticRank.Gate.House
public import OAI.NumberTheory.EllipticRank.Gate.Cash.Company
public import OAI.NumberTheory.EllipticRank.Gate.Tag.Pass
public import OAI.NumberTheory.EllipticRank.Gate.Hinge.Winner
public import OAI.NumberTheory.EllipticRank.Gate.Hinge.Flat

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
variable {t : Theater} {r : Shard}

open OAI.NumberTheory.RankCircuits.Spectrum

lemma nil_steady {a : Shape (t.g r)} (v : a.vol ≤ t.I.M) :
    (Pile.nil t r a).Steady t.I.dust := by
  intro h
  have e := (h.gear.turn_listen h.plus h.x).entropy
  change h.push.H ≤ _ at e
  have u : h.x.H = 0 := (h.left.steady _).trans (Pile.nil_e ..)
  have j : t.s^8*a.vol ≤ t.I.dust := by gpay t [v,a.vol_nonneg]
  exact sub_le_iff_le_add'.mpr ((Track.pair_bound (x := h.y) (y := h.push)
    (fun _ _ => congrArg₂ (· + ·))).trans (add_le_add h.base.le
      (e.trans (by rw [u,zero_add]; exact j))))

variable [WAPI]

namespace Theater.House
variable (h : t.House)
include h

lemma rolling : t.Rolling := ⟨h.estate.traffic,Pile.cap⟩

variable [PrismAPI]

lemma origin {a : Shape (t.g r)} {x : Pile t r a} (m : x.Origin) :
    x.Steady (t.I.dust^64) := by
  cases m with
  | full x e => exact (Pile.Steady.full e).mono (by positivity)
  | tag p init top => exact p.steady h.estate h.rolling init top

lemma winner {R} {q : Bill t r R} (s : q.Scope (t.I.H^2))
    {p} (n : q.receipt.Near p) : p.Steady (t.I.dust^8) :=
  Bill.winner_steady h.rolling (fun i => h.origin (s.origin i)) s.len s.dst n

lemma social : t.Social :=
  fun _ s _ n => (h.winner s n).flat (h.atSpace _) s.src

end Theater.House

namespace Script.Play

variable {t : Script} (q : Play t r) (h : t.toTheater.House)

include h

/-- Steadiness on plain keys, for Trip. -/
lemma steady [PrismAPI] {k} (hp : t.plain r (.key k)) :
    (q.supplier k).Steady t.I.dust := by
  match k with
  | .nil a => exact nil_steady a.property
  | .win j => exact (h.winner ((q.m.scope j).mono (by gpay t)) (q.near j)).mono (by gpay t)
  | .mark (.mask u) => exact (h.origin (q.m.origin u)).mono (by gpay t)
  | .mark (.gate _) => exact False.elim hp
