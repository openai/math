module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pays
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Playback

/-!
# Comparing bonuses by one pad
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {G : GGov g L}
variable {D : Depot L}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable {v : EraStock G} {p : Spark g} {A : Face}
variable {i : G.Pad U}

omit [Serre.Available] in
lemma Gov.Works.clock (hi : G.Works p A i) : i.tempo.Valid := hi.in_time

omit [Serre.Available] in
lemma Gov.Works.piece (hi : G.Works p A i) (f : V.Reindex U)
    {t : Tempo V} (s : i.tempo.Sync f t) :
    G.Works p A (i.piece f t) := by
  have cs : i.card.Sync f (i.piece f t).card := ⟨s,rfl,rfl⟩
  have ok := (Theme.Patch.ok_reindex f (Deck.sync_singleton cs)).mp hi.works
  exact Theme.Patch.fits (i := i.piece f t) (β := ⊤) hi.pal s.right ok

namespace Bonus

/-- Equality at a pad. -/
def Match (B C : Bonus D v) (p : Spark g) (A : Face) (i : G.Pad U)
    (d ν : I → Multiplier) : Prop :=
  B.read d ν p A i = C.read d ν p A i

/-- Constant parameters. -/
def Tie (B C : Bonus D v) (p : Spark g) (A : Face) (i : G.Pad U) : Prop :=
  ∀ h r, B.Match C p A i (fun _ => h) (fun _ => r)

variable {B C : Bonus D v} (hb : B.Regular p A) (hc : C.Regular p A)
include hb hc

lemma of_echo {d ν : I → Multiplier} (hi : G.Works p A i)
    (f : V.Reindex U) {t : Tempo V} (s : i.tempo.Sync f t)
    (m : B.Match C p A (i.piece f t) (d ∘ f) (ν ∘ f)) :
    B.Match C p A i d ν := by
  unfold Match at *
  have hj := hi.piece f s
  rw [← hb.echo f d ν hi hj s, ← hc.echo f d ν hi hj s, m]

lemma of_walk {d ν : I → Multiplier} (hi : G.Works p A i)
    {j : G.Pad U} (hj : G.Works p A j) (t : i.tempo ≤ j.tempo)
    (m : B.Match C p A j d ν) : B.Match C p A i d ν := by
  unfold Match at *
  rw [← hb.walk d ν hi hj t, ← hc.walk d ν hi hj t, m]

lemma fast (ci : U.CI) (d ν : I → Multiplier)
    {j : G.Pad V} (hj : G.Works p A j) (m : B.Tie C p A j) :
    B.Match C p A (j.piece (U.rightPlayback V).r (j.tempo.right U))
      (d ∘ Sigma.fst) (ν ∘ Sigma.fst) := by
  unfold Match
  have hh := hj.piece _ (hj.clock.sync_play (U.rightPlayback V))
  let f := UFrame.Reindex.id (U.bindConst V)
  have bu := hb.samples f (d ∘ Sigma.fst) (ν ∘ Sigma.fst) (fun _ => j.tempo)
    ci Function.bijective_id hh (.of_forall fun _ => hj)
    (.of_forall fun k => hj.clock.sample U k)
  have cu := hc.samples f (d ∘ Sigma.fst) (ν ∘ Sigma.fst) (fun _ => j.tempo)
    ci Function.bijective_id hh (.of_forall fun _ => hj)
    (.of_forall fun k => hj.clock.sample U k)
  refine bu.trans ((congrArg (Lab.Venue.bill _ _ _) (funext fun l => ?_)).trans cu.symm)
  exact m (d l) (ν l)

/-- A single station, constant durations and multipliers, suffices. -/
lemma of_tie {j : G.Pad V} (hj : G.Works p A j) (m : B.Tie C p A j)
    {d ν : I → Multiplier} (hi : G.Works p A i) : B.Match C p A i d ν := by
  have sy := hi.clock.sync_left (fun _ => V)
  let f := (U.leftPlayback fun _ => V).r
  exact of_echo hb hc hi f sy
    (of_walk hb hc (hi.piece f sy) (hj.piece _ (hj.clock.sync_play (U.rightPlayback V)))
      (Tempo.left_le_right hi.clock hj.clock) (fast hb hc hi.clock.ci d ν hj m))

/-- Return to a single spark. The pad needs both eligibilities. -/
lemma of_tie_unary {j : G.Pad V} (hj : G.Works p A j) (m : B.Tie C p A j)
    {d ν : I → Multiplier} (hi : G.Works p p.face i) (hi' : G.Works p A i) :
    B.Match C p p.face i d ν :=
  (hb.base d ν hi hi').symm.trans ((of_tie hb hc hj m hi').trans (hc.base d ν hi hi'))

end Bonus
end OAI.NumberTheory.Langlands.ArithmeticShtukas
