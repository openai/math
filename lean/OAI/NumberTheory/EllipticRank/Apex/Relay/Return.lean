module
public import OAI.NumberTheory.EllipticRank.Apex.Relay.Ping
public import OAI.NumberTheory.EllipticRank.Apex.Relay.Apart
public import OAI.NumberTheory.EllipticRank.Apex.Relay.Bid
public import OAI.NumberTheory.EllipticRank.ANG.May

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Wind Set Filter
open LEX.Env
open Flow (Test)

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {E : ANG.Studio ι} {B : Beacon A E.a} {C : B.Coast}

open ANG hiding tap
namespace Ping

variable {f : A.Wire → E.Ω → ZMod 2}

open Beacon
variable [Fintype A.X] [Fintype A.Y]

def back (B : Beacon A E.a) (f : A.Wire → E.Ω → ZMod 2) : Exact E.Ω :=
  ∑ i, tap (f i) (B.depth i / E.D)

variable (g : B.Good) (h : Typed f)
include g h

/-- Split the raw bit for each probe into angular pieces.
Inside pieces by projecting an output again, exterior pieces on `S`.
Crucially we read, literally, raw minus exterior (by agreement). -/
private lemma angle (j : B.F.Entry) :
    ∃ S : Finset (Sector ι),
      (∀ k ∈ S, Disjoint (interior k.cone) {p | B.G.CoverZ (B.point j) p}) ∧
      ∀ R : Realm E, ∀ p, R.Holds (gate f) p →
        R.Holds (call B f j - ∑ k ∈ S, proj k (call B f j)) p := by
  have col := h.color (B := B) j
  obtain ⟨T,apart,covers,faces⟩ := mesh_sector (origin (call B f j)) A.sz
  have exp : Agree (call B f j) (∑ k ∈ T, proj k (call B f j)) :=
    resolution col.start apart (fun p hp _ => covers p (interior_subset hp))
  let fits (k : Sector ι) := ∃ z, B.G.gz z = B.point j ∧ k ≤ A.sz z
  refine ⟨{k ∈ T | ¬ fits k},?_,?_⟩
  · intro k m
    obtain ⟨m,n⟩ := Finset.mem_filter.mp m
    rw [Set.disjoint_left]
    rintro p hp ⟨z,eq,hz⟩
    exact Set.disjoint_left.mp ((faces k m z).resolve_left (fun l => n ⟨z,eq,l⟩)) hp hz
  · intro R p t
    apply (exp.sub (.refl _)).symm.holds
    rw [← Finset.sum_filter_add_sum_filter_not T fits,add_sub_cancel_right]
    refine .sum fun k m => ?_
    obtain ⟨-,z,eq,l⟩ := Finset.mem_filter.mp m
    exact (proj_nested col l).holds (proj_holds _ (proj_typed _ col).color
      ((agrees g h j z eq).symm.holds (t.map (· z))))

/-- Read raw-minus-exterior bits from gate taps; also, exterior itself
can be read at zero from inputs. Therefore use bid transfer. -/
lemma answer {v : FinEmb E.K two} (radar : ∀ C : B.Coast, Radar E.C v C)
    {τ : E.lex.Trace} {x : ℝ}
    (b : τ.Bid (mode v) (widen (tap (wire f) + tap (gate f) (beat / E.D))) x) :
    τ.Bid (mode v) (widen (back B f)) (x - (B.J.credit-B.toll)/E.Z) := by
  choose S d l using angle g h
  let C : B.Coast := ⟨S,d⟩
  let P : Cabin C E.Ω := ⟨f,fun j k => proj k (call B f j)⟩
  have ok : P.Legal
    | .inl i => h i
    | .inr q => proj_typed q.2 (h.color (B := B) q.1)
  have pick : τ.May (P.shore + P.near) (tap (wire f) + tap (gate f) (beat/E.D)) := by
    apply ANG.may
    intro R
    simp only [Cabin.shore,Cabin.near,tap,Realm.has_add,Realm.has_sum,Realm.has_tap]
    rintro ⟨w,t⟩
    constructor
    · rintro (i|q) -
      · exact w.map (· i)
      · change R.Holds (ANG.proj q.2 (call B f q.1)) (vert 0)
        exact proj_holds (b := R) (p := vert 0) (x := call B f q.1) q.2
          (Typed.color (B := B) h q.1) (Ping.held (p := vert 0) (B := B) (f := f) w q.1)
    · intro j _
      change R.Held (call B f j - ∑ k : S j, proj k (call B f j)) _
      rw [← Finset.attach_eq_univ, Finset.sum_attach _ (fun k => ANG.proj k (call B f j))]
      exact l j R _ t
  exact (Cabin.relay (radar C) ok ((b.freeW pick le_rfl).down Test.snd_le)).down
    (Test.widen_mono (show P.far ≤ _ from Test.snd_le))

end Ping
end OAI.NumberTheory.EllipticRank.Apex
