module
public import OAI.NumberTheory.EllipticRank.Gate.Bridge.Link
public import OAI.NumberTheory.EllipticRank.Gate.Lesson.DPI
public import OAI.NumberTheory.EllipticRank.Gate.Cash.Bill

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

namespace Bill
variable {R : Inv.Roll} (q : Bill t r R)

/-- Seats providing a bill's noise. -/
abbrev Screen := (t.lab r).Roster q.stack

namespace Screen
variable {q} (w : q.Screen)

abbrev lane (j) : (q.pile j).Seat := w.seat j

abbrev fog : t.Ω r → q.fogs.Label := q.sign ∘ w.vec

lemma fog_inj : Function.Injective q.sign := by
  intro _ _ e
  exact funext fun j => (q.pile j).packet.inj (congrFun (q.transpose.injective e) j)

lemma display : Display w.roots w.fog q.haze :=
  ⟨_,w,q.sign,rfl,rfl,q.haze_stack⟩

lemma over : Over w.roots w.fog :=
  ⟨w.display.live,fun d => (w.feed_vec d).trans (Test.exact_le.mpr fun _ _ e =>
    fog_inj (e.eq le_rfl))⟩

lemma rate : H₀ w.roots w.fog = ∑ j, (q.pile j).e :=
  w.display.price.trans q.haze_entropy

lemma tune : t.Tune q.fogs w.fog := Tune.pi fun j => (w.lane j).tuned

abbrev track {s} (l : w.roots ⊆ s) : (t.clean r s).Track q.fogs :=
  ⟨w.fog,w.tune,L₀_sub l w.over.live⟩

variable {p : q.receipt.Entry} (v : p.Seat) (m : v.root ∉ w.roots)

include m in
lemma price (i) :
    H₀ ({v.root} ∪ w.roots) (fun u => q.eat i (v.note u,w.fog u)) = q.receipt.ask i p := by
  rw [Receipt.ask,← q.eat_deck]
  exact ((v.display.pair w.display (by simpa)).push (q.eat i)).price

include m in
/-- Ordinary bill objective's test entropy played out at clean start. -/
lemma response {s} (l : w.roots ⊆ s) (k : v.root ∈ s) (i) :
    (((v.sing k).pair (w.track l)).map (q.test i)).H = q.receipt.ask i p := by
  rw [← w.price v m i]
  exact H₀_subset (Finset.union_subset
    (Finset.singleton_subset_iff.mpr k) l)
    ((v.display.pair w.display (by simpa)).push (q.eat i)).live

lemma fresh (q : Bill t r R) (s : Finset (t.lab r).Root) :
    ∃ w : q.Screen, Disjoint s w.roots := Batch.exists_fresh _ _
