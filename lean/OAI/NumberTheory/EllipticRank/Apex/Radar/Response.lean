module
public import OAI.NumberTheory.EllipticRank.Apex.Radar.Mixer
public import OAI.NumberTheory.EllipticRank.Apex.Weave.Local
public import OAI.NumberTheory.EllipticRank.Apex.Weave.Book

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {S : Scene} {a : Chart S ι} {B : Beacon A a} {g : B.Good} {C : B.Coast}

variable {K α : Type} [Field K]

open Mist
namespace Beacon
open scoped Pointwise

namespace Cabin
open Sheet

variable [NumberField K] [Finite α] [Nonempty α] {P : Cabin C α} {d : ℝ}
variable {H : Config.Costs S K} {v : FinEmb K two} {R : Arena H v}
variable {M : Model.{1} S (Cp two)} {x : M.Symbol α}
variable {c : Config S K α} {ts : Multiset (ATest S (Cp two) α)}

local notation "F" => frame a
local notation "e" => M.act.e (frame a)
local notation "L" => Real.log 2

variable [Fintype A.Wire]

variable (r : g.Ready C d) (small : d ≤ 1/4)
variable (h : P.Shield d c) (acc : Accepts R c ts x) (ok : Valid c ts)
variable (j : B.F.Entry)
variable (tap : c.Holds (S.core beat) (P.air j))

local notation "Z" => B.J.Z j
local notation "b" => B.J.h (Sigma.fst j)

include r h acc ok tap

/-- On probe window: air tap covers threshold, exterior clears by separation. -/
lemma answer : High b (e Z (chord (B.joins j) (x.val ∘ P.pin))) := by
  have room : b ≤ L := (g.low j.1).trans (by unfold beat; linarith [show 0 < L by positivity])
  have k := ((P.mixed x j).weaken room).project (B.J.out j).cell
  rw [map_sub,map_add,map_sum] at k
  refine k.redo (.add ?_ (.sum ?_))
  · refine acc.wall ok (fun _ => unit_val _) ((h.air j).comp val)
      (dual ι (beat • Wind.coord none)) ?_ (B.J.out j).cell ?_
    · change c.Holds (here a _) _
      rw [here_vertical]; exact tap.comp val
    · intro t ht
      erw [dual_inner (beat • Wind.coord none) t]; exact g.level j t ht
  · intro y _
    have m := (h.clear r.pos acc ok (.inr ⟨j,y⟩)).project (B.J.out j).cell
    erw [map_sub,M.act.inter F (B.J.out j).cell (halo_cell _ r.pos),
      disjoint_iff_inter_eq_empty.mp (r.miss j y y.2).symm,M.act.empty,sub_zero] at m
    exact m.weaken room

include small

local notation "songJ" => song B.J (g.desk r.pos) P.pin j

/-- Still meets threshold using projected inputs, because sums into window
from halos must use assigned bands (so `local_pair` applies). -/
lemma receive : High b (e Z (x.eval songJ)) := by
  have hi : Z ⊆ (F).above 1 := fun t ht =>
    lt_trans (by linarith [g.tint.q_pos]) (g.margin j t (subset_closure ht)).2.1
  have above (k : Sector ι) : halo k d ⊆ (F).above (-(1/4)) := by
    intro t ht
    have p := Sector.pos ht
    rw [Pi.add_apply,tip_none,mom_none] at p
    change -(1/4) < t.fst
    linarith
  let z (i) := e (halo (A.color i) d) (x.val (P.pin i))
  have tone : High b (e Z (chord (B.joins j) z)) := by
    have dif : High L (chord (B.joins j) (x.val ∘ P.pin) - chord (B.joins j) z) :=
      .relative (P.sound x) (fun i => (P.sound x i).project (halo_cell _ r.pos))
        (h.focal r.pos acc ok) _
    have t := dif.project (B.J.out j).cell
    rw [map_sub] at t
    exact (t.weaken ((g.low j.1).trans (by unfold beat; linarith [show 0 < L by positivity]))).undo
      (answer r h acc ok j tap)
  convert tone using 1
  symm
  rw [chord,song,read_total _ x.eval (by simp [Model.Symbol.eval]) (by intros; rfl),map_sum,map_sum]
  refine Finset.sum_congr rfl fun ⟨i,k⟩ hp => ?_
  refine local_pair M.act (halo_cell _ r.pos) (halo_cell _ r.pos) (B.J.out j).cell
    zero_lt_one hi (above _) (above _) ((F).slab_cell (g.band i)) ((F).slab_cell (g.band k))
    (fun p pp q pq pz => ?_) (x.val (P.pin i)) (x.val (P.pin k))
  obtain ⟨l,u⟩ := r.capture j i k (mem_pairs.mp hp) p pp q pq pz
  exact ⟨l.1,u.1⟩

omit acc

/-- Add spectral test for this probe. -/
lemma free : R.cost c (ts + {ask B.J (g.desk r.pos) P.pin j}) ≤ R.cost c ts := by
  have held := ask_held B.J (g.desk r.pos) h.pin j
  refine (R.add_test ok held 0 0 (by simp) ?_).trans (by simp)
  obtain ⟨M,x,acc⟩ := receiver R ok
  simp only [ask,sub_zero,zero_mul,add_zero]
  intro U sub u y ry
  refine (acc.cut (w := songJ) held («F» := F) u).mpr ?_
  rcases U.eq_empty_or_nonempty with rfl|⟨q,hq⟩
  · rw [M.act.empty]; exact .zero
  have t := (receive r small h acc ok j tap).project u
  rw [M.act.inter F u (B.J.out j).cell,inter_eq_left.mpr sub] at t
  exact t.weaken (ry q hq)

end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
