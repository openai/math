module
public import OAI.NumberTheory.EllipticRank.Gate.Hinge.Toll
public import OAI.NumberTheory.EllipticRank.Gate.Hinge.Stable
public import OAI.NumberTheory.EllipticRank.Gate.Hinge.Loot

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

variable {q} {p : q.receipt.Entry} (v : Hinge p) {x : Pile t r q.paired}
variable (k : v.Loot x) (i : R.Ω)
variable (δ : ℝ) (h : ∀ i, (q.pile i).Steady δ)
include k h in
/-- Test entropy after cash: transfer bend, use noise steadiness. -/
lemma test_low :
    (q.duoDeck x i).ent / t.E r ≤
      2*q.receipt.ask i p + Fintype.card q.I * δ + t.s^8*(q.dst i).vol := by
  obtain ⟨m,d⟩ := Screen.fresh q v.roots
  obtain ⟨n,d'⟩ := Screen.fresh q (v.roots ∪ m.roots)
  obtain ⟨e,g⟩ := Finset.disjoint_union_left.mp d'
  have dis := Finset.disjoint_union_right.mpr ⟨d,e⟩
  let s := v.roots ∪ (m.roots ∪ n.roots)
  have f : v.roots ⊆ s := Finset.subset_union_left
  have l : m.roots ⊆ s := Finset.subset_union_left.trans Finset.subset_union_right
  have b : n.roots ⊆ s := Finset.subset_union_right.trans Finset.subset_union_right
  let X := v.left.sing (f v.l)
  let Y := v.right.sing (f v.r_mem)
  let G := gears v.motor (f v.m)
  let Z := Y + G.turn v.plus X
  let reply := ((X.pair (m.track l)).map (q.test i)).pair (((Z.pair (n.track b))).map (q.test i))
  have P : (X.pair Z).sig = v.pair.sig := by
    have z : Z.sig = v.z.sig := by
      change Y.sig + (pm v.plus (G.go X)).sig = _
      rw [pm_sig,v.z_sig]
      rfl
    exact congrArg (fun f u i => (X.sig u i, f u i)) z
  apply (k.fee (m.display.pair n.display g) dis (q.duo i)).trans
  rw [← P]
  have red : H₀ s ((t.enlist (q.dst i)).symm ∘ reply.sig) ≤ reply.H :=
    (good_roots ..).H_mono reply.live fun _ _ => congrArg _
  apply red.trans
  apply (G.bend_pair v.plus X Y _ _ (q.test i)).trans
  have first := m.response v.left (Finset.disjoint_left.mp d v.l) l (f v.l) i
  have second := screened m n v.motor (!v.plus) v.right i l b (f v.m) (f v.r_mem)
    g (Finset.disjoint_left.mp d v.m) (Finset.disjoint_left.mp e v.m)
    (Finset.disjoint_left.mp d v.r_mem) (Finset.disjoint_left.mp e v.r_mem) v.rm δ h
  exact add_le_add ((add_le_add first.le second).trans (by linarith only)) le_rfl

/-- Strict hinge absorption on every near-winning packet for a bill,
given stronger strictness for the fog. -/
lemma winner_steady (C : t.Rolling)
    (fog : ∀ i, (q.pile i).Steady (t.I.dust^64))
    (len : Fintype.card q.I ≤ t.I.H ^ 2)
    (dst : ∀ i, (q.dst i).vol ≤ t.I.H ^ 2)
    (near : q.receipt.Near p) :
    p.Steady (t.I.dust^8) := by
  intro v
  obtain ⟨x,k⟩ := v.collect
  refine q.squeeze x p C near k.cost k.rate _ k.drop (fun i => ?_)
  apply (test_low v k i _ fog).trans
  rw [add_assoc]
  apply add_le_add le_rfl
  gpay t [len,dst i,(q.dst i).vol_nonneg]
