module
public import OAI.NumberTheory.EllipticRank.Gate.Hinge.Triad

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

/-- Motor rate. -/
abbrev fuel (_ : Hinge p) := (t.lab r).rate (t.refinery r)

lemma sum_ht : ∑ z ∈ h.τ.roots, z.ht = p.ht + p.ht := by
  change ∑ z ∈ h.roots, _ = _
  rw [roots, Finset.sum_union h.dm,rods,Finset.sum_union h.dlr]
  rw [Finset.sum_singleton,Finset.sum_singleton,Finset.sum_singleton,
    h.left.height,h.right.height,h.motor.ht,t.refinery_height,add_zero]
  rfl

lemma bids {L R} (l : (Trace.start {h.left.root}).Good L)
    (r : (Trace.start {h.right.root}).Good R) (d) :
    h.τ.Bid none (L + R + tap h.gas d)
      ((Trace.start {h.left.root}).p L + (Trace.start {h.right.root}).p R + d * h.fuel) := by
  have g := l.enlarge r h.dlr
  have dm : Disjoint ((Trace.start {h.left.root}).enlarge {h.right.root}).roots {h.motor.root} :=
    h.dm
  have m := (g.enlarge (h.motor.good d) dm).bid
  rw [g.enlarge_p (h.motor.good d) dm,l.enlarge_p r h.dlr,h.motor.p_start,
    start_enlarge,start_enlarge] at m
  exact m

lemma triple (l r d) :
    h.τ.Bid none (tap h.x.sig l + tap h.y.sig r + tap h.gas d)
      (l*p.e + r*p.e + d*h.fuel) := by
  have i := h.bids (h.left.clear l) (h.right.clear r) d
  rw [h.left.price,h.right.price] at i
  exact i

lemma rolls (d) :
    h.τ.Bid none (t.run a h.x.sig + t.run a h.y.sig + tap h.gas d)
      (p.ramp + p.ramp + d*h.fuel) := by
  have i := h.bids (good_run _ _ (h.left.clear 0)) (good_run _ _ (h.right.clear 0)) d
  rw [h.left.price_run,h.right.price_run] at i
  exact i

lemma pair_to (d) : tap h.pair.sig d ≤ tap h.x.sig d + tap h.z.sig d :=
  Test.exact_le.mpr fun _ _ e => congrArg₂ (fun (x z : a.Label) i => (x i,z i))
    (e.eq Test.fst_le) (e.eq Test.snd_le)

lemma pair_x (d) : tap h.x.sig d ≤ tap h.pair.sig d :=
  Test.exact_le.mpr fun _ _ e =>
    congrArg (fun (q : (a.prod a).Label) i => (q i).1) (e.eq le_rfl)

lemma pair_z (d) : tap h.z.sig d ≤ tap h.pair.sig d :=
  Test.exact_le.mpr fun _ _ e =>
    congrArg (fun (q : (a.prod a).Label) i => (q i).2) (e.eq le_rfl)

lemma recover {C} (m : h.τ.Live C h.gas) (q : h.τ.Live C h.pair.sig) :
    h.τ.Knows h.start.deck C := by
  have l : h.τ.Live C h.x.sig := q.down (h.pair_x _)
  have z : h.τ.Live C h.z.sig := q.down (h.pair_z _)
  have b : h.τ.Live C h.push.sig := by
    rw [push,pm_sig,funext (fun x => pm_apply h.plus (h.gear.go h.x).sig x)]
    exact Live.map (pass_live _ h.x.tune l m) (pm h.plus)
  have k : h.τ.Live C h.y.sig := by
    have n : h.τ.Live C (h.z - h.push).sig := Live.map₂ z b (· - ·)
    simpa only [Hinge.z,add_sub_cancel_right] using n

  change h.τ.Knows (rootsTest h.roots 0) C
  rw [roots,rootsTest_union h.dm,rods,rootsTest_union h.dlr,
    rootsTest_singleton h.motor.root]
  exact .add (.add (l.down (h.left.over.covers 0)) (k.down (h.right.over.covers 0)))
    (m.down (h.motor.to_root 0))

/-- Fuel at -1, pair at 0; foot for a step. -/
def center := tap h.gas (-1) + tap h.pair.sig

lemma know_center : h.τ.Knows h.center h.start.deck :=
  .add (Live.tap h.gear.live _) h.pair.live

lemma center_knows : h.τ.Knows h.start.deck h.center :=
  h.recover (.blind (by simp [tap,center])) (.le Test.snd_le)

lemma center_good : h.τ.Good h.center :=
  h.start.good.transfer h.know_center h.center_knows

lemma center_H : h.τ.H h.center h.z.sig = h.z.H :=
  (H_congr h.start.good h.center_good h.z.live h.center_knows h.know_center).symm
