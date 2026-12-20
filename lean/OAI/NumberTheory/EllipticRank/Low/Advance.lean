module
public import OAI.NumberTheory.EllipticRank.Low.Gauge
public import OAI.NumberTheory.EllipticRank.Low.Sleet

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

variable {r : Reel} (q : Cold r.C) {a : r.K.Wire}

def Cold.stamp (n : ℕ) := q.A * (n : ℝˢ)

theorem Cold.future {I : NSA.Obj} (f : I → r.C.Zone a) (hf : Legal f := by legal) :
    ∀ᶠ n in Filter.atTop, ∀ i, Quick (r := r) q.toCompiler (q.stamp n) (f i) := by
  suffices h : ∃ n, ∀ i, Quick (r := r) q.toCompiler (q.stamp n) (f i) by
    obtain ⟨n,k⟩ := h
    refine Filter.eventually_atTop.mpr ⟨n,fun m hm i => q.mono (k i) (fun _ => ?_)⟩
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) q.pos.le
  by_contra! bad
  choose v hv using bad
  obtain ⟨g,hg⟩ := extend_seq v
  obtain ⟨P,r',u,e⟩ := Testable.exists_retract (A := HFin horizonN)
  obtain ⟨n,w⟩ := q.supply (Z := fun p => f (g (hval (r' p)))) (by legal) (by legal)
  obtain ⟨j,hj⟩ : ∃ j : HFin horizonN, hval j = std n := by
    have h := horizonN_gt n
    standardize with h
    exact ⟨⟨n,h⟩,rfl⟩
  apply hv n
  rw [← hg,← hj,← e j]
  exact w.pull (fun _ => u j)

namespace Cold

theorem single (U : r.C.Zone a) :
    ∀ᶠ n in Filter.atTop, Quick (r := r) q.toCompiler (q.stamp n) U :=
  (q.future (fun _ : Probe.solo => U)).mono fun _ h => h (std PUnit.unit)

theorem future2 {I J : NSA.Obj.{0}}
    (f : I → J → r.C.Zone a) (hf : Legal f := by legal) :
    ∀ᶠ n in Filter.atTop, ∀ i j, Quick (r := r) q.toCompiler (q.stamp n) (f i j) :=
  (q.future (fun x : I ×ᵢ J =>
    f (ifst x) (isnd x))).mono fun _ h i j =>
      by simpa using h (ipair i j)

theorem future3 {I J K : NSA.Obj.{0}}
    (f : I → J → K → r.C.Zone a) (hf : Legal f := by legal) :
    ∀ᶠ n in Filter.atTop, ∀ i j k, Quick (r := r) q.toCompiler (q.stamp n) (f i j k) :=
  (q.future (fun x : I ×ᵢ J ×ᵢ K =>
    f (ifst x) (ifst (isnd x)) (isnd (isnd x)))).mono fun _ h i j k =>
      by simpa using h (ipair i (ipair j k))

theorem future4 {I J K L : NSA.Obj.{0}}
    (f : I → J → K → L → r.C.Zone a) (hf : Legal f := by legal) :
    ∀ᶠ n in Filter.atTop, ∀ i j k l, Quick (r := r) q.toCompiler (q.stamp n) (f i j k l) :=
  (q.future (fun x : I ×ᵢ J ×ᵢ K ×ᵢ L =>
    f (ifst x) (ifst (isnd x)) (ifst (isnd (isnd x))) (isnd (isnd (isnd x))))).mono fun _ h i j k l =>
      by simpa using h (ipair i (ipair j (ipair k l)))

end Cold

open Obj Cable

namespace Booth
variable (b : Booth) {w : b.W} {U : b.Q.C.Zone (core w)}

structure Fresh (b : Booth) {w : b.W} (U : b.Q.C.Zone (core w)) : Prop where
  has : (b.room w).Has U
  quick : Quick (r := b.reel) b.pair.cold.toCompiler b.s.start U

theorem fresh_cheap (k : b.Fresh U) : b.s.spool.Cheap (b.white U) := by
  constructor
  · intro _ i j _
    exact le_rfl
  · intro _ _ _ j _
    simp only [b.frame_white k.has]
    refine k.quick.fast.relax (fun i => ?_)
    change b.s.start ≤ b.s.budget (j i)
    unfold Shoot.budget
    linarith [(Shoot.bounds (j i)).1]

def ice (U : b.Q.C.Zone (core w)) (k : b.Fresh U) : b.C.Zone w :=
  b.s.spool.project b.t (b.white U) (b.fresh_cheap k).dubs

theorem hit_ice (k : b.Fresh U) : b.pale.Hit U (b.ice U k) :=
  ⟨k.has,b.s.spool.screens ..⟩

@[legal] theorem legal_ice : Legal (@ice b) := by unfold ice; legal

theorem beat (k : b.Fresh U) {u : b.C.Zone w} (e : b.pale.Hit U u) :
    (b.gauge.ht u).val ≤ₐ[b.L.v] (b.Q.ht U / b.s.unit).val := by
  have h := b.ht_vs _ (b.fresh_cheap k) e.screens
  rw [total_sum] at h
  simp only [b.frame_white k.has] at h
  rw [b.s.sum_const] at h
  rw [← mul_div_mul_left _ _ b.s.count_pos.ne']
  exact h

theorem beat_zero (k : b.Fresh U) {u : b.C.Zone w} (e : b.pale.Hit U u) (h : b.Q.ht U = 0) :
    b.gauge.ht u = 0 := by
  have w := b.beat k e
  rw [h,zero_div] at w
  rtrop [b.le,b.gauge.ht_nonneg u]

end Booth
