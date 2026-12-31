module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopGlueAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.GridProof
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Matching through the echo

In the stationary chamber-machine framework (Setup: `Machine`, `Shop`, `RunAPI`).
For fixed inflow, i.e., differences supported away from the inner chamber,
terminal data are `monoMap` of initial data plus a `kick` from the force.
Thus a linear periodic wave problem is equivalent to the seam fixed point
equation. We also need the construction linear in joint data: `lap` solves
on one period then records that period repeated forever. Data satisfying
the seam condition give fully regular solutions; gluing follows by uniqueness
on overlapping double periods (`GridProof.stitch_sol`).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ground Stabilization.Branching.Ground

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

namespace Ha
open Stabilization.Branching.Ha

/-- Representative in `[0,P)`. -/
def cycleTime (P t : ℝ) : ℝ := t + (-(slabNo P t) : ℤ) * P

theorem cycleTime_mem {P : ℝ} (hp : 0 < P) (t : ℝ) : cycleTime P t ∈ Icc 0 P := by
  rw [cycleTime, Int.cast_neg, neg_mul, ← sub_eq_add_neg]
  exact ⟨sub_nonneg.mpr (slabNo_le hp _),
    (sub_lt_iff_lt_add'.mpr (lt_slabNo_add hp _)).le⟩

theorem cycleTime_periodic {P : ℝ} (hp : 0 < P) : Function.Periodic (cycleTime P) P := by
  intro t
  have e := slabNo_add hp t 1
  rw [Int.cast_one, one_mul] at e
  rw [cycleTime, cycleTime, e, neg_add, Int.cast_add, Int.cast_neg (n := 1), Int.cast_one,
    add_mul, neg_one_mul, add_comm _ (-P), ← add_assoc, add_neg_cancel_right]

end Ha

open SmoothBranching.Ha Stabilization.Branching.Ha

namespace Ground

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Ground E} {P : ℝ}

theorem pair_periodic (h : Function.Periodic u P) : Function.Periodic u.pair P := by
  intro t
  rw [← pair_advance, show advance P u = u from funext h]

theorem wave_period {s A : ℝ} (hp : 0 < P) (h : Function.Periodic u P)
    (hw : Wave s (Icc 0 P) u A) : Wave s univ u A := by
  refine ⟨(waveBall hw).nonneg, ?_, fun t _ => ?_⟩
  · intro t _ x
    have hs := (waveBall hw).smooth
    let a := (-slabNo P t : ℤ) * P
    have m : MapsTo (· + a) {t} (Icc 0 P) := mapsTo_singleton.mpr (cycleTime_mem hp t)
    have hh : (advance a u).Class 1 {t} := hs.advance m
    rw [show advance a u = u from funext (h.int_mul _)] at hh
    exact hh _ (mem_singleton t) _
  · simpa only [cycleTime, (pair_periodic h).int_mul _ _] using
      (waveBall hw).pair _ (cycleTime_mem hp t)

end Ground

namespace Ha.Machine
open Stabilization.Branching.Ha.Machine

variable {I : Type} [Fintype I]

/-- The forced contribution to the terminal data. -/
def kick (l : Machine I) (c : Shop) (P : ℝ) :
    Ground (I → ℝ) →ₗ[ℝ] Phase (I → ℝ) :=
  Ground.trace P ∘ₗ l.solve c 0 P ∘ₗ LinearMap.inr ℝ _ _

/-- Given initial pair and force, the solution on the period and then looped.
Unchecked data need not give a solution across the seam. -/
def lap (l : Machine I) (c : Shop) (P : ℝ) :
    Phase (I → ℝ) × Ground (I → ℝ) →ₗ[ℝ] Ground (I → ℝ) where
  toFun z t := l.solve c 0 P z (cycleTime P t)
  map_add' _ _ := funext fun _ => by rw [map_add]; rfl
  map_smul' _ _ := funext fun _ => by rw [map_smul]; rfl

variable {l : Machine I} {c : Shop} {P s : ℝ} {f u : Ground (I → ℝ)}
  {x : Phase (I → ℝ)}

theorem lap_periodic (hp : 0 < P) (z) : Function.Periodic (l.lap c P z) P :=
  fun t => congrArg (l.solve c 0 P z) (cycleTime_periodic hp t)

namespace Stationary
open Stabilization.Branching.Ha.Machine.Stationary

variable [RunAPI] (h : l.Stationary c P)
include h

theorem terminal (hs : 20 ≤ s) (hu : l.Sol c s (Icc 0 P) f u) :
    u.pair P = l.monoMap c P (u.pair 0) + l.kick c P f :=
  h.ready.endpoint h.pos aligned_zero (hu.of_le hs) rfl

theorem kick_mem (can : l.Can c s (Icc 0 P)) (hs : 20 ≤ s)
    (hf : (c.force s (Icc 0 P)).mem f) :
    (c.state s 0).mem (l.kick c P f) := by
  obtain ⟨sol, e⟩ := can.solve h.pos aligned_zero hs Shop.state_valid.zero_mem hf
  have t := h.terminal hs sol
  rw [e, map_zero, zero_add] at t
  rw [← t, ← h.end_state]
  exact sol.pair_mem (right_mem_Icc.mpr h.pos.le)

theorem periodic_match (hs : 20 ≤ s)
    (hu : l.Sol c s univ f u) (hp : Function.Periodic u P) :
    l.monoMap c P (u.pair 0) + l.kick c P f = u.pair 0 := by
  rw [← h.terminal hs (hu.mono (subset_univ _))]
  exact (zero_add P) ▸ (pair_periodic hp 0)

theorem eq_lap (hs : 20 ≤ s)
    (hu : l.Sol c s univ f u) (hp : Function.Periodic u P) :
    u = l.lap c P (u.pair 0, f) :=
  funext fun t => (hp.int_mul _ t).symm.trans
    (h.ready.eq_solve h.pos aligned_zero ((hu.of_le hs).mono (subset_univ _)) rfl
      (cycleTime_mem h.pos t))

open Stabilization.Branching.Ha.GridProof in
theorem lap_sol (can : l.Can c s (Icc 0 P)) (hs : 20 ≤ s)
    (hf : (c.force s univ).mem f) (hfp : Function.Periodic f P)
    (hx : (c.state s 0).mem x) (he : l.monoMap c P x + l.kick c P f = x) :
    l.Sol c s univ f (l.lap c P (x, f)) ∧ (l.lap c P (x, f)).pair 0 = x := by
  let v := l.solve c 0 P (x, f)
  obtain ⟨hv, ini⟩ := can.solve h.pos aligned_zero hs hx
    (Shop.force_mem_mono hf (subset_univ _))
  have fin : v.pair P = x := (h.terminal hs hv).trans (ini.symm ▸ he)
  let pieces (i : ℤ) := Ground.advance (edge P (-i)) v
  have a (i : ℤ) : edge P i + edge P (-i) = 0 := by simp [edge]
  have b (i : ℤ) : edge P (i+1) + edge P (-i) = P := by
    rw [edge_next, add_right_comm, a, zero_add]
  have shift (i : ℤ) : MapsTo (· + edge P (-i)) (slit P i) (Icc 0 P) :=
    fun _ ht => ⟨(a i).ge.trans (add_le_add_left ht.1 _),
      (add_le_add_left ht.2 _).trans (b i).le⟩
  have matchP (i) : (pieces i).pair (edge P (i+1)) =
      (pieces (i+1)).pair (edge P (i+1)) := by
    unfold pieces
    rw [pair_advance, pair_advance, b, a, fin, ini]
  have segments (i) : l.Sol c 20 (slit P i) f (pieces i) := by
    have sol := (hv.of_le hs).advance_period h.ready (h.periodic.int_mul (-i))
      (h.periodic_shop.int_mul (-i)) (shift i) (Delay.window_Icc (h.aligned i))
    rw [show Ground.advance _ f = f from funext (hfp.int_mul (-i))] at sol
    exact sol
  obtain ⟨_, hw⟩ := hv.wave
  obtain ⟨w, sol, pairs⟩ := stitch_sol h.basic h.pos h.periodic.aligned
    (Shop.force_mem_of_le hf hs) segments matchP (fun i => Wave_advance hw (shift i))
  have e : w = l.lap c P (x, f) := funext fun t =>
    congrArg Prod.fst (pairs _ (under h.pos t))
  rw [← e]
  refine ⟨sol, ?_⟩
  have eq : edge P 0 = 0 := by simp [edge]
  have t := pairs 0 (left h.pos 0)
  unfold pieces at t
  rwa [pair_advance, a, ini, eq] at t

theorem roundtrip (can : l.Can c s (Icc 0 P)) (hs : 20 ≤ s)
    (hf : (c.force s univ).mem f) (hfp : Function.Periodic f P) :
    ((c.state s 0).mem x ∧ l.monoMap c P x + l.kick c P f = x) ↔
    (∃ u : Ground (I → ℝ), Function.Periodic u P ∧ l.Sol c s univ f u ∧ u.pair 0 = x) := by
  constructor
  · rintro ⟨hx, he⟩
    exact ⟨_, lap_periodic h.pos _, h.lap_sol can hs hf hfp hx he⟩
  · rintro ⟨u, hper, hu, rfl⟩
    exact ⟨hu.pair_mem (mem_univ _), h.periodic_match hs hu hper⟩

end Stationary

open Ultra

/-- Estimate an echo's forced contribution. -/
theorem Plan.kick [RunAPI]
    {b : Budget} {l : Hy (Machine I)} {c : Hy Shop}
    {P : Hy ℝ} {r : ℝ}
    {R : Hy ℝ → Hy ℝ → Prop} [GRel R b] {d : Hy ℝ}
    {f : Hy (Ground (I → ℝ))}
    (h : Plan b l c r 0 P) (hs : 20 ≤ s) (he : Ev (l.Reaches r s))
    (hf : GBound R (c.force s (Icc 0 P)) f d) :
    GBound R (c.state s P) (l.kick c P f) d := by
  have vh : EvValid (c.state (E := I → ℝ) s 0) := Ev.of_forall Shop.state_valid
  have zero : GBound R (c.state s 0) (0 : Hy (Phase (I → ℝ))) d :=
    vh.zero
  apply (h.solve hs he zero hf).map
  filter_upwards [h.order, h.ready, hf.mem] with _ hp hr hf A hw
  have hu := (hr.solve hp aligned_zero Shop.state_valid.zero_mem
    (Shop.force_mem_of_le hf hs)).1
  have hz := right_mem_Icc.mpr hp.le
  have e := hu.class_one.trace_eq hz
  rw [show l.kick c P f = _ from e]
  exact ⟨hu.fits _ hz, hw.pair _ hz⟩

end Ha.Machine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
