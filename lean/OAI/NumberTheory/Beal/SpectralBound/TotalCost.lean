module

public import OAI.NumberTheory.Beal.SpectralBound.Discriminant

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open WindowPrice Calibration Spectral Weighted
open NumberField Real OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {s : Input K}
  {q : ℕ} {A : Type} [Fintype A]
  (z : Scene s) (S : State s q A)

def Scene.change (v : FinPlace K) : ℝ :=
  Module.finrank ℚ K * (2 * s.band.len * z.t + (s.flag v).w * s.S v)

theorem Scene.charge_eq (v : FinPlace K) :
    charge s v = z.gain v + 4 * z.loss v - z.change v := by
  unfold charge summand gain change
  ring

/-- Old-slot bill. -/
def backlog : ℝ :=
  4 * s.band.width * s.band.len * S.h

/-- Depth-proportional slack required in recession. -/
def margin (g : Rate) : ℝ :=
  6 * S.P.angle.η * (Fintype.card (Letter s.m) * S.h + Module.finrank ℚ K) +
    g.r 40000 / S.top

/-- Final fixed cost of errors, in units of ε. -/
def Scene.penalty : ℝ :=
  (2 + 4 * Module.finrank ℚ K * s.band.width) + 1 +
    ∑ v ∈ z.small, (3 * v.place.weight + 1)

/-- Bounds on error terms and net ability to pay backlog. -/
structure Balanced (g : Rate) (ε : ℝ) : Prop where
  oldFee : S.κ * S.oldMarks.fee / S.denom ≤ ε
  fee : S.κ * S.marks.fee / S.denom ≤
    4 * Module.finrank ℚ K * s.band.width *
      (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε)) + ε
  low (v) : v ∈ z.small →
    margin S g * z.low - (z.low / S.top) * (z.change v + ε) ≤ ε
  solvency : ∃ P : Finset Nat.Primes, Disjoint z.small (overPrimes K P) ∧
    backlog S - ε ≤ ∑ p ∈ P, (S.rebate p - margin S g * Echo.depth s.band p)

structure Settled (g : Rate) (ε : ℝ) (m : ℕ) (C : TestPrice K)
    (W : FinPlace K → TestPrice K) : Prop where
  ready : Ready z S m (g.r 500000)
  record : Record z S m (g.r 500000) C W
  good : S.Good C z.U z.t z.small g ε m
  balanced : Balanced z S g ε

private theorem margin_identity (g : Rate) (l : ℝ) (h : 0 < S.top) :
    margin S g * l = capAt S l + l / S.top * (g.r 40000 - S.budget) := by
  unfold margin capAt State.budget
  field_simp
  ring

namespace Settled

variable {z S} {g : Rate} {ε : ℝ} {m : ℕ} {C : TestPrice K} {W : FinPlace K → TestPrice K}
  (h : Settled z S g ε m C W)
include h

/-- Recede from shallow marker depth to full depth with move taps. -/
private theorem recede (v : FinPlace K)
    (T : Test K S.P.env) (ht : T.Taps)
    {anchor change : ℝ}
    (moved : S.cost C (S.marks + T) ≤ anchor + change)
    (bare : S.cost C T ≤ anchor - S.budget + g.r 40000)
    {l saving : ℝ} (hn : 0 ≤ l) (hl : l ≤ S.top)
    (shallow_bound : S.cost (W v) (shallow S l) ≤ capAt S l - saving) :
    saving - change - (margin S g * l - l / S.top * change) ≤
      anchor - S.cost (W v) (S.marks + T) := by
  rw [margin_identity _ _ _ h.ready.top_pos]
  have r := h.record.recession v T ht l hn hl
  have hr0 := div_nonneg hn h.ready.top_pos.le
  have hr1 := sub_nonneg.mpr ((div_le_one h.ready.top_pos).mpr hl)
  linear_combination r + shallow_bound + (1-l/S.top)*moved + (l/S.top)*bare

theorem far_lower (v : FinPlace K) (hv : v ∉ z.small) :
    S.rebate v.resPrime - margin S g * Echo.depth s.band v.resPrime ≤
      S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.pureTest z.U z.t) := by
  simpa only [sub_zero, mul_zero] using!
    h.recede v _ (S.taps_taps _) (change := 0) (by rw [add_zero]; exact le_rfl) h.good.pureBare
      (Echo.depth_pos _ _).le ((Echo.depth_le ..).trans h.ready.far_le) (h.record.far v hv)

private theorem mixed_lower (v : FinPlace K) (hv : v ∈ z.small) :
    4 * z.loss v - z.change v - 2*ε ≤
      S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.mixTest z.U z.t v) := by
  have hm : S.cost C (S.mixTest z.U z.t v) ≤
      S.cost C (S.pureTest z.U z.t) + (z.change v + ε) := by
    rw [← add_assoc]
    exact h.good.mixed v hv
  refine le_trans ?_
    (h.recede v _ (S.taps_taps _) hm (h.good.mixedBare v hv)
      z.low_pos.le h.ready.low_le (h.record.near v hv))
  linear_combination h.balanced.low v hv

theorem near_lower (v : FinPlace K) (hv : v ∈ z.small) :
    v.place.weight * charge s v - (3 * v.place.weight + 1) * ε ≤
      v.place.weight *
        (S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.flagTest z.U z.t v)) := by
  have reserve : S.cost C S.archive + S.resCost .idle m (g.r 500000) ≤
      S.cost C (S.archivePlus m (g.r 500000)) + ε :=
    h.good.sharp
  have plus := (h.record.archivePlus v).trans h.balanced.oldFee
  have hw := v.place.weight_pos
  rw [z.charge_eq]
  linear_combination plus + v.place.weight *
    (reserve + h.record.archive v + h.record.exchange v hv + h.mixed_lower v hv)

private theorem neutral_rhs :
    S.cost C (S.pureTest z.U (z.t - s.band.width)) -
      S.cost C (S.pureTest z.U z.t) + S.κ * S.marks.fee / S.denom ≤
    targetR s + backlog S + (2 + 4 * Module.finrank ℚ K * s.band.width) * ε := by
  have hc := h.good.pure
  unfold State.b at hc
  unfold targetR backlog
  linear_combination hc + h.balanced.fee

theorem bound : targetL s ≤ targetR s + z.penalty * ε := by
  obtain ⟨P,hd,hb⟩ := h.balanced.solvency
  have small :
      targetL s - (∑ v ∈ z.small, (3 * v.place.weight + 1)) * ε ≤
      ∑ v ∈ z.small, v.place.weight *
        (S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.flagTest z.U z.t v)) := by
    rw [← z.sum_charge, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum h.near_lower
  have large :
      backlog S - ε ≤
      ∑ v ∈ overPrimes K P, v.place.weight *
        (S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.pureTest z.U z.t)) := by
    refine hb.trans ?_
    rw [← sum_overPrimes K]
    refine Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (h.far_lower v ?_) v.place.weight_pos.le
    exact fun hv' => Finset.disjoint_left.mp hd hv' hv
  have joint := (add_le_add small large).trans ((h.record.neutral _ hd).trans h.neutral_rhs)
  unfold Scene.penalty
  linear_combination joint

end Settled
end OAI.NumberTheory.Beal.SpectralBound
