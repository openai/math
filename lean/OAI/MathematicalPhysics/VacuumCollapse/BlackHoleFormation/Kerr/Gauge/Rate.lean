module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Feed

/-!
# The feedback rate on a whole timeline

For constructing ancient limits.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge

set_option autoImplicit false
noncomputable section

open SmoothBranching
open SmoothBranching.CEFE Thread
open Filter Set
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Topology ContDiff

lemma IsTick.neg_nat {T : ℝ} (h : IsTick T) (hlt : T < 32) :
    ∃ i : ℕ, T = -tick i := by
  obtain ⟨j, rfl⟩ := h
  have : (j : ℝ) < 1 := by linarith only [hlt]
  have hj : j < 1 := by exact_mod_cast this
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -j by omega)
  refine ⟨i, ?_⟩
  rw [neg_eq_iff_eq_neg.mp hi, Int.cast_neg, Int.cast_natCast, tick, mul_neg]

lemma IsTick.separate {T T' : ℝ} (h : IsTick T) (h' : IsTick T') (hlt : T < T') :
    T + 32 ≤ T' := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, rfl⟩ := h'
  have : (i : ℝ) < j := by linarith only [hlt]
  have hij : i + 1 ≤ j := Int.add_one_le_iff.mpr (by exact_mod_cast this)
  have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  linarith only [this]

variable [Ctrl] (a : V 4 → Frm TAlg)

def mkRate (t : ℝ) : V 4 :=
  let T := (exists_tick t).choose
  bump (t - T) • Ctrl.measure (snapshot a T)

omit [Ctrl] in
private lemma off {T T' t : ℝ} (h : IsTick T) (h' : IsTick T') (hne : T ≠ T')
    (ht : t ∈ Icc (T'-1) (T'+33)) : bump (t - T) = 0 := by
  apply bump_zero
  rcases hne.lt_or_gt with hlt|hgt
  · right
    linarith only [h.separate h' hlt, ht.1]
  · left
    linarith only [h'.separate h hgt, ht.2]

lemma mkRate_eventuallyEq {T t : ℝ} (h : IsTick T) (ht : t ∈ Icc T (T+32)) :
    mkRate a =ᶠ[𝓝 t] fun s => bump (s-T) • Ctrl.measure (snapshot a T) := by
  refine mem_of_superset (overlap_mem ht) ?_
  intro s hs
  let T' := (exists_tick s).choose
  have h' : IsTick T' := (exists_tick s).choose_spec.1
  have hs' : s ∈ Icc (T'-1) (T'+33) :=
    mem_of_mem_nhds (overlap_mem (exists_tick s).choose_spec.2)
  change bump (s-T') • Ctrl.measure (snapshot a T') =
    bump (s-T) • Ctrl.measure (snapshot a T)
  rcases eq_or_ne T' T with e|e
  · rw [e]
  rw [off h' h e hs, off h h' e.symm hs', zero_smul, zero_smul]

lemma mkRate_eq {T t : ℝ} (h : IsTick T) (ht : t ∈ Icc T (T+32)) :
    mkRate a t = bump (t-T) • Ctrl.measure (snapshot a T) :=
  (mkRate_eventuallyEq a h ht).self_of_nhds

lemma mkRate_cd : ContDiff ℝ ∞ (mkRate a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  obtain ⟨T, h, ht⟩ := exists_tick t
  refine ContDiffAt.congr_of_eventuallyEq ?_ (mkRate_eventuallyEq a h ht)
  exact (bump_cd.contDiffAt.comp t (contDiffAt_id.sub contDiffAt_const)).smul contDiffAt_const

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge
