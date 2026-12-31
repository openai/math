module

public import OAI.NumberTheory.Langlands.BlochKato.Least.Ferry
import OAI.NumberTheory.Langlands.EN.Em.Complete

/-!
# Trim the raw catalyst until its small image is dominated

An order-compatible alternative to taking least feasible tuples
(SW D9 after grade-before-projection). Each step is exactly
the projected meet in the D9 argument; we need only this one
decreasing chain of feasible tuples.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
open Lab EN Filter Topology

namespace Least.Bridge

variable {K : LabelKit} {G H : Geo K} [EmCore G] [EmCore H]
  {Y : ALab K} (b : Bridge G H) (r : Em H Y)

def step (x : Em G Y) := b.down.em (b.up.em x ⊓ r)

def trim : ℕ → Em G Y
| 0 => b.down.em r
| n+1 => b.step r (trim n)

def trimmed := limUnder atTop (b.trim r)

omit [EmCore G] in
theorem step_le (x : Em G Y) : b.step r x ≤ x :=
  (b.down.mono inf_le_left).trans_eq (b.em_down_up x)

omit [EmCore G] in
theorem le_trim {x : Em G Y} (h : b.up.em x ≤ r) (n : ℕ) : x ≤ b.trim r n := by
  induction n with
  | zero => exact (b.em_down_up _).ge.trans (b.down.mono h)
  | succ n ih => exact (b.em_down_up _).ge.trans (b.down.mono (le_inf (b.up.mono ih) h))

omit [EmCore G] in
theorem anti : Antitone (b.trim r) :=
  antitone_nat_of_succ_le fun _ => b.step_le _ _

private theorem converge {x y : Em G Y} (f : ℕ → Em G Y) (ha : Antitone f)
    (lo : ∀ n, x ≤ f n) (hi : ∀ n, f n ≤ y) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) := by
  have bd : BddBelow (Set.range (fun n => rk (f n))) :=
    ⟨rk x, by rintro _ ⟨n,rfl⟩; exact rk_mono (lo n)⟩
  have c : CauchySeq f := by
    obtain ⟨t,tn,h⟩ := Em.exists_le_translate x y
    apply cauchySeq_of_le_tendsto_0' (fun n => √(t * (rk (f n) - ⨅ i, rk (f i))))
    · intro n m le
      rw [dist_comm]
      apply Real.le_sqrt_of_sq_le
      apply (Em.ordered_sq tn (ha le) ((hi _).trans (h.trans
        ((Em.translate_le_translate _).mpr (lo _))))).trans
      exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (ciInf_le bd _)) tn
    · simpa using (((tendsto_atTop_ciInf (rk_mono.comp_antitone ha) bd).sub_const
        (⨅ i, (rk ∘ f) i)).const_mul t).sqrt
  obtain ⟨a,_,k⟩ := Em.isComplete_Icc x y _ c
    (le_principal_iff.mpr (mem_map.mpr <| mem_of_superset univ_mem (fun n _ => ⟨lo n, hi n⟩)))
  change Tendsto f atTop (𝓝 a) at k
  rwa [k.limUnder_eq]

theorem trim_tendsto : Tendsto (b.trim r) atTop (𝓝 (b.trimmed r)) := by
  obtain ⟨_,_,_,h,_⟩ := r.bounded
  exact converge _ (b.anti _) (b.le_trim r ((b.up.em_c _ _).le.trans h))
    (fun n => b.anti r (Nat.zero_le n))

omit [EmCore G] in
theorem step_lip : LipschitzWith 1 (b.step r) := by
  refine .of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  exact (b.shrinks (b.up.em x ⊓ r).state (b.up.em y ⊓ r).state).trans (by
    apply le_of_sq_le_sq _ dist_nonneg
    rw [Em.dist_state]
    apply le_trans (le_add_of_nonneg_right (sq_nonneg _))
    apply (Em.sort_dist ..).trans
    have d : dist (b.up.em x) (b.up.em y)^2 = 1 * dist x y^2 := b.like.scale _ _
    simp [d])

theorem step_trimmed : b.step r (b.trimmed r) = b.trimmed r := by
  apply tendsto_nhds_unique (((b.step_lip _).continuous.tendsto _).comp (b.trim_tendsto r))
  exact (b.trim_tendsto r).comp (tendsto_add_atTop_nat 1)

theorem up_trimmed_le : b.up.em (b.trimmed r) ≤ r := by
  apply inf_eq_left.mp
  refine eq_of_le_of_rk_ge inf_le_left ?_
  have h := congrArg rk (b.step_trimmed r)
  simpa [Em.rk_eq, step] using h.ge

theorem le_trimmed {x : Em G Y} : x ≤ b.trimmed r ↔ b.up.em x ≤ r :=
  ⟨fun h => (b.up.mono h).trans (b.up_trimmed_le _),
    fun h => ge_of_tendsto' (b.trim_tendsto _) (b.le_trim r h)⟩

variable {r} {l u : ℝ}

omit [EmCore G] in
theorem trim_caps (h : Caps Y r.state l u) (n) : Caps Y (b.trim r n).state l u := by
  rw [Em.caps_iff] at *
  refine ⟨h.1, b.le_trim _ ((b.up.em_c _ _).le.trans h.2.1) _,
    (b.anti r (Nat.zero_le n)).trans ?_⟩
  exact (b.down.mono h.2.2).trans (b.down.em_c _ _).le

theorem trimmed_caps (h : Caps Y r.state l u) : Caps Y (b.trimmed r).state l u := by
  rw [Em.caps_iff] at *
  refine ⟨h.1, (b.le_trimmed r).mpr ((b.up.em_c _ _).le.trans h.2.1), ?_⟩
  rw [← b.em_down_up (b.trimmed r)]
  exact (b.down.mono ((b.up_trimmed_le _).trans h.2.2)).trans (b.down.em_c _ _).le

end Least.Bridge

end OAI.NumberTheory.Langlands.BlochKato
