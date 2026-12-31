module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabS2Trail
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.GridProof
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.TrailProof

/-!
# Ancient orbits and ancient solutions

For stationary period data, we can sample an ancient solution at seams
to get a homogeneous past orbit, or stitch solutions together from an
orbit. Rate bounds transfer exactly at seams, and for the stitched solution
we recover a rate bound using the ordinary period slab estimate.
-/

set_option autoImplicit false

noncomputable section

section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.Ground SmoothBranching.Ground GridProof
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

theorem edge_zero {P : ℝ} : edge P 0 = 0 := by simp [edge]

theorem weight {α P : ℝ} (i : ℤ) :
    Green.weight (α * P) i = Real.exp (α * edge P i) := by
  rw [Green.weight, edge, mul_left_comm]

-- Green.Past works with all-time orbits (rate only on the past).

theorem continue_orbit {E : Type} [AddCommGroup E] [Module ℝ E] {x : ℤ → E}
    {M : Module.End ℝ E} (hx : ∀ i < 0, x (i + 1) = M (x i)) :
    ∃ y, Green.defect M y = 0 ∧ ∀ i ≤ 0, y i = x i := by
  let y (i : ℤ) := if i ≤ 0 then x i else (M ^ i.toNat) (x 0)
  have h₁ (i : ℤ) (hi : i ≤ 0) : y i = x i := ite_eq_left hi
  have h₂ (i : ℤ) (hi : 0 ≤ i) : y i = (M ^ i.toNat) (x 0) := by
    rcases hi.eq_or_lt with rfl|hi
    · simp [y]
    · exact ite_eq_right hi.not_ge
  refine ⟨y, Green.homogeneous_iff.mpr (fun i => ?_), h₁⟩
  rcases lt_or_ge i 0 with hi|hi
  · rw [h₁ (i + 1) (by omega), h₁ i hi.le, hx i hi]
  · rw [h₂ (i + 1) (by omega), h₂ i hi, show (i + 1).toNat = i.toNat + 1 by omega, pow_succ']
    rfl

variable {I : Type} [Fintype I] {l : Machine I} {c : Shop} {P s α : ℝ}

section

variable [RunAPI] (h : l.Stationary c P)
include h

omit [RunAPI] in
theorem state (s : ℝ) (i : ℤ) : c.state (E := I → ℝ) s (edge P i) = c.state s 0 :=
  h.seam_state s i

theorem pair_end {i : ℤ} {u : Ground (I → ℝ)} (hu : l.Sol c 20 (slit P i) 0 u) :
    u.pair (edge P (i + 1)) = l.monoMap c P (u.pair (edge P i)) := by
  rw [h.ready.eq_cycle (apart h.pos i) (h.aligned i) hu rfl]
  have hx := hu.pair_mem (left h.pos i)
  rw [state h] at hx
  rw [show edge P (i + 1) = (i + 1 : ℝ) * P by simp [edge]]
  exact h.cycle_one hx i

theorem sampled (hs : 20 ≤ s) {u : Ground (I → ℝ)} (hu : l.Trail c s α u)
    (i : ℤ) (hi : i ≤ 0) :
    u.pair (edge P i) ∈ Green.Past (c.state s 0) (l.monoMap c P) (α * P) := by
  have hm {j : ℤ} (hj : j ≤ 0) : edge P j ≤ 0 :=
    ((edges h.pos).monotone hj).trans edge_zero.le
  obtain ⟨y, he, hy⟩ := continue_orbit (x := fun j => u.pair (edge P j))
    (fun j hj => pair_end h ((trail_sol hu (hm (by omega))).of_le hs))
  obtain ⟨A, ha⟩ := hu.bound
  have hb : Green.past (c.state s 0) (α * P) y A := by
    refine ⟨by simpa using Phase.gauge_valid.nonneg (ha 0 le_rfl), fun j hj => ?_⟩
    rw [hy j hj, ← state h s j, weight]
    exact ⟨hu.fits _ (hm hj), ha _ (hm hj)⟩
  exact (Green.mem_past Shop.state_valid).mpr
    ⟨Green.advance i y, ⟨_, Green.window_advance hb i (fun _ hj => add_nonpos hj hi)⟩,
     by rw [Green.defect_advance, he, map_zero],
     by rw [Green.advance_apply, zero_add, hy i hi]⟩

theorem noTrail (hs : 20 ≤ s) (hz : l.Zero c P s α) : l.NoTrail c s α := by
  intro u hu t ht
  obtain ⟨i, hi⟩ : ∃ i, edge P i < t :=
    ⟨slabNo P t - 1, (edges h.pos (sub_one_lt _)).trans_le (under h.pos t).1⟩
  have hi' := hi.trans_le (mem_Iic.mp ht)
  have hm := sampled h hs hu i ((edges h.pos).le_iff_le.mp (hi'.le.trans edge_zero.ge))
  rw [hz, Submodule.mem_bot] at hm
  exact (h.ready.runs hi' (h.aligned i)).unique ((trail_sol hu le_rfl).of_le hs)
    .zero (by rw [hm, pair_zero]) ⟨hi.le, ht⟩

theorem realize (hw : l.Can c s univ) (hs : 20 ≤ s) {x : ℤ → Phase (I → ℝ)}
    (hx : (Green.past (c.state s 0) (α * P)).mem x) (he : Green.defect (l.monoMap c P) x = 0) :
    ∃ u, l.Trail c s α u ∧ u.pair 0 = x 0 := by
  obtain ⟨A, hA, hx⟩ := hx
  have hxm (i : ℤ) (hi : i ≤ 0) : (c.state 20 0).mem (x i) :=
    Shop.state_mem_of_le ⟨_, hx i hi⟩ hs
  have hm (i) : (c.state 20 (edge P i)).mem (x i) := by
    rw [state h]
    rcases le_total i 0 with hi|hi
    · exact hxm i hi
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, by omega⟩
      rw [Green.forward_zero he n]
      exact h.map_pow_mem (hxm 0 le_rfl) n
  let v (i : ℤ) := l.solve c (edge P i) (edge P (i + 1)) (x i, 0)
  have hv' (i) := h.ready.solve (apart h.pos i) (h.aligned i) (hm i) Shop.force_valid.zero_mem
  have hv (i) : l.Sol c 20 (slit P i) 0 (v i) := (hv' i).1
  have hi (i) : (v i).pair (edge P i) = x i := (hv' i).2
  obtain ⟨u, hu, hf, heq, hg⟩ := stitch h.basic h.pos h.periodic.aligned Shop.force_valid.zero_mem
    hv (fun i => by rw [pair_end h (hv i), hi, hi, Green.homogeneous_iff.mp he i])
  obtain ⟨C, hc⟩ := (hw.erase.mono (subset_univ _)).estimate h.pos Machine.aligned_zero
    (le_trans (by norm_num) hs)
  refine ⟨_, ⟨hu.mono (subset_univ _), hf.mono (subset_univ _), heq.mono (subset_univ _),
    C * A * Real.exp (|α| * P), ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨i, hit⟩ : ∃ i, t ∈ slit P i := ⟨_, under h.pos t⟩
    have hix : i ≤ 0 := (edges h.pos).le_iff_le.mp ((hit.1.trans ht).trans edge_zero.ge)
    have hp : l.Estimate c.erase s (edge P i) (edge P (i + 1)) C := by
      simpa [edge] using h.price hc i (subset_univ _)
    have hb := hp.hom (hv i).erase (A := A * _) (by rw [hi]; exact (hx i hix).2)
    rw [hg i hit]
    refine Phase.gauge_valid.mono (hb.pair t hit) ?_
    rw [weight, ← mul_assoc, mul_assoc (C * A), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hc.nonneg hA)
    rw [← sub_le_iff_le_add, show α * edge P i - α * t = -α * (t - edge P i) by ring]
    exact mul_le_mul (neg_le_abs _) ((sub_le_sub_right hit.2 _).trans length.le)
      (sub_nonneg.mpr hit.1) (abs_nonneg _)
  · simpa only [edge_zero] using (hg 0 (left h.pos 0)).trans (hi 0)

theorem zero (hw : l.Can c s univ) (hs : 20 ≤ s) (hn : l.NoTrail c s α) :
    l.Zero c P s α := by
  refine le_bot_iff.mp (fun y hy => ?_)
  obtain ⟨x, hx, he, rfl⟩ := (Green.mem_past Shop.state_valid).mp hy
  obtain ⟨u, hu, hu₀⟩ := realize h hw hs hx he
  have hp : (-1 : ℝ) < 0 := by norm_num
  have hb := (trail_sol hu le_rfl).class_one.pair_congr Class.zero (Span.Icc hp)
    ((hn hu).mono Icc_subset_Iic_self) (right_mem_Icc.mpr hp.le)
  rw [Submodule.mem_bot, ← hu₀, hb, pair_zero]

end

public theorem make [RunAPI] : TrailAPI where
  zero_iff h hw hs := ⟨noTrail h hs, zero h hw hs⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.TrailProof.make

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.TrailProof
