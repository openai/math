module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopGridAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Rules for period slabs and finite concatenations

Uses RunAPI.

* Carry prices and cycles through time translations.
* Factor a cycle through an intermediate time.
* Matching two pieces of an inhomogeneous solution.
* `Machine.Stationary`: baseline well-posedness and periodicity.
  Reduce cycles across repeated periods to powers.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

namespace Machine

structure Stationary (l : Machine I) (c : Shop) (P : ℝ) : Prop where
  pos : 0 < P
  periodic : l.Periodic P
  periodic_shop : c.Periodic P
  basic : l.Ready c threshold univ

/-- One-period monodromy map based at time zero. -/
abbrev monoMap (l : Machine I) (c : Shop) (P : ℝ) : Module.End ℝ (Phase (I → ℝ)) :=
  l.cycle c 0 P

variable {l : Machine I} {c : Shop} {r s C P p a z t : ℝ} {x : Phase (I → ℝ)}
  {u v f : Ground (I → ℝ)}

theorem shiftMaps (a z p : ℝ) : MapsTo (· + p) (Icc a z) (Icc (a + p) (z + p)) :=
  fun _ h => ⟨by simpa using h.1, by simpa using h.2⟩

section

variable [RunAPI]

theorem Estimate.of_advance (he : (l.advance p).Estimate (c.advance p) s a z C)
    (h : l.Ready c r (Icc (a + p) (z + p))) (ha : l.Aligned a) (hp : l.Aligned p) :
    l.Estimate c s (a + p) (z + p) C := by
  intro f u A d hu hx hf hd hb
  have hm := shiftMaps a z p
  have hg := he (hu.advance h hp hm (Delay.window_Icc ha)) (by rwa [pair_advance])
    (hf.imp fun _ hf => Shop.force_advance hf hm) (d := fun t => d (t + p)) (A := A)
    (hd.comp (continuous_id.add continuous_const).continuousOn hm) (fun _ ht => hb _ (hm ht))
  rw [intervalIntegral.integral_comp_add_right] at hg
  have hm' : MapsTo (· + -p) (Icc (a + p) (z + p)) (Icc a z) := by
    simpa using shiftMaps (a + p) (z + p) (-p)
  simpa only [Ground.advance_advance, neg_add_cancel, advance_zero_time] using Wave_advance hg hm'

theorem Ready.cycle_advance (h : l.Ready c r (Icc (a + p) (z + p)))
    (haz : a < z) (ha : l.Aligned a) (hp : l.Aligned p)
    (hx : (c.state 20 (a + p)).mem x) :
    (l.advance p).cycle (c.advance p) a z x = l.cycle c (a + p) (z + p) x := by
  have hr := shiftMaps a z p
  have hz : a + p < z + p := by simpa
  obtain ⟨hu, hi⟩ := h.solve hz (ha.add hp) hx Shop.force_valid.zero_mem
  have he := hu.advance h hp hr (Delay.window_Icc ha)
  rw [← h.eq_cycle hz (ha.add hp) hu hi,
    ← (h.advance hp hr).eq_cycle haz ha he ((pair_advance ..).trans hi), pair_advance]

theorem Ready.cycle_mem (h : l.Ready c r (Icc a z)) (haz : a < z) (ha : l.Aligned a)
    (hx : (c.state 20 a).mem x) :
    (c.state 20 z).mem (l.cycle c a z x) :=
  h.can20.cycle_mem haz ha le_rfl hx

theorem Ready.cycle_split (h : l.Ready c r (Icc a z))
    (h₁ : a < t) (h₂ : t < z) (ha : l.Aligned a) (ht : l.Aligned t)
    (hx : (c.state 20 a).mem x) :
    l.cycle c a z x = l.cycle c t z (l.cycle c a t x) := by
  have il : Icc a t ⊆ Icc a z := Icc_subset_Icc_right h₂.le
  have ir : Icc t z ⊆ Icc a z := Icc_subset_Icc_left h₁.le
  obtain ⟨hu, hi⟩ := h.solve (h₁.trans h₂) ha hx Shop.force_valid.zero_mem
  rw [← h.eq_cycle (h₁.trans h₂) ha hu hi]
  exact (h.mono ir).eq_cycle h₂ ht (hu.mono ir)
    ((h.mono il).eq_cycle h₁ ha (hu.mono il) hi)

theorem Can.glue (h : l.Can c s (Icc a z)) (hs : 20 ≤ s)
    (h₁ : a < t) (h₂ : t < z) (ha : l.Aligned a) (ht : l.Aligned t)
    (hf : (c.force s (Icc a z)).mem f)
    (hu : l.Sol c s (Icc a t) f u) (hv : l.Sol c s (Icc t z) f v)
    (hm : u.pair t = v.pair t) :
    ∃ w, l.Sol c s (Icc a z) f w ∧ EqOn w u (Icc a t) ∧ EqOn w v (Icc t z) := by
  have il : Icc a t ⊆ Icc a z := Icc_subset_Icc_right h₂.le
  have ir : Icc t z ⊆ Icc a z := Icc_subset_Icc_left h₁.le
  obtain ⟨hw, hi⟩ := h.solve (h₁.trans h₂) ha hs (hu.pair_mem (left_mem_Icc.mpr h₁.le)) hf
  have he := ((h.ready.mono il).runs h₁ ha).unique ((hw.of_le hs).mono il) (hu.of_le hs) hi
  exact ⟨_, hw, he, ((h.ready.mono ir).runs h₂ ht).unique ((hw.of_le hs).mono ir) (hv.of_le hs)
    (((hw.mono il).class_one.pair_congr hu.class_one (Span.Icc h₁) he
      (right_mem_Icc.mpr h₁.le)).trans hm)⟩

end

namespace Stationary

theorem erase (h : l.Stationary c P) : l.Stationary c.erase P :=
  ⟨h.pos, h.periodic, Shop.periodic_erase, h.basic.erase⟩

theorem ready (h : l.Stationary c P) : l.Ready c threshold (Icc a z) :=
  h.basic.mono (subset_univ _)

theorem aligned (h : l.Stationary c P) (i : ℤ) : l.Aligned (i * P) :=
  h.periodic.aligned.int_mul i

-- For state periodicity no machine is involved; use the general lemma.

end Stationary
end Machine

omit [Fintype I] in
theorem Shop.Periodic.state {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {c : Shop} {P : ℝ} (h : c.Periodic P) (s : ℝ) :
    Function.Periodic (c.state (E := E) s) P := by
  intro t; rw [← Shop.state_advance, h.advance]

namespace Machine

variable {l : Machine I} {c : Shop} {P s C α : ℝ} {x : Phase (I → ℝ)}

namespace Stationary

variable (h : l.Stationary c P)
include h

theorem seam_state (s : ℝ) (i : ℤ) :
    c.state (E := I → ℝ) s (i * P) = c.state s 0 := by
  simpa only [zero_add] using ((h.periodic_shop.state s).int_mul i) 0

theorem end_state (s : ℝ) : c.state (E := I → ℝ) s P = c.state s 0 := by
  simpa only [zero_add] using h.periodic_shop.state s 0

variable [RunAPI]

theorem price (he : l.Estimate c.erase s 0 P C) :
    l.Price c P s univ C := by
  intro i _
  have he' : (l.advance (i * P)).Estimate (c.erase.advance (i * P)) s 0 P C := by
    simpa only [(h.periodic.int_mul i).advance, (h.erase.periodic_shop.int_mul i).advance]
  simpa only [zero_add, add_mul, one_mul, add_comm P] using
    he'.of_advance h.erase.ready aligned_zero (h.aligned i)

theorem cycle_one (hx : (c.state 20 0).mem x) (i : ℤ) :
    l.cycle c (i * P) ((i + 1) * P) x = l.monoMap c P x := by
  have hm : (c.state 20 (0 + i * P)).mem x := by rw [zero_add, h.seam_state]; exact hx
  have he := h.ready.cycle_advance h.pos aligned_zero (h.aligned i) hm
  rw [(h.periodic.int_mul i).advance, (h.periodic_shop.int_mul i).advance,
    zero_add, add_comm P] at he
  rw [add_mul, one_mul]; exact he.symm

theorem map_mem (hx : (c.state 20 0).mem x) :
    (c.state 20 0).mem (l.monoMap c P x) :=
  h.end_state 20 ▸ h.ready.cycle_mem h.pos aligned_zero hx

theorem map_pow_mem (hx : (c.state 20 0).mem x) (n : ℕ) :
    (c.state 20 0).mem ((l.monoMap c P ^ n) x) := by
  induction n with
  | zero => rwa [pow_zero]
  | succ n ih => rw [pow_succ']; exact h.map_mem ih

theorem cycle_many (hx : (c.state 20 0).mem x) {i j : ℤ} (hij : i < j) :
    l.cycle c (i * P) (j * P) x = (l.monoMap c P ^ (j - i).toNat) x := by
  change i + 1 ≤ j at hij
  induction j, hij using Int.leInduction with
  | base =>
    rw [show (i + 1 - i).toNat = 1 by omega, pow_one, Int.cast_add, Int.cast_one]
    exact h.cycle_one hx i
  | succ j hij ih =>
    have hm : (c.state 20 (i * P)).mem x := by rwa [h.seam_state]
    have h₁ : i * P < j * P :=
      mul_lt_mul_of_pos_right (by exact_mod_cast (show i < j from hij)) h.pos
    have h₂ : j * P < (j + 1) * P :=
      mul_lt_mul_of_pos_right (lt_add_one _) h.pos
    rw [Int.cast_add, Int.cast_one,
      h.ready.cycle_split h₁ h₂ (h.aligned i) (h.aligned j) hm,
      ih, h.cycle_one (h.map_pow_mem hx _),
      show (j + 1 - i).toNat = (j - i).toNat + 1 by omega, pow_succ']
    rfl

theorem power_iff :
    l.Power c P s univ α C ↔ ∀ n : ℕ, 0 < n → ∀ ⦃x : Phase (I → ℝ)⦄ ⦃A : ℝ⦄,
      (c.state 20 0).mem x → Phase.gauge s x A →
      Phase.gauge s ((l.monoMap c P ^ n) x) (C * Real.exp (α * (n * P)) * A) := by
  constructor
  · intro hp n hn x A hm hx
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have he := hp hn' (subset_univ _) (by rw [h.seam_state]; exact hm) hx
    rw [h.cycle_many hm hn'] at he
    simpa using he
  · intro hp i j hij _ x A hm hx
    rw [h.seam_state] at hm
    rw [h.cycle_many hm hij]
    have hn : ((j - i).toNat : ℝ) = (j : ℝ) - i := by
      exact_mod_cast (show ((j - i).toNat : ℤ) = j - i by omega)
    rw [← sub_mul, ← hn]
    exact hp _ (by omega) hm hx

theorem map_bound (he : l.Estimate c s 0 P C) (hm : (c.state 20 0).mem x)
    {A : ℝ} (hx : Phase.gauge s x A) :
    Phase.gauge s (l.monoMap c P x) (C * A) := by
  obtain ⟨hu, hi⟩ := h.ready.solve h.pos aligned_zero hm Shop.force_valid.zero_mem
  have hy := he.hom hu (show Phase.gauge s _ A from hi.symm ▸ hx)
  rw [monoMap, ← h.ready.eq_cycle h.pos aligned_zero hu hi]
  exact hy.pair _ (right_mem_Icc.mpr h.pos.le)

theorem map_pow_bound (he : l.Estimate c s 0 P C) (hm : (c.state 20 0).mem x)
    {A : ℝ} (hx : Phase.gauge s x A) (n : ℕ) :
    Phase.gauge s ((l.monoMap c P ^ n) x) (C ^ n * A) := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ', pow_succ', mul_assoc]; exact h.map_bound he (h.map_pow_mem hm n) ih

theorem power_of_nilpotent (hw : l.Can c s univ) (hs : 20 ≤ s) {n : ℕ}
    (hn : ∀ x, (c.state s 0).mem x → (l.monoMap c P ^ n) x = 0) (α : ℝ) :
    ∃ C, l.Power c P s univ α C := by
  obtain ⟨C, he⟩ := (hw.mono (subset_univ _)).estimate h.pos aligned_zero
    (le_trans (by norm_num) hs)
  obtain ⟨R, hR⟩ := ((finite_Iic n).image
    (fun m : ℕ => C ^ m / Real.exp (α * (m * P)))).bddAbove
  refine ⟨max 0 R, h.power_iff.mpr (fun m _ x A hm hx => ?_)⟩
  have ha := Phase.gauge_valid.nonneg hx
  rcases le_total m n with hm'|hm'
  · refine Phase.gauge_valid.mono (h.map_pow_bound he hm hx m)
      (mul_le_mul_of_nonneg_right ?_ ha)
    exact (div_le_iff₀ (Real.exp_pos _)).mp
      ((hR (mem_image_of_mem _ hm')).trans (le_max_right _ _))
  · have hz := hn x (Shop.state_mem.mpr ⟨(Shop.state_mem.mp hm).1, _, hx⟩)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm'
    rw [hk, add_comm n, pow_add, Module.End.mul_apply, hz, map_zero]
    exact Phase.gauge_valid.zero_of_nonneg (by positivity)

end Stationary
end Machine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
