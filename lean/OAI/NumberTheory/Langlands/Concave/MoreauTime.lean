module

public import OAI.NumberTheory.Langlands.Concave.MoreauEnvelope
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Time estimates, semigroup of envelopes and proximal resolvent identity
-/

public section

open Set Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.Concave

variable {X : Type*} [PseudoMetricSpace X] [CAT0 X] [CompleteSpace X]
variable (f : Concave X) {s t : ℝ}

private lemma frac {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    0 ≤ 1 - s/t ∧ 1 - s/t ≤ 1 := by
  have ht := hs.trans_le hst
  exact ⟨sub_nonneg.mpr ((div_le_one ht).mpr hst), sub_le_self _ (by positivity)⟩

lemma M_resolvent (hs : 0 < s) (hst : s ≤ t) (x : X) :
    f.M s (interp x (f.prox t x) (1 - s/t)) =
      f.M t x + (t-s) * (dist x (f.prox t x) / t)^2 / 2 := by
  have ht := hs.trans_le hst
  obtain ⟨a, b⟩ := frac hs hst
  let y := interp x (f.prox t x) (1 - s/t)
  rw [← sub_eq_iff_eq_add']
  apply le_antisymm
  · apply (f.M_sub_le ht hs x y).trans
    apply le_of_eq
    unfold y
    rw [dist_comm x (interp ..), dist_interp_left _ _ a b]
    field_simp
    ring
  · apply le_trans _ (f.M_lower ht hs x y)
    apply le_of_eq
    unfold y
    rw [dist_interp_right _ _ a b, sub_sub_cancel]
    field_simp

lemma dist_prox_resolvent (hs : 0 < s) (hst : s ≤ t) (x : X) :
    dist (f.prox s (interp x (f.prox t x) (1 - s/t))) (f.prox t x) = 0 := by
  have ht := hs.trans_le hst
  obtain ⟨a, b⟩ := frac hs hst
  apply f.dist_prox_eq_zero hs _ (f.prox_mem ht x)
  rw [f.M_resolvent hs hst x, f.M_eq ht x, dist_interp_right _ _ a b, sub_sub_cancel]
  apply le_of_eq
  field_simp
  ring

lemma dist_prox_time (hs : 0 < s) (hst : s ≤ t) (x : X) :
    dist (f.prox s x) (f.prox t x) ≤ (1 - s/t) * dist x (f.prox t x) := by
  let y := interp x (f.prox t x) (1 - s/t)
  obtain ⟨a, b⟩ := frac hs hst
  calc
    _ ≤ dist (f.prox s x) (f.prox s y) + dist (f.prox s y) (f.prox t x) := dist_triangle ..
    _ ≤ dist x y + 0 := add_le_add (f.dist_prox hs x y) (f.dist_prox_resolvent hs hst x).le
    _ = _ := by rw [add_zero, dist_comm]; exact dist_interp_left _ _ a b

lemma speed_anti (hs : 0 < s) (hst : s ≤ t) (x : X) :
    dist x (f.prox t x) / t ≤ dist x (f.prox s x) / s := by
  rw [le_div_iff₀ hs]
  linear_combination dist_triangle x (f.prox s x) (f.prox t x) + f.dist_prox_time hs hst x

lemma dist_prox_time_le (hs : 0 < s) (ht : 0 < t) (x : X) :
    dist (f.prox s x) (f.prox t x) ≤ |s-t| * (dist x (f.prox t x) / t) := by
  rcases le_total s t with h|h
  · apply (f.dist_prox_time hs h x).trans
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact le_of_eq (by field_simp; ring)
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    apply (f.dist_prox_time ht h x).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (f.speed_anti ht h x) (sub_nonneg.mpr h))
    exact le_of_eq (by field_simp)

lemma displacement_mono (hs : 0 < s) (hst : s ≤ t) (x : X) :
    dist x (f.prox s x) ≤ dist x (f.prox t x) := by
  rcases hst.eq_or_lt with rfl|h
  · exact le_rfl
  have ht := hs.trans h
  apply le_of_sq_le_sq _ dist_nonneg
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr h)).mp
  have h₁ := f.M_lower hs ht x x
  have h₂ := f.M_lower ht hs x x
  field_simp at h₁ h₂
  linear_combination h₁ + h₂

lemma val_prox_mono (hs : 0 < s) (hst : s ≤ t) (x : X) :
    f (f.prox s x) ≤ f (f.prox t x) := by
  have ht := hs.trans_le hst
  have h := f.le_M ht x (f.prox_mem hs x)
  rw [f.M_eq ht] at h
  apply (sub_le_sub_iff_right _).mp (h.trans ?_)
  gcongr
  exact f.displacement_mono hs hst x

lemma M_step (hs : 0 < s) (ht : 0 < t) (x y : X) :
    f.M s y - dist x y^2 / (2*t) ≤ f.M (s+t) x := by
  have h := f.M_sub_le (add_pos hs ht) hs x y
  rw [show s - (s+t) = -t by ring] at h
  let v := dist x (f.prox (s+t) x) / (s+t)
  change _ ≤ v * dist x y + -t * v^2 / 2 at h
  field_simp
  linear_combination 2*t*h + sq_nonneg (dist x y - t*v)

lemma M_step_eq (hs : 0 < s) (ht : 0 < t) (x : X) :
    let y := interp x (f.prox (s+t) x) (t/(s+t))
    f.M s y - dist x y^2 / (2*t) = f.M (s+t) x := by
  have hr := add_pos hs ht
  have h := le_add_of_nonneg_right (a := s) ht.le
  obtain ⟨a, b⟩ := frac hs h
  dsimp only
  rw [show t/(s+t) = 1 - s/(s+t) by field_simp; ring, dist_comm,
    dist_interp_left _ _ a b, f.M_resolvent hs h]
  field_simp
  ring

lemma M_semigroup (hs : 0 < s) (ht : 0 < t) (x : X) :
    (f.envelope hs).M t x = f.M (s+t) x := by
  apply le_antisymm
  · exact (f.envelope hs).M_le (fun y _ ↦ f.M_step hs ht x y)
  · exact (f.M_step_eq hs ht x).ge.trans ((f.envelope hs).le_M ht x (mem_univ _))

lemma dist_prox_envelope (hs : 0 < s) (ht : 0 < t) (x : X) :
    dist ((f.envelope hs).prox t x) (interp x (f.prox (s+t) x) (t/(s+t))) = 0 :=
  (f.envelope hs).dist_prox_eq_zero ht x (mem_univ _)
    ((f.M_semigroup hs ht x).le.trans (f.M_step_eq hs ht x).ge)

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ} {u : ι → X} {x : X}

lemma tendsto_prox (ht : 0 < t) (hr : Tendsto r l (𝓝 t)) (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun i ↦ f.prox (r i) (u i)) l (𝓝 (f.prox t x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (hu.dist tendsto_const_nhds (b := x)).add
    ((hr.sub_const t).abs.mul_const (dist x (f.prox t x) / t))
  rw [dist_self, sub_self, abs_zero, zero_mul, add_zero] at h
  apply squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) _ h
  filter_upwards [hr.eventually (lt_mem_nhds ht)] with i hi
  exact (dist_triangle ..).trans (add_le_add (f.dist_prox hi _ _) (f.dist_prox_time_le hi ht x))

lemma tendsto_M (ht : 0 < t) (hr : Tendsto r l (𝓝 t)) (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun i ↦ f.M (r i) (u i)) l (𝓝 (f.M t x)) := by
  let p := f.prox t x
  let L y s := dist x p^2 / (2*t) - dist y p^2 / (2*s)
  let U y s := dist x p/t * dist x y + (s-t) * (dist x p/t)^2 / 2
  have lo : Tendsto (fun i ↦ L (u i) (r i)) l (𝓝 (L x t)) :=
    tendsto_const_nhds.sub (((hu.dist tendsto_const_nhds).pow 2).div (hr.const_mul 2) (by positivity))
  have hi : Tendsto (fun i ↦ U (u i) (r i)) l (𝓝 (U x t)) :=
    ((tendsto_const_nhds.dist hu).const_mul _).add (((hr.sub_const _).mul_const _).div_const 2)
  rw [show L x t = 0 by unfold L; ring] at lo
  rw [show U x t = 0 by simp [U]] at hi
  rw [← tendsto_sub_nhds_zero_iff]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [hr.eventually (lt_mem_nhds ht)] with i hi using f.M_lower ht hi x _
  · filter_upwards [hr.eventually (lt_mem_nhds ht)] with i hi using f.M_sub_le ht hi x _

end OAI.NumberTheory.Langlands.Concave

namespace OAI.NumberTheory.Langlands.Concave

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X]
variable (f : Concave X) {s t : ℝ}

lemma prox_resolvent (hs : 0 < s) (hst : s ≤ t) (x : X) :
    f.prox s (interp x (f.prox t x) (1 - s/t)) = f.prox t x :=
  dist_eq_zero.mp (f.dist_prox_resolvent hs hst x)

lemma prox_envelope (hs : 0 < s) (ht : 0 < t) (x : X) :
    (f.envelope hs).prox t x = interp x (f.prox (s+t) x) (t/(s+t)) :=
  dist_eq_zero.mp (f.dist_prox_envelope hs ht x)

end OAI.NumberTheory.Langlands.Concave
