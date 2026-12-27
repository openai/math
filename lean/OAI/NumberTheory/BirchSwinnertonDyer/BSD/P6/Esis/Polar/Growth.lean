module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Lens.Rim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Polynomial sector bounds for completed kernels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology Matrix
open scoped ContDiff ComplexConjugate


open Sector Complex Set MeasureTheory

namespace Puffy

variable {α : Type*} {S : Set α} {f g : α → ℂ → ℂ}

lemma add (h : Puffy S f) (k : Puffy S g) : Puffy S (fun a z => f a z + g a z) := by
  obtain ⟨n,h⟩ := h
  obtain ⟨m,k⟩ := k
  exact ⟨max n m, (h.mono (le_max_left ..)).add (k.mono (le_max_right ..))⟩

lemma «conj» (h : Puffy S f) : Puffy S (fun a z => conj (f a z)) := by
  obtain ⟨n,h⟩ := h
  exact ⟨n,h.conj⟩

lemma compact [TopologicalSpace α] {u : α → ℂ} (hS : IsCompact S) (hu : ContinuousOn u S) :
    Puffy S (fun a _ => u a) := by
  obtain ⟨C,k⟩ := hS.exists_bound_of_continuousOn hu
  exact bounded C (fun _ _ => aestronglyMeasurable_const) fun a ha _ _ => k a ha

end Puffy

variable {D : ℕ} [NeZero D] (j : ℤ) (c : Tile D → ℂ)

namespace Lens

def residue (z : ℂ) (t : ℝ) : ℂ :=
  let θ := (body j c z).theta j.natAbs t 0
  (if 1 < t then θ - c 0 * 0^j.natAbs else 0) +
  (if t ∈ Ioo 0 1 then
    θ - traceConst D j * ↑(t ^ (-((j.natAbs:ℝ)+1))) * (aurora c 0 * 0^j.natAbs) else 0)

def field (s z : ℂ) := mellin (residue j c z) (offset j s)

lemma field_eq {z : ℂ} (hz : 0 < z.im) (s) :
    field j c s z = (panel j c hz).symm.Λ₀ (offset j s) := by
  unfold field WeakFEPair.Λ₀
  congr 1
  funext t
  rw [WeakFEPair.f_modif,(front j c hz).heat,(front j c hz).center_eq,(front j c hz).k,
    WeakFEPair.symm_g₀,(back j c hz).center_eq,WeakFEPair.symm_ε,panel_eps]
  simp [residue, indicator, traceConst]

lemma residue_meas : Measurable (Function.uncurry (residue j c)) := by
  have h : Measurable (fun p : ℂ × ℝ => (body j c p.1).theta j.natAbs p.2 0) := by
    unfold Beam.theta
    refine Measurable.tsum (fun v => ?_)
    unfold Beam.particle Beam.wave
    simp only [body,latticeBeam]
    fun_prop
  exact (Measurable.ite (measurableSet_lt measurable_const measurable_snd) (h.sub_const _)
    measurable_const).add
      (Measurable.ite (measurable_snd measurableSet_Ioo) (h.sub (by fun_prop)) measurable_const)

lemma field_meas (s) : AEStronglyMeasurable (field j c s) (volume.restrict wide) := by
  unfold field mellin
  refine StronglyMeasurable.aestronglyMeasurable (StronglyMeasurable.integral_prod_right ?_)
  exact ((by fun_prop : Measurable (fun p : ℂ × ℝ => (p.2:ℂ)^(offset j s - 1))).smul
    (residue_meas j c)).stronglyMeasurable

lemma flux_bound {r : ℝ} (hr : 2 < r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ wide, (body j c z).flux r ≤ B * thickness z ^ ⌈r⌉ := by
  obtain ⟨b,hb⟩ := (finite_range (fun v => ‖c v‖)).bddAbove
  have pb : 0 ≤ b := (norm_nonneg _).trans (hb ⟨0,rfl⟩)
  refine ⟨‖root D‖ ^ r * b * 5 ^ r * ∑' v, grit r v,
    mul_nonneg (by positivity) (tsum_nonneg (fun _ => (grit_pos ..).le)), fun z hz => ?_⟩
  have p := thickness_pos z
  exact hasSum_le (fun v => by
    rw [body_weight j c (pos hz) (show 0 < r by linarith),norm_mul]
    rcases eq_or_ne v 0 with rfl|hv
    · have gp := grit_pos r 0
      rw [pin,show reed z 0 = 0 by simp [reed,vz],spoke_zero,norm_zero,mul_zero,mul_zero]
      positivity
    rw [pin,norm_spoke _ _ (reed_ne (pos hz) hv),ofReal_re]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (show ‖c (tile D v)‖ ≤ b from hb ⟨_,rfl⟩)
        (reed_grit hz (by linarith : 0 ≤ r) hv) (by positivity) pb)
      (by positivity))
    exact le_of_eq (by ring))
    ((body_decay j c (pos hz)).summable _ hr).hasSum
    (((grit_summable hr).hasSum.mul_left _).mul_right _)

lemma puffy_field {S : Set ℂ} (hS : IsCompact S) : Puffy S (field j c) := by
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn
    (f := fun s => (offset j s).re) (by unfold offset; fun_prop)
  obtain ⟨k,hk⟩ := exists_nat_gt (j.natAbs + 2 + |B|)
  have he : j.natAbs+2 < k := by
    exact_mod_cast (show (j.natAbs : ℝ) + 2 < k by linarith [abs_nonneg B])
  have he' : j.natAbs+2 < 2*k := by omega
  obtain ⟨A,pa,ha⟩ := flux_bound j c (Beam.order_gt he')
  obtain ⟨C,pc,hc⟩ := flux_bound j (aurora c) (Beam.order_gt he')
  obtain ⟨K,p,f⟩ := Beam.tail_bound (ι := Row ℤ) he'
  refine ⟨⌈Beam.order j.natAbs k⌉,fun s _ => field_meas j c s,
    (A*K + ‖traceConst D j‖ * (C*K)) * edge,
    mul_nonneg (by positivity) edge_nonneg, fun s hs z hz => ?_⟩
  obtain ⟨l,u⟩ := abs_le.mp (show |(offset j s).re| ≤ |B| from (hB s hs).trans (le_abs_self _))
  have ba := body_decay j c (pos hz)
  have bc := body_decay j (aurora c) (pos hz)
  rw [field_eq j c (pos hz)]
  refine (Λ₀_bound _ (mul_nonneg (Beam.flux_nn _ _) p) (mul_nonneg (Beam.flux_nn _ _) p)
    (f _ ba) (f _ bc) (by linarith [Nat.cast_nonneg (α := ℝ) j.natAbs])
    (by rw [(front _ _ _).k]; linarith)).trans ?_
  rw [WeakFEPair.symm_ε,panel_eps,traceConst]
  refine (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right (ha z hz) p)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc z hz) p) (norm_nonneg _)))
      edge_nonneg).trans ?_
  exact le_of_eq (by ring)

end Lens

open Lens

variable {c}

lemma puffy_window (hc : c 0 = 0) {S : Set ℂ} (hS : IsCompact S) (h : S ⊆ {2}ᶜ) :
    Puffy S (window j c) := by
  have p : ContinuousOn (fun s => -polarPart j c s) S := fun _ hs =>
    (polarPart_diff _ _ (h hs)).continuousAt.neg.continuousWithinAt
  have q : ContinuousOn (fun s => (root D ^ s)⁻¹) S := fun s _ =>
    ((differentiableAt_id.const_cpow (.inl root_ne)).inv (root_pow_ne s)).continuousAt.continuousWithinAt
  refine (((puffy_field j c hS).add (.compact hS p)).mul (.compact hS q)).congr fun s _ z hz => ?_
  rw [window_eq _ (pos hz) hc,field_eq _ _ (pos hz),← sub_eq_add_neg,div_eq_mul_inv]

lemma puffy_window_at (hc : c 0 = 0) {s : ℂ} (hs : s ≠ 2) {α : Type*} (S : Set α) :
    Puffy S (fun _ => window j c s) :=
  (puffy_window j hc isCompact_singleton (singleton_subset_iff.mpr hs)).comp
    (fun _ => s) (fun _ _ => rfl)

lemma puffy_wrap_dual (hc : c 0 = 0) {s : ℂ} (hs : 0 < s.re) {α : Type*} (S : Set α) :
    Puffy S (fun _ z => wrap (aurora c) s z j) := by
  have e : 2 - s ≠ 2 := fun h => hs.ne' (congrArg re (show s = 0 by linear_combination -h))
  refine ((Puffy.const ((lensSingle j s)⁻¹ * (lensSign j * (D:ℂ)^(2-s)))).mul
    (puffy_window_at j hc e S)).congr fun _ _ z hz => ?_
  rw [mul_assoc,← window_poisson j (pos hz) hc hs,
      inv_mul_cancel_left₀ (lensSingle_ne_zero j hs)]

lemma puffy_wrap_one (hc : c 0 = 0) (h : ∑ v, c v = 0) {α : Type*} (S : Set α) :
    Puffy S (fun _ z => wrap c 1 z j) := by
  refine ((Puffy.const (lensSingle j 1)⁻¹).mul
    (puffy_window_at j hc (by norm_num : (1 : ℂ) ≠ 2) S)).congr fun _ _ z hz => ?_
  rw [← wrap_window j (pos hz) h (by simp),
      inv_mul_cancel_left₀ (lensSingle_ne_zero j (by simp))]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
