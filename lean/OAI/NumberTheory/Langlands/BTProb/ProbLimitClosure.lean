module

public import OAI.NumberTheory.Langlands.BTProb.ProbLimit
import OAI.NumberTheory.Langlands.BT.LimitExists
import OAI.NumberTheory.Langlands.BT.LimitComplete
import OAI.Geometry.Langlands.Rescaled.BTRescaled

/-!
# BT probability-unit scale limits exist

Apply the tight limit theorem to inputs rescaled by the inverse units.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BTProb

open Geometry.Langlands
open Filter Topology

variable {I : Type} {u : UFrame I} {D : I → PosReal} {X : I → BTProb} {Y : BTProb}

def zoom (D : I → PosReal) (x : Seq X) (i : I) : Rescaled (D i)⁻¹ (X i) := ⟨x i⟩

lemma dist_zoom (x y : Seq X) (i : I) :
    dist (zoom D x i) (zoom D y i) = dist (x i) (y i) / D i := by
  simp [zoom, div_eq_inv_mul]

lemma tail_zoom (x y : Seq X) (i : I) (t) (ht : 0 ≤ t) :
    tail₂ (zoom D x i) (zoom D y i) t = tail₂ (x i) (y i) (t * D i) / D i := by
  rw [← dist_chop_self _ _ ht,
    ← dist_chop_self _ _ (mul_nonneg ht (D i).property.le)]
  simp [zoom, chop, div_eq_inv_mul, mul_comm t]

lemma bounded_zoom (x : Seq X) :
    BT.Bounded u.ultra (zoom D x) ↔ Bounded u D x := by
  simp [Bounded, BT.Bounded, zoom, div_eq_inv_mul]

lemma shift_zoom (x : Seq X) (r : I → ℝ) (i : I) :
    zoom D (fun j => shift (x j) (r j)) i = shift (zoom D x i) (r i / D i) := by
  apply Rescaled.val_injective
  simp [zoom, (D i).property.ne']

def ofScaled (L : BT.Limit u.ultra (fun i => Rescaled (D i)⁻¹ (X i)) Y) : Limit u D X Y where
  Rep x p := L.Rep (zoom D x) p
  surj p := by
    obtain ⟨x, hx⟩ := L.surj p
    exact ⟨fun i => (x i).val, hx⟩
  bounded hx := (bounded_zoom _).mp hx.bounded
  exists_lim hx := (L.rep_iff _).mpr ((bounded_zoom _).mpr hx)
  zero := L.rep_zero
  rep_sup hx hy := L.rep_sup hx hy
  rep_inf hx hy := L.rep_inf hx hy
  rep_shift {x p r t} hx hr := by
    apply (L.rep_shift hx t).of_dist
    simp only [shift_zoom, BTMetric.dist_shift_shift_self, Rescaled.mass,
      mass, Real.sqrt_one, one_mul]
    simpa only [sub_self, abs_zero] using (hr.const_sub t).abs
  tendsto_rank hx := by
    simpa [zoom, div_eq_inv_mul] using L.tendsto_rk hx
  tendsto_truncated {x y p q} hx hy t ht := by
    obtain ⟨d, hd⟩ := hx.bounded.exists_tendsto_dist hy.bounded
    have h := (hd.pow 2).sub (hx.tendsto_tail_sq hy hd t)
    rw [← sub_sub, sub_sub_cancel] at h
    simpa only [dist_zoom, tail_zoom _ _ _ _ ht] using h

public theorem hasLimits : HasLimits where
  hasLimit u _ D X := by
    let X' := fun i => Rescaled (D i)⁻¹ (X i)
    have hm : Tendsto (fun i => BT.mass (X' i)) u.f (𝓝 1) := by
      simp [X', mass]
    have hr : Tendsto (fun i => rk (0 : X' i)) u.f (𝓝 0) := by
      simp [X', rk_zero]
    obtain ⟨Z, ⟨L⟩⟩ := BT.exists_limit hm hr
    let : CompleteSpace (BT.Full u.ultra X') :=
      UltraLimit.completeSpace_of_ci (UFrame.CI.exists_tendsto u)
    let := L.completeSpace
    let Y : BTProb := {
      carrier := Z
      mass := tendsto_nhds_unique L.tendsto_mass hm
      rk_zero := tendsto_nhds_unique (L.tendsto_rk L.rep_zero) hr
      rankCC := BTMetric.rankCC _
    }
    exact ⟨Y, ⟨ofScaled L⟩⟩

end OAI.NumberTheory.Langlands.BTProb
