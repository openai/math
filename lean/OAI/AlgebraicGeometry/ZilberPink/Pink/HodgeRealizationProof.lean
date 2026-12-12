module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.HodgeRealization
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalFiltration

/-!
# HodgeRealization supply
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Filter Topology QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

theorem hodgeRealization : HodgeRealization where
  mhs {m n _ _} ρ x₀ hw := by
    let h (x : m.dom) := (m.h x).map ρ
    have w (x) : (h x).hue.W = (h x₀).hue.W := m.D.same_weight_map ρ x.val x₀.val
    have rat (x) : (h x).RationalW := by
      unfold Hodge.RationalW; rw [w x]
      exact (m.h x₀).rationalW ρ hw
    choose M hW hF e using fun x : m.dom =>
      (m.D.varnish x.val).exists_mhs ρ (rat x)
    refine ⟨M,e,hF,fun x => (hW x).trans (w x), fun x => ?_⟩
    have sh := (h x).shade_iff FiltrationLimits.weight 1 (h x₀)
    simp only [FiltrationLimits.weight_step, mat_one, one_mulVec, one_mul] at sh
    obtain ⟨a,ha⟩ := sh.mp (fun _ _ => by rw [w x])
    simp_rw [e x, map_inv]
    exact ⟨a.val,(continuous_subtype_val.tendsto a).comp ha⟩
