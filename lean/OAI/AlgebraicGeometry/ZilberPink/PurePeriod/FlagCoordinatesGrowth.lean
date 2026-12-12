module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FlagInterpolation
import Mathlib.Analysis.Complex.Schwarz

/-!
# A lens estimate
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec Metric

variable {s : PureDomain} {I J : Type} [Fintype I] [Fintype J]
    {q : s.D → J → ℂ}

private lemma lens_bound {τ : (I → ℂ) → s.D} {v} (hτ : HolAt τ v)
    (hq : ∀ d, HolAt q d) (hs : s.Mod q) :
    Soft ⊤ s.radius (fun d => fderiv ℂ (fun w => q (s.move d • τ w)) v) := by
  obtain ⟨C,hC⟩ := s.radius_plot hτ
  obtain ⟨r,r0,h⟩ := Metric.eventually_nhds_iff.mp (hτ.eventually.and hC)
  obtain ⟨D,N,b⟩ := hs
  let k d := |D| * (s.radius d * C) ^ N
  have hk : Soft ⊤ s.radius k :=
    (Soft.const _).mul ((Soft.self.mul (.const C)).pow N)
  refine ((hk.add hk).mul (.const r⁻¹)).of_le (.of_forall fun d => ?_)
  have bound w (hw : w ∈ ball v r) : ‖q (s.move d • τ w)‖ ≤ k d := by
    have a := b (s.move d * s.move (τ w))
    rw [mul_smul,s.move_o] at a
    exact a.trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (s.size_nonneg _)
      ((s.size_mul ..).trans (mul_le_mul_of_nonneg_left (h hw).2 (s.size_nonneg _))) N)
      (pow_nonneg (s.size_nonneg _) _) (abs_nonneg _))
  rw [← div_eq_mul_inv]
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball _ _ r0
  · intro w hw
    exact (holAt_iff.mp ((hq _).comp ((s.hol _ _).comp (h hw).1))).differentiableAt.differentiableWithinAt
  · intro w hw
    exact (dist_le_norm_add_norm ..).trans (add_le_add (bound _ hw) (bound _ (mem_ball_self r0)))

namespace FlagLine.Lens

/-- Lens estimate applied to soft vectors. -/
lemma estimate {L : FlagLine s} {τ : (L.m → ℂ) → s.D}
    {l : Filter s.D} {v w : s.D → L.m → ℂ}
    (h : L.Lens τ s.o) (hq : ∀ d, HolAt q d) (hs : s.Mod q)
    (hv : ∀ᶠ d in l, v d ∈ L.line d ∧ v d ≠ 0)
    (hb : Soft l s.radius (fun d => ‖v d‖⁻¹)) (hw : Soft l s.radius w) :
    ∃ τ' : s.D → (L.m → ℂ) → s.D, (∀ᶠ d in l, L.Lens (τ' d) d) ∧
      Soft l s.radius (fun d => fderiv ℂ (q ∘ τ' d) (v d) (w d)) := by
  have e : ∀ᶠ d in l, ∃ c : ℂ, c • v d = L.R (s.r (s.move d)) *ᵥ L.baseGenerator := by
    filter_upwards [hv] with d hd
    apply L.line_mul hd.1 hd.2
    simpa only [s.move_o] using (L.mem_smul_iff (s.move d) s.o).mpr L.baseGenerator_mem
  let c d := Classical.epsilon fun c : ℂ => c • v d = L.R (s.r (s.move d)) *ᵥ L.baseGenerator
  have eq : ∀ᶠ d in l,
     c d • v d = L.R (s.r (s.move d)) *ᵥ L.baseGenerator :=
    e.mono fun _ hd => Classical.epsilon_spec hd
  have r : Soft l s.radius (fun d => s.size (s.move d)) := Soft.self
  have b : Soft l s.radius c := by
    refine ((((r.r.lamp L).mulVec (.const L.baseGenerator)).norm).mul hb).of_le ?_
    filter_upwards [eq,hv] with d hd hv'
    rw [← hd,norm_smul,mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv'.2),mul_one]
  let M d := L.R (s.r (s.move d)⁻¹)
  have i : ∀ᶠ d in l, c d • (M d *ᵥ v d) = L.baseGenerator := by
    filter_upwards [eq] with d hd
    rw [← mulVec_smul,hd,mulVec_mulVec]
    simp only [M,← map_mul,inv_mul_cancel,map_one,one_mulVec]
  refine ⟨fun d x => s.move d • τ (c d • (M d *ᵥ x)), ?_, ?_⟩
  · filter_upwards [i] with d hd
    have n : c d ≠ 0 := fun he => L.baseGenerator_ne (by rw [← hd,he,zero_smul])
    simpa only [s.move_o] using h.push (s.move d) n
  · have H := (h.read L.baseGenerator_mem L.baseGenerator_ne).2
    refine (((lens_bound H hq hs).mono le_top).clm_apply
      (b.smul ((r.size_inv.r.lamp L).mulVec hw))).congr ?_
    filter_upwards [i] with d hd
    let m := c d • (M d).mulVecLin.toContinuousLinearMap
    let p x := q (s.move d • τ x)
    change fderiv ℂ p L.baseGenerator (m (w d)) = fderiv ℂ (p ∘ m) (v d) (w d)
    have eq : m (v d) = L.baseGenerator := hd
    have hol : HolAt p (m (v d)) := by rw [eq]; exact (hq _).comp ((s.hol _ _).comp H)
    rw [fderiv_comp _ (holAt_iff.mp hol).differentiableAt m.differentiableAt,m.fderiv,eq]; rfl

end FlagLine.Lens
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
