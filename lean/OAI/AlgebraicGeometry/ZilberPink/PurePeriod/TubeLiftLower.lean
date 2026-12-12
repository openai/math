module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.TubeLiftLog
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VMonodromy
import Mathlib.Analysis.Complex.Schwarz

/-!
# Depth bound for nontrivial monodromy

As the i-th upper half plane coordinate gets high, a nontrivial i-th loop
gives a matrix which is quantitatively near 1 in Hodge gauge
(use prior work on small steps and monodromy powers; then Schwarz).
The same holds for the conjugate loop at any lift.
Since the loop is integral in the original marking,
this forces a large radius for any lift.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
variable {s : PureDomain} {V : PeriodQuotient s} {I : Type} [DecidableEq I] [Fintype I]

lemma entry_norm_bound {n m : Type} [Fintype n] [Fintype m]
    (A : Matrix m n ℂ) (i j) : ‖A i j‖ ≤ ‖A‖ := by
  classical
  simpa [Pi.norm_single] using (norm_le_pi_norm (A *ᵥ Pi.single j 1) i).trans (linfty_opNorm_mulVec ..)

lemma PeriodQuotient.integral_sep (V : PeriodQuotient s) {g h} (hg : g ∈ V.Γ) (hh : h ∈ V.Γ)
    (ne : s.r g ≠ s.r h) : 1 ≤ ‖s.r g - s.r h‖ := by
  by_contra! lt
  apply ne
  ext i j
  obtain ⟨a,ha⟩ := V.integral _ hg i j
  obtain ⟨b,hb⟩ := V.integral _ hh i j
  have h := (entry_norm_bound _ i j).trans_lt lt
  rw [Matrix.sub_apply, ← ha, ← hb, ← Int.cast_sub, Complex.norm_intCast] at h
  have h' : |a-b| < 1 := by exact_mod_cast h
  rw [abs_lt] at h'
  rw [← ha, ← hb, show a = b by omega]

namespace TubeLift

open Metric

variable (t : TubeLift V I)

private lemma close : ∃ D : ℝ, 0 < D ∧ ∀ᶠ z in deep I,
    ∀ g : s.G, g • s.o = t.f z → ∀ i,
      ‖s.r (g⁻¹ * t.γ i * g) - 1‖ ≤ D / (z i).im := by
  have tube : s.B.LogTube t.N (s.F ∘ t.f) (s.F s.o) := ⟨t.logs,t.tube_exp,t.variation⟩
  obtain ⟨δ,hδ,h⟩ := tube.shift_small (closedBall_mem_nhds _ zero_lt_one)
  refine ⟨1 / δ, by positivity, ?_⟩
  filter_upwards [h, eventually_high (1 / δ)] with z hz hi g eg i
  let u (w : ℂ) := (s.r g)⁻¹ * shift t.N (Pi.single i w) * s.r g
  have diff (w : ℂ) : DifferentiableAt ℂ u w := by
    apply DifferentiableAt.mul_const
    apply DifferentiableAt.const_mul
    exact ((analytic_shift _ _).comp
      ((ContinuousLinearMap.single ℂ (fun _ : I => ℂ) i).analyticAt w)).differentiableAt
  have u0 : u 0 = 1 := by
    unfold u
    rw [shift, pencil_single, zero_smul, NormedSpace.exp_zero, mul_one,
      mat_inv_mul (s.runit _)]
  have m : MapsTo u (ball 0 (δ * (z i).im)) (closedBall (u 0) 1) := by
    rw [u0]
    exact fun w hw => hz _ (show s.B.Gauge _ (s.F (t.f z)) _ from
      eg ▸ s.gauge_smul g s.o) i w (mem_ball_zero_iff.mp hw).le
  have u1 : u 1 = s.r (g⁻¹ * t.γ i * g) := by
    unfold u
    rw [shift, pencil_single, one_smul, t.exp_log, map_mul, map_mul, s.r_inv]
  have out := Complex.dist_le_div_mul_dist_of_mapsTo_ball (z := (1:ℂ))
    (fun w _ => (diff w).differentiableWithinAt) m (by
      simpa using (div_lt_iff₀' hδ).mp (hi i))
  rwa [u1, u0, dist_zero_right, norm_one, mul_one, dist_eq_norm, ← div_div] at out

lemma lower : ∃ D : ℝ, 0 < D ∧ ∀ᶠ z in deep I,
    ∀ i, t.N i ≠ 0 → ∀ h ∈ V.Γ, (z i).im ≤ D * s.radius (h • t.f z)^2 := by
  obtain ⟨D,hD,e⟩ := t.close
  refine ⟨D,hD,?_⟩
  filter_upwards [e,eventually_high 0] with z hz hi i hne h hh
  let a := s.move (h • t.f z)
  let g := h⁻¹ * a
  let b := h * t.γ i * h⁻¹
  let k := g⁻¹ * t.γ i * g
  have ne : s.r b ≠ 1 := by
    intro e
    apply hne
    rw [t.zero_iff, show t.γ i = h⁻¹ * b * h by unfold b; group, map_mul, map_mul,
      e, mul_one, ← map_mul, inv_mul_cancel, map_one]
  have m : 1 ≤ ‖s.r b - 1‖ := by
    rw [← s.r.map_one]
    exact V.integral_sep (V.Γ.mul_mem (V.Γ.mul_mem hh (t.mem i)) (V.Γ.inv_mem hh))
      V.Γ.one_mem (s.r.map_one.symm ▸ ne)
  have close : ‖s.r k - 1‖ ≤ D / (z i).im := hz g (by simp [g,a,mul_smul,s.move_o]) i
  have eq : s.r b - 1 = s.r a * (s.r k - 1) * s.r a⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul,
      mul_inv_cancel, map_one, show a * k * a⁻¹ = b by unfold k g b; group]
  calc (z i).im = 1 * (z i).im := by ring
    _ ≤ D * s.size a^2 := by
      rw [← le_div_iff₀ (hi i)]
      refine m.trans ?_
      have eq' : D * s.size a^2 / (z i).im =
          s.size a * (D / (z i).im) * s.size a := by ring
      rw [eq,eq']
      have := hi i
      have := s.size_nonneg a
      grw [norm_mul_le, norm_mul_le, s.norm_le_size a, close,
        s.norm_le_size a⁻¹, s.size_inv]

end TubeLift
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
