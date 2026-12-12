module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.System
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.SheetLift
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.Estimates

/-!
# The induced system is Gentle
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems FlagGeneration.CurveDetection Coefficients Tangent Transport
open Filter _root_.Topology
open scoped unitInterval Matrix.Norms.Elementwise

variable {S : Hall} {b : CurveInduction S}

namespace EtaleChart

variable {h : b.Y.A} (c : b.EtaleChart h)

namespace Spin

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable {V : Panel 2 S m} {c} (s : c.Spin) (L : Coeff b.star.U.H n)

variable [Current] {s L}
open PurePeriod

private lemma flare_soft (hL : AtProjection V b L) (y : c.Z.Pt) (l : I → c.U.Mark)
    (hl : ContinuousOn l (Set.Ioi 0))
    (lim : Tendsto (c.drop ∘ l) (𝓝[>] 0) (𝓝 y)) (z : I → ℂ)
    (hz : ContinuousOn z (Set.Ioi 0)) (e : ∀ i, 0 < i → Puiseux.q (z i) = c.drop (l i) c.q) :
    drift (𝓝[>] 0) (fun i => 1 + ‖z i‖) (fun i => (s.flare L).P (l i)) := by
  let Y := c.port.loc.pt y
  have toY (m : c.U.Mark) : b.ran (c.back.lift m) = c.port.loc.pt (c.drop m) := c.back_pt m
  have ly : Tendsto (b.ran ∘ (c.back.lift ∘ l)) (𝓝[>] 0) (𝓝 Y) :=
    ((c.port.loc.pt.continuous.tendsto y).comp lim).congr fun _ => (toY _).symm
  have soft := (drift_iff _ (fun i => show 1 ≤ 1 + ‖z i‖ from le_add_of_nonneg_right (norm_nonneg _))).mpr
    (hL.mild _ (c.back.lift.continuous.comp_continuousOn hl) z hz Y ly (fun y0 => by
      have ydy : y c.d = 1 := by
        change Y (1 + b.t * h) = _
        rw [map_add,map_mul,y0,zero_mul,map_one,add_zero]
      rw [← ydy]
      refine (((Sol.continuous_apply c.d).tendsto y).comp lim).congr'
        (eventually_mem_nhdsWithin.mono fun i hi => ?_)
      change c.drop (l i) c.d = Puiseux.q (z i) / b.ran (c.back.lift (l i)) b.t
      rw [e i hi,toY,c.factor,map_mul]
      exact (mul_div_cancel_left₀ _ ((c.units.1.map (c.U.eval (l i))).ne_zero)).symm))
  have root (i) : ‖Sign.root s.torch (l i)‖ = Real.sqrt ‖c.drop (l i) s.beacon.val‖ := by
    rw [← show Sign.root s.torch (l i) ^ 2 = c.drop (l i) s.beacon.val from Sign.root_sq _ _,
      norm_pow,Real.sqrt_sq (norm_nonneg _)]
  have rl := (((Sol.continuous_apply s.beacon.val).tendsto y).comp lim).norm.sqrt.congr
    (fun i => (root i).symm)
  have yne := norm_pos_iff.mpr (s.beacon.isUnit.map y.toRingHom).ne_zero
  constructor
  · exact (Soft.of_norm (Soft.of_tendsto rl)).smul soft.1
  · simp_rw [flare,Coeff.twist_P_inv]
    exact (Soft.of_norm (Soft.of_tendsto ((rl.inv₀ (Real.sqrt_pos.mpr yne).ne').congr
      (fun _ => (norm_inv _).symm)))).smul soft.2

lemma gentle (hL : AtProjection V b L) {W} (D : Induced c.down c.bar (s.flare L) W) :
    Gentle c.B.D c.B.U c.B.edge W := by
  intro x a
  obtain ⟨z,π,inj,-,lim⟩ := c.waves D a
  let B i := Matrix.of fun j k => c.drop (D.sheetLift j (a.lift i)) (c.basis k)
  rw [← drift_iff (fun i => W.P (a.lift i))
    (fun i => show 1 ≤ 1 + ‖a.ray.z i‖ from le_add_of_nonneg_right (norm_nonneg _))]
  apply drift_induce B (fun j i => (s.flare L).P (D.sheetLift j (a.lift i))) _
    _ (c.matrix_sheet c.basis _ z π inj) (fun i j u k v => D.P _ j k u v)
  · exact fun j => flare_soft hL (z j) _ ((D.sheetLift j).continuous.comp_continuousOn a.cont)
      (lim j) _ (c.read_wave a).1 (c.lip_q D a j)
  · exact tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k =>
      ((Sol.continuous_apply _).tendsto _).comp (lim j)

end Spin

end EtaleChart

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction
