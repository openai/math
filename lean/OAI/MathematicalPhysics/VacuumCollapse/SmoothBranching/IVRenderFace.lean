module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Tangent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksChartBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.CovarianceAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.CovarianceMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Haul
import Mathlib.Analysis.Normed.Operator.Banach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Regularity transfer under facing

Switch which chamber is shrinking by the turn diffeomorphism (`PRS.face`).
Only physical regularity transfers here; we ask for damping in the
turned chamber separately.

Pull by a homogeneous diffeomorphism, using tensor-density actions on
the Einstein operator and conserved test stresses. As also in the
neck reparametrization argument of `Sphere.Rechart.Reg`, to transfer
intrinsic surjectivity pull the test stresses backwards.

The action on the residual is a continuous linear map of each Banach
level (needed in particular for transferring the probe test).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Cyl PRS Matrix
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Facing on regular echoes -/

public lemma Cyl.IsCd.face {g : Render.Tensor} {n : ℕ} (hc : IsCd n g) (b : Bool) :
    IsCd n (face b g) :=
  ⟨by rw [face_at_zero, hc.at_zero],
    fun hx => contDiffAt_face (WithTop.coe_le_coe.mpr le_top) hx (hc.contDiffAt (turn_mem.mpr hx))⟩

namespace PRS

variable {p n : ℕ} (hp : 0 < p) (b : Bool)

private def turnC (g : Cyc p n (EAlg.Ten ℝ)) : Cyc p n (EAlg.Ten ℝ) :=
  .of hp (g.echo.face b) (g.isCd.face b)

@[simp] private lemma turnC_val (g : Cyc p n (EAlg.Ten ℝ)) :
    (turnC hp b g).val = face b g.val :=
  Cyc.val_of ..

public def faceCLM : Cyc p n (EAlg.Ten ℝ) →L[ℝ] Cyc p n (EAlg.Ten ℝ) where
  toFun := turnC hp b
  map_add' v w := Cyc.ext (by simp [face_add])
  map_smul' r v := Cyc.ext (by simp [face_smul])
  cont := by
    refine continuous_iff_continuousAt.mpr fun g => (Cyc.tendsto_iff hp).mpr ?_
    simp only [turnC_val]
    exact tendsCOn_face (WithTop.coe_le_coe.mpr le_top)
      (Cyc.tends (f := g) tendsto_id) b

@[simp] public lemma faceCLM_val (g : Cyc p n (EAlg.Ten ℝ)) :
    (faceCLM hp b g).val = face b g.val :=
  turnC_val hp b g

@[simp] public lemma faceCLM_faceCLM (g : Cyc p n (EAlg.Ten ℝ)) :
    faceCLM hp b (faceCLM hp b g) = g :=
  Cyc.ext (by simp)

end PRS

namespace Cyl
open SmoothBranching.Extensions

public lemma Cyc.eventually_good {p n : ℕ} (hp : 0 < p)
    {g : Cyc p n (EAlg.Ten ℝ)} (hg : Good g.val) : ∀ᶠ h in 𝓝 g, Good h.val := by
  have b : ∀ᶠ h in 𝓝 g, ∀ x ∈ band 0 (0 + shift p), Sliced (met h.val x) := by
    apply (isCompact_band ..).eventually_forall_within
    intro x hx
    have hc := tendsCAt_met (Cyc.tends (f := g) tendsto_id x hx.1)
    exact (hc.tendsto.eventually_sliced (hg x hx.1)
      (.of_forall fun _ => met_symm _ _)).filter_mono
      (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  filter_upwards [b] with h hh x hx
  obtain ⟨m, hm⟩ := exists_dy_mem_band hx 0 (Int.natCast_pos.mpr hp)
  simpa only [met, h.echo.int_mul m x] using hh _ hm

end Cyl

/-! ## Pullback -/

namespace Render

open EAlg Haul

variable (b : Bool) {p : ℕ} {g : Tensor}

lemma chart : Haul.Chart (turn b) :=
  ⟨turn_zero b, fun h => turn_mem.mpr h, fun h => turn_smul b h,
    fun h => contDiffAt_turn b h, fun h => jac_turn_det b h, fun h => jac_turn_smul b h⟩

lemma act (hg : g 0 = 0) :
    face b g = fun x => pullMat (jacmat (turn b) x) *ᵥ g (turn b x) := by
  funext x
  by_cases hx : x = 0
  · simp [hx, hg]
  rw [face_apply _ _ hx, pull, ten_pull_cov, ten_mat]

lemma twist {z : Circle} {t : Fin 2 → Tensor} (ht : LoopTwist p z t) :
    LoopTwist p z (fun i => face b (t i)) := by
  let L : Tensor →ₗ[ℝ] Tensor :=
    { toFun := face b, map_add' := face_add b, map_smul' := face_smul b }
  refine ht.map L fun i => ?_
  funext x
  exact (face_smul_coord b _ (show 0 < (2 : ℝ) ^ (p : ℤ) by positivity) x).symm

lemma two (h : IsCd 2 g) : IsCd 2 (face b g) :=
  IsCd.face (n := 2) h b

lemma lin [CovarianceAPI] (hc : IsCd 2 g) (hg : Good g) (hb : Good (face b g))
    {v : Tensor} (hv : IsCd 2 v) :
    gravLin (face b g) (face b v) = haul (turn b) (gravLin g v) := by
  funext x
  rw [haul_apply]
  by_cases hx : x = 0
  · simp [hx]
  have hy := (chart b).map_ne_zero hx
  rw [gravLin_physical hx (det_ne_of_good hb hx), gravLin_physical hy (det_ne_of_good hg hy),
    (chart b).ply_norm hx,
    ein_lin_overlap ((contDiffAt_turn b hx).of_le (by decide)) (jac_turn_det b hx)
      (hc.contDiffAt hy) ((two b hc).contDiffAt hx) (det_ne_of_good hg hy)
      (s := univ) (by simp) (fun _ _ => congrFun (act b hc.at_zero) _)
      (hv.contDiffAt hy) ((two b hv).contDiffAt hx)
      (fun _ _ => congrFun (act b hv.at_zero) _)]

variable [CovarianceAPI]

public theorem CapTangent.face_tangent {n : ℕ} {v : Tensor} (t : CapTangent 2 p n g v)
    (hn : 2 ≤ n) (hc : IsCd 2 g) (hg : Good g) {b : Bool} (hb : Good (face b g)) :
    CapTangent 2 p n (face b g) (face b v) :=
  ⟨t.echo.face _, t.isCd.face _, by
    rw [lin _ hc hg hb (t.isCd.of_le (by exact_mod_cast hn)),
      t.vac.eq_zero_full one_lt_two (by simp), map_zero]
    exact Cap.zero⟩

public theorem Reg.face_reg {α : ℝ} (h : Reg α p g) {b : Bool}
    (ha : 1 < α) (hd : Damping.Damped coreLevel (face b g)) : Reg α p (face b g) := by
  have hc : IsCd 2 g := h.cd.of_le (by
    exact_mod_cast (show 2 ≤ coreLevel by rw [coreLevel_eq, baseLevel_eq]; decide))
  have reg {x} (hx : x ∈ region α) : turn b x ∈ region α := by
    rw [region_full ha]
    exact turn_mem.mpr hx.1
  refine ⟨h.hα, h.hp, h.echo.face _, h.cd.face _, hd, ?_, .inr ha, ?_⟩
  · intro x hx
    rw [(chart b).haul_grav (act b hc.at_zero) h.good hc,
      haul_apply, h.vac _ (reg hx), map_zero]
  intro z T ht hdT he
  have hb := hd.ma.base.good
  have hc' := two b hc
  have he' (i) : divert g (haul (turn b) (T i)) = 0 := by
    rw [← face_face b g]
    exact (chart b).haul_conserved (act b hc'.at_zero) hb (hc'.of_le (by decide))
      ((hdT i).of_le (by exact_mod_cast show 1 ≤ densityLevel + 20 by omega)) (he i)
  obtain ⟨v, ht', hv, eq⟩ := h.intrinsic z _ ((chart b).haul_twist ht)
    (fun i => (chart b).haul_cd (hdT i)) he'
  refine ⟨_, twist b ht', fun i => (hv i).face _, fun i x hx => ?_⟩
  have e := sub_eq_zero.mp (eq i _ (reg hx))
  have hi : IsCd 2 (v i) := (hv i).of_le (by
    exact_mod_cast (show 2 ≤ densityLevel by rw [densityLevel_eq]; omega))
  rw [Pi.sub_apply, lin b hc h.good hb hi, haul_apply, e,
    (chart b).ply_haul hx.1 (turn_turn b _) (jac_turn_turn b hx.1), sub_self]

/-! ## Turning the residual on the Banach levels -/

public theorem face_stress (hp : 0 < p) (b : Bool) (n : ℕ) :
    ∃ L : Cyc p n (Ten ℝ) →L[ℝ] Cyc p n (Ten ℝ),
      ∀ g (R : Cyc p n (Ten ℝ)), Good g → IsCd 2 g →
        grav g = R.val → grav (face b g) = (L R).val := by
  have echo (R : Cyc p n (Ten ℝ)) : Echo p (haul (turn b) R.val) := by
    apply (loops_field _).mp
    rw [Loops, ← (chart b).haul_scroll, ((loops_field _).mpr R.echo).eq]
  let f (R) := Cyc.of hp (echo R) ((chart b).haul_cd R.isCd)
  let L : Cyc p n (Ten ℝ) →ₗ[ℝ] Cyc p n (Ten ℝ) := {
    toFun := f
    map_add' := fun _ _ => Cyc.ext (by simp [f])
    map_smul' := fun _ _ => Cyc.ext (by simp [f])
  }
  have e (R) : (L R).val = haul (turn b) R.val := Cyc.val_of ..
  have c : Continuous L := by
    apply L.continuous_of_seq_closed_graph
    intro u R S hu hv
    apply Cyc.ext
    funext x
    rw [e, haul_apply]
    have h := ((Cyc.eval x).continuous.tendsto _).comp hv
    simp only [Function.comp_def, Cyc.eval_apply, e, haul_apply] at h
    have k := ((Cyc.eval (turn b x)).continuous.tendsto _).comp hu
    simp only [Function.comp_def, Cyc.eval_apply] at k
    exact tendsto_nhds_unique h (((ply (turn b) x).continuous.tendsto _).comp k)
  refine ⟨⟨L, c⟩, fun g R hg hc h => ?_⟩
  rw [(chart b).haul_grav (act b hc.at_zero) hg hc, h]
  exact (e R).symm

end Render

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
