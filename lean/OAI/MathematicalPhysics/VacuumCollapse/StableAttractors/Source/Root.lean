module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Cusp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Cusp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthScreen -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff

-- internal

/-!
# Leading column lifts the screen space [V] F3

At a valid frame and temporal base metric, `cov` and `screen` give
the central covector and rotating screen. With normalized TT readout
`Frame.project` and gauge readout `Frame.readGauge`, a tensor in
the constraint-symbol kernel is determined (`Frame.is_gauge` at
zero TT). Root columns are in this kernel; they project to standard
basis vectors, and the leading slots are exactly their gauge coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped Est

open Cyl ER

@[expose] def liftColumn {c : Config} (g : Ten ℝ) (s : Slots c) (u : X 2) : Ten ℝ :=
  ∑ j, u j • column g s (root c) j

variable {c : Config} {g : Ten ℝ}

theorem column_eq (s : Slots c) : column g s = Kernel.column g s := /-impl-/ by rfl

theorem column_root (s : Slots c) :
    column g s (root c) = Kernel.lead g s.1 s.2 := /-impl-/ by
  rw [column_eq, Kernel.column, dite_eq_left rfl]

lemma Frame.project_linear (z : Frame c) (g : Ten ℝ) : IsLinearMap ℝ (z.project g) := /-impl-/ by
  have h := Raw.readTT_linear (z.screen g)
  refine ⟨fun x y => ?_, fun a x => ?_⟩ <;> unfold Frame.project
  · rw [h.map_add, smul_add]
  · rw [h.map_smul, smul_comm]

lemma Frame.readGauge_linear (z : Frame c) (g : Ten ℝ) : IsLinearMap ℝ (z.readGauge g) := /-impl-/
  Raw.readX_linear ..

/-! ### Smoothness toolkit at arbitrary regularity -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E} {k : ℕ∞}

-- begin internal

private lemma pair_reg {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : E → F}
    (ha : CAt k a p) (hb : CAt k b p) : CAt k (fun q => ![a q, b q]) p :=
  contDiffAt_pi.mpr fun i => by fin_cases i; exact ha; exact hb

-- end internal

@[local est] -- internal
lemma RootCalc.un {a : E → Ten ℝ}
    (ha : CAt k a p) :
    CAt k (fun q => unpack (a q)) p := /-impl-/ by
  unfold unpack; est

@[local est] -- internal
lemma RootCalc.pk {a : E → Mat 4}
    (ha : CAt k a p) :
    CAt k (fun q => pack (a q)) p := /-impl-/ by
  refine contDiffAt_pi.mpr fun r => ?_
  induction r using Sym2.ind with
  | _ i j =>
    change CAt k (fun q => half * (a q i j + a q j i)) p
    est

@[local est] -- internal
lemma RootCalc.mv {a : E → Ten ℝ} {b : E → X 4}
    (ha : CAt k a p) (hb : CAt k b p) :
    CAt k (fun q => Raw.mv (a q) (b q)) p := /-impl-/ by
  unfold Raw.mv; est

@[local est] -- internal
lemma RootCalc.bil {a : E → Ten ℝ} {b : E → X 4} {d : E → X 4}
    (ha : CAt k a p) (hb : CAt k b p) (hd : CAt k d p) :
    CAt k (fun q => Raw.bil (a q) (b q) (d q)) p := /-impl-/ by
  dsimp only [Raw.bil]; est

@[local est] -- internal
lemma RootCalc.tr {a : E → Ten ℝ} {b : E → Ten ℝ}
    (ha : CAt k a p) (hb : CAt k b p) :
    CAt k (fun q => Raw.tr (a q) (b q)) p := /-impl-/ by
  dsimp only [Raw.tr]; est

@[local est] -- internal
lemma RootCalc.symMul {a : E → X 4} {b : E → X 4}
    (ha : CAt k a p) (hb : CAt k b p) :
    CAt k (fun q => Raw.symMul (a q) (b q)) p := /-impl-/ by
  dsimp only [Raw.symMul]; est

@[local est] -- internal
lemma RootCalc.symJ {a : E → Ten ℝ} {b : E → X 4} {d : E → X 4}
    (ha : CAt k a p) (hb : CAt k b p) (hd : CAt k d p) :
    CAt k (fun q => Raw.symJ (a q) (b q) (d q)) p := /-impl-/ by
  dsimp only [Raw.symJ]; est

@[local est] -- internal
lemma RootCalc.symC {a : E → Ten ℝ} {b : E → X 4} {d : E → Ten ℝ}
    (ha : CAt k a p) (hb : CAt k b p) (hd : CAt k d p) :
    CAt k (fun q => Raw.symC (a q) (b q) (d q)) p := /-impl-/ by
  dsimp only [Raw.symC]; est

@[local est] -- internal
lemma RootCalc.partner {a : E → Ten ℝ} {b : E → X 4} {d : E → X 4}
    (ha : CAt k a p) (hb : CAt k b p) (hd : CAt k d p) :
    CAt k (fun q => Raw.partner (a q) (b q) (d q)) p := /-impl-/ by
  dsimp only [Raw.partner, Raw.quad]; est

@[local est] -- internal
lemma RootCalc.liftTT {a : E → Ten ℝ} {b : E → Basis2 ℝ} {d : E → X 2}
    (ha : CAt k a p) (hb : CAt k b p) (hd : CAt k d p) :
    CAt k (fun q => Raw.liftTT (a q) (b q) (d q)) p := /-impl-/ by
  dsimp only [Raw.liftTT]; est

@[local est] -- internal
lemma RootCalc.readX {a : E → Ten ℝ} {b : E → X 4} {d : E → X 4} {e : E → Ten ℝ}
    (ha : CAt k a p) (hb : CAt k b p) (hd : CAt k d p) (he : CAt k e p) :
    CAt k (fun q => Raw.readX (a q) (b q) (d q) (e q)) p := /-impl-/ by
  dsimp only [Raw.readX]; est

@[local est] -- internal
lemma RootCalc.liftC {a : E → Ten ℝ} {b : E → Ten ℝ} {d : E → X 4} {e : E → X 4} {f : E → X 4}
    (ha : CAt k a p) (hb : CAt k b p) (hd : CAt k d p) (he : CAt k e p) (hf : CAt k f p) :
    CAt k (fun q => Raw.liftC (a q) (b q) (d q) (e q) (f q)) p := /-impl-/ by
  dsimp only [Raw.liftC, Raw.rev]; est

@[local est] -- internal
lemma RootCalc.readTT {a : E → Basis2 ℝ} {b : E → Ten ℝ}
    (ha : CAt k a p) (hb : CAt k b p) :
    CAt k (fun q => Raw.readTT (a q) (b q)) p := /-impl-/ by
  unfold Raw.readTT
  apply pair_reg <;> est

@[local est] -- internal
lemma RootCalc.tp {a : E → Ten ℝ} {b : E → X 4}
    (ha : CAt k a p) (hb : CAt k b p)
    (h : Raw.mv (a p) (b p) 0 ≠ 0) :
    CAt k (fun q => timePartner (a q) (b q)) p := /-impl-/ by
  unfold timePartner; est

@[local est] -- internal
lemma RootCalc.inv {a : E → Ten ℝ}
    (ha : CAt k a p)
    (ht : Temporal (unpack (a p))) :
    CAt k (fun q => invTen (a q)) p := /-impl-/ by
  exact ha.thenPost ((invTen_reg ht.lorentz.det).lower le_top)

@[local est] -- internal
lemma RootCalc.ray {a : E → Pose c}
    (ha : CAt k a p)
    (hv : (a p).Valid) :
    CAt k (fun q => Pose.ray (a q)) p := /-impl-/ by
  exact CAt.thenPost (ha.prodMk contDiffAt_const)
    ((hv.smooth_cot (lift pole)).lower le_top)

/-! ### Null geometry, kernel test, smoothness -/

namespace Frame

variable {z : Frame c} (hz : z.Valid) (hg : Temporal (unpack g))

-- Uniform hypotheses even on identities not needing both (cov_spatial, screen_time).

include hz hg

-- begin internal

private lemma rad : 0 < Ray.radicand (unpack g) 0 z.1.ray.2 :=
  (Ray.radicand_zero_pos hg).mpr (fun e => hz.ray_neg.ne (congrFun e 0))

-- end internal

theorem cov_null : Raw.quad (invTen g) (z.cov g) = 0 := /-impl-/ by
  change Mat.bil (unpack (invTen g)) (z.cov g) (z.cov g) = 0
  rw [invTen_unpack]
  exact (Ray.inv_bil_cov hg (rad hz hg).le).trans (neg_zero)

set_option linter.unusedSectionVars false in
theorem cov_spatial :
    (jac z.1.fwd focus).tp.mv (X.tail (z.cov g)) = X.cons (-1) 0 := /-impl-/ by
  rw [cov, Ray.cov, X.tail_cons]
  change (jac z.1.fwd focus).tp.mv
    ((jac z.1.fwd focus).inv.tp.mv (-X.cons 1 0)) = _
  rw [Mat.tp_inv, Mat.mv_inv_mv]
  · ext i; cases i using Fin.cases <;> simp
  · simpa using (hz.fwd_det focus).ne'

theorem speed_pos : 0 < Raw.mv (invTen g) (z.cov g) 0 := /-impl-/ by
  change 0 < Mat.mv (unpack (invTen g)) (z.cov g) 0
  rw [invTen_unpack]
  exact Ray.vel_pos hg (rad hz hg)

theorem pair : Raw.PairNull (invTen g) (z.cov g) (timePartner (invTen g) (z.cov g)) := /-impl-/
  timePartner_pair (cov_null hz hg) (speed_pos hz hg).ne'

theorem screen_cov : Raw.Screen g (z.cov g) (z.screen g) := /-impl-/ by
  constructor
  · intro i
    fin_cases i <;>
      simp [screen, axes, cov, Ray.cov, dotProduct_add, screenY_dot _ hz.ray_neg.ne,
        screenZ_dot _ hz.ray_neg.ne]
  · intro i j
    change Mat.bil (unpack g) _ _ = _
    have hrev :
        Mat.bil (unpack g) (screenZ (unpack g) z.1.ray.2) (screenY (unpack g) z.1.ray.2) = 0 :=
      (hg.lorentz.symm.bil ..).trans (screen_orth hg _)
    fin_cases i <;> fin_cases j <;>
      simp [screen, axes, Mat.bil_add_left, Mat.bil_add_right, screenY_unit hg,
        screenZ_unit hg, screen_orth hg, hrev] <;>
      linarith only [Real.sin_sq_add_cos_sq z.2]

set_option linter.unusedSectionVars false in
theorem screen_time (i : Fin 2) : z.screen g i 0 = 0 := /-impl-/ by
  fin_cases i <;> simp [screen, axes, screenY_time, screenZ_time]

theorem screen_partner :
    Raw.Screen g (timePartner (invTen g) (z.cov g)) (z.screen g) := /-impl-/
  screen_timePartner (screen_cov hz hg) (screen_time hz hg) _

theorem density_pos : 0 < z.density g := /-impl-/ by
  exact Real.sqrt_pos.mpr (mul_pos
    (mul_pos (Real.sqrt_pos.mpr (abs_pos.mpr hg.lorentz.det)) (speed_pos hz hg))
    (abs_pos.mpr (hz.fwd_det _).ne'))

theorem project_gauge (v : X 4) : z.project g (Raw.symJ g (z.cov g) v) = 0 := /-impl-/ by
  rw [project, Raw.readTT_symJ (screen_cov hz hg), smul_zero]

theorem read_gauge (v : X 4) : z.readGauge g (Raw.symJ g (z.cov g) v) = v := /-impl-/
  Raw.readX_left (invTen_isInv_temporal hg) (pair hz hg) v

theorem is_gauge {h : Ten ℝ} (hh : Raw.symC (invTen g) (z.cov g) h = 0)
    (hp : z.project g h = 0) :
    h = Raw.symJ g (z.cov g) (z.readGauge g h) := /-impl-/ by
  refine Raw.gauge_of_read_zero (invTen_isInv_temporal hg) (pair hz hg) (screen_cov hz hg) hh ?_
  rw [project, smul_eq_zero] at hp
  exact hp.resolve_left (density_pos hz hg).ne'

theorem smooth_cov :
    CAt ⊤ (fun q => cov q.1 q.2) (z, g) := /-impl-/ by
  have h : CAt ⊤ (fun q => (unpack q.2, (0 : ℝ), q.1.1.ray.2)) (z, g) := by est; exact hz
  exact h.thenPost (Ray.cov_reg hg (rad hz hg))

theorem smooth_screen :
    CAt ⊤ (fun q => screen q.1 q.2) (z, g) := /-impl-/ by
  have hj : CAt ⊤ (fun q => (unpack q.2, q.1.1.ray.2)) (z, g) := by est; exact hz
  have hy := hj.thenPost (screenY_cAt hg hz.ray_neg.ne)
  have hw := hj.thenPost (screenZ_cAt hg hz.ray_neg.ne)
  dsimp only [Function.uncurry] at hy hw
  unfold screen axes; dsimp only
  apply pair_reg <;> est

theorem smooth_density :
    CAt ⊤ (fun q => density q.1 q.2) (z, g) := /-impl-/ by
  have hu : CAt ⊤ (fun q => unpack q.2) (z, g) := by est
  have hj := (show CAt ⊤ (fun q => (q.1.1, focus)) (z, g) from by est).thenPost
    (hz.smooth_jac focus)
  have hv := (hu.det.norm ℝ hg.lorentz.det).sqrt (abs_ne_zero.mpr hg.lorentz.det)
  have hs := contDiffAt_pi.mp
    (RootCalc.mv (RootCalc.inv contDiffAt_snd hg) (smooth_cov hz hg)) 0
  exact ((hv.mul hs).mul (hj.det.norm ℝ (hz.fwd_det focus).ne')).sqrt
    (Real.sqrt_pos.mp (density_pos hz hg)).ne'

theorem smooth_project (h : Ten ℝ) :
    CAt ⊤ (fun q => project q.1 q.2.1 q.2.2) (z, g, h) := /-impl-/ by
  have hc : CAt ⊤ (fun q => (q.1, q.2.1)) (z, g, h) := by est
  exact (hc.thenPost (smooth_density hz hg)).smul
    (RootCalc.readTT (hc.thenPost (smooth_screen hz hg)) contDiffAt_snd.snd)

theorem smooth_readGauge (h : Ten ℝ) :
    CAt ⊤ (fun q => readGauge q.1 q.2.1 q.2.2) (z, g, h) := /-impl-/ by
  have hc : CAt ⊤ (fun q => (q.1, q.2.1)) (z, g, h) := by est
  have hx := hc.thenPost (smooth_cov hz hg)
  have hu := RootCalc.inv hc.snd hg
  exact RootCalc.readX hu hx (RootCalc.tp hu hx (speed_pos hz hg).ne') contDiffAt_snd.snd

end Frame

variable {s : Slots c} (hs : s.Valid) (hg : Temporal (unpack g))
include hs hg

/-! ### The two root columns -/

theorem symC_root (j : Fin 2) :
    Raw.symC (invTen g) (s.1.cov g) (column g s (root c) j) = 0 := /-impl-/ by
  have hu := invTen_isInv_temporal hg
  have h := Raw.symC_linear (invTen g) (s.1.cov g)
  rw [column_root, Kernel.lead, h.map_add, h.map_smul,
    Raw.symC_lift hu (Frame.screen_cov hs hg), Raw.symC_symJ hu, Frame.cov_null hs hg,
    smul_zero, zero_smul, add_zero]

theorem project_root (j : Fin 2) :
    s.1.project g (column g s (root c) j) = Pi.single j 1 := /-impl-/ by
  have h := s.1.project_linear g
  rw [column_root, Kernel.lead, h.map_add, h.map_smul, Frame.project_gauge hs hg, add_zero]
  rw [Frame.project, inv_smul_smul₀ (Frame.density_pos hs hg).ne',
    Raw.readTT_lift (Frame.screen_cov hs hg)]

theorem readGauge_root (j : Fin 2) :
    s.1.readGauge g (column g s (root c) j) = s.2.lead j := /-impl-/ by
  have h := s.1.readGauge_linear g
  rw [column_root, Kernel.lead, h.map_add, h.map_smul, Frame.read_gauge hs hg]
  dsimp only [Frame.readGauge]
  rw [Raw.readX_lift (invTen_isInv_temporal hg) _ (Frame.screen_partner hs hg), smul_zero, zero_add]

theorem symC_liftColumn (u : X 2) :
    Raw.symC (invTen g) (s.1.cov g) (liftColumn g s u) = 0 := /-impl-/ by
  have h := Raw.symC_linear (invTen g) (s.1.cov g)
  rw [liftColumn, Fin.sum_univ_two, h.map_add, h.map_smul, h.map_smul,
    symC_root hs hg, symC_root hs hg, smul_zero, smul_zero, add_zero]

theorem project_liftColumn (u : X 2) :
    s.1.project g (liftColumn g s u) = u := /-impl-/ by
  have h := s.1.project_linear g
  rw [liftColumn, Fin.sum_univ_two, h.map_add, h.map_smul, h.map_smul,
    project_root hs hg, project_root hs hg]
  ext i
  fin_cases i <;> simp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
