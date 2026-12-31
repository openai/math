module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsMeter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Band
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootRunAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APICone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIConeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIConeDeep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI

/-!
# Restoring the symmetries after filtering

ADS Y leakage. We need to construct approximations which respect
the TT constraint, wave cone localization and reflection and reality
symmetries. We are free to filter first and impose the constraints
afterwards: the bandwidths, localization and error estimates persist.
This file develops the algebra.

* `Pin` puts wave components on-cone, TT.
* `Pad` combines bandwidth and halo localization.
* `dock` restores all constraints.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

set_option autoImplicit false

@[expose] public section

noncomputable section

open Years Action RM Ultra Micro

/-! ## Cone pins -/

/-- Two ordinary cone thresholds in (0,1). -/
structure Pin where
  inner : ℝ
  outer : ℝ
  pos : 0 < inner
  gap : inner < outer
  lt : outer < 1

namespace Pin

/-- Smooth projection to TT within a slightly wider cone.
Not required to be idempotent in the transition region. -/
def op (p : Pin) [Period] : COp WaveIx WaveIx :=
  projectTT ⊚ coneBump p.inner p.outer

variable (p : Pin)

theorem deep [Request] [Design] [Scene] [ConeDeep] : Deep p.op :=
  deep_ttCone p.pos p.gap p.lt

theorem rough [HPeriod] [ConeAPI] (i j : Lane) : Rough .base 1 0 i j p.op :=
  rough_ttCone p.pos p.gap p.lt i j

variable [Period] [JointAPI]

theorem rowFin : p.op.RowFin := rowFin_projectTT.mul (rowFin_coneBump _ _)

theorem ap (x : WaveField) :
    p.op x = projectTT (coneBump p.inner p.outer x) := by
  rw [op, rowFin_projectTT.mul_ap]

theorem fixed {x : WaveField} (hc : InCone p.inner x) (ht : IsTT x) : p.op x = x := by
  rw [p.ap, coneBump_fixed p.gap hc, ht.fixed]

theorem cone (x : WaveField) : InCone p.outer (p.op x) := by
  rw [p.ap]
  exact (inCone_coneBump p.gap x).project

theorem tt (x : WaveField) : IsTT (p.op x) := by
  rw [p.ap]
  exact isTT_projectTT _

theorem dag : p.op† = p.op := by
  rw [op, MatOp.dag_mul, dag_projectTT, dag_coneBump, projectTT_eq, coneBump, csp_eq]
  exact cjoint_comm ..

theorem real [BaseAPI] : cbarMat p.op = p.op := by
  rw [op, cbarMat_mul (.of_rowFin rowFin_projectTT), cbarMat_projectTT, cbarMat_coneBump]

theorem real_ap [BaseAPI] (x : WaveField) : cbar (p.op x) = p.op (cbar x) := by
  rw [← cbarMat_ap_cbar (.of_rowFin p.rowFin), p.real]

theorem reflect_ap (r) (x : WaveField) :
    reflectWave r (p.op x) = p.op (reflectWave r x) := by
  rw [p.ap, p.ap, ← (rowFin_reflectWave r).mul_ap, reflectWave_mul_projectTT,
    rowFin_projectTT.mul_ap, ← (rowFin_reflectWave r).mul_ap, reflectWave_mul_coneBump,
    (rowFin_coneBump _ _).mul_ap]

theorem mbd_full (s : ℝ) : MBd (full s) (full s) p.op 1 := by
  rw [← one_mul (1 : ℝ)]
  exact (mbd_projectTT_full s).mul (mbd_coneBump_full _ _ _)

theorem mbd_temp (s : ℝ) : MBd (temp s) (temp s) p.op 1 := by
  rw [← one_mul (1 : ℝ)]
  exact (mbd_projectTT_temp s).mul (mbd_coneBump_temp _ _ _)

theorem mbd : MBd 1 1 p.op 1 := by simpa using p.mbd_temp 0

end Pin

/-! ## Widths and sums -/

variable {I J : Type}

theorem rough_lane [HPeriod] [RoughAPI] [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {T : Hy (COp I J)}
    (h : Smooth b A 0 T) (k : Lane) :
    Rough b A 0 k k T := by
  cases k
  · exact h.rough
  · exact h.tt le_rfl

namespace Band

variable [Request] [Design] [Scene] [RoughAPI] [BandAPI] [Fintype I] [Fintype J]
variable {k j : Lane} {l p : Hy ℝ} {x : Hy (CField I)} {y : Hy (CField J)}
  {z : Hy (CField (I ⊕ J))} {T : Hy (COp I J)}

theorem rough_base (hx : Band k l p x) {m : ℝ} (h : Rough .base 1 m k j T) :
    Band j l p (T x) :=
  hx.rough₁ (h.mono_budget (Budget.base_le _))

theorem smooth_base (hx : Band k l p x) (h : Smooth .base 1 0 T) :
    Band k l p (T x) :=
  hx.rough_base (rough_lane h k)

variable [SplitAPI]

theorem left (hz : Band k l p z) : Band k l p (sumLeft z) :=
  hz.smooth_base smooth_sumLeft

theorem right (hz : Band k l p z) : Band k l p (sumRight z) :=
  hz.smooth_base smooth_sumRight

theorem sum_pair (hx : Band k l p x) (hy : Band k l p y) :
    Band k l p (sumPair x y) :=
  (hx.smooth_base smooth_sumLeft.dag).add (hy.smooth_base smooth_sumRight.dag)

end Band

/-! ## Combined localization -/

section

variable [Request] [Design] [Scene]

/-- Bandlimited and localized. -/
structure Pad (l p : Hy ℝ) (i : HPane) (x : Hy (CField I)) : Prop where
  bw : Bw l p x
  around : Around x i

namespace Pad

variable {l p : Hy ℝ} {i : HPane}
variable {x x' : Hy (CField I)} {y : Hy (CField J)}
  {z : Hy (CField (I ⊕ J))} {T : Hy (COp I J)}

variable [GalaxyAPI]

theorem add (hx : Pad l p i x) (hx' : Pad l p i x') : Pad l p i (x + x') :=
  ⟨hx.bw.add hx'.bw, hx.around.add hx'.around⟩

theorem smul_const (hx : Pad l p i x) (c : ℂ) : Pad l p i (c • x) :=
  ⟨hx.bw.smul_const c, hx.around.smul (.const _)⟩

variable [RoughAPI] [BandAPI] [BrightSky] [Fintype I] [Fintype J]

theorem rough (hx : Pad l p i x) (h : Rough faint 1 0 .T .T T) (hd : Deep T) :
    Pad l p i (T x) :=
  ⟨hx.bw.rough₁ h, hx.around.op hd (h.shift.l2.mono (Budget.subpow_le_poly ..)) hx.bw.oball⟩

theorem rough_base (hx : Pad l p i x) (h : Rough .base 1 0 .T .T T) (hd : Deep T) :
    Pad l p i (T x) :=
  hx.rough (h.mono_budget (Budget.base_le _)) hd

theorem wall [DecidableEq I] [Swap I] (hx : Pad l p i x)
    {d : ℕ} {M : Reflection → S3 → Matrix I I ℂ} {R : Reflection → COp I I}
    (hr : MirrorAction d M R) :
    Pad l p i (R .wall x) :=
  ⟨hx.bw.wall hr, hx.around.op (hr.deep _) ((hr.shift _ .T).l2.mono (Budget.base_le _))
    hx.bw.oball⟩

open scoped Matrix.Norms.Elementwise in
theorem conj [BaseAPI] [Swap I] (hx : Pad l p i x) : Pad l p i (cbar x) := by
  have h : Pad l p i (barOp x) := ⟨hx.bw.bar, hx.around.bar⟩
  have hc : Coeff faint 1 (fun _ => Swap.matrix (I := I)) := .const (.const _)
  simp only [cbar_eq, swapOp_eq]
  exact h.rough hc.rough_matrixOp (deep_matrixOp hc.memLp)

theorem smooth_dag (hy : Pad l p i y) (h : Smooth .base 1 0 T) (hd : Deep T) :
    Pad l p i (T† y) :=
  hy.rough_base (h.dag.tt le_rfl) (hd.dag (h.shift.bound 0).maps)

variable [SplitAPI] [SplitDeepAPI]

theorem left (hz : Pad l p i z) : Pad l p i (sumLeft z) :=
  hz.rough_base (smooth_sumLeft.tt le_rfl) deep_sumLeft

theorem right (hz : Pad l p i z) : Pad l p i (sumRight z) :=
  hz.rough_base (smooth_sumRight.tt le_rfl) deep_sumRight

theorem sum_pair (hx : Pad l p i x) (hy : Pad l p i y) : Pad l p i (sumPair x y) :=
  (hx.smooth_dag smooth_sumLeft deep_sumLeft).add (hy.smooth_dag smooth_sumRight deep_sumRight)

end Pad

end

/-! ## Symmetrization -/

namespace Dock

section

variable [Swap I]

/-- Restore reality. -/
def clean (x : CField I) : CField I :=
  (2 : ℂ)⁻¹ • (x + cbar x)

/-- Restore reality, then reflection symmetry. -/
def polish (R : Reflection → COp I I) (x : CField I) : CField I :=
  (2 : ℂ)⁻¹ • (clean x + R .wall (clean x))

variable (R : Reflection → COp I I)

theorem cbar_clean (x : CField I) : cbar (clean x) = clean x := by
  rw [clean, map_smulₛₗ, map_add, cbar_cbar, add_comm]
  rw [map_inv₀, map_ofNat]

theorem polish_fixed {x : CField I} (hc : cbar x = x) (hm : R .wall x = x) :
    polish R x = x := by
  have half : (2 : ℂ)⁻¹ • (x + x) = x := by rw [smul_add, ← add_smul]; norm_num
  rw [polish, clean, hc, half, hm, half]

theorem polish_sub (x y : CField I) :
    polish R (x - y) = polish R x - polish R y := by
  have he : clean (x - y) = clean x - clean y := by
    simp only [clean, map_sub, ← smul_sub, sub_add_sub_comm]
  simp only [polish, he, map_sub, ← smul_sub, sub_add_sub_comm]

variable [Fintype I] [DecidableEq I] {R}
  {d : ℕ} {M : Reflection → S3 → Matrix I I ℂ}

theorem polish_cbar (hr : MirrorAction d M R) (x : CField I) :
    cbar (polish R x) = polish R x := by
  rw [polish, map_smulₛₗ, map_add, hr.cbar_ap, cbar_clean, map_inv₀, map_ofNat]

theorem polish_wall (hr : MirrorAction d M R) (x : CField I) :
    R .wall (polish R x) = polish R x := by
  rw [polish, map_smul, map_add, hr.inv, add_comm]

theorem polish_pad [Request] [Design] [Scene]
    [BaseAPI] [RoughAPI] [GalaxyAPI] [BrightSky] [BandAPI]
    (hr : MirrorAction d M R) {l p : Hy ℝ} {i : HPane} {x : Hy (CField I)}
    (hx : Pad l p i x) :
    Pad l p i (polish R x) :=
  have h : Pad l p i (clean x) := (hx.add hx.conj).smul_const _
  (h.add (h.wall hr)).smul_const _

end

/-! ## Docking a pair -/

def pin : Pin := ⟨0.03, 0.04, by norm_num, by norm_num, by norm_num⟩

def wave [Period] (x : WaveField) : WaveField :=
  pin.op (polish reflectWave x)

def ell (x : EllField) : EllField :=
  sumPair (polish reflectState (sumLeft x)) (polish reflectState (sumRight x))

end Dock

open Dock

/-- Restore all constraints. Fixes pairs which satisfy them and are
in a slightly narrower cone. -/
def dock [Period] (x : RunField) : RunField :=
  sumPair (Dock.wave (wavePart x)) (Dock.ell (ellPart x))

section

private theorem sum_pair_sub (x x' : CField I) (y y' : CField J) :
    sumPair (x - x') (y - y') = sumPair x y - sumPair x' y' := by
  simp only [sumPair, map_sub, sub_add_sub_comm]

variable [Period]

theorem wave_dock (x : RunField) : wavePart (dock x) = Dock.wave (wavePart x) :=
  sumLeft_sumPair ..

theorem ell_dock (x : RunField) : ellPart (dock x) = Dock.ell (ellPart x) :=
  sumRight_sumPair ..

theorem dock_sub (x y : RunField) : dock (x - y) = dock x - dock y := by
  simp only [dock, wave, ell, map_sub, polish_sub, sum_pair_sub]

variable [JointAPI] [AlignedAPI]

theorem dock_aligned [BaseAPI] [MirrorOK] (x : RunField) : Aligned 0.04 (dock x) where
  cone := by rw [wave_dock]; exact pin.cone _
  tt := by rw [wave_dock]; exact pin.tt _
  mirror := by
    rw [reflectRun_ap, reflectEll_ap, wave_dock, ell_dock]
    rw [wave, ell, sumLeft_sumPair, sumRight_sumPair, pin.reflect_ap,
      polish_wall MirrorOK.wave, polish_wall MirrorOK.state, polish_wall MirrorOK.state]
    rfl
  real := by
    rw [dock, wave, ell, cbar_sumPair, cbar_sumPair, pin.real_ap, polish_cbar MirrorOK.wave,
      polish_cbar MirrorOK.state, polish_cbar MirrorOK.state]

theorem dock_fixed {x : RunField} (hx : Aligned 0.03 x) :
    dock x = x := by
  have mw := congrArg (fun t => sumLeft t) hx.mirror
  have me := congrArg (fun t => sumRight t) hx.mirror
  simp only [reflectRun_ap, sumLeft_sumPair, sumRight_sumPair] at mw me
  have ml := congrArg (fun t => sumLeft t) me
  have mr := congrArg (fun t => sumRight t) me
  simp only [reflectEll_ap, sumLeft_sumPair, sumRight_sumPair] at ml mr
  have hw := congrArg (fun t => sumLeft t) hx.real
  have hl := congrArg (fun t => sumLeft (sumRight t)) hx.real
  have hr := congrArg (fun t => sumRight (sumRight t)) hx.real
  simp only [sumLeft_cbar, sumRight_cbar] at hw hl hr
  rw [dock, wave, ell, wavePart, ellPart, polish_fixed _ hw mw, polish_fixed _ hl ml,
    polish_fixed _ hr mr]
  rw [pin.fixed hx.cone hx.tt, sumPair_parts, sumPair_parts]

end

theorem Pad.docked [Request] [Design] [Scene]
    [BaseAPI] [RoughAPI] [GalaxyAPI] [BrightSky] [BandAPI]
    [SplitAPI] [SplitDeepAPI] [ConeAPI] [ConeDeep] [MirrorOK]
    {l p : Hy ℝ} {i : HPane} {x : Hy RunField}
    (hx : Pad l p i x) :
    Pad l p i (dock x) :=
  .sum_pair
    ((polish_pad MirrorOK.wave hx.left).rough_base (pin.rough ..) pin.deep)
    (.sum_pair (polish_pad MirrorOK.state hx.right.left)
      (polish_pad MirrorOK.state hx.right.right))

/-! ## Elementary norm estimates -/

section

variable {a b : ℝ}

theorem contract_ball {T : MatOp I J} {u : Wt I} {v : Wt J} {x : Arr I}
    (h : MBd u v T 1) (hx : Ball u x a) : Ball v (T x) a := by
  simpa only [one_mul] using h.ap hx

theorem pair_ball (w : Wt CIdx) {x : CField I} {y : CField J}
    (hx : Ball w.fiber x a) (hy : Ball w.fiber y b) :
    Ball w.fiber (sumPair x y) (a + b) :=
  (contract_ball (mbd_sumLeft_dag w) hx).add (contract_ball (mbd_sumRight_dag w) hy)

theorem half_ball {w : Wt I} {x y : Arr I} (hx : Ball w x a) (hy : Ball w y a) :
    Ball w ((2 : ℂ)⁻¹ • (x + y)) a := by
  refine ((hx.add hy).smul _).mono ?_
  rw [norm_inv, Complex.norm_ofNat]
  exact le_of_eq (by ring)

variable [Period] {s : ℝ}

namespace Dock

theorem polish_ball [Fintype I] [DecidableEq I] [Swap I]
    {d : ℕ} {M : Reflection → S3 → Matrix I I ℂ} {R : Reflection → COp I I}
    (hr : MirrorAction d M R) {x : CField I}
    (hx : Ball (temp s) x a) :
    Ball (temp s) (polish R x) a :=
  have h := half_ball hx (hx.cbar (.temp _))
  half_ball h (contract_ball (hr.mbd_temp _ _) h)

variable [MirrorOK]

theorem ell_ball {x : EllField} (hx : Ball (temp s) x a) :
    Ball (temp s) (ell x) (a + a) :=
  pair_ball (tempFreq s)
    (polish_ball MirrorOK.state (contract_ball (mbd_sumLeft (tempFreq s)) hx))
    (polish_ball MirrorOK.state (contract_ball (mbd_sumRight (tempFreq s)) hx))

theorem wave_ball [JointAPI] {x : WaveField} (hx : Ball (temp s) x a) :
    Ball (temp s) (wave x) a :=
  contract_ball (pin.mbd_temp s) (polish_ball MirrorOK.wave hx)

end Dock

theorem dock_ball [MirrorOK] [JointAPI] {x : RunField}
    (hx : Ball 1 x a) :
    Ball 1 (dock x) (3 * a) := by
  have hx' : Ball (temp 0) x a := by simpa
  have h : Ball (temp 0) (dock x) (a + (a + a)) :=
    pair_ball (tempFreq 0)
      (wave_ball (contract_ball (mbd_sumLeft (tempFreq 0)) hx'))
      (ell_ball (contract_ball (mbd_sumRight (tempFreq 0)) hx'))
  rw [show 3 * a = a + (a + a) by ring]
  simpa using h

end

/-! ## Weak norm -/

section
variable [Period]

namespace weakSize

theorem mbd_ell : MBd 1 (temp (-0.5)) ellPart 1 :=
  (show MBd 1 1 ellPart 1 from mbd_sumRight 1).wmono le_rfl (temp.le_one (by norm_num))

theorem weak_nonneg (x : RunField) : 0 ≤ weakSize x :=
  add_nonneg (wnorm_nonneg ..) (wnorm_nonneg ..)

variable {x y : RunField}

omit [Period] in
theorem fits_wave (hx : Fits 1 x) : Fits 1 (wavePart x) :=
  (mbd_sumLeft 1).maps.ap hx

theorem fits_ell (hx : Fits 1 x) : Fits (temp (-0.5)) (ellPart x) :=
  mbd_ell.maps.ap hx

theorem weak_le (hx : Fits 1 x) : weakSize x ≤ 2 * wnorm 1 x := by
  rw [two_mul]
  exact add_le_add (contract_ball (mbd_sumLeft 1) hx.self).wnorm_le
    (contract_ball mbd_ell hx.self).wnorm_le

theorem weak_dock [MirrorOK] [JointAPI] (hx : Fits 1 x) :
    weakSize (dock x) ≤ 2 * weakSize x := by
  have hw : Ball (temp 0) (wavePart x) (wnorm 1 (wavePart x)) := by
    simpa using (fits_wave hx).self
  have hw' := (wave_ball hw).wnorm_le
  simp at hw'
  rw [weakSize, wave_dock, ell_dock, weakSize, mul_add, two_mul, two_mul]
  exact add_le_add (hw'.trans (le_add_of_nonneg_right (wnorm_nonneg ..)))
    (ell_ball (fits_ell hx).self).wnorm_le

theorem weak_add (hx : Fits 1 x) (hy : Fits 1 y) :
    weakSize (x + y) ≤ weakSize x + weakSize y := by
  unfold weakSize
  rw [map_add, map_add, add_add_add_comm]
  exact add_le_add ((fits_wave hx).self.add (fits_wave hy).self).wnorm_le
    ((fits_ell hx).self.add (fits_ell hy).self).wnorm_le

end weakSize
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak
