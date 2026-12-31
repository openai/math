module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Velvet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Scope
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Centering the moving pane

Parallel axes, electric tensor and higher optics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal sequence of lemmas sharing theory assumptions.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open ZoomCalc AxK Ext Wave Wave.Lab Echo
open scoped Matrix
open Cal KCanvas Ext.EE.Spot Filter

/-! ## Disk first jet -/

section
variable [Zoom] [ArcTheory] [Cal.ZoomTheory] [AxK.Theory]

lemma dm_dif {n m l} {f : KV n → KMat m l} {x} (h : HolAt f x) (i) :
    dm f x i = difZ f x (Pi.single i 1) := by
  ext j k
  exact (HasDifZ.apply (HasDifZ.apply (h.hasDifZ _) j) k).difZ

lemma dm_pull_eq {g h : Field4} {f : KV 4 → KV 4} {x}
    (hf : HolAt f x) (hg : niceM g (f x)) (hh : niceM h (f x))
    (e : g (f x) = h (f x)) (d : dm g (f x) = dm h (f x)) :
    dm (pullback f g) x = dm (pullback f h) x := by
  rw [ee_pull,ee_pull,dm_pull (niceV_zoom.mpr hf) hg,dm_pull (niceV_zoom.mpr hf) hh,e,d]

lemma dm_pull_zero {g : Field4} {f : KV 4 → KV 4} {x}
    (hf : HolAt f x) (hg : niceM g (f x)) (df : dm (Jac f) x = 0)
    (dg : dm g (f x) = 0) :
    dm (pullback f g) x = 0 := by
  rw [ee_pull,dm_pull (niceV_zoom.mpr hf) hg, funext (jac_self f), df,dg]
  funext
  simp [EE.pullD]

lemma Round.dm_eq {g h : Field4} {a b} (hg : Round g a b) (hh : Round h a b) (t) :
    dm g (axis t) = dm h (axis t) := by
  funext i; cases i using Fin.cases
  · rw [hg.dt,hh.dt]
  · rw [hg.dx,hh.dx]

lemma wind_zero (i) : wind 0 i = 0 := by
  have h : skewAxle 0 = 0 := by
    ext j k
    simp [skewAxle,cross3]
    fin_cases j <;> rfl
  have v : (skewAxle 0).col i = 0 := by rw [h]; rfl
  simp [wind,v]

variable [Transit]
variable [Hyp.API] [Hyp.ZoomAPI] [Collar.ShiftAPI]

lemma disk_axis (t) : toDisk (axis t) = axis t := disk_center (rad_line _)

lemma model_axis_nice {d} (l : 1+d ≠ 0) (a t) :
    niceM (model d a) (axis t) :=
  (model_metric l (by rw [z_axis]; exact one_ne_zero)).nice

lemma disk_flat (t) : dm (pullback toDisk (model 0 0)) (axis t) = 0 := by
  have a : srad (axis t) = 0 := rad_line _
  have nz : 1 + (0:K) ≠ 0 := by simp
  refine dm_pull_zero (disk_at (center_hall a))
    ((disk_axis t).symm ▸ model_axis_nice nz _ t) ?_ ?_
  · funext i
    rw [dm_dif ⟨_,Transit.regular_jac.hol _ (center_hall a)⟩]
    exact Transit.d_jac_center a i
  · rw [disk_axis]
    funext i
    cases i using Fin.cases
    · exact (model_round nz _).dt _
    · rw [(model_round nz _).dx,neg_zero,wind_zero]; rfl

end

/-! ## Block derivatives -/

section
variable [Zoom]

lemma head_block (a b) : head a b = Collar.block a 0 0 b := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Collar.block, Collar.put]

lemma wall_head (ℓ) : wall ℓ = head (-(ℓ^2)) ((4:K) • 1) := by
  rw [wall_eq, head_block]

lemma eta_head : keta 4 = head (-1) 1 := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [keta, Matrix.diagonal_apply, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]

lemma wall_dye {B : KMat 3 3} (hB : Bᵀ * B = 1) (ℓ b : K) :
    dye (head b ((2⁻¹:K) • B)) (wall ℓ) = head (-((b*ℓ)^2)) 1 := by
  rw [dye,head_transpose,wall_head,head_mul,head_mul]
  congr 1
  · ring
  rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.mul_smul, mul_one, Matrix.smul_mul,
    Matrix.smul_mul,hB,smul_smul,smul_smul]
  norm_num

lemma head_sub (a c B D) : head a B - head c D = head (a-c) (B-D) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp

lemma jac_ktx {n} {t : KV n → K} {s : KV n → KV 3} {x} {M : KMat 4 n}
    (dt : ∀ v, HasDifZ t x v ((M *ᵥ v) 0))
    (ds : ∀ v, HasDifZ s x v (ksp (M *ᵥ v))) :
    Jac (fun y => ktx (t y) (s y)) x = M := by
  ext i j
  nth_rw 1 [show M i j = (M *ᵥ Pi.single j 1) i by rw [Matrix.mulVec_single_one]; rfl]
  cases i using Fin.cases with
  | zero => exact (dt _).difZ
  | succ i =>
    simp only [Jac, Matrix.of_apply, ktx_succ]
    exact ((ds _).apply i).difZ

lemma dif_space {x v : KV 4} : HasDifZ ksp x v (ksp v) :=
  HasDifZ.id.linear (show KV 4 →ₗ[K] KV 3 from ⟨⟨ksp,ksp_add⟩,ksp_smul⟩)

lemma dif_vec {n m} {X} [Add X] [SMul K X] {x v : X} {f : X → KMat n m}
    {g : X → KV m} {a b} (hf : HasDifZ f x v a) (hg : HasDifZ g x v b) :
    HasDifZ (fun y => f y *ᵥ g y) x v ((a *ᵥ g x) + (f x *ᵥ b)) :=
  hf.bilinear hg (Matrix.mulVecBilin ..)

lemma disk_jac [AxK.Theory] [Transit] (t) :
    Jac toDisk (axis t) = head 1 ((2⁻¹:K) • 1) := by
  change Jac toDisk (line t) = _
  rw [Transit.jac_center (rad_line _)]
  ext i j
  have v (i : Fin 3) : vec4 (1:K) 2⁻¹ 2⁻¹ 2⁻¹ i.succ = 2⁻¹ := by
    fin_cases i <;> rfl
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.diagonal_apply,Ne.symm (Fin.succ_ne_zero _), v, Matrix.one_apply]

end

/-! ## Observation charts -/

namespace Shuttle
variable [Request] [Design] [Block] [Loom] [Tidy]
variable [ArcTheory] [ElemTheory] [AxK.Theory] [AFTheory]
variable [BellTheory] [TidyTheory] [Tip.TiltTheory]
variable [GenericTheory] [Cal.ZoomTheory]
variable [TransferTheory] [FilterTheory]
variable [SS.ToolsTheory]
variable [Kin.BridgeTheory]
variable [KmanTheory] [PaletteTheory] [Transit]
variable [SecNorm] [SolverOps] [SolverTheory]
variable [WAction.Theory] [Collar.Theory] [EE.Theory]
variable [PictureTheory] [Kin.CovTheory]
variable [Hyp.API] [Hyp.ZoomAPI] [Collar.ShiftAPI]
variable (R : Shuttle)

def Frame.view (W : Frame) (x : KV 4) := toDisk (W.map x)

lemma Frame.axis_map (W : Frame) (s) : W.map (axis s) = axis (W.time (axis s)) := by
  rw [map,axis_space,Matrix.mulVec_zero]; rfl

lemma Frame.axis_view (W : Frame) (s) :
    W.view (axis s) = axis (W.time (axis s)) := by rw [view,axis_map,disk_axis]

lemma axis_glow (s) : axis s ∈ glow := by
  change High _ (srad (line s))
  rw [rad_line]; exact .zero

lemma axis_hall {p : ℝ} (s) : axis s ∈ hall p := center_hall (rad_line s)

lemma axis_disc {p : ℝ} {s x} (h : x ∈ disc p (axis s)) : High p (srad x) := by
  have h' := High.ksp h
  rwa [ksp_sub,axis_space,sub_zero,←high_rad] at h'

abbrev main := centerMetric R.g₀

lemma main_high {x} (h : High R.k (srad x)) :
    R.main x = WAction.phys kZ R.velvet x := by
  rw [main,centerMetric,R.velvet_neutral h]
  rfl

lemma round : Round R.main R.ℓ (centerConn R.g₀) :=
  of_centered R.fill.centered

lemma main_metric (s) : IsMetricAt R.main (axis s) :=
  (R.velvet_air (tube_high (axis_glow _)) (by rw [z_axis]; exact one_ne_zero)).metric.congr
    ⟨R.k, fun _ h => (R.main_high (axis_disc h)).symm⟩

namespace Good

variable {R} {W : Frame} (g : R.Good W)
include g

lemma view_metric (s) : IsMetricAt R.main (W.view (axis s)) := by
  rw [Frame.axis_view]; exact R.main_metric _

lemma view_at {x} (hx : x ∈ hall (2*R.k)) : HolAt W.view x :=
  (disk_at (band_anti (by fare) (g.maps hx))).comp (g.at_hall hx)

lemma view_pull (s) :
    R.raw W =ᶠ[nhdsZ (axis s)] pullback W.view R.main := by
  refine ⟨R.k, fun x hx => ?_⟩
  have r : High R.k (srad x) := axis_disc hx
  have h := g.at_hall (hall_of_high (r.mono R.kpos.le))
  have m : High R.k (srad (W.map x)) := by rwa [g.rad]
  have b : W.map x ∈ hall 0 := hall_of_high (m.mono R.kpos.le)
  change R.raw W x = pullback (fun y => toDisk (W.map y)) _ _
  rw [g.physical,← pull_pull _ (disk_at b) h,dye_pull,dye_pull,R.canvas_phys b,
    dye_pull,dye_pull,R.main_high (disk_high R.kpos.le m)]

lemma view_jac (s) :
    Jac W.view (axis s) = head 1 ((2⁻¹:K) • 1) * Jac W.map (axis s) := by
  have a := disk_at (band_anti (by fare) (g.maps (axis_hall s)))
  unfold Frame.view
  rw [jac_comp a (g.at_hall (axis_hall _)),Frame.axis_map,disk_jac]

lemma view_chart (s) : IsChartAt W.view (axis s) := by
  refine ⟨niceV_zoom.mpr (g.view_at (axis_hall s)), ?_⟩
  rw [g.view_jac, Matrix.det_mul, head_det, one_mul, Matrix.det_smul,
    Matrix.det_one,mul_one]
  exact mul_ne_zero (by positivity) (g.jac_det (axis_hall s)).ne_zero

end Good

/-- Product form of differential on axis. -/
def Lift (W : Frame) (s b : K) := Jac W.map (axis s) = head b (W.basis (axis s))

lemma lift {W : Frame} {s b} (dt : ∀ v, HasDifZ W.time (axis s) v (b * v 0))
    (basis : HolAt W.basis (axis s)) :
    Lift W s b := by
  refine jac_ktx (fun v => by rw [head_vec,ktx_zero]; exact dt v) ?_
  intro v
  have h := dif_vec (basis.hasDifZ v) dif_space
  rw [head_vec,ksp_ktx]
  rwa [axis_space, Matrix.mulVec_zero, zero_add] at h

namespace Good
variable {R} {W : Frame} (g : R.Good W) {s b : K}
include g

lemma view_lift (l : Lift W s b) :
    Jac W.view (axis s) = head b ((2⁻¹:K) • W.basis (axis s)) := by
  rw [g.view_jac,l,head_mul,one_mul,Matrix.smul_mul,one_mul]

lemma axis_wall (l : Lift W s b) :
    R.raw W (axis s) = head (-((b*R.ℓ)^2)) 1 := by
  rw [spot (g.view_pull s), dye_pull, g.view_lift l, Frame.axis_view, R.round.value,
    wall_dye (g.orth (axis s))]

end Good

lemma spring_dt (i x v) :
    HasDifZ (R.spring i).time x v (R.ℓ⁻¹ * v 0) := by
  change HasDifZ (fun _ => _ + _ / _) _ _ _
  simp only [div_eq_mul_inv]
  simpa only [mul_zero,add_zero,zero_add,mul_comm] using
    (HasDifZ.const (R.hand i)).add
      ((HasDifZ.id.apply 0 (x:=x) (v:=v)).mul (.const R.ℓ⁻¹))

lemma spring_lift (i s) : Lift (R.spring i) s R.ℓ⁻¹ :=
  lift (R.spring_dt _ _) ⟨_,(R.spring_basis i).hol _ (Set.mem_univ _)⟩

lemma fleet_lift (i s) :
    Lift (R.fleet i) s (R.tick ((R.fleet i).time (axis s)))⁻¹ := by
  refine lift ?_ ⟨_,(R.fleet_basis i).hol _ (Set.mem_univ _)⟩
  intro v
  have h := ((HasDifZ.const i.1).add (HasDifZ.id.apply 0 (x:=axis s) (v:=v))).comp
    ⟨_,R.lab_hol .one _⟩
  rw [zero_add,R.dif_lab,div_eq_inv_mul] at h
  exact h

lemma ref_axis (i s) : R.refPane i (axis s) = keta 4 := by
  rw [refPane, (R.good_spring i).axis_wall (R.spring_lift _ _), eta_head,
    inv_mul_cancel₀ R.lapse_price.ne_zero,one_pow]

lemma live_axis (i s) :
    Price (life-R.fee) (R.live i (axis s) - keta 4) := by
  let t := (R.fleet i).time (axis s)
  rw [live,(R.good_fleet i).axis_wall (R.fleet_lift _ _),eta_head,head_sub,
    sub_self, neg_sub_neg]
  have z := R.tick_price t
  let y := (R.tick t)⁻¹ * R.ℓ
  have e : Price (life-R.fee) (1-y) := by
    unfold y
    rw [← inv_mul_cancel₀ z.ne_zero,← mul_sub]
    exact pmulr (by zprice [z]) (R.tick_dif t)
  apply head_price _ Price.zero
  change Price _ (1-y^2)
  rw [show 1-y^2 = (1-y)*(1+y) by ring]
  exact pmull e (Price.one.add (recover (e.sub_symm.mono (by fare)) .one))

end Shuttle

/-! ## Reversing the spin -/

section
variable [Zoom]

def wheel : KMat 3 3 := !![0, -1, 0; 1, 0, 0; 0, 0, 0]

lemma spin_vec (a x) : Collar.spin a x = skewAxle a *ᵥ x := by
  ext i; rw [axle,Matrix.mulVec,dotProduct]
  fin_cases i <;> simp [Fin.sum_univ_three,Collar.spin] <;> ring

private lemma all3 (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨a,b,c⟩ i => by fin_cases i <;> assumption⟩
lemma axle_smul (b : K) (a) : skewAxle (b • a) = b • skewAxle a := by
  rw [axle,axle]
  ext i j
  revert i j
  simp only [all3, Matrix.of_apply,Matrix.cons_val,Matrix.smul_apply,Pi.smul_apply,
    smul_neg,smul_zero,and_self]

lemma axle_column (Q : KMat 3 3) :
    skewAxle (Q.col 2) * Q = (Q.adjugate)ᵀ * wheel := by
  ext i j; rw [Matrix.mul_apply,Matrix.mul_apply,axle,Matrix.adjugate_fin_three]
  revert i j
  simp only [all3, wheel, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.col_apply,
    Matrix.of_apply,Matrix.cons_val,zero_mul,mul_zero,mul_one,mul_neg,zero_add,add_zero]
  repeat' apply And.intro
  all_goals ring

lemma axle_rotation {Q : KMat 3 3} (h : Qᵀ * Q = 1) (d : Q.det = 1) :
    skewAxle (Q.col 2) * Q = Q * wheel := by
  have a : Q.adjugate = Qᵀ := by
    rw [← one_mul Q.adjugate, ← h, mul_assoc, Matrix.mul_adjugate, d,
      one_smul, mul_one]
  rw [axle_column,a,Matrix.transpose_transpose]

lemma turn_dt [AxK.Theory] [ArcTheory] [ElemTheory] (x v) :
    difZ turntable x v = v • (wheel * turntable x) := by
  have h : HolAt turntable x := ⟨0,turn_hol _⟩
  ext i j
  rw [← (HasDifZ.apply (HasDifZ.apply (h.hasDifZ v) i) j).difZ,
    Matrix.smul_apply,smul_eq_mul,mul_comm,Matrix.mul_apply]
  apply HasDifZ.difZ
  revert i j
  simp only [all3,wheel,turntable,Fin.sum_univ_three,Matrix.of_apply,Matrix.cons_val,
    neg_one_mul,one_mul,zero_mul,mul_zero,zero_add,add_zero]
  repeat' apply And.intro
  · exact HasDifZ.id.cos
  · rw [neg_mul]; exact HasDifZ.id.sin.neg
  · exact .const _
  · exact HasDifZ.id.sin
  · exact HasDifZ.id.cos
  all_goals exact .const _

lemma block_vec (a c d v) :
    Collar.block a 0 c d *ᵥ v = ktx (a*v 0) (v 0 • c + d *ᵥ ksp v) := by
  nth_rw 1 [←ktx_ksp v]
  change _ *ᵥ Collar.put _ _ = Collar.put _ _
  rw [Collar.block_mulVec,zero_dotProduct,add_zero]

lemma dye_disk {B : KMat 3 3} (h : Bᵀ * B = 1) {x y}
    (e : srad y = srad x) :
    dye (head 1 B) (Collar.g y) = Collar.g x := by
  have f : Collar.factor (ksp y) = Collar.factor (ksp x) := by
    rw [srad_krad,srad_krad] at e
    unfold Collar.factor
    rw [← krad_sq,← krad_sq,e]
  rw [disk_block,disk_block, ← head_block, ← head_block,dye,head_transpose,
    head_mul,head_mul, Matrix.mul_smul,mul_one, Matrix.smul_mul,mul_one,h,f,one_mul]

lemma untilt {ℓ : K} (h : ℓ ≠ 0) (a B y) :
    Collar.tilt (ℓ-1) (-a) y *
      Collar.block ℓ⁻¹ 0 ((-ℓ⁻¹) • (skewAxle a *ᵥ y)) B = head 1 B := by
  rw [Collar.tilt,spin_neg',spin_vec,Collar.block_mul,head_block]
  simp [h]

lemma z_rad {x y} (e : srad y = srad x) : kZ y = kZ x := by
  rw [srad_krad,srad_krad] at e
  rw [z_eq,z_eq, Collar.factor,Collar.factor, ←krad_sq,←krad_sq,e]

end

namespace Shuttle
variable [Request] [Design] [Block] [Loom] [Tidy]
variable [ArcTheory] [ElemTheory] [AxK.Theory] [AFTheory]
variable [BellTheory] [TidyTheory] [Tip.TiltTheory]
variable [GenericTheory] [Cal.ZoomTheory]
variable [TransferTheory] [FilterTheory]
variable [SS.ToolsTheory]
variable [Kin.BridgeTheory]
variable [KmanTheory] [PaletteTheory] [Transit]
variable [SecNorm] [SolverOps] [SolverTheory]
variable [WAction.Theory] [Collar.Theory] [EE.Theory]
variable [PictureTheory] [Kin.CovTheory]
variable [Hyp.API] [Hyp.ZoomAPI] [Collar.ShiftAPI]
variable (R : Shuttle)

abbrev A := centerConn R.g₀

lemma axle_Q : skewAxle R.A * R.Q = R.ω • (R.Q * wheel) := by
  have a : R.A = R.ω • R.Q.col 2 := R.run.conn
  rw [a,axle_smul,Matrix.smul_mul,axle_rotation R.Q_orth R.Q_det]

lemma spring_db (i x v) :
    HasDifZ (R.spring i).basis x v
      ((-(v 0) * R.ℓ⁻¹) • (skewAxle R.A * (R.spring i).basis x)) := by
  have h : HasDifZ (fun y => R.bearing i - R.ω * (y 0 / R.ℓ)) x v
      (-(R.ω * (v 0 * R.ℓ⁻¹))) := by
    simp only [div_eq_mul_inv]
    simpa using (HasDifZ.const (R.bearing i)).sub ((HasDifZ.const R.ω).mul
      ((HasDifZ.id.apply 0 (x:=x) (v:=v)).mul (.const R.ℓ⁻¹)))
  have m := (HasDifZ.const R.Q).mul (h.comp ⟨0,turn_hol _⟩)
  rw [zero_mul,zero_add,turn_dt,Matrix.mul_smul,←mul_assoc R.Q] at m
  rw [funext (R.spring_basis_eq i), ←mul_assoc (skewAxle R.A), R.axle_Q, Matrix.smul_mul,smul_smul,
    show -(v 0)*R.ℓ⁻¹*R.ω = -(R.ω * (v 0 * R.ℓ⁻¹)) by ring]
  exact m

lemma spring_jac (i x) :
    Jac (R.spring i).map x = Collar.block R.ℓ⁻¹ 0
      ((-R.ℓ⁻¹) • (skewAxle R.A *ᵥ ksp ((R.spring i).map x)))
      ((R.spring i).basis x) := by
  apply jac_ktx
  · intro v; rw [block_vec,ktx_zero]; exact R.spring_dt _ _ _
  · intro v
    have h := dif_vec (R.spring_db i x v) dif_space
    rw [Matrix.smul_mulVec] at h
    rw [block_vec,ksp_ktx,smul_smul,mul_neg,←neg_mul]
    have m : ksp ((R.spring i).map x) = _ := ksp_ktx ..
    rw [m,Matrix.mulVec_mulVec]
    exact h

abbrev proxy := model (R.ℓ - 1) (-R.A)

lemma spring_reverse (i) : pullback (R.spring i).map R.proxy = model 0 0 := by
  funext x
  let y := (R.spring i).map x
  have g := R.good_spring i
  rw [model_zero, dye_pull,proxy,model,dye_smul,R.spring_jac]
  change _ • dye _ (dye (Collar.tilt _ _ (ksp y)) (Collar.g y)) = _
  rw [dye_dye, untilt R.lapse_price.ne_zero, dye_disk (g.orth x) (g.rad x),
    z_rad (g.rad x)]
  rfl

lemma spring_disk (i) {x} (hx : x ∈ hall 0) :
    (R.spring i).view x = (R.spring i).map (toDisk x) := by
  refine event (by rfl) ?_
  have e := (R.good_spring i).rad x
  rw [Frame.view, disk_space (hall_same hx e), e, Frame.map, Frame.map,
    ksp_ktx,ksp_ktx,disk_space hx, Matrix.mulVec_smul]; rfl

lemma spring_proxy (i s) :
    pullback (R.spring i).view R.proxy =ᶠ[nhdsZ (axis s)]
      pullback toDisk (model 0 0) := by
  refine ⟨0, fun x hx => ?_⟩
  have g := R.good_spring i
  have r := axis_disc hx
  have e : (R.spring i).view =ᶠ[nhdsZ x] (fun y => (R.spring i).map (toDisk y)) :=
    ⟨0,fun _ h => R.spring_disk i (disc_band (hall_of_high r) h)⟩
  have m := g.at_hall (hall_of_high (disk_high le_rfl r))
  change pullback _ _ x = pullback _ _ x
  rw [pull_eq _ (g.view_at (hall_of_high r)) e,
    ← pull_pull _ m (disk_at (hall_of_high r)), R.spring_reverse]

lemma ref_flat (i s) : dm (R.refPane i) (axis s) = 0 := by
  have nz : 1 + (R.ℓ - 1) ≠ 0 := by simpa using R.lapse_price.ne_zero
  have b : Round R.proxy R.ℓ R.A := by simpa using model_round nz (-R.A)
  have g := R.good_spring i
  rw [refPane, dm_eq (g.view_pull s),
    dm_pull_eq (h:=R.proxy) (g.view_at (axis_hall _)) (g.view_metric s).nice,
    dm_eq (R.spring_proxy i s), disk_flat]
  · rw [Frame.axis_view]; exact model_axis_nice nz _ _
  · rw [Frame.axis_view, R.round.value, b.value]
  · rw [Frame.axis_view]; exact R.round.dm_eq b _

end Shuttle

/-! ## Electric readings -/

section
variable [Zoom]

def electric (W : Four) : KMat 3 3 := Matrix.of fun i j => W i.succ 0 j.succ 0

def lower (W : Four) (a : K) : KMat 3 3 := Matrix.of fun i j => W i.succ 0 j.succ 0 / a

abbrev Six := Fin 4 → Fin 4 → Four

def electric2 (W : Six) : Spectrum4 := fun i j => electric (W i.succ j.succ)

lemma electric_eq (ℓ : K) (Q : KMat 3 3) (W : Four) (i j) :
    EE.pullFour (head ℓ⁻¹ ((2⁻¹:K) • Q)) W (Fin.succ i) 0 (Fin.succ j) 0 =
      (Qᵀ * lower W (4*ℓ^2) * Q) i j := by
  rw [EE.pullFour]
  -- Keep the first sum; the temporal indices contract exactly.
  have e (a) : head ℓ⁻¹ ((2⁻¹:K) • Q) a 0 = if a = 0 then ℓ⁻¹ else 0 := by
    cases a using Fin.cases <;> simp
  simp only [e, mul_ite,ite_mul,zero_mul,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ, ↓reduceIte]
  conv => lhs; arg 2; ext; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ, ↓reduceIte]
  simp only [Fin.sum_univ_succ (n:=3), head_tx, head_xx, zero_mul,mul_zero,
    zero_add, Matrix.smul_apply,smul_eq_mul,Finset.sum_const_zero]
  rw [mul_assoc Qᵀ]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, lower, Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

lemma lower_four (W : Four) (a : K) :
    lower W (16*a) = (4⁻¹:K) • lower W (4*a) := by
  ext
  simp only [lower,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  ring

lemma electric2_eq (ℓ : K) (Q : KMat 3 3) (W : Six) (k l) :
    electric2 (EE.pullSix (head ℓ⁻¹ ((2⁻¹:K) • Q)) W) k l =
      ∑ a, ∑ b, (Q a k * Q b l) • (Qᵀ * lower (W a.succ b.succ) (16*ℓ^2) * Q) := by
  ext i j
  rw [electric2,electric,Matrix.of_apply]
  simp only [EE.pullSix,EE.pullFive,Fin.sum_univ_succ (n:=3),head_tx,zero_mul,zero_add,head_xx,
    electric_eq, Matrix.sum_apply,Finset.mul_sum,Finset.sum_const_zero]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [lower_four,Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.smul_apply,smul_eq_mul]
  ring

lemma observe_smul (a : K) (Q) (w : Spectrum) :
    Spectrum.observe Q (a • w) = a • Spectrum.observe Q w := by
  apply Prod.ext
  · change Qᵀ * (a • w.1) * Q = a • (Qᵀ * w.1 * Q)
    rw [Matrix.mul_smul,Matrix.smul_mul]
  · funext i j
    simp only [Spectrum.observe,Prod.smul_snd,Pi.smul_apply,Matrix.mul_smul,
      Matrix.smul_mul,Finset.smul_sum]
    apply Finset.sum_congr rfl; intro _ _
    apply Finset.sum_congr rfl; intro _ _
    exact smul_comm ..

lemma observe_mul (P Q) (w : Spectrum) :
    Spectrum.observe Q (Spectrum.observe P w) = Spectrum.observe (P*Q) w := by
  simp only [Spectrum.observe,Matrix.transpose_mul, Prod.mk.injEq, Matrix.mul_assoc,
    true_and]
  funext i j
  conv =>
    lhs
    simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_assoc,Finset.smul_sum]
  conv =>
    rhs
    simp only [Matrix.mul_apply,Finset.sum_mul]
    simp only [Finset.mul_sum,Finset.sum_smul]
  conv => lhs; arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro _ _
  conv => lhs; arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  iterate 3
    apply Finset.sum_congr rfl
    intro _ _
  rw [smul_smul]
  congr 1
  ring

lemma observe_sub (Q) (w v : Spectrum) :
    Spectrum.observe Q (w-v) = Spectrum.observe Q w - Spectrum.observe Q v := by
  apply Prod.ext
  · simp only [Spectrum.observe,Prod.fst_sub,mul_sub,sub_mul]
  · funext i j
    simp only [Spectrum.observe,Prod.snd_sub,Pi.sub_apply,mul_sub,sub_mul,
      smul_sub,Finset.sum_sub_distrib]

lemma observe_price {p Q} {w : Spectrum} (h : Price 0 Q) (g : Price p w) :
    Price p (Spectrum.observe Q w) := by
  have h' : Price 0 Qᵀ := fun i j => h j i
  refine ⟨pmatl (pmatr h' g.fst) h,fun i j => ?_⟩
  simp only [Spectrum.observe]
  exact Price.sum fun a _ => Price.sum fun b _ =>
    psmulr (pmull (h a i) (h b j)) (pmatl (pmatr h' (g.snd a b)) h)

def flash (g : Field4) (x : KV 4) : Spectrum :=
  (electric (Optic.curv 1 g x),electric2 (Optic.hess 1 g x))

end

namespace Shuttle
variable [Request] [Design] [Block] [Loom] [Tidy]
variable [ArcTheory] [ElemTheory] [AxK.Theory] [AFTheory]
variable [BellTheory] [TidyTheory] [Tip.TiltTheory]
variable [GenericTheory] [Cal.ZoomTheory]
variable [TransferTheory] [FilterTheory]
variable [SS.ToolsTheory]
variable [Kin.BridgeTheory]
variable [KmanTheory] [PaletteTheory] [Transit]
variable [SecNorm] [SolverOps] [SolverTheory]
variable [WAction.Theory] [Collar.Theory] [EE.Theory]
variable [PictureTheory] [Kin.CovTheory]
variable [Hyp.API] [Hyp.ZoomAPI] [Collar.ShiftAPI]
variable (R : Shuttle)

lemma ref_flash_axis (i s) :
    flash (R.refPane i) (axis s) =
      Spectrum.observe ((R.spring i).basis (axis s))
        (optic R.g₀ ((R.spring i).time (axis s))) := by
  have g := R.good_spring i
  have e : R.raw (R.spring i) =ᶠ[nhdsZ (axis s)] pulled (R.spring i).view R.main :=
    g.view_pull s
  rw [flash,refPane,curv_eq e,hess_eq e,
    curv_pulled (g.view_chart s) (g.view_metric s),
    hess_pulled (g.view_chart s) (g.view_metric s),
    Frame.axis_view, g.view_lift (R.spring_lift _ _)]
  apply Prod.ext
  · ext j k
    exact electric_eq _ _ _ _ _
  · funext j k
    exact electric2_eq _ _ _ _ _

lemma ref_flash (i) :
    mon (-lumen) • flash (R.refPane i) 0 =
      Spectrum.observe (R.rose i) (lamp R.g₀ (R.hand i)) := by
  rw [←axis_zero,R.ref_flash_axis, ←observe_smul]
  simp only [spring,axis_time,zero_div,mul_zero,neg_zero,turn_zero,mul_one,add_zero]
  rfl

end Shuttle

/-! ## Comparing scales -/

section
variable [Zoom]

def squash (c : K) (g : Field4) (x) := g (c • x)

variable [Cal.ZoomTheory] [ArcTheory]
variable {c : K} {x : KV 4}

lemma squash_at (c : K) (x : KV 4) : HolAt (fun y => c • y) x :=
  ⟨0,(Hol.const _).smul .id⟩

lemma squash_tend (c : K) (x : KV 4) :
    Tendsto (fun y => c • y) (hood x) (hood (c • x)) :=
  tendsto_hood (niceV_zoom.mpr (squash_at _ _))

lemma squash_D {f g : KV 4 → K} (hf : nice f (c • x)) {b}
    (e : g =ᶠ[hood x] (fun y => b * f (c • y))) (i) :
    D i g x = b * c * D i f (c • x) := by
  have h := ((nice_zoom.mp hf).hasDifZ (Pi.single i 1)).dir_smul c
  have s : HasDifZ (fun y => f (c • y)) x (Pi.single i 1)
      (c * D i f (c • x)) :=
    h.congr_line (Eventually.of_forall fun t => by rw [smul_add,smul_comm t c])
  have r := ((HasDifZ.const b).mul s).congr e.symm
  rw [zero_mul,zero_add,←mul_assoc] at r
  exact r.difZ

variable {g : Field4}

lemma squash_dm (h : niceM g (c • x)) :
    dm (squash c g) x = c • dm g (c • x) := by
  ext i j k
  simpa only [one_mul] using! squash_D (h j k)
    (Eventually.of_forall (fun _ => (one_mul _).symm)) i

lemma squash_ddm (h : niceM g (c • x)) :
    ddm (squash c g) x = c^2 • ddm g (c • x) := by
  ext i j a b
  rw [sq]
  exact squash_D (nice_dm h j a b) (((squash_tend c x).eventually h.eventually).mono
    (fun _ hy => congrArg (fun w => w j a b) (squash_dm hy))) i

lemma squash_metric (h : IsMetricAt g (c • x)) : IsMetricAt (squash c g) x :=
  ⟨h.nice.comp (niceV_zoom.mpr (squash_at c x)),
    (squash_tend c x).eventually h.eventually_isSymm, h.det_ne⟩

lemma squash_einstein (h : niceM g (c • x)) (Λ) :
    einstein (c^2 * Λ) (squash c g) x = c^2 • einstein Λ g (c • x) := by
  rw [einstein,squash_dm h,squash_ddm h]
  simpa only [one_mul,one_smul] using!
    EE.einstein_rescale (one_mul 1) c Λ (g (c • x)) (g (c • x))⁻¹
      (dm g (c • x)) (ddm g (c • x))

lemma Air.zoom {Λ} (h : Air Λ g (c • x)) :
    Air (c^2 * Λ) (squash c g) x where
  metric := squash_metric h.metric
  eqn := by rw [squash_einstein h.metric.nice, h.eqn,smul_zero]

lemma squash_christ (h : niceM g (c • x)) :
    christ (squash c g) x = c • christ g (c • x) := by
  rw [christ,squash_dm h]
  simpa only [one_mul,one_smul] using!
    EE.christ_rescale (one_mul 1) c (g (c • x))⁻¹ (dm g (c • x))

lemma squash_riemann (h : niceM g (c • x)) :
    riemann (squash c g) x = c^2 • riemann g (c • x) := by
  rw [riemann,squash_dm h,squash_ddm h]
  simpa only [one_mul,one_smul] using!
    EE.riemann_rescale (one_mul 1) c (g (c • x)) (g (c • x))⁻¹
      (dm g (c • x)) (ddm g (c • x))

lemma squash_curv (h : niceM g (c • x)) :
    Optic.curv (c^2) (squash c g) x = c^2 • Optic.curv 1 g (c • x) := by
  rw [curv_kul,curv_kul,squash_riemann h,smul_add,smul_smul,mul_one_div]; rfl

lemma squash_four (h : niceM g (c • x)) {w u : KV 4 → Four} {r : K}
    (p : niceFour u (c • x)) (e : w =ᶠ[hood x] (fun y => r • u (c • y))) :
    nablaFour (squash c g) w x = (r*c) • nablaFour g u (c • x) := by
  have d : dFour w x = (r*c) • dFour u (c • x) := by
    funext a i j k l
    exact squash_D (p i j k l) (e.mono fun _ e => congrArg (fun v => v i j k l) e) a
  rw [nablaFour,nablaFour,d,hood_self e,squash_christ h]
  funext a i j k l
  simp only [EE.nablaFour,Pi.smul_apply,smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro _ _
  ring

lemma squash_second (h : IsMetricAt g (c • x)) {w u : KV 4 → Four} {r : K}
    (p : ∀ y, IsMetricAt g y → niceFour u y) (e : w =ᶠ[hood x] (fun y => r • u (c • y))) :
    secondFour (squash c g) w x = (r*c*c) • secondFour g u (c • x) := by
  have n : (nablaFour (squash c g) w) =ᶠ[hood x]
      (fun y => (r*c) • nablaFour g u (c • y)) := by
    exact (((squash_tend c x).eventually h.eventually).and
      (eventually_eventually_nhdsZ e)).mono fun _ y => squash_four y.1.nice (p _ y.1) y.2
  funext a b i j k l
  simp only [secondFour,nablaFive]
  rw [squash_four h.nice (h.nice_nablaFour (p _ h) b)
    (n.mono fun _ hy => congrFun hy b), squash_christ h.nice,hood_self n]
  simp only [nablaFive,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro _ _
  ring

lemma squash_hess (h : IsMetricAt g (c • x)) :
    Optic.hess (c^2) (squash c g) x = c^4 • Optic.hess 1 g (c • x) := by
  rw [show c^4 = c^2*c*c by ring]
  refine squash_second h ?_ ?_
  · exact fun _ h i j k l => (h.nice_riemann i j k l).add
      ((Cal.nice_const _).mul (((h.nice _ _).mul (h.nice _ _)).sub
        ((h.nice _ _).mul (h.nice _ _))))
  · exact ((squash_tend c x).eventually h.eventually).mono fun _ hy => squash_curv hy.nice

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge
