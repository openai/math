module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press.Average
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry

/-!
# Weak equation in the target frame

This file attacks the weak residual. Covariance and commutation with smooth
averaging are exact; estimate afterwards.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Auction

open Bill Ax Cal Ultra Filter Topology MeasureTheory ZoomCalc
open scoped ContDiff Matrix.Norms.Elementwise Matrix
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open EE.Spot

abbrev Field4 := X4 → M4
abbrev J2 := M4 × (Fin 4 → M4) × (Fin 4 → Fin 4 → M4)

def Jet (f : Field4) (x : X4) : J2 := (f x, dm f x, ddm f x)

def densityB (f : Field4) : Field4 := density (-3) (vol f) f

def linB (f : Field4) : Field4 → Field4 := linDensity (-3) (vol f) f

theorem dm_eq {f : Field4} {x : X4} (h : SmoothNear f x) (i : Fin 4) :
    dm f x i = fderiv ℝ f x (Pi.single i 1) := by
  ext
  exact (h.fderiv_matrix ..).symm

def operator (g : Field4) (x : X4) : J2 →L[ℝ] M4 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun j => EE.linDensity (-3) (vol g x) (g x) (g x)⁻¹ (dm g x) (ddm g x)
      j.1 j.2.1 j.2.2
    map_add' := fun _ _ => (EE.linDensity_linear ..).add ..
    map_smul' := fun _ _ => (EE.linDensity_linear ..).smul ..
  }

theorem operator_apply (g h : Field4) (x : X4) :
    operator g x (Jet h x) = linB g h x := rfl

/-! ## Polynomial closure -/

structure Closure (I : Type) where
  P : (I → ℝ) → Prop
  const (r : ℝ) : P (fun _ => r)
  add {f g} : P f → P g → P (f + g)
  mul {f g} : P f → P g → P (f * g)
  neg {f} : P f → P (-f)

namespace Closure

variable {I : Type} (p : Closure I)

def rel : EE.Rel ℝ (I → ℝ) where
  r _ _ := p.P
  add := p.add
  mul := p.mul
  neg := p.neg
  mono h _ := h
  zero := p.const 0
  one := p.const 1
  half := p.const (EE.half : ℝ)

def matrix (f : I → M4) := ∀ i j, p.P (fun t => f t i j)

structure Curve (x : I → X4) (f : I → Field4) : Prop where
  val : p.matrix (fun i => f i (x i))
  d (a : Fin 4) : p.matrix (fun i => dm (f i) (x i) a)
  dd (a b : Fin 4) : p.matrix (fun i => ddm (f i) (x i) a b)

theorem lin {x : I → X4} {g h : I → Field4} (hg : p.Curve x g)
    (hv : p.P (fun i => vol (g i) (x i)))
    (hi : p.matrix (fun i => (g i (x i))⁻¹))
    (hh : p.Curve x h) : p.matrix (fun i => linB (g i) (h i) (x i)) :=
  p.rel.linDensity_pi (p := 0) (Λ := 0) (μ := 0)
    (g := 0) (u := 0) (dg := 0) (ddg := 0) (h := 0) (dh := 0) (ddh := 0)
    (p.const _) hv hg.val hi hg.d hg.dd hh.val hh.d hh.dd

end Closure

/-! ## Regularity and averaging for the linearized Einstein density -/

abbrev Duo := X4 × X4
abbrev Film := X4 → X4 → M4

def cad (p : Duo) : Closure Duo where
  P f := ContDiffAt ℝ ∞ f p
  const _ := contDiffAt_const
  add := ContDiffAt.add
  mul := ContDiffAt.mul
  neg := ContDiffAt.neg

def still (f : Film) (θ : X4) : Field4 := fun x => f x θ

def dp (f : Film) (i : Fin 4) : Film :=
  fun x θ => dm (still f θ) x i

section

variable {f : Film} {p : Duo} (hf : SmoothNear (Function.uncurry f) p)
include hf

theorem frozen : SmoothNear (still f p.2) p.1 :=
  hf.comp (g := fun x => (x,p.2)) (.of_contDiff (contDiff_id.prodMk contDiff_const))

theorem dp_smooth (i : Fin 4) : SmoothNear (Function.uncurry (dp f i)) p := by
  have hs : SmoothNear (fun p => fderiv ℝ (still f p.2) p.1 (Pi.single i 1)) p := by
    filter_upwards [hf] with q hq
    exact (ContDiffAt.fderiv (f := fun p => still f p.2)
      (hq.comp (q,q.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd)) contDiffAt_fst
      (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiffAt_const
  exact hs.congr (hf.eventually.mono fun _ e => (dm_eq (frozen e) i).symm)

theorem cad_curve : (cad p).Curve Prod.fst (fun q => still f q.2) where
  val := contDiffAt_matrix.mp hf.contDiffAt
  d i := contDiffAt_matrix.mp (dp_smooth hf i).contDiffAt
  dd i j := contDiffAt_matrix.mp (dp_smooth (dp_smooth hf j) i).contDiffAt

theorem Jet_cd : ContDiffAt ℝ ∞ (fun q => Jet (still f q.2) q.1) p :=
  hf.contDiffAt.prodMk ((contDiffAt_pi.mpr fun i => (dp_smooth hf i).contDiffAt).prodMk
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      (dp_smooth (dp_smooth hf j) i).contDiffAt))

theorem linB_cd {g : Field4} (hg : IsMetricAt g p.1) :
    ContDiffAt ℝ ∞ (fun q => linB g (still f q.2) q.1) p :=
  contDiffAt_matrix.mpr ((cad p).lin
    (cad_curve (f := fun x _ => g x)
      ((niceM_real.mp hg.nice).comp (g := Prod.fst) (.of_contDiff contDiff_fst)))
    (hg.nice_vol.smoothNear.contDiffAt.comp p contDiffAt_fst)
    (contDiffAt_matrix.mp
      ((niceM_real.mp (hg.nice.inv hg.det_ne)).contDiffAt.comp p contDiffAt_fst))
    (cad_curve hf))

end

namespace Pocket

variable {f : Film} {x : X4} {s : Set X4} (p : Pocket f x s)
include p

theorem dm_int (i : Fin 4) :
    dm (fun v => ∫ θ in s, f v θ) x i = ∫ θ in s, dp f i x θ := by
  rw [dm_eq p.integral]
  refine (pd_setIntegral_compact p.compact
    (fun _ h => (p.smooth _ h).contDiffAt.of_le (by simp)) i).trans ?_
  exact setIntegral_congr_fun p.compact.measurableSet fun θ h =>
    (dm_eq (frozen (p.smooth _ h)) i).symm

theorem ddm_int (i j : Fin 4) :
    ddm (fun v => ∫ θ in s, f v θ) x i j = ∫ θ in s, ddm (still f θ) x i j := by
  have q : Pocket (dp f j) x s :=
    ⟨p.compact, fun _ h => dp_smooth (p.smooth _ h) j⟩
  exact (congrFun (dm_congr (niceM_real.mpr q.integral)
    (p.nhds.mono fun _ t => (t.dm_int j).symm)) i).symm.trans (q.dm_int i)

theorem jet_integrable : IntegrableOn (fun θ => Jet (still f θ) x) s :=
  ContinuousOn.integrableOn_compact p.compact fun _ h =>
    ((Jet_cd (p.smooth _ h)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

open ContinuousLinearMap in
theorem jet_int :
    Jet (fun v => ∫ θ in s, f v θ) x = ∫ θ in s, Jet (still f θ) x := by
  have h (L : J2 →L[ℝ] M4) := L.integral_comp_comm p.jet_integrable
  let P := ContinuousLinearMap.proj (φ := fun _ : Fin 4 => M4) (R := ℝ)
  let Q := ContinuousLinearMap.proj (φ := fun _ : Fin 4 => Fin 4 → M4) (R := ℝ)
  exact Prod.ext (h (fst ..)) <| Prod.ext
    (funext fun i => (p.dm_int i).trans (h ((P i).comp ((fst ..).comp (snd ..)))))
    (funext fun i => funext fun j => (p.ddm_int i j).trans
      (h ((P j).comp ((Q i).comp ((snd ..).comp (snd ..))))))

theorem lin_int (g : Field4) :
    linB g (fun v => ∫ θ in s, f v θ) x = ∫ θ in s, linB g (still f θ) x := by
  rw [← operator_apply, p.jet_int]
  exact ((operator g x).integral_comp_comm p.jet_integrable).symm

end Pocket

/-! ## The physical law -/

def uncomp (g : Field4) : Field4 := fun x => ((omegaR x)^2)⁻¹ • g x

section

variable {g G h H : Field4} {x : X4}
variable (hg : niceM g x) (eg : g =ᶠ[𝓝 x] G)
include hg eg

theorem density_germ (Λ : ℝ) :
    density Λ (vol g) g x = density Λ (vol G) G x := by
  rw [density,density,vol,vol,dm_congr hg eg,ddm_congr hg eg,eg.eq_of_nhds]

theorem div_germ (f : Field4) :
    divDen g f x = divDen G f x := by
  rw [divDen,divDen,christ,christ,dm_congr hg eg,eg.eq_of_nhds]

theorem lin_germ (hh : niceM h x) (eh : h =ᶠ[𝓝 x] H) (Λ : ℝ) :
    linDensity Λ (vol g) g h x = linDensity Λ (vol G) G H x := by
  rw [linDensity,linDensity,vol,vol,dm_congr hg eg,ddm_congr hg eg,eg.eq_of_nhds,
    dm_congr hh eh,ddm_congr hh eh,eh.eq_of_nhds]

end

namespace Cell

variable (c : Cell)

abbrev send (θ : X4) := c.a.seat (c.shift θ)
abbrev body := uncomp c.g

def castBack (θ : X4) (g : Field4) : Field4 :=
  fun y => (c.m^2)⁻¹ • EE.Spot.pull (c.send θ) g y

def Angle (θ : X4) := ‖θ‖ ≤ 10

def Scene (y : X4) := c.a.Inside y ∧ |c.m * y 0| < 99.9

structure View (θ y : X4) : Prop where
  sits : c.a.Sits (c.shift θ) y
  nice : niceV (c.send θ) y
  pos : 0 < (c.mat θ y).det
  metric : IsMetricAt c.body (c.send θ y)
  force : niceM c.F (c.send θ y)

structure Stage : Prop where
  rim : c.a.Frame
  scale : 0 < c.δ
  view {θ y : X4} : Angle θ → c.Scene y → c.View θ y

variable {c} {θ y : X4}

theorem angle_of_pupil (hθ : θ ∈ pupil) : Angle θ :=
  (mem_disc _).mp (pupil_disc hθ)

theorem Scene.within (h : c.Scene y) : c.Within y := ⟨h.1.desk,h.2.le⟩

namespace Stage

variable (s : c.Stage)
include s

theorem unit : (c.m^2)⁻¹ ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ s.rim.pos.ne')

omit s in
theorem Λ : c.data.Λ = ((c.m^2)⁻¹)⁻¹ * (-3) := by rw [Data.Λ,inv_inv,mul_comm]; rfl

theorem scene (hy : y ∈ c.floor) : c.Scene y :=
  ⟨hy.2, ((c.mem_times s.rim.pos).mp hy.1).trans (by norm_num)⟩

theorem nhds (hy : c.Scene y) : ∀ᶠ v in 𝓝 y, c.Scene v :=
  (s.rim.nhds hy.1).and ((continuousAt_const.mul
    (continuous_apply 0).continuousAt).abs.eventually (gt_mem_nhds hy.2))

theorem forcing :
    c.data.atAngle c.data.f θ = pullDen (c.send θ) c.F :=
  c.atAngle_pack s.scale c.force θ

variable (hθ : Angle θ) (hy : c.Scene y)
include hθ hy

theorem metric_eq :
    c.castBack θ c.body y = c.data.g θ y := by
  let v := s.view hθ hy
  have he : c.data.gBar = c.pack c.hole := rfl
  rw [Data.g,he,c.atAngle_pack s.scale]
  let A := c.mat θ y
  let w := omegaR (c.send θ y)
  let l := c.a.veil (c.shift θ) y
  let g := c.g (c.send θ y)
  change (c.m^2)⁻¹ • (Aᵀ * ((w^2)⁻¹ • g) * A) =
    ((z c.m (sp y))^2)⁻¹ • ((l^2 / c.m^2) • (Aᵀ * g * A))
  have hl : 0 < l := s.rim.veil_pos hy.1.desk v.sits
  have e : l * w = z c.m (sp y) := s.rim.veil_omega hy.1.desk v.sits
  rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul,smul_smul,← e,mul_pow,mul_inv]
  congr 1
  rw [div_eq_mul_inv]
  field_simp

theorem cast_metric :
    c.castBack θ c.body =ᶠ[𝓝 y] c.data.g θ :=
  (s.nhds hy).mono fun _ hv => s.metric_eq hθ hv

theorem chart : IsChartAt (c.send θ) y :=
  ⟨(s.view hθ hy).nice,(s.view hθ hy).pos.ne'⟩

local notation "G" => EE.Spot.pull (c.send θ) c.body
local notation "A" => c.mat θ y

theorem nice_back : niceM G y :=
  let v := s.view hθ hy
  nice_pull v.nice v.metric.nice

theorem nice_cast : niceM (c.castBack θ c.body) y :=
  (s.nice_back hθ hy).smul (nice_const _)

omit s hθ hy in
theorem vol_back :
    vol (c.castBack θ c.body) y = ((c.m^2)⁻¹)^2 * vol G y :=
  vol_smul (by simp) (fun _ => _)

theorem vol_seat :
    vol G y = (A).det * vol c.body (c.send θ y) := by
  rw [vol_pull,abs_of_pos (show 0 < (Jac (c.send θ) y).det from (s.view hθ hy).pos)]
  rfl

theorem force_push :
    A * c.data.atAngle c.data.f θ y * (A)ᵀ = (A).det • c.F (c.send θ y) := by
  rw [s.forcing]
  have d : IsUnit (A).det := (s.view hθ hy).pos.ne'.isUnit
  let t := c.F (c.send θ y)
  change A * ((A).det • ((A)⁻¹ * t * (A)⁻¹ᵀ)) * (A)ᵀ = _
  rw [Matrix.mul_smul,Matrix.smul_mul,mul_assoc,mul_assoc,← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ d,Matrix.transpose_one,mul_one,
    ← mul_assoc,Matrix.mul_nonsing_inv _ d, one_mul]

variable [EE.Theory]

theorem divergence :
    c.data.divergence θ y = (A).det • ((A)⁻¹ *ᵥ divDen c.body c.F (c.send θ y)) := by
  rw [Data.divergence,s.forcing,
    ← div_germ (s.nice_cast hθ hy) (s.cast_metric hθ hy)]
  exact (divDen_smul_metric s.unit (s.nice_back hθ hy) _).trans
    ((s.chart hθ hy).divDen_pull (s.view hθ hy).metric (s.view hθ hy).force)

theorem density_seat :
    c.data.density θ y = pullDen (c.send θ) (densityB c.body) y := by
  rw [Data.density, ← density_germ (s.nice_cast hθ hy) (s.cast_metric hθ hy), Λ]
  exact (density_smul s.unit (s.nice_back hθ hy) _ _ vol_back).trans
    ((s.chart hθ hy).density_pull (s.view hθ hy).metric _ _ (s.vol_seat hθ hy))

theorem density_near :
    c.data.density θ =ᶠ[𝓝 y] pullDen (c.send θ) (densityB c.body) :=
  (s.nhds hy).mono fun _ hv => s.density_seat hθ hv

theorem push {h : Field4} (hh : IsSymmAt h (c.send θ y))
    {k : TensorField} (ek : c.castBack θ h =ᶠ[𝓝 y] c.data.atAngle k θ) :
    A * c.data.residual k θ y * (A)ᵀ =
      (A).det • (linB c.body h (c.send θ y) - c.F (c.send θ y)) := by
  let v := s.view hθ hy
  have ph := nice_pull v.nice hh.nice
  have ch : niceM (c.castBack θ h) y := ph.smul (nice_const _)
  rw [Data.residual,Pi.sub_apply, mul_sub,sub_mul,s.force_push hθ hy,
    ← lin_germ (s.nice_cast hθ hy) (s.cast_metric hθ hy) ch ek, Λ, smul_sub]
  have he := linDensity_smul_metric s.unit (s.nice_back hθ hy) (-3) _ ph (vol_back (θ := θ))
  unfold castBack at *
  rw [he]
  exact congrArg (· - _) ((s.chart hθ hy).linDensity_push v.metric hh _ _ _ (s.vol_seat hθ hy))

end Stage
end Cell

/-! ## The weak estimate -/

theorem Shutter.Box.Open.vol_cont {b : Shutter.Box} {u : X4} (h : b.Open u) :
    ContinuousAt b.vol u := by
  refine ((ContinuousLinearMap.continuous_det.continuousAt.comp
    (h.cd.continuousAt_fderiv (by simp))).neg).congr ?_
  exact h.nhds.mono fun _ t => (congrArg Neg.neg t.det).trans (neg_neg _)

open LinearMap in
def pairing : M4 →L[ℝ] M4 →L[ℝ] ℝ := by
  refine toContinuousLinearMap (toContinuousLinearMap.toLinearMap.comp
    (mk₂ ℝ EE.pair ?_ ?_ ?_ ?_))
  all_goals intro x y z; simp [EE.pair, Finset.mul_sum, mul_assoc, mul_left_comm,
    mul_add, add_mul, Finset.sum_add_distrib]

theorem pair_scale (a : ℝ) (g h : M4) :
    EE.pair (a • g) h = a * EE.pair g h :=
  map_smul (pairing.flip h) a g

namespace Cell

def shot (c : Cell) (k : TensorField) (θ : X4) : Field4 :=
  fun v => linB c.body (still (c.frame k) θ) v - c.F v

def error (c : Cell) (k : TensorField) : Field4 :=
  fun v => linB c.body (c.avg k) v - c.F v

def negative (c : Cell) (k : TensorField) (x : X4) : Field4 :=
  fun u => (c.box x).vol u • c.error k ((c.box x).U u)

structure Production (c : Cell) (k : TensorField) (x : X4) : Prop extends
    c.Reading k x where
  stage : c.Stage

namespace Production

variable {c : Cell} {k : TensorField} {x u θ y : X4} (p : c.Production k x)
include p

local notation "b" => (c.box x)

section

variable (hu : u ∈ disc)
include hu

theorem data :
    IsMetricAt c.body ((b).U u) ∧ niceM c.F ((b).U u) := by
  rw [← p.zero.seat hu]
  have v := p.stage.view (angle_of_pupil zero_pupil) (p.stage.scene (p.zero.lands hu))
  exact ⟨v.metric,v.force⟩

theorem shot_cd (hθ : θ ∈ pupil) :
    ContDiffAt ℝ ∞ (fun w : Duo => c.shot k w.2 w.1) ((b).U u,θ) :=
  (linB_cd (p.framed_at hu hθ) (p.data hu).1).sub
    ((niceM_real.mp (p.data hu).2).contDiffAt.comp (f := Prod.fst) _ contDiffAt_fst)

theorem shot_cont :
    ContinuousOn (fun θ => c.shot k θ ((b).U u)) pupil :=
  fun _ hθ => ((p.shot_cd hu hθ).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

theorem error_eq :
    c.error k ((b).U u) = ∫ θ in pupil, kernel θ • c.shot k θ ((b).U u) := by
  let v := (b).U u
  let f := c.F v
  have hk := kernel_cd.continuous.continuousOn (s := pupil)
  apply sub_eq_iff_eq_add.mpr
  have e : f = ∫ θ in pupil, kernel θ • f := by
    rw [integral_smul_const,kernel_integral,one_smul]
  change _ = _ + f
  unfold avg
  rw [(p.pocket hu).lin_int,e, ← integral_add]
  · refine setIntegral_congr_fun compact_pupil.measurableSet fun θ hθ => ?_
    have s := frozen (p.framed_at hu hθ)
    change _ = kernel θ • (_ - f) + kernel θ • f
    rw [smul_sub, sub_add_cancel]
    exact (linDensity_linear ..).smul _ (niceM_real.mpr s)
  · exact (hk.smul (p.shot_cont hu)).integrableOn_compact compact_pupil
  · exact (hk.smul continuousOn_const).integrableOn_compact compact_pupil

theorem pair_eq (A : M4) :
    EE.pair (c.negative k x u) A = ∫ θ in pupil,
      kernel θ * ((b).vol u * EE.pair (c.shot k θ ((b).U u)) A) := by
  rw [negative,pair_scale,p.error_eq hu]
  have hk := kernel_cd.continuous.continuousOn (s := pupil)
  change _ * pairing.flip A _ = _
  have hi : IntegrableOn (fun θ => kernel θ • c.shot k θ ((b).U u)) pupil :=
    (hk.smul (p.shot_cont hu)).integrableOn_compact compact_pupil
  rw [← (pairing.flip A).integral_comp_comm hi, ← integral_const_mul]
  exact setIntegral_congr_fun compact_pupil.measurableSet fun θ _ =>
    by rw [map_smul,smul_eq_mul,mul_left_comm]; rfl

end

variable [EE.Theory]

theorem shot_push (hθ : θ ∈ pupil) (hy : y ∈ c.floor) :
    c.mat θ y * c.data.residual k θ y * (c.mat θ y)ᵀ =
      (c.mat θ y).det • c.shot k θ (c.send θ y) := by
  refine p.stage.push (angle_of_pupil hθ) (p.stage.scene hy)
    (h := still (c.frame k) θ)
    ⟨niceM_real.mpr (frozen (p.framed hθ hy)),?_⟩ ?_
  · exact (continuousAt_id.prodMk continuousAt_const).eventually (p.frame_symm hθ hy)
  · filter_upwards [p.zero.open_region.eventually_mem hy] with v hv
    change (c.m^2)⁻¹ • ((c.mat θ v)ᵀ * c.frame k (c.send θ v) θ * c.mat θ v) = _
    unfold send
    rw [p.pulled hθ hv,inv_smul_smul₀ (pow_ne_zero _ p.pos.ne')]
    rfl

theorem weak (χ : Field4) (hc : Continuous χ) (hs : Function.support χ ⊆ disc) :
    ∫ u in disc, EE.pair (c.negative k x u) (χ u) = ∫ θ in pupil,
      kernel θ * (∫ y, EE.pair (c.data.residual k θ y) (c.test x θ χ y)) := by
  let H := fun u θ => kernel θ *
    ((b).vol u * pairing (c.shot k θ ((b).U u)) (χ u))
  have hh : ContinuousOn (Function.uncurry H) (disc ×ˢ pupil) := by
    rintro ⟨u,θ⟩ ⟨hu,hθ⟩
    have t := p.clears hu
    have st : ContinuousAt (fun q => c.shot k q.2 ((b).U q.1)) (u,θ) :=
      (p.shot_cd hu hθ).continuousAt.comp (f := fun q : Duo => ((b).U q.1,q.2))
        ((t.cd.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd)
    exact ((kernel_cd.continuous.comp continuous_snd).continuousAt.mul
      ((t.vol_cont.comp continuousAt_fst).mul
        ((pairing.continuous.continuousAt.comp st).clm_apply
          (hc.comp continuous_fst).continuousAt))).continuousWithinAt
  obtain ⟨_,_,e⟩ := compact_swap compact_disc compact_pupil hh
  refine Eq.trans (setIntegral_congr_fun compact_disc.measurableSet
    (fun _ hu => p.pair_eq hu _)) (e.trans ?_)
  refine setIntegral_congr_fun compact_pupil.measurableSet fun θ hθ => ?_
  have t := (p.path _ hθ).weak hs _ _ (fun _ hy => p.shot_push hθ hy)
  unfold test
  rw [t, ← integral_const_mul]
  rfl

end Production
end Cell

variable [Zoom]

theorem weak_dim [EE.Theory] {c : Hy Cell} {r q : ℝ} {x : Hy X4} (h : Focus c r x)
    (s : Ev c.Stage) {k : Hy TensorField} {A : Hy ℝ} (g : Grant c k A (stepR q)) :
    Span.Dim (q - r - 1) (c.negative k x) := by
  have p : Ev (c.Production k x) := ((g.reading h).and s).mono fun e => ⟨e.1,e.2⟩
  intro χ t
  have e := ((p.and t.smooth).and t.support).mono fun w =>
    w.1.1.weak χ w.1.2.continuous w.2
  exact (Budget.Bound.of_ev_eq e).trans (charge_pupil fun θ hθ =>
    by eprice [g.weak _ _ _ (h.testing hθ t), (kernel_lens θ).real, h.rate])

/-! ## Crude bounds -/

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem Lens.root {f : Hy (X → ℝ)} {k : ℕ∞} {x : Hy X} (h : Lens k 1 f x)
    (hl : 1 ≲[thin] f x) : Lens k 1 (fun y => rt (f y)) x := by
  have hp : Ev (0 < (f x)^2) := by aprice [hl]
  have p := ((h.mul₁ h).eq (g := fun y => (f y)^2) (.of_forall fun _ => sq _)).sqrt_unit
    (by aprice [hl]) hp
  simp only [Real.sqrt_sq_eq_abs] at p
  exact p.sqrt_unit (by aprice [hl]) (by aprice [hl])

theorem vol_high {g : Hy Field4} {x : Hy X4} (hl : 1 ≲[thin] (g x).det) :
    1 ≲[thin] vol g x := by
  have e : Ev (vol g x ^ 2 = |(g x).det|) := .of_forall (vol_sq ..)
  aprice [hl,e]

def Crude (f : Hy (X4 → E)) := ∃ p : ℝ, Span p f

namespace Crude

theorem one {f : Hy (X4 → E)}
    (h : ∀ u : Hy X4, ‖u‖ ≺[thin] 1 → Lens ⊤ 1 f u) : Crude f :=
  ⟨0, fun _ hu => (h _ hu).mono (by eprice [])⟩

theorem neg {f : Hy (X4 → E)} (h : Crude f) : Crude (fun u => - f u) :=
  let ⟨p,t⟩ := h; ⟨p,fun _ hu => (t _ hu).neg⟩

theorem add {f g : Hy (X4 → E)} (h : Crude f) (i : Crude g) : Crude (fun u => f u + g u) :=
  let ⟨p,t⟩ := h; let ⟨q,s⟩ := i
  ⟨min p q, fun _ hu => (t.mono (min_le_left ..) _ hu).add
    (s.mono (min_le_right ..) _ hu)⟩

theorem smul {a : Hy (X4 → ℝ)} {f : Hy (X4 → E)}
    (h : Crude a) (i : Crude f) : Crude (fun u => a u • f u) :=
  let ⟨p,t⟩ := h; let ⟨q,s⟩ := i
  ⟨p+q, fun _ hu => ((t _ hu).smul (s _ hu)).mono (by eprice [])⟩

theorem entry {f : Hy Field4} (h : Crude f) (i j : Fin 4) : Crude (fun u => f u i j) :=
  let ⟨p,t⟩ := h; ⟨p,fun _ hu => (t _ hu).entry i j⟩

theorem matrix {f : Hy Field4} (h : ∀ i j, Crude (fun u => f u i j)) : Crude f := by
  choose p t using h
  obtain ⟨w,b⟩ := (Set.finite_range (Function.uncurry p)).bddBelow
  exact ⟨w, fun u hu => .matrix fun i j => (t i j).mono (b ⟨(i,j),rfl⟩) u hu⟩

abbrev Base := UIdx × X4

def closed : Closure Base where
  P f := Crude (fun v => f (inferInstance,v))
  const _ := one fun _ _ => .fixed _
  add := add
  mul := smul
  neg := neg

abbrev coord (b : Hy Shutter.Box) (p : Base) : X4 := (@b p.1).U p.2
abbrev reader (f : Hy Field4) (p : Base) := @f p.1

open Shutter

variable {b : Hy Shutter.Box} (s : Screen b) {q : ℝ}
  (hq : b.δ⁻¹ * (depth b.x)⁻¹ ≲[thin] stepR q)
include s hq

theorem take {f : Hy (X4 → ℝ)} (h : Crude (fun u => f (b.U u))) (i : Fin 4) :
    Crude (fun u => Cal.D i f (b.U u)) :=
  let ⟨p,t⟩ := h
  ⟨p+q, fun _ hu => ((s.retake hu.bound (t _ hu)).app₂
    (.fixed (Pi.single i 1))).mono (by eprice [hq])⟩

theorem curve {f : Hy Field4} (h : Crude (fun u => f (b.U u))) :
    closed.Curve (coord b) (reader f) :=
  ⟨h.entry,fun a i j => take s hq (f := fun v => f v i j) (h.entry i j) a,
    fun a c i j => take s hq (take s hq (f := fun v => f v i j) (h.entry i j) c) a⟩

theorem lin {g f : Hy Field4} (hg : Crude (fun u => g (b.U u)))
    (hi : Crude (fun u => (g (b.U u))⁻¹))
    (hv : Crude (fun u => vol g (b.U u)))
    (hf : Crude (fun u => f (b.U u))) :
    Crude (fun u => linB g f (b.U u)) := by
  apply matrix
  have h := closed.lin (curve s hq (f := g) hg) hv hi.entry (curve s hq (f := f) hf)
  exact h

end Crude

/-! ## Physical estimates and conclusion -/

open Shutter

theorem Shutter.Safe.omega {x : Hy X4} (s : Safe x) : Lens ⊤ 1 omegaR x :=
  (s.deep.mul₁ s.glaze_jet).eq (.of_forall fun _ => (scale_depth _).symm)

theorem Shutter.Safe.omega_ne {x : Hy X4} (s : Safe x) (hd : Ev (0 < depth x)) :
    Ev (omegaR x ≠ 0) := by aprice [s.omega_price,hd]

structure OnSet (c : Hy Cell) (r : ℝ) (θ y : Hy X4) : Prop extends Foundation c r where
  angle : Ev (Cell.Angle θ)
  scene : Ev (c.Scene y)

structure CostHere (c : Hy Cell) (x : Hy X4) (τ q : ℝ) : Prop where
  low : 1 ≲[thin] (c.g x).det
  density : Lens 1 (stepR τ / (depth x)^2) (blow (depth x) x (densityB c.body)) 0
  divergence : ‖divDen c.body c.F x‖ ≲[thin] stepR q

/-- Regularity and cost of the given metric and forcing through the scene.
`σ` prices the physical forcing, `τ` the background density
(with a depth weight), `q` the divergence error. -/
structure Sleeve (c : Hy Cell) (r σ τ q : ℝ) : Prop extends Ledger c r (stepR σ) where
  cost {θ y : Hy X4} : OnSet c r θ y → CostHere c (c.send θ y) τ q

variable {c : Hy Cell} {r σ τ q : ℝ} {θ y : Hy X4}

namespace OnSet

variable (h : OnSet c r θ y)
include h

theorem hood : Ev (c.Within y) := h.scene.mono fun t => t.within

theorem small : ‖c.shift θ‖ ≺[thin] 1 := by
  simp only [Cell.shift,norm_smul]
  aprice [show Ev (‖θ‖ ≤ 10) from h.angle,h.tiny]

theorem sitting : Seated c.a (c.shift θ) y := h.seated h.hood h.small

theorem safe : Safe (c.send θ y) := h.sitting.safeAt

theorem deep : Ev (0 < depth (c.send θ y)) := by
  filter_upwards [h.frame,h.sitting.sits,h.scene] with _ f s t
  exact (Rim.Sits.blue s f t.1).2

end OnSet

namespace Sleeve

variable (s : Sleeve c r σ τ q)
include s

theorem view (h : OnSet c r θ y) : Ev (c.View θ y) := by
  have t := h.sitting
  have a := s.atSeat _ _ h.hood h.small
  have low := s.cost h |>.low
  have ne : Ev ((c.g (c.send θ y)).det ≠ 0) := by aprice [low]
  filter_upwards [t.sits,t.seat.fix_first.smooth,t.det_pos,a.metric.smooth,s.sym,ne,
    h.safe.omega.smooth,h.safe.omega_ne h.deep,
    a.load.smoothNear h.ne] with _ b g p r' S d m n f
  have mg : IsMetricAt c.g (c.send θ y) :=
    ⟨niceM_real.mpr r',.of_forall fun _ => (S _).1,d⟩
  have mo : nice omegaR (c.send θ y) := m
  exact ⟨b,niceV_real.mpr g,p,mg.smul ((mo.pow 2).inv (pow_ne_zero _ n))
    (inv_ne_zero (pow_ne_zero _ n)),niceM_real.mpr f⟩

theorem stage : Ev c.Stage := by
  have hh : Ev (∀ θ y, Cell.Angle θ → c.Scene y → c.View θ y) :=
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun h => ev_imp.mpr fun k =>
      s.view ⟨s.toLedger.toFoundation,h,k⟩
  filter_upwards [s.frame,s.scale,hh] with _ f d t
  exact ⟨f,d,t _ _⟩

end Sleeve

open LinearMap in
def applyMat : M4 →L[ℝ] X4 →L[ℝ] X4 :=
  toContinuousLinearMap (toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ))

theorem applyMat_price (M : Hy M4) (v : Hy X4) :
    ‖M *ᵥ v‖ ≲[thin] ‖M‖ * ‖v‖ := by
  have h : Ev (‖M *ᵥ v‖ ≤ ‖applyMat‖ * ‖M‖ * ‖v‖) :=
    .of_forall (applyMat.le_opNorm₂ ..)
  aprice [h]

namespace Sleeve

variable [EE.Theory] (s : Sleeve c r σ τ q)
include s

section

variable (h : OnSet c r θ y)
include h

theorem divergence : ‖c.data.divergence θ y‖ ≲[thin] stepR q := by
  have e := ((s.stage.and h.angle).and h.scene).mono fun w =>
    congrArg norm (w.1.1.divergence w.1.2 w.2)
  have d : (c.mat θ y).det ≲[thin] 1 := h.sitting.det_price.1
  have i : ‖(c.mat θ y)⁻¹‖ ≲[thin] 1 := h.sitting.inverse.val
  simp only [norm_smul] at e
  aprice [e,d,i,applyMat_price (c.mat θ y)⁻¹ (divDen c.body c.F (c.send θ y)),
    (s.cost h).divergence]

local notation "z'" => depth (c.send θ y)

theorem density :
    Lens 1 (stepR τ / (z')^2) (blow (z') y (c.data.density θ)) 0 := by
  have t := h.sitting
  have d := h.safe.deep.real
  have e := ((s.stage.and h.angle).and h.scene).mono fun w =>
    w.1.1.density_near w.1.2 w.2
  have g : Lens 1 (stepR τ / (z')^2)
      (fun u => densityB c.body (blow (z') y (c.send θ) u)) 0 := by
    have seat : Lens 1 1 (c.send θ) y := t.seat.fix_first.low le_top
    exact Rapid.eval (by simpa [blow] using (s.cost h).density)
      (h.deep.mono fun p => p.ne') (by simpa [blow] using seat.motion d)
  have i := (t.inverse.fix_first.magnify d).low (le_top (a := 1))
  have a : Lens 1 (stepR τ / (z')^2)
      (blow (z') y (pullDen (c.send θ) (densityB c.body))) 0 :=
    ((t.J.fix_first.magnify d).det.low le_top).smul₁ ((i.mm₁ g).mm₂ i.transpose)
  exact a.blow_congr e

end

omit [EE.Theory] in
theorem project {p : Hy Params} {x : Hy X3}
    (hp : Ev (p ∈ tray c.data)) (hx : Ev (x ∈ exterior c.data.m)) :
    OnSet c r p.2 (c.data.pt p x) := by
  refine ⟨s.toLedger.toFoundation,hp.mono (fun h => h.2.trans (by norm_num)), ?_⟩
  filter_upwards [hp,hx] with _ t u
  constructor
  · rw [Rim.Inside, Data.pt, sp_tx]
    exact u
  · change |c.m * (c.δ * p.1)| < _
    rw [← mul_assoc]
    exact t.1.trans_lt (by norm_num)

/-- The deterministic field used in averaging is licensed for the
physical prices under the hypotheses indicated. -/
theorem grant {o : Ops} {C η penalty K : ℝ} {g : Hy (Seed ℝ)} {e : Hy ℝ}
    (ho : Valid o) (hc : Calibrated o C η penalty K) (hK : 0 < K)
    (hg : Agreement c C η g e)
    (hq : q ≤ τ + σ - 2*r) :
    Grant c (slabField o c.data penalty (stepR (q - σ + 2*r)) (stepR q))
      (stepR (σ - r)) (stepR q) := by
  have d : c.data.δ ≐[thin] stepR r := s.rate
  refine Input.grant (cost := K) (F := stepR σ) (τ := stepR τ) ?_ (by eprice [hq,d])
  refine ⟨ho,hK,s.pos,s.scale,.of_forall (stepR_pos _),.of_forall (stepR_pos _),
    s.high,by eprice [d],by eprice [d],fun _ t => (s.card t hg hc).1,
    fun _ t => (s.card t hg hc).2,fun _ => s.zero,
    fun _ _ hp hx => s.divergence (s.project hp hx),?_,?_⟩
  all_goals
    intro p x hp hx
    have h := s.project hp hx
    have e : z c.data.m (sp (c.data.pt p x)) ≐[thin] depth (c.send p.2 (c.data.pt p x)) :=
      h.sitting.z_price
    have zt : z c.data.m x ≐[thin] depth (c.send p.2 (c.data.pt p x)) := by simpa [Data.pt]
  · aprice [(s.density h).blow_val,zt]
  · aprice [(s.density h).blow_deriv,zt]

end Sleeve

/-! ## From weak to pointwise -/

variable {x u : Hy X4}

theorem Focus.coverU (h : Focus c r x) (hu : ‖u‖ ≺[thin] 1) :
    ∃ y : Hy X4, OnSet c r 0 y ∧ Ev ((c.box x).U u = c.send 0 y) := by
  have m : Ev (u ∈ disc) := by simp only [mem_disc]; aprice [hu]
  refine ⟨c.visit x 0 u,
    ⟨h.toFoundation,.of_forall (Cell.angle_of_pupil zero_pupil),?_⟩,?_⟩
  · filter_upwards [h.lands (.of_forall zero_pupil) m,h.pos] with _ t f
    exact ⟨t.2, ((c.mem_times f).mp t.1).trans (by norm_num)⟩
  · filter_upwards [h.route (.of_forall zero_pupil),m] with _ v t
    exact (v.seat t).symm

theorem tiny_zero : ‖(0 : X4)‖ ≺[thin] 1 := by simp only [norm_zero]; aprice []

theorem Focus.cover (h : Focus c r x) :
    ∃ y : Hy X4, OnSet c r 0 y ∧ Ev (x = c.send 0 y) :=
  let ⟨y,t,e⟩ := h.coverU tiny_zero
  ⟨y,t,(h.screen.center.and e).mono fun w => w.1.symm.trans w.2⟩

structure Window (c : Hy Cell) (r : ℝ) (x : Hy X4) : Prop extends Focus c r x where
  sees : ∃ p : ℝ, stepR p ≲[thin] depth x

namespace Sleeve

local notation "U" => Shutter.Box.U (c.box x)
local notation "d" => depth x

variable (s : Sleeve c r σ τ q) (h : Window c r x)
include s h

theorem rawU (hu : ‖u‖ ≺[thin] 1) :
    Lens ⊤ 1 (fun v => c.g (U v)) u ∧
    (1 ≲[thin] (c.g (U u)).det) ∧
    Lens ⊤ (stepR σ) (fun v => c.F (U v)) u := by
  obtain ⟨y,t,e⟩ := h.coverU hu
  have a := s.atSeat _ _ t.hood t.small
  have m : Lens ⊤ c.δ (fun v => U v - U u) u := h.screen.motion hu.bound
  refine ⟨Rapid.eval ?_ h.ne m,?_,Rapid.eval ?_ h.ne m⟩
  · exact a.fast.eq (e.mono fun ht _ => by rw [ht])
  · aprice [(s.cost t).low,e.mono fun w => congrArg (fun v => (c.g v).det) w]
  · exact a.load.eq (e.mono fun ht _ => by rw [ht])

theorem bodyU (hu : ‖u‖ ≺[thin] 1) :
    Lens ⊤ ((d^2)⁻¹) (fun v => c.body (U v)) u ∧
    Lens ⊤ (d^2) (fun v => (c.body (U v))⁻¹) u ∧
    Lens ⊤ ((d^2)⁻¹ * (d^2)⁻¹) (fun v => vol c.body (U v)) u := by
  obtain ⟨g,l,_⟩ := s.rawU h hu
  have w : Lens ⊤ (d^2) (fun v => (omegaR (U v))^2) u := by
    have j := h.screen.omega_jet hu.bound
    simp only [sq]
    exact j.mul j
  have e : omegaR (U u) ≐[thin] d := h.screen.omega_price hu.bound
  have i : Lens ⊤ ((d^2)⁻¹) (fun v => ((omegaR (U v))^2)⁻¹) u :=
    (w.inv (by aprice [e,h.deep]) (by aprice [e])).mono (by aprice [e])
  refine ⟨i.smul₂ g,(w.smul₂ (g.inv_matrix l)).eq (.of_forall fun v => ?_),?_⟩
  · let a := (omegaR (U v))^2
    change (a⁻¹ • _)⁻¹ = a • _
    by_cases ha : a = 0
    · simp [ha]
    rw [inv_smul (inv_ne_zero ha),inv_inv]
  · refine ((i.mul i).mul₂ (g.det.root l)).eq (.of_forall fun v => ?_)
    rw [← sq (((omegaR (U v))^2)⁻¹)]
    exact vol_smul (by simp) (fun x' => ((omegaR x')^2)⁻¹)

variable {k : Hy TensorField} (g : Grant c k (stepR (σ-r)) (stepR q))
include g

theorem crude : Crude (c.negative k x) := by
  obtain ⟨p,l⟩ := h.sees
  have high := h.safe.deep.real
  have b : Crude (fun u => linB c.body (c.avg k) (U u)) :=
    Crude.lin h.screen (q := -r-p) (show c.δ⁻¹ * (d)⁻¹ ≲[thin] _ from by eprice [h.rate,l])
      ⟨-2*p, fun _ hu => (s.bodyU h hu).1.mono (by eprice [l])⟩
      (Crude.one fun _ hu => (s.bodyU h hu).2.1.mono (by aprice [high]))
      ⟨-4*p, fun _ hu => (s.bodyU h hu).2.2.mono (by eprice [l])⟩
      ⟨σ-5*r-p, fun _ hu => (g.average h.toFocus hu).mono (by eprice [l,h.rate])⟩
  have f : Crude (fun u => c.F (U u)) := ⟨σ, fun _ hu => (s.rawU h hu).2.2⟩
  have f' : Crude (fun u => c.error k (U u)) := by
    simp only [Cell.error, sub_eq_add_neg]
    exact b.add f.neg
  have v : Crude (c.box x).vol := Crude.one fun _ hu =>
    (h.screen.volume hu.bound).mono (show c.δ^4 * d ≲[thin] _ from by aprice [h.tiny,high])
  exact v.smul f'

/-- Pointwise Einstein residual from the grant. -/
theorem error_price [EE.Theory] :
    d * ‖c.error k x‖ ≲[thin] stepR (q - 5*r - 5) := by
  obtain ⟨_,t⟩ := s.crude h g
  have j := (t.reveal (weak_dim h.toFocus s.stage g) 0 tiny_zero).val
  have v : (c.box x).vol 0 ≐[thin] c.δ^4 * d :=
    h.screen.volume_price tiny_zero.bound
  have e : Ev (‖c.error k (U 0)‖ = ‖c.error k x‖) :=
    h.screen.center.mono fun e => congrArg (fun y => ‖c.error k y‖) e
  simp only [Cell.negative,norm_smul] at j
  eprice [v,h.rate,e,j]

end Sleeve

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press
