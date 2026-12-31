module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Optic.Compare
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# Comparing true cuts with cone graphs
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Optic.View

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Matrix ZoomCalc Wave Wave.Lab Screen
open Echo hiding band
open Screen.Channel (Cool Color)
open Echo.Rays (Dir)
open Glass (band)

-- We work internally with the full toolbox as indicated throughout.

set_option linter.unusedSectionVars false
variable [Request] [Design] [Block] [Loom]
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [KmanTheory] [KBridgeTheory]
variable [Channel.Theory] [Channel.Transfer]
variable [ElemTheory] [PhasePaletteTheory] [PaletteTheory]

variable [Box.StepTheory]
open Sensor

open scoped Extensions.Matrix

open Ray Filter
open scoped Real ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable [FlowTheory] [Ray.GaugeTheory]

/-! ## Rendering -/

open Ultra
variable [FilterTheory] [TransferTheory]
variable {A : Face} {u : Par}

def zone := Glass.band ×ˢ {x : KV 3 | ExactPrice 0 x}

theorem reg_time (s : Smooth A) : RegularZ fee (Par.time A) zone := by
  have d : TightZ Par.dir zone :=
    (tightZ_toSph 2).comp (TightZ.id.snd) fun _ h => h.2
  have q : TightZ Par.proj zone := TightZ.id.fst.pair d
  exact s.reg.comp (q.regularZ fee0) (fun _ h => ⟨h.1,trivial⟩) (q.mapsTo fee0)

structure Screened (A : Face) (a : Hy (Param → ℝ)) : Prop where
  diff : Ev (Differentiable ℝ a)
  val : ModelsOn (Par.time A) a zone
  der {u : Par} (e : u ∈ zone) {x : Hy Param} (h : Reads u x) {v} {w : Hy Param}
    (t : Reads v w) : Reads (difZ (Par.time A) u v) (fderiv ℝ a x w)

theorem render (s : Smooth A) : ∃ a : Hy (Param → ℝ), Screened A a := by
  have q := reg_time s
  obtain ⟨a,m,t,d⟩ := q.lifts.exists_smooth (r := fee) fun x e =>
    ⟨(kBall_subset_kThick e).trans (le_of_eq (kThick_idem ..)),q.thick.hol x e⟩
  refine ⟨a,.mk (Ev.of_forall fun [_] => d.1.differentiable (by decide))
    (m.mono subset_kThick) ?_⟩
  intro u e x h v w hw
  exact m.reads_difZ t ⟨_,kBall_subset_kThick e⟩ h hw

theorem byBound {X : Type} (Y : Type) [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y]
    [Cart Y] [Reps Y X] [NormedAddCommGroup X] [NormedSpace ℝ X] [RepsCart Y X]
    {x : Hy X} {c : ℝ} (h : Ev (‖x‖ ≤ c)) :
    ∃ y : Y, Reads y x ∧ Price 0 y := by
  have p : ‖x‖ ≲[thin] stepR 0 := by
    simp only [stepR_zero]
    exact (Budget.Bound.of_le (.of_forall (norm_nonneg x)) h).trans (.const c)
  obtain ⟨y,r⟩ := Moderate.exists_norm_value (A := Y) (Moderate.of_thin p)
  exact ⟨y,r,r.price_norm_iff.mpr p⟩

variable {x : Hy Param}

theorem reads_end : Reads endpt (π/2) := by
  simpa [endpt,K.pi,map_ofNat] using Reads.real (π/2)

structure Probe (u : Par) (x : Hy Param) : Prop where
  rep : Reads u x
  test : Ev (x ∈ test)

theorem probe (h : Ev (x ∈ test)) : ∃ u, Probe u x := by
  obtain ⟨u,r,_⟩ := byBound Par (x := x) (c := 2) (h.mono fun e => by
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_of_nonneg e.1.1]
    exact ⟨e.1.2.trans (by linarith only [Real.pi_le_four]),
      (norm_le_rad _).trans ((show rad _ = 1 from e.2).le.trans (by norm_num))⟩)
  exact ⟨u,r,h⟩

namespace Probe
variable (p : Probe u x)
include p

theorem band : u.1 ∈ Glass.band :=
  ⟨Reads.zero.le p.rep.fst (p.test.mono fun e => e.1.1),
    p.rep.fst.le reads_end (p.test.mono fun e => e.1.2)⟩

theorem unit : krad u.2 = 1 := p.rep.snd.krad.eq .one (p.test.mono fun e => e.2)

theorem dir : u.dir.val = u.2 := by
  simpa only [Par.dir,p.unit,one_smul] using KSph.krad_smul_toSph u.2

theorem zone : u ∈ zone :=
  ⟨p.band, p.dir ▸ u.dir.exactPrice_val⟩

theorem scale : Reads (scale u.1) (1 + Real.cos x.1) :=
  Reads.one.add p.rep.fst.cos

theorem radius : Reads (Glass.radius u.1) (R x.1) :=
  p.rep.fst.sin.div p.scale (exact_scale p.band).ne_zero

theorem spatial : Reads u.spatial (site x) := by
  rw [Par.spatial,disk,p.dir]
  exact p.radius.smul p.rep.snd

def normalProj (u v : Par) : Par :=
  (v.1, v.2 - (u.2 ⬝ᵥ v.2) • u.2)

theorem proj {v : Par} {w : Hy Param} (h : Reads v w) :
    Reads (normalProj u v) (project x w) :=
  h.fst.pair (h.snd.sub ((p.rep.snd.kdot h.snd).smul p.rep.snd))

variable (e : u.covers)
include e

theorem tangent (v : KV 3) :
    Par.tangent u v = v - (u.2 ⬝ᵥ v) • u.2 := by
  have l := ((((tightZ_krad 3).regularZ fee0).hol _ e.2).at_disc mem_kBall).hasDifZ v
  have a := ((l.smul (Par.tangent_has e v)).congr (g := fun x => x)
    (Eventually.of_forall KSph.krad_smul_toSph)).difZ
  rw [HasDifZ.id.difZ,p.unit,one_smul] at a
  change v = _ • u.dir.val + _ at a
  have h := congrArg (u.dir.val ⬝ᵥ ·) a
  rw [dotProduct_add,dotProduct_smul,u.dir.property, Par.tangent_dot e,
    add_zero,smul_eq_mul,mul_one] at h
  rw [← p.dir,h]
  exact (sub_eq_iff_eq_add'.mpr a).symm

theorem disp_proj {v : Par} {w : Hy Param} (h : Reads v w) :
    Reads (difZ Par.spatial u v) (disp x (project x w)) := by
  rw [(Par.spatial_der e v).difZ,p.dir,p.tangent e]
  exact ((h.fst.div p.scale (exact_scale p.band).ne_zero).smul p.rep.snd).add
    (p.radius.smul (p.proj h).snd)

theorem tan_proj (s : Smooth A) (v : Par) :
    difZ (Par.time A) u (normalProj u v) = difZ (Par.time A) u v := by
  rw [(Par.key e s _).difZ,(Par.key e s v).difZ,(Par.spatial_der e _).difZ,
    (Par.spatial_der e v).difZ,p.tangent e,p.tangent e]
  simp [normalProj,dotProduct_sub,dotProduct_smul,← krad_sq,p.unit]

end Probe

/-! ## Reading true cuts -/

/-- Approximate correspondence on bounded active offsets. -/
def Fits (r : ℝ) (h : Hy Rep) (O : Hy ℝ) (G : Form) : Prop :=
  ∀ (b : Hy ℝ) (y : Hy (V 3)), Ev (|b| ≤ 3) → Ev (y ∈ ADS.disk) →
    ∀ {t : K} {z : KV 3}, Reads t b → Reads z y →
      ∃ m : Mat, Reads m (h (tx (O + b) y)) ∧ Price r (G (ktx t z) - m)

structure Frame (r : ℝ) (T : Hy Trial) (G : Form) (a : KV 3) (t : K)
    (d : Dir) (A : Face) : Prop where
  pos : 0 < r
  edge : Edge G a t d A
  fits : Fits r T.h T.O G
  center : Reads t T.t
  small : Price weight t
  sign : Reads d.val T.s.val
  offset : Reads a T.a
  cuts : ∃ (ε : Hy ℝ) (δ : K), Ev (T.Checks ε) ∧ Reads δ ε ∧ High 0 δ

variable {r : ℝ} {T : Hy Trial} {G : Form} {a : KV 3} {t : K} {d : Dir}

theorem high_small {X Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y]
    [Cart Y] [Reps Y X] [NormedAddCommGroup X] [NormedSpace ℝ X] [RepsCart Y X]
    {y : Y} {z : Hy X} (r : Reads y z) (h : High 0 y) {c : ℝ} (p : 0 < c) :
    Ev (‖z‖ < c) := by
  have e := (r.high_norm_iff.mp h).strict.lt_mul p
  simpa only [stepR_zero,abs_one,mul_one,abs_norm] using e

namespace Frame
variable (F : Frame r T G a t d A)
include F

theorem checks : Ev (∃ ε, T.Checks ε ∧ ε ≤ 1) := by
  obtain ⟨e,_,h,R,P⟩ := F.cuts
  filter_upwards [h,high_small R P zero_lt_one] with i hi k
  exact ⟨e,hi,(le_abs_self _).trans k.le⟩

variable (p : Probe u x)
include p

theorem short : Ev (|field T x| ≤ 3) := by
  have b : Ev (‖T.t‖ < 0.4) := high_small F.center (F.small.high (by price [])) (by norm_num)
  filter_upwards [F.checks,b,p.test] with i h k e
  obtain ⟨_,c,_⟩ := h
  rw [← sub_add_cancel (field T x) T.t]
  exact (abs_add_le ..).trans ((add_le_add (c.short (test_site e)) k.le).trans (by norm_num))

theorem reads : ∃ b : K, Reads b (field T x) ∧ Price 0 b := byBound K (F.short p)

variable {b : K} (rb : Reads b (field T x))

theorem normal {y : Hy (V 3)} (h : Ev (y ∈ ADS.disk ∧ y ≠ 0)) :
    ∃ η : KV 3, Reads η (T.η y) := by
  obtain ⟨C,hc⟩ := bound_η
  have k : Ev (‖T.η y‖ ≤ C) := by
    filter_upwards [h,F.checks] with i e c
    obtain ⟨_,t,l⟩ := c
    exact hc T t l e.1 e.2
  obtain ⟨η,R,_⟩ := byBound (KV 3) k
  exact ⟨η,R⟩

include rb in
theorem center_case (h : u.1 = 0) : b = Par.time A u := by
  rw [Par.time,h,F.edge.center]
  by_cases z : Ev (site x = 0)
  · refine rb.eq F.center ?_
    filter_upwards [F.checks,z] with i H k
    obtain ⟨_,c,_⟩ := H
    rw [field,k,c.zero]
  have k : Ev (∃ y ∈ ADS.disk, y ≠ 0 ∧ field T x - T.t = T.η y ⬝ᵥ site x) := by
    filter_upwards [F.checks,p.test,ev_not.mpr z] with i H e n
    obtain ⟨_,c,_⟩ := H
    exact c.center (test_site e) n
  obtain ⟨y,yh⟩ := ev_exists.mp k
  obtain ⟨_,v⟩ := F.normal p (y := y) (yh.mono fun e => ⟨e.1,e.2.1⟩)
  have eq := (rb.sub F.center).eq (v.kdot p.spatial) (yh.mono fun e => e.2.2)
  rw [Par.spatial,disk,h,Glass.radius,K.sin_zero,zero_div,zero_smul,dotProduct_zero] at eq
  exact sub_eq_zero.mp eq

include rb in
theorem pair_material :
    ∃ H, Reads H (material T.h T.a (T.O + field T x) (site x)) ∧
      Price r (pullShift G a (ktx b u.spatial) - H) := by
  let J := jet a u.spatial
  have g := Reads.one.sub (p.spatial.kdot p.spatial)
  have S : Reads (shiftBy a u.spatial) (shiftBy T.a (site x)) :=
    p.spatial.add ((g.pow 2).smul F.offset)
  have C := ((Reads.ofNat 4).neg.mul g).smul p.spatial
  have j : Reads J (jetR T.a (site x)) := by
    apply Reads.one.add
    exact fun i k => (Reads.zero.ktx F.offset i).mul (Reads.zero.ktx C k)
  have w : Reads Jᵀ (jetR T.a (site x))ᵀ := fun i k => j k i
  have e : Ev (shiftBy T.a (site x) ∈ ADS.disk) := by
    filter_upwards [F.checks,p.test] with i h v
    obtain ⟨_,c,_⟩ := h
    exact c.shift (test_site v)
  obtain ⟨m,R,P⟩ := F.fits _ _ (F.short p) e rb S
  refine ⟨_,(w.mul R).mul j,?_⟩
  rw [pullShift,push_apply, show space (ktx b u.spatial) = u.spatial from ksp_ktx ..]
  have q : Price 0 J := by
    have x : Price 0 u.spatial := by
      change Price 0 ((K.sin u.1 / Optic.scale u.1) • u.dir.val)
      zprice [exact_scale p.band, u.dir.exactPrice_val]
    have h := (jet_small F.edge.tiny x).mono (show 0 ≤ weight by price [])
    exact sub_add_cancel J 1 ▸ h.add Price.one
  have k : Price 0 Jᵀ := fun i k => q k i
  rw [← sub_mul,← mul_sub]
  exact ((k.mul P).mul q).mono (by price [])

variable (ne : u.1 ≠ 0)
include ne

omit F in
theorem sep : Ev (0 < x.1) :=
  Reads.zero.ev_lt p.rep.fst (p.band.1.lt_of_ne ne.symm)

theorem normal_rep : ∃ η : KV 3, Reads η (T.η (site x)) := by
  apply F.normal p
  filter_upwards [p.test,sep p ne] with i e h
  exact ⟨test_site e,site_ne e h⟩

variable {η : KV 3} (N : Reads η (T.η (site x)))
include N

include rb in
theorem pair_null :
    ∃ H, quad H (ktx (-1) η) = 0 ∧ Price r (pullShift G a (ktx b u.spatial) - H) := by
  obtain ⟨H,R,P⟩ := F.pair_material p rb
  have s : Safe H := (F.edge.light.safe (fun _ _ => b) p.band u.dir).sub
    (P.sub_symm.high F.pos)
  have n := Reads.one.neg.ktx N
  refine ⟨H,(n.kdot ((R.inv_mat s.det).mulVec n)).eq .zero ?_,P⟩
  filter_upwards [F.checks,p.test,sep p ne] with i c e h
  obtain ⟨_,c,_⟩ := c
  exact c.null (test_site e) (site_ne e h)

theorem wall_normal (w : Ev (x.1 = π/2)) :
    High 0 (η ⬝ᵥ u.2 - d.val) := by
  obtain ⟨ε,δ,h,R,P⟩ := F.cuts
  have v : High 0 a := F.edge.tiny.high (by price [])
  obtain ⟨C,hc⟩ := (diff_path 0).isBigO_sub.bound
  obtain ⟨b,bp,t⟩ := Metric.mem_nhds_iff.mp hc
  have e : |η ⬝ᵥ u.2 - d.val| ≤ 3 * (δ + 4 * (|K.real C| * krad a)) := by
    refine ((N.kdot p.rep.snd).sub F.sign).abs.le
      ((Reads.ofNat 3).mul (R.add ((Reads.ofNat 4).mul
        ((Reads.real C).abs.mul F.offset.krad)))) ?_
    filter_upwards [high_small F.offset v bp,p.test,h,w] with i a y c w
    have hp := t (show T.a ∈ Metric.ball 0 b by simpa)
    have l : ‖path T.a - path 0‖ ≤ |C| * rad T.a := by
      simpa only [sub_zero] using hp.trans (mul_le_mul (le_abs_self _)
        (by simpa using norm_le_rad T.a) (norm_nonneg _) (abs_nonneg _))
    rw [site,w,View.R,Real.sin_pi_div_two,Real.cos_pi_div_two,add_zero,div_one,one_smul,
      Trial.η,wall_back (test_unit y)]
    have k := abs_dotProduct_le (T.target x.2 - T.s.val • x.2) x.2
    rw [sub_dotProduct,smul_dotProduct,test_unit y,smul_eq_mul,mul_one,
      show rad x.2 = 1 from y.2,mul_one] at k
    refine k.trans ((rad_le _).trans (mul_le_mul (Real.sqrt_le_iff.mpr ⟨by norm_num,
      by norm_num⟩) ((c.wall_err (test_unit y)).trans ?_) (norm_nonneg _) (by norm_num)))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left l (by norm_num))
  refine High.of_abs_le ?_ (e.trans (le_abs_self _))
  zprice [P,v.krad]

omit F N in
theorem covers : u.covers := ⟨⟨p.band,ne⟩,p.zone.2⟩

def gapDer (A : Face) (u : Par) (η : KV 3) (v : Par) :=
  difZ (Par.time A) u v - η ⬝ᵥ difZ Par.spatial u v

variable {f : Hy (Param → ℝ)} (m : Screened A f)
include m

def gapFn (f : Param → ℝ) (T : Trial) := f - field T

omit N in
theorem diff : Ev (DifferentiableAt ℝ (gapFn f T) x) := by
  filter_upwards [F.checks,m.diff,p.test,sep p ne] with i c d e k
  obtain ⟨_,c,_⟩ := c
  exact (d _).sub (tan_field c e k 0).diff

theorem reads_der {v : Par} {w : Hy Param} (h : Reads v w) :
    Reads (gapDer A u η v) (fderiv ℝ (gapFn f T) x (project x w)) := by
  have e := covers p ne
  have b := m.der p.zone p.rep (p.proj h)
  rw [p.tan_proj e F.edge.fresh.smooth] at b
  refine (b.sub (N.kdot (p.disp_proj e h))).congr ?_
  filter_upwards [F.checks,m.diff,p.test,sep p ne] with i c d y k
  obtain ⟨_,c,_⟩ := c
  exact (HasTan.sub ⟨d x,rfl⟩ (tan_field c y k (project x w))).eq.symm

theorem reads_jump : Reads (gapDer A u η (1,0)) (jump (gapFn f T) x) :=
  (F.reads_der p ne N m (Reads.one.pair .zero)).congr
    (.of_forall (by simp [project,jump]))

omit m in
theorem wall_jump (w : Ev (x.1 = π/2)) :
    High 0 (gapDer A u η (1,0)) := by
  have e := covers p ne
  have k : scale u.1 = 1 := by
    rw [p.rep.fst.eq reads_end w,scale,endpt,K.cos_pi_div_two,add_zero]
  have j : difZ Par.spatial u (1,0) = u.dir.val := by
    rw [(Par.spatial_der e _).difZ,p.tangent e,k]
    simp
  have v := F.edge.light.rhs_cost F.edge.fresh p.band u.dir
  rw [rhs,F.edge.null _ p.band ne,mul_zero,sub_zero] at v
  rw [gapDer,(Par.key e F.edge.fresh.smooth _).difZ,j,normal_dot,k,one_mul,
    ← sub_sub_sub_cancel_right _ _ d.val]
  exact (v.high (by price [])).sub (p.dir.symm ▸ F.wall_normal p ne N w)

variable (k : Ev (Peak (gapFn f T) (stepR 1) x))
include k

theorem jump_id (v : Par) : gapDer A u η v = gapDer A u η (1,0) * v.1 := by
  have h := Reads.rep v
  refine (F.reads_der p ne N m h).eq ((F.reads_jump p ne N m).mul h.fst) ?_
  filter_upwards [F.diff p ne m,sep p ne,k] with i di l k
  exact k.angular l di _

include rb

-- At the maximum, either interior or wall, the jump is small
-- and controls the height.

theorem jump_ctrl :
    High 0 (gapDer A u η (1,0)) ∧
    ∀ w, Price w (gapDer A u η (1,0)) → Price (w-1) (Par.time A u - b) := by
  let v := Par.time A u - b
  let j := gapDer A u η (1,0)
  have g : Reads v (gapFn f T x) := (m.val p.zone p.rep).sub rb
  have a := F.reads_jump p ne N m
  constructor
  · by_cases h : Ev (x.1 = π/2)
    · exact F.wall_jump p ne N h
    have e : |j| ≤ mon 1 * |v| := by
      refine a.abs.le ((Reads.mon _).mul g.abs) ?_
      filter_upwards [F.diff p ne m,sep p ne,k,ev_not.mpr h] with i di l k h
      rw [(k.radial l di).2 (k.mem.1.2.lt_of_ne h)]
      exact mul_le_mul_of_nonneg_left k.height_bounds.2 k.pos.le
    obtain ⟨_,rb',pb⟩ := F.reads p
    rw [rb'.uniq rb] at pb
    have t : Price 0 v := (F.edge.fresh.value (by price []) p.band _).sub pb
    change High 0 j
    refine High.of_abs_le ?_ (e.trans (le_abs_self _))
    zprice [t]
  · intro w h
    have e : mon 1 * |v| ≤ |j| * 3 := by
      refine ((Reads.mon _).mul g.abs).le (a.abs.mul (Reads.ofNat 3)) ?_
      filter_upwards [F.diff p ne m,sep p ne,k] with i di l k
      have t := mul_le_mul_of_nonneg_left (k.bound _ k.mem) k.pos.le
      rw [← mul_assoc] at t
      exact t.trans (mul_le_mul_of_nonneg_right (k.radial l di).1 (by norm_num))
    have i : Price w (mon 1 * |v|) := by
      refine Price.of_abs_le (b := |j| * 3) ?_ ?hle
      case hle =>
        rw [abs_of_nonneg (mul_nonneg (mon_pos _).le (abs_nonneg _))]
        exact e.trans (le_abs_self _)
      change Price w j at h
      zprice [h]
    change Price _ v
    zprice [i]

omit N ne in
theorem price_peak : Price (r-1) (Par.time A u - b) := by
  by_cases z : u.1 = 0
  · rw [F.center_case p rb z,sub_self]
    exact Price.zero
  obtain ⟨η,N⟩ := F.normal_rep p z
  obtain ⟨H,n,v⟩ := F.pair_null p rb z N
  obtain ⟨j,s⟩ := F.jump_ctrl p rb z N m k
  exact contact F.edge.light F.edge.fresh F.edge.null (covers p z)
    (F.jump_id p z N m k) j s n F.pos v

omit N ne m k

theorem price : Price (r-1) (Par.time A u - b) := by
  obtain ⟨f,m⟩ := render F.edge.fresh.smooth
  have ex : Ev (∃ y, Peak (gapFn f T) (stepR 1) y) := by
    filter_upwards [F.checks,m.diff,stepR_lt zero_lt_one] with i c d l
    obtain ⟨_,c,_⟩ := c
    rw [stepR_zero] at l
    exact has_peak (stepR_pos 1) l.le (d.continuous.continuousOn.sub (field_cont c))
  obtain ⟨y,k⟩ := ev_exists.mp ex
  obtain ⟨v,q⟩ := probe (k.mono fun i => i.mem)
  obtain ⟨z,rz,_⟩ := F.reads q
  have g : Reads (Par.time A u-b) (gapFn f T x) := (m.val p.zone p.rep).sub rb
  have h : Reads (Par.time A v-z) (gapFn f T y) := (m.val q.zone q.rep).sub rz
  have e : |Par.time A u-b| ≤ |Par.time A v-z| * 3 := by
    refine g.abs.le (h.abs.mul (Reads.ofNat _)) ?_
    filter_upwards [p.test,k] with i a k
    exact (k.bound _ a).trans
      (mul_le_mul_of_nonneg_right k.height_bounds.2 (by norm_num))
  refine Price.of_abs_le ?_ (e.trans (le_abs_self _))
  zprice [F.price_peak q rz m k]

end Frame

/-- True doubler enters the small-metric range with some strictly positive price. -/
def Soft (h : Hy Rep) : Prop :=
  ∃ (ε : Hy ℝ) (δ : K), Ev (Mild (doubled h) ε) ∧ Reads δ ε ∧ High 0 δ

/-- Price accuracy with which a raw observable reads a target. -/
def Sees (p : ℝ) (z : Hy ℝ) (goal : K) : Prop :=
  ∃ b, Reads b z ∧ Price p (goal - b)

namespace Sees
variable {p : ℝ} {w z : Hy ℝ} {q s : K}

theorem exact_of (h : Reads s z) : Sees p z s :=
  ⟨s,h,by rw [sub_self]; exact Price.zero⟩

theorem sub (h : Sees p w q) (k : Sees p z s) : Sees p (w-z) (q-s) :=
  let ⟨_,a,b⟩ := h
  let ⟨_,c,d⟩ := k
  ⟨_,a.sub c,by rw [sub_sub_sub_comm]; exact b.sub d⟩

theorem add (h : Sees p w q) (k : Sees p z s) : Sees p (w+z) (q+s) :=
  let ⟨_,a,b⟩ := h
  let ⟨_,c,d⟩ := k
  ⟨_,a.add c,by rw [add_sub_add_comm]; exact b.add d⟩

theorem congr (h : Sees p w q) (e : Ev (w = z)) : Sees p z q :=
  let ⟨_,a,b⟩ := h
  ⟨_,a.congr e,b⟩

theorem exact_all (h : ∀ r > 0, Sees (r-1) w q) : Reads q w := by
  obtain ⟨b,c,_⟩ := h 1 zero_lt_one
  suffices q = b by rwa [this]
  apply eq_of_price
  intro p
  obtain ⟨_,g,k⟩ := h (|p|+1) (by positivity)
  rw [g.uniq c,add_sub_cancel_right] at k
  exact k.mono (le_abs_self _)

end Sees

variable [CutTheory]

theorem soft_checks (s : Soft T.h) (r : Reads a T.a) (p : Price weight a) :
    ∃ (ε : Hy ℝ) (δ : K), Ev (T.Checks ε) ∧ Reads δ ε ∧ High 0 δ := by
  obtain ⟨ρ,C,t⟩ := CutTheory.radius
  obtain ⟨ε,δ,m,R,H⟩ := s
  obtain ⟨b,bp,g⟩ := Metric.mem_nhds_iff.mp arc_near
  have q : High 0 a := p.high (by price [])
  refine ⟨C*ε,_,?_,(Reads.real C).mul R,by zprice [H]⟩
  filter_upwards [high_small r q bp,m,high_small R H t.pos,
    high_small r.krad q.krad (show (0:ℝ)<1/4 by norm_num)] with i a m l d
  refine checks t _ m ((le_abs_self _).trans l.le) ?_ (g (by simpa))
  rw [← rad_sq]
  exact (sq_le_sq.mpr (show |rad T.a| ≤ |1/4| from
    d.le.trans (le_abs_self _))).trans (by norm_num)

def sense : Dir → Sense | .plus => .pos | .minus => .neg

theorem sense_val (d : Dir) : Reads d.val (sense d).val := by
  cases d
  · exact .one
  · exact Reads.one.neg

def observe (h : Rep) (d : Dir) (s : ℝ) (y : S3) (n : S2) :=
  arrival (doubled h) (sense d) s y (S3.polar (π/2) n)

theorem wall_polar (x : V 3) (n : S2) :
    sky (shiftBy x n.1) = S3.polar (π/2) n := by
  rw [wall_shift n.2]
  exact S3.ext_xyz_z
    (by rw [xyz_sky,wall_factor n.2,S3.xyz_polar,Real.sin_pi_div_two])
    (by rw [z_sky,wall_factor n.2,S3.z_polar,Real.cos_pi_div_two,sub_self])

variable {h : Hy Rep} {O s : Hy ℝ} {y : Hy (V 3)}
variable {n : Hy S2} {ν : KS2}

theorem sees (l : 0 < r) (soft : Soft h) (fit : Fits r h O G)
    (g : Edge G a t d A) (src : Reads t (s-O)) (p : Price weight t)
    (off : Reads a y) (n' : Reads ν n) :
    Sees (r-1) (observe h d s (sky y) n - O) (A endpt ν) := by
  let T : Hy Trial := ⟨h,sense d,O,s-O,y⟩
  have f : Frame r T G a t d A :=
    ⟨l,g,fit,src,p,sense_val d,off,soft_checks soft off g.tiny⟩
  have e : Probe (endpt,ν.val) (π/2,n.1) := by
    refine ⟨reads_end.pair n',.of_forall ?_⟩
    intro i
    exact ⟨right_mem_Icc.mpr (by positivity), show rad n.1 = 1 by simp [rad,n.2]⟩
  obtain ⟨b,v,_⟩ := f.reads e
  have w := f.price e v
  rw [Par.time,show Par.dir (endpt,ν.val) = ν from Subtype.ext e.dir] at w
  refine ⟨_,v.congr (.of_forall ?_),w⟩
  intro i
  dsimp only [field,site,Trial.beta,Trial.y,Trial.source,T]
  rw [R,Real.sin_pi_div_two,Real.cos_pi_div_two,add_zero,div_one,one_smul,
    wall_polar,add_sub_cancel]
  rfl

variable {σ : Speed} {g : LabTen} {θ : Phase}

theorem sees_moved (l : 0 < r) (soft : Soft h) (fit : Fits r h O (stamp σ.ν g θ))
    (u : Sensor.Good σ g) (src : Reads t (s-O)) (p : Price weight t)
    (off : Reads a y) (pa : Price weight a) (n' : Reads ν n) (d : Dir) :
    Sees (r-1) (observe h d s (sky y) n - O) (moved σ.ν g a t d ν) := by
  obtain ⟨_,e,w⟩ := moved_edge u pa p θ d
  rw [← w]
  exact sees l soft fit e src p off n'

def mismatch (h : Rep) (s : ℝ) (n : S2) :=
  observe h .plus s 1 n - observe h .minus (s+π) 1 n

def deltaCut (ν : Phase) (g : LabTen) :=
  (glass ν g).cut .plus - (glass ν g).cut .minus

theorem sees_gap (l : 0 < r) (soft : Soft h)
    (fp : ∃ θ, Fits r h O (stamp σ.ν g θ))
    (fm : ∃ θ, Fits r h (O+π) (stamp σ.ν g θ))
    (u : Sensor.Good σ g) (src : Reads (glass σ.ν g).vertex (s-O))
    (n' : Reads ν n) :
    Sees (r-1) (mismatch h s n) (deltaCut σ.ν g ν) := by
  obtain ⟨_,fp⟩ := fp
  obtain ⟨_,fm⟩ := fm
  have p := (vertex_price u).mono weight_le
  have c := (adjusted u).toClose
  have a := sees l soft fp (glass_edge u _ .plus) src p .zero n'
  have b := sees l soft fm (glass_edge u _ .minus) (s := s+π)
    (by simpa using src) p .zero n'
  rw [endpt,c.plus] at a
  rw [endpt,c.minus] at b
  have d := a.sub (b.add (Sees.exact_of (Reads.real π)))
  rw [← K.pi,sub_add_cancel] at d
  refine d.congr (.of_forall ?_)
  intro i
  rw [sky_zero,mismatch]
  ring

/-! ## Periods -/

theorem parity {j : K} (h : IntK j) :
    ∃ k : K, IntK k ∧ (j = 2*k ∨ j = 2*k + 1) := by
  obtain ⟨z,h⟩ := h
  obtain ⟨k,t⟩ := ev_exists.mp (.of_forall (Int.even_or_odd' z))
  rcases ev_or.mp t with e | e
  · refine ⟨j/2, ⟨k,(h.div (Reads.ofNat 2) (by norm_num)).congr ?_⟩, .inl (by ring)⟩
    exact e.mono fun g => by rw [g]; push_cast; ring
  · refine ⟨(j-1)/2, ⟨k,((h.sub .one).div (Reads.ofNat 2) (by norm_num)).congr ?_⟩,
      .inr (by ring)⟩
    exact e.mono fun g => by rw [g]; push_cast; ring

theorem k_mem {z : KV 3} {y : Hy (V 3)} (h : Ev (y ∈ ADS.disk)) (r : Reads z y) :
    z ⬝ᵥ z ≤ 1 :=
  (r.kdot r).le Reads.one h

theorem shell_mem {z : KV 3} (d : z ⬝ᵥ z ≤ 1) (t : K) : ktx t z ∈ shell 0 1 :=
  tube_shell (show ksp (ktx t z) ⬝ᵥ ksp (ktx t z) ≤ 1 by rwa [ksp_ktx])

theorem retime (u : Sensor.Good σ g) (φ : Phase) {j : K} (h : IntK j) :
    ∃ θ, ∀ {z}, z ⬝ᵥ z ≤ 1 → ∀ b : K,
      stamp σ.ν g φ (ktx (j*K.pi+b) z) = stamp σ.ν g θ (ktx b z) := by
  obtain ⟨_,_,c⟩ := u
  have a := c.metric.ready
  obtain ⟨k,t,e|e⟩ := parity h
  · refine ⟨φ + (j*K.pi) • σ.ν,fun {z} d b => ?_⟩
    simp only [stamp,ktx_zero,add_smul,← add_assoc]
    rw [show j*K.pi+b = b+2*K.pi*k by rw [e]; ring]
    exact a.time _ _ _ (shell_mem d b) _ t
  · let θ := φ + (j*K.pi) • σ.ν - Phase.deck
    refine ⟨θ,fun {z} d b => ?_⟩
    simp only [stamp,ktx_zero,add_smul,← add_assoc]
    rw [show j*K.pi+b = b+K.pi+2*K.pi*k by rw [e]; ring,
      a.time _ _ _ (shell_mem d (b+K.pi)) _ t,
      show φ + (j*K.pi) • σ.ν + b • σ.ν = θ + b • σ.ν + Phase.deck by unfold θ; abel]
    exact a.deck _ _ _ (shell_mem d b)

/-- Half period offset; the integer is moderate but not necessarily bounded. -/
def Period (o : Hy ℝ) : Prop := ∃ j : K, IntK j ∧ Reads (j*K.pi) o

theorem fits_period (u : Sensor.Good σ g) (φ : Phase) (o : Period O)
    (fit : ∀ (b : Hy ℝ) (y : Hy (V 3)), Ev (|b| ≤ 3) → Ev (y ∈ ADS.disk) →
      ∀ {v : K} {z : KV 3}, Reads v (O+b) → Reads z y →
        ∃ m : Mat, Reads m (h (tx (O+b) y)) ∧
          Price r (stamp σ.ν g φ (ktx v z) - m)) :
    ∃ θ, Fits r h O (stamp σ.ν g θ) := by
  obtain ⟨j,k,e⟩ := o
  obtain ⟨θ,w⟩ := retime u φ k
  refine ⟨θ,?_⟩
  intro b y l d v z t z'
  rw [← w (k_mem d z')]
  exact fit _ _ l d (e.add t) z'

/-! ## Small exponential offsets -/

theorem exp_near : ∃ C, ∀ᶠ v in 𝓝 (0 : V 3), ∃ y, sky y = S3.exp v ∧ ‖y‖ ≤ C * ‖v‖ := by
  let χ := @sph.stereo 3 true
  have t : (0 : V 3) ∈ χ.target := by simp [χ,sph.stereo_target]
  have e : S3.exp 0 = χ.symm 0 := S3.exp_zero.trans sky_zero.symm
  have g := S3.cd_exp (k := 1) 0
  have r : S3.exp 0 ∈ χ.source := e.symm ▸ χ.map_target t
  have f : DifferentiableAt ℝ (χ ∘ S3.exp) 0 :=
    (cdAt_flat_iff.mp (((sph.isChart true 1).cdAt r).comp _ g)).differentiableAt one_ne_zero
  obtain ⟨C,c⟩ := f.isBigO_sub.bound
  refine ⟨C,?_⟩
  filter_upwards [c,g.continuousAt.eventually (χ.open_source.mem_nhds r)] with v k l
  rw [sub_zero,Function.comp_apply,Function.comp_apply,e,χ.right_inv t,sub_zero] at k
  exact ⟨_,χ.left_inv l,k⟩

theorem exp_offset {v : Hy (V 3)} (p : ‖v‖ ≲[thin] stepR weight) :
    ∃ (y : Hy (V 3)) (a : KV 3),
      Ev (sky y = S3.exp v) ∧ Reads a y ∧ Price weight a := by
  obtain ⟨C,h⟩ := exp_near
  obtain ⟨b,bp,g⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨z,r⟩ := Moderate.exists_norm_value (A := KV 3) (Moderate.of_thin p)
  have e : Ev (∃ y, sky y = S3.exp v ∧ ‖y‖ ≤ C * ‖v‖) :=
    (high_small r ((r.price_norm_iff.mpr p).high (by price [])) bp).mono
      fun i => g (by simpa)
  obtain ⟨y,h⟩ := ev_exists.mp e
  have t : ‖y‖ ≲[thin] stepR weight :=
    (Budget.Bound.of_le (.of_forall (norm_nonneg y)) (h.mono fun i => i.2)).trans
      ((Budget.Bound.const C).mul_left p)
  obtain ⟨a,R⟩ := Moderate.exists_norm_value (A := KV 3) (Moderate.of_thin t)
  exact ⟨y,a,h.mono (fun i => i.1),R,R.price_norm_iff.mpr t⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Optic.View
