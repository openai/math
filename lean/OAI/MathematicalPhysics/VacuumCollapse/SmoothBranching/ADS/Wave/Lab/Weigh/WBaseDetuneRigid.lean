module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionOutward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseDetuneUniform

/-!
# Rates and rigid motions

## Velocity: Taking velocities of the wall and bulk equations

* `track`: laws of a `Pencil`, using `Stroke` to control germ velocities.
* `Compat`, `div_linRes`: linearized Bianchi identity in the interior,
  extended through the wall.
* `Issued`: regularity of residuals (and reduction of `Output`
  to inversion symmetry).

## Rigid: Covariance and residuals

* `Rigid`: time and phase shifts together with a spatial orthogonal map.
  Action on bulk and wall. Covariance of the stamped equation.
* Mirror symmetry concludes `Output`. `Calm`: interior vacuum.
* `Wind`: velocities of rigid motions; use `Test` to allow changing
  representatives away from the shell.
* `Helix`: wind generating a spacetime vector field, e.g. an axial rotation
  or stamped time shift. `axial_laws` for regular vacuum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.Weigh

set_option autoImplicit false

-- Internal lemmas under common assembly hypotheses.

set_option linter.unusedSectionVars false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZPatch

/-! ## Part: Velocity -/

section

open Filter ZoomCalc Ext
open scoped Matrix ZFast

variable [Environment]
variable [Request] [Design] [Block] [Loom]

variable {R r u : K} {g h : LabTen} {σ : Speed} {x : KV 4}
variable {k : K → LabTen} {t : K}

theorem slide_refl {A : Type} {f : KV 4 → A} : Slide x x f f :=
  Slide.same.mpr (.of_forall fun _ => rfl)

theorem rateM {m n} {f : K → KMat m n} (p : Cal.niceAtM f t) :
    HasDifZ f t 1 (Cal.dotM f t) := by
  rw [Cal.dotM_zoom p]
  exact (Cal.niceAtM_zoom.mp p).hasDifZ _

/-- Germ velocity of a symmetric tensor family. -/
structure Rate (F : K → FG.Disk K K) (t : K) (x : KV 4) (H : FG.Disk K K) : Prop where
  joint : Cal.niceJointM F t x
  speed : ∀ᶠ y in nhdsZ x, HasDifZ (fun s => F s y) t 1 (H y)
  sym : ∀ᶠ s in nhdsZ t, (F s x).IsSymm

theorem Stroke.stamp_rate (p : Stroke R r k t h) (ν θ) (hx : x ∈ shell R r) :
    Rate (fun s => stamp ν (k s) θ) t x (stamp ν h θ) := by
  obtain ⟨w,_,_,e⟩ := p.pages.exists
  refine ⟨Cal.niceJointM_zoom.mpr ?_,p.stamp_speed _ _ hx,
    e.mono (fun _ q => q.2 _ _ (page_mem hx))⟩
  apply PatchZ.holAt (s := {(t,x)}) _ rfl
  zpatch [p.patch]
  rintro _ rfl; exact ⟨rfl,trivial,hx⟩

theorem Stroke.rate (p : Stroke R r k t h) (θ) (hx : x ∈ shell R r) :
    Rate (fun s => k s θ) t x (h θ) := by
  simpa only [stamp_zero_phase] using p.stamp_rate 0 θ hx

namespace Rate
variable {F : K → FG.Disk K K} {H : FG.Disk K K}
open WAction

theorem vel_same (p : Rate F t x H) : Slide x x (WAction.vel F t) H := by
  have e : ∀ᶠ y in nhdsZ x, Cal.niceJointM F t y :=
    (Cal.hood_zoom x) ▸ Cal.hoodJoint_space.eventually p.joint.eventually
  rw [Slide.same]
  filter_upwards [e,p.speed] with y n d using (rateM n.time).uniq d

theorem fg {s v} (p : Rate F t (Collar.put s v) H) (n) :
    HasDifZ (fun z => FG.coef n (F z) s v) t 1 (FG.coef n H s v) := by
  have d := rateM (FG.niceWall_coef p.joint n).time
  rwa [FG.dotM_coef p.joint,p.vel_same.coef] at d

theorem z_nice : Cal.nice kZ x :=
  Cal.nice_zoom.mpr ((show PatchZ kZ Set.univ by zpatch).holAt trivial)

theorem vel_s (p : Rate F t x H) (d : (F t x).det ≠ 0) (o) :
    Slide x x
      (WAction.vel (fun s => WAction.T o kZ (EE.Spot.vol (F s)) (F s)) t)
      (WAction.dT o kZ (EE.Spot.vol (F t)) (F t) H) := by
  rw [Slide.same]
  refine EventuallyEq.trans ?_
    (Slide.same.mp (slide_refl.dT slide_refl slide_refl p.vel_same o))
  rw [← Cal.hood_zoom]
  filter_upwards [Cal.hoodJoint_space.eventually p.joint.eventually,
      p.joint.space.det.eventually_ne d] with y n d
  exact dotM_T _ _ (moves_vol n d)

theorem t_joint (p : Rate F t x H) (d : (F t x).det ≠ 0) (o) :
    Cal.niceJointM (fun s => WAction.T o kZ (EE.Spot.vol (F s)) (F s)) t x :=
  niceJoint_T _ z_nice (niceJoint_vol p.joint d) p.joint d

theorem t_rate (p : Rate F t x H) (d : (F t x).det ≠ 0) (o) :
    HasDifZ (fun s => WAction.T o kZ (EE.Spot.vol (F s)) (F s) x) t 1
      (WAction.dT o kZ (EE.Spot.vol (F t)) (F t) H x) := by
  rw [← (p.vel_s d o).eq]
  exact rateM (p.t_joint d o).time

theorem res_rate (p : Rate F t x H) (d : (F t x).det ≠ 0) :
    HasDifZ (fun s => FG.res (EE.Spot.vol (F s)) (F s) x) t 1
      (FG.dres (EE.Spot.vol (F t)) (F t) H x) := by
  have e := p.t_joint d .den
  have h := rateM (FG.niceAt_stripM e 4)
  rw [FG.dotM_stripM e] at h
  change HasDifZ _ _ _ (FG.stripM 4 (WAction.vel _ _) x) at h
  rwa [((p.vel_s d .den).stripM rfl 4).eq] at h

theorem physical (p : Rate F t x H) (z : kZ x ≠ 0) :
    Rate (fun s => WAction.phys kZ (F s)) t x (WAction.phys kZ H) where
  joint i j := ((z_nice.pow 2).inv (pow_ne_zero _ z)).toJoint.smul (p.joint i j)
  speed := by
    refine p.speed.mono fun y e => ?_
    simpa using! (HasDifZ.const ((kZ y ^ 2)⁻¹)).smul e
  sym := p.sym.mono fun _ e => e.smul _

open WAction.Skin in
theorem surface [Skin.Theory] (p : Rate F t x H) {a} (q : Good (F t) a x) :
    Vary F a H t x := by
  have v : Vary F a (WAction.vel F t) t x := vary q p.joint (by rw [Cal.hoodAt_zoom]; exact p.sym)
  have w := p.vel_same
  constructor
  · rw [v.area_dot,dArea,dArea,w.eq]
  · rw [v.mean_dot,dMean,dMean,(slide_refl (f := F t)).dMeanNum (slide_refl (f := a)) w |>.eq,
      (slide_refl (f := F t)).dWVec (slide_refl (f := a)) w |>.eq]
  · exact v.meanNum_dot.trans (slide_refl.dMeanNum slide_refl w).eq
  · exact v.tangent_dot.trans (slide_refl.dTangent slide_refl w).eq
  · exact v.mom_dot.trans (slide_refl.dMom slide_refl slide_refl w).eq

end Rate

theorem inside (l : r < 1) (hx : x ∈ shell R r) : 0 < kZ x := by
  rw [kZ,sub_pos,KSph.factor,lt_div_iff₀ (KSph.one_add_dot_pos _),← krad_sq]
  have h := hx.2.trans_lt l
  nlinarith [krad_nonneg (space x)]

theorem krad_eq (v : KV 3) : krad v = Collar.radius v :=
  (sq_eq_sq₀ (krad_nonneg v) (Collar.radius_nonneg v)).mp
    ((krad_sq v).trans (Collar.radius_sq v).symm)

theorem normal_dr : conormal = fun x => -FG.dr x := by
  funext x
  change ktx 0 (-(krad (space x))⁻¹ • space x) =
    -ktx 0 ((Collar.radius (space x))⁻¹ • space x)
  rw [krad_eq,← ktx_neg,neg_zero,neg_smul]

open WAction.Skin (Good lsq)

theorem Anchor.region_metric (p : Anchor R r g) (ν θ) (hx : x ∈ shell R r) (z : kZ x ≠ 0) :
    EE.Spot.IsMetricAt (stamp ν (phys g) θ) x :=
  WAction.metric_phys Rate.z_nice z (p.stamp_metric ν θ hx)

theorem Anchor.skin_good (p : Anchor R R g) (ν θ) (hx : x ∈ shell R R)
    (pos : 0 < R) (l : R < 1) (q : timelike R g) :
    Good (stamp ν (phys g) θ) conormal x := by
  have z := (inside l hx).ne'
  have n := space_ne pos hx
  refine ⟨p.region_metric ν θ hx z, ?_, ?_, ?_⟩
  · rw [normal_dr]; exact (FG.nice_dr n).neg
  · rw [normal_dr]
    filter_upwards [FG.near_tail n] with y hy
    rw [show Cal.Jac (fun x => -FG.dr x) y = -(Cal.Jac FG.dr y) from
      Matrix.ext fun i j => Cal.D_neg (FG.nice_dr hy i) j]
    exact (FG.closed_dr hy).neg
  · rw [stamp_phys]
    change lsq (phys (stamp ν g) θ) _ _ ≠ 0
    rw [lsq_phys (stamp ν g) θ _ z (p.det _ _ hx)]
    exact mul_ne_zero (pow_ne_zero _ z) (q pos _ _ hx).ne'

namespace Stroke

theorem patch_momIn (p : Stroke R R k t h) (q : Anchor R R (k t))
    (pos : 0 < R) (l : R < 1) (m : timelike R (k t)) (ν) :
    Pack (fun s => momIn ν (k s)) {t} (plate R R) := by
  zpatch [p.patch]
  all_goals rintro ⟨s,θ,x⟩ ⟨rfl,_,hx⟩
  · exact (inside l hx).ne'
  · exact ⟨rfl,trivial,hx⟩
  · exact q.det _ _ hx
  · exact space_ne pos hx
  · exact (m pos _ _ hx).ne'

theorem surface_rate [WAction.Skin.Theory] (p : Stroke R R k t h) (q : Anchor R R (k t))
    (pos : 0 < R) (l : R < 1) (m : timelike R (k t)) (ν θ) (hx : x ∈ shell R R) :
    HasDifZ (fun s => momIn ν (k s) θ x) t 1 (linMomIn ν (k t) h θ x) := by
  have n : Cal.niceAtM (fun s => momIn ν (k s) θ x) t := Cal.niceAtM_zoom.mpr
    (((p.patch_momIn q pos l m ν).left (s := {t}) (a := (θ,x))
      (fun _ e => ⟨e,trivial,hx⟩)).holAt rfl)
  suffices Cal.dotM (fun s => momIn ν (k s) θ x) t = linMomIn ν (k t) h θ x by
    rw [← this]; exact rateM n
  exact (((p.stamp_rate ν _ hx).physical (inside l hx).ne').surface
    (q.skin_good ν _ hx pos l m)).mom_dot

theorem s_rate (p : Stroke R r k t h) (q : Anchor R r (k t)) (ν θ) (hx : x ∈ shell R r) :
    HasDifZ (fun s => S ν (k s) θ x) t 1 (dS ν (k t) h θ x) :=
  (p.stamp_rate ν _ hx).t_rate (q.det _ _ hx) .den

theorem res_rate (p : Stroke R r k t h) (q : Anchor R r (k t)) (ν θ) (hx : x ∈ shell R r) :
    HasDifZ (fun s => res ν (k s) θ x) t 1 (linRes ν (k t) h θ x) :=
  (p.stamp_rate ν _ hx).res_rate (q.det _ _ hx)

theorem coef_rate (p : Stroke R 1 k t h) (l : R ≤ 1) (n θ a) :
    HasDifZ (fun s => coef n (k s) θ a) t 1 (coef n h θ a) :=
  (p.rate θ (shell_wall l a.1 a.2)).fg n

theorem clean_var (p : Stroke R 1 k t h) (pg : FitG σ R (k t)) (ν)
    (e : ∀ᶠ s in nhdsZ t, Clean ν (k s)) : CleanVar ν (k t) h := by
  intro θ τ v
  have m := p.stamp_rate ν θ (shell_wall pg.radii.2.le τ v)
  apply (slide_refl.cleanVar m.vel_same v.property).mp
  refine FG.cleanVar_vel m.joint ?_ v.property ?_
  · rw [← FG.coef_zero,coef_stamp]
    exact coef0_det pg _ (τ,v)
  · rw [Cal.hoodAt_zoom]
    exact e.mono fun _ b => b _ _ v

end Stroke

section
variable {n : ℕ} {f g₁ : K → KMat n n} {a b : KMat n n}

theorem rate_conj (L M : KMat n n) (d : HasDifZ f t 1 a) :
    HasDifZ (fun s => L * f s * M) t 1 (L * a * M) := by
  simpa using! ((HasDifZ.const L).matMulZ d).matMulZ (.const M)

theorem rate_trace (d : HasDifZ f t 1 a) :
    HasDifZ (fun s => (f s).trace) t 1 a.trace :=
  HasDifZ.sum fun i _ => d.entryZ i i

theorem rate_pair (d : HasDifZ f t 1 a) (e : HasDifZ g₁ t 1 b) :
    HasDifZ (fun s => EE.pair (f s) (g₁ s)) t 1 (EE.pair a (g₁ t) + EE.pair (f t) b) := by
  simp only [EE.pair_eq_trace,← Matrix.trace_add]
  exact rate_trace (d.transposeZ.matMulZ e)

theorem halfK : (EE.half : K) = (2 : K)⁻¹ :=
  (eq_inv_of_mul_eq_one_left EE.half_mul_two)

theorem rate_scalar {u : K → K} (p : Cal.niceAt u t) :
    HasDifZ u t 1 (Cal.dot u t) := by
  rw [Cal.dot_zoom]
  exact (Cal.niceAt_zoom.mp p).hasDifZ _

theorem rate_vol (d : HasDifZ f t 1 a) (p : Cal.niceAtM f t)
    (m : (f t).det ≠ 0) (s : (f t).IsSymm) :
    HasDifZ (fun z => Cal.rt (f z).det) t 1 (EE.linVol (Cal.rt (f t).det) (f t)⁻¹ a) := by
  suffices Cal.dot (fun z => Cal.rt (f z).det) t = EE.linVol (Cal.rt (f t).det) (f t)⁻¹ a by
    rw [← this]
    exact rate_scalar (Cal.nice_rt p.det.toNice m)
  rw [WAction.dot_rt p.det m, WAction.dot_det p m,(rateM p).uniq d,
    EE.linVol,EE.pair_eq_trace,s.inv,halfK]
  field_simp

end

section
variable {f B : K → KMat 3 3} {a b : KMat 3 3}

theorem rate_density (d : HasDifZ f t 1 a) (e : HasDifZ B t 1 b) (p : Cal.niceAtM f t)
    (m : (f t).det ≠ 0) (s : (f t).IsSymm) :
    HasDifZ (fun z => wallDensity (f z) (B z)) t 1 (dWallDensity (f t) (B t) a b) := by
  have i : HasDifZ (fun z => (f z)⁻¹) t 1 (EE.linInv (f t)⁻¹ a) := d.matrix_invZ m
  convert! (rate_vol d p m s).smul
    (((i.matMulZ e).matMulZ i).sub ((rate_pair i e).smul i)) using 1
  simp only [dWallDensity,wallDensity,EE.raise,add_mul,add_smul,smul_add,smul_sub]
  abel

theorem rate_atf (d : HasDifZ f t 1 a) (v : KV 3) :
    HasDifZ (fun z => atf v (f z)) t 1 (atf v a) := by
  let P := ATF.tang (algebraMap K K ∘ v)
  have e := rate_conj P P ((d.add d.transposeZ).const_smul (2:K)⁻¹)
  simp only [atf,div_eq_mul_inv]
  simpa using! e.sub (((rate_trace e).mul (.const (2:K)⁻¹)).smul (.const P))

end

theorem rate_project {f : K → WallTen} {a : WallTen}
    (p : ∀ θ x, HasDifZ (fun z => f z θ x) t 1 (a θ x)) (θ x) :
    HasDifZ (fun z => project (f z) θ x) t 1 (project a θ x) :=
  ((rate_atf (p θ x) _).sub (rate_atf (p _ _) _)).const_smul _

theorem face_sym (p : FitG σ R g) (θ a) : (dDrive σ g θ a).IsSymm := by
  have e : (Collar.tang 0 a.2.1).IsSymm := by
    simp [Matrix.IsSymm,Collar.tang,Collar.proj,Collar.nn]
  simpa only [drive,sub_add_cancel] using (p.atf θ a).1.add e

namespace Stroke

theorem inert_rate (p : Stroke R 1 k t h) (l : R ≤ 1) (σ n θ a) :
    HasDifZ (fun s => inert σ (coef n (k s)) θ a) t 1 (inert σ (coef n h) θ a) :=
  rate_conj _ _ (p.coef_rate l n θ a)

theorem drive_rate (p : Stroke R 1 k t h) (l : R ≤ 1) (σ θ a) :
    HasDifZ (fun s => drive σ (k s) θ a) t 1 (dDrive σ h θ a) := by
  simpa using! (p.inert_rate l σ 0 θ a).sub (.const (Collar.tang 0 a.2.1))

theorem mom_rate (p : Stroke R 1 k t h) (pg : FitG σ R (k t)) (θ a) :
    HasDifZ (fun s => mom σ (k s) θ a) t 1 (dmom σ (k t) h θ a) := by
  refine rate_project (f := fun s => panel σ (k s)) (a := dPanel σ (k t) h) (fun θ a => ?_) θ a
  let d := p.inert_rate pg.radii.2.le σ
  refine rate_density (d 0 θ a) (d 3 θ a) (Cal.niceAtM_zoom.mpr ?_) (face_det pg _ _) ?_
  · apply PatchZ.holAt (s := {t}) _ rfl
    change PatchZ (fun s => dDrive σ (k s) θ a) _
    zpatch [p.patch]
    · exact fun _ hx => ⟨hx,trivial,shell_wall pg.radii.2.le _ a.2⟩
    · exact fun _ _ => pg.pos
  · exact face_sym pg _ _

theorem radial_var (p : Stroke R r k t h) (hx : x ∈ shell R r) {θ}
    (e : ∀ᶠ s in nhdsZ t, FG.Radial (k s θ) x) : FG.RadialVar (h θ) x := by
  let v := algebraMap K K ∘ Collar.put 0 (Collar.tail x)
  have d := ((p.speed θ hx).sub (.const (FG.base K x))).mulVecZ (.const v)
  rw [sub_zero,Matrix.mulVec_zero,add_zero] at d
  exact d.uniq ((HasDifZ.const 0).congr (e.mono fun _ z => Eq.symm z))

theorem radial_family (p : Stroke R 1 k t h) (l : R ≤ u)
    (e : ∀ᶠ s in nhdsZ t, radial (k s) u) : radialVar h u :=
  fun _ _ hx => p.radial_var ⟨l.trans hx.1,hx.2⟩ (e.mono fun _ z => z _ _ hx)

theorem fit (p : Stroke R 1 k t h) (e : ∀ᶠ s in nhdsZ t, FitG σ R (k s))
    (l : u ∈ Set.Ioo R 1) (z : ∀ᶠ s in nhdsZ t, radial (k s) u) : FitH σ R h := by
  have pg := of_eventually_nhdsZ e
  have lr := pg.radii.2.le
  have d := p.drive_rate lr σ
  refine ⟨p.velocity.smooth,pg.radii,pg.pos,?_,?_,?_,⟨u,l,p.radial_family l.1.le z⟩,?_,?_,?_⟩
  · exact fun _ _ hx => (p.velocity.unstamped_sym _ hx).isSymm
  · intro θ s v hx
    have hx' : ktx (s+K.pi) v ∈ shell R 1 := by simpa [shell] using hx
    exact (p.speed _ hx').uniq ((p.speed θ hx).congr (e.mono fun _ q =>
      (q.deck θ s v hx).symm))
  · intro θ s v hx
    have hx' : ktx s (-v) ∈ shell R 1 := by simpa [shell,krad_neg] using hx
    exact (p.speed _ hx').uniq ((rate_conj _ _ (p.speed θ hx)).congr (e.mono fun _ q =>
      (q.invt θ s v hx).symm))
  · funext θ a
    exact (p.coef_rate lr 1 θ a).uniq ((HasDifZ.const 0).congr
      (e.mono fun _ q => congrFun (congrFun q.coef1.symm θ) a))
  · intro θ a
    have m := d θ a
    refine ⟨m.transposeZ.uniq (m.congr ?_),?_,(rate_trace m).uniq ((HasDifZ.const 0).congr ?_)⟩
    · exact e.mono fun _ q => Eq.symm (q.atf _ _).1
    · have v := m.mulVecZ (.const a.2.1)
      rw [Matrix.mulVec_zero,add_zero] at v
      exact v.uniq ((HasDifZ.const 0).congr (e.mono fun _ q => (q.atf θ a).2.1.symm))
    · exact e.mono fun _ q => (q.atf θ a).2.2.symm
  · intro θ s v
    exact (d θ _).uniq ((d θ (s,v)).neg.congr (e.mono fun _ q => (q.odd θ s v).symm))

end Stroke

theorem inner_subset (l : R ≤ r) : shell R R ⊆ shell R r :=
  fun _ hx => ⟨hx.1,hx.2.trans l⟩

theorem track [WAction.Skin.Theory] (q : Pencil σ R u k) : PencilLaws σ R u k := by
  have p := stroke_pencil q
  have d : ∀ᶠ s in nhdsZ 0, s ∈ delta := by rw [delta_eq_disc]; exact ⟨0,fun _ h => h⟩
  have z := d.mono (fun _ h => q.radial h)
  have pg := q.fit (of_eventually_nhdsZ d)
  have l := pg.radii.2.le
  refine ⟨p.fit (d.mono fun _ h => q.fit h) q.collar z,p.radial_family q.collar.1.le z,
    p.clean_var pg _ (d.mono fun _ h => q.clean h),p.drive_rate l _,p.mom_rate pg,
    fun _ _ hx => p.res_rate pg.anchor _ _ hx,?_⟩
  exact fun e _ _ hx => (p.mono (inner_subset l)).surface_rate
    (pg.anchor.mono (inner_subset l)) e pg.radii.2 pg.timelike _ _ hx

/-! ## Compatibility: linearized at a zero of the residual

In taking this variation, only the matrix of order zero coefficients
of the divergence varies. Thus the correction (to linearized compatibility)
depends pointwise on the original residual, after *regular* continuation to
the wall.
-/

namespace Compat

open WAction Cal Ext.EE.Spot

abbrev tau (F : FG.Disk K K) := WAction.S kZ (vol F) F
abbrev flaw (F : FG.Disk K K) := FG.res (vol F) F
abbrev dflaw (F H : FG.Disk K K) := FG.dres (vol F) F H
abbrev drop (F H : FG.Disk K K) := WAction.divB kZ F H

variable [WAction.Theory] {F H : FG.Disk K K}

def lower (i a b : Fin 4) (F : FG.Disk K K) (x : KV 4) :=
  kZ x * christ F x i a b + F x a b * ((F x)⁻¹ *ᵥ WAction.dz K kZ x) i

theorem drop_eq (F H : FG.Disk K K) (x : KV 4) (i : Fin 4) :
    drop F H x i = kZ x * (∑ a, Cal.D a (fun y => H y a i) x) +
      ∑ a, ∑ b, lower i a b F x * H x a b := by
  simp only [drop,WAction.divB,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    divDen,EE.divDen,EE.pair,lower]
  rw [mul_add,add_assoc]
  refine congrArg₂ (· + ·) rfl ?_
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {U : K → FG.Disk K K}

theorem joint_lower (p : niceJointM U t x) (d : (U t x).det ≠ 0) (i a b) :
    niceJoint (fun s y => lower i a b (U s) y) t x := by
  have w : niceJointM (fun s y => (U s y)⁻¹) t x :=
    niceJointM_zoom.mpr ((niceJointM_zoom.mp p).matrix_invZ d)
  simp only [lower,christ,EE.christ,Matrix.mulVec,dotProduct]
  refine (Rate.z_nice.toJoint.mul ?_).add ((p a b).mul (niceJoint_sum ?_))
  · exact (niceJoint.const _).mul (niceJoint_sum fun j => (w i j).mul
      ((((p _ _).diff _).add ((p _ _).diff _)).sub ((p _ _).diff _)))
  · exact fun j => (w i j).mul ((nice_dz Rate.z_nice j).toJoint)

theorem nice_drop (p : IsMetricAt F x) (q : niceM H x) (i) :
    nice (fun y => drop F H y i) x := by
  simp only [drop_eq]
  refine (Rate.z_nice.mul (nice_sum ?_)).add (nice_sum (fun a => nice_sum fun b => ?_))
  · exact fun a => (q a i).diff _
  · exact (joint_lower (t := 0) p.nice.toJoint p.det_ne i a b).space.mul (q a b)

omit [WAction.Theory] in
theorem nice_tau (p : IsMetricAt F x) : niceM (tau F) x :=
  nice_T _ Rate.z_nice p.nice_vol p.nice p.det_ne

theorem flaw_sym (p : IsMetricAt F x) (hx : kZ x ≠ 0) : (flaw F x).IsSymm := by
  have q : (tau F x).IsSymm := (Theory.regular (by simp) Rate.z_nice p).symm_T _ _
  change (FG.stripM 4 (tau F) x).IsSymm
  rw [FG.stripM_of_ne hx]
  exact q.smul _

theorem divergence (p : IsMetricAt F x) (hx : kZ x ≠ 0) :
    drop F (flaw F) x = 0 := by
  have o : FG.OrderM 4 (tau F) x := .of_ne hx (nice_tau p) _
  have sym : SymAt (flaw F) x := by
    refine ⟨o.strip,?_⟩
    filter_upwards [p.eventually,Rate.z_nice.eventually_ne hx] with _ p z using flaw_sym p z
  refine (balanceB_iff (by simp) Rate.z_nice p hx sym o.eqn).mp ?_
  exact ((Theory.interior (by simp) Rate.z_nice p hx).bianchiS p.isVolumeAt).base

theorem wall_divergence (p : IsMetricAt F x) (hx : 0 ≤ kZ x) (q : niceM (flaw F) x) :
    drop F (flaw F) x = 0 := by
  funext i
  apply FG.side_eq (nice_drop p q i) (nice_const 0) hx
  filter_upwards [FG.side_le p.eventually,FG.side_pos] with y p z
  exact congrFun (divergence p z.ne') i

def slide (F H : FG.Disk K K) (s : K) : FG.Disk K K := fun y => F y + s • H y
@[simp] theorem slide_zero (F H) : slide F H 0 = F := by funext y; simp [slide]

theorem slides (p : IsMetricAt F x) (q : SymAt H x) : Rate (slide F H) 0 x H where
  joint i j := (p.nice i j).toJoint.add (.smul niceAt.id.toJoint (q.nice i j).toJoint)
  speed := .of_forall fun y => by
    simpa using! (HasDifZ.const (F y)).add
      ((HasDifZ.id (x := (0:K)) (v := 1)).smul (.const (H y)))
  sym := .of_forall fun s => (SymAt.of_metric p).isSymm.add (q.isSymm.smul s)

theorem slides_det (p : IsMetricAt F x) : (slide F H 0 x).det ≠ 0 := by
  rw [slide_zero]; exact p.det_ne

theorem slide_flaw (p : IsMetricAt F x) (q : SymAt H x) :
    HasDifZ (fun s => flaw (slide F H s) x) 0 1 (dflaw F H x) := by
  simpa using (slides p q).res_rate (slides_det p)

theorem joint_flaw (p : IsMetricAt F x) (q : SymAt H x) (z : kZ x ≠ 0) :
    niceJointM (fun s => flaw (slide F H s)) 0 x := by
  refine FG.niceJoint_stripM ((slides p q).t_joint (slides_det p) .den) ?_
  filter_upwards [hoodJoint_snd.eventually (Rate.z_nice.eventually_ne z)]
    with _ z eq using (z eq).elim

theorem slide_on (p : IsMetricAt F x) (q : SymAt H x) :
    ∀ᶠ s in nhdsZ (0 : K), IsMetricAt (slide F H s) x := by
  rw [← hoodAt_zoom]
  filter_upwards [(slides p q).joint.time.det.eventually_ne (slides_det p)] with s d
  have e := (SymAt.of_metric p).add (q.smul (nice_const s))
  exact ⟨e.nice,e.symm,d⟩

def fee (F H : FG.Disk K K) (i : Fin 4) (x : KV 4) :=
  ∑ a, ∑ b, dot (fun s => lower i a b (slide F H s) x) 0 * flaw F x a b

theorem slide_D (p : IsMetricAt F x) (q : SymAt H x) (z : kZ x ≠ 0) (i a) :
    HasDifZ (fun s => Cal.D a (fun y => flaw (slide F H s) y a i) x)
      0 1 (Cal.D a (fun y => dflaw F H y a i) x) := by
  have f := joint_flaw p q z a i
  have d := rate_scalar (f.diff a).time
  rw [dot_D f] at d
  convert! d using 1
  refine Eq.symm (D_congr f.diffTime.space ?_ _)
  filter_upwards [p.eventually,q.eventually,hoodJoint_space.eventually f.eventually]
    with y p q n using (rate_scalar n.time).uniq ((slide_flaw p q).entryZ _ _)

theorem correction (p : IsMetricAt F x) (q : SymAt H x) (z : kZ x ≠ 0) (i) :
    drop F (dflaw F H) x i + fee F H i x = 0 := by
  refine HasDifZ.uniq (f := fun s => drop (slide F H s) (flaw (slide F H s)) x i)
    (x := 0) (v := 1) ?_ ((HasDifZ.const 0).congr ?_)
  · simp only [drop_eq,fee]
    erw [add_assoc, add_comm (∑ a, ∑ b, lower i a b F x * _)]
    simp only [← Finset.sum_add_distrib]
    refine HasDifZ.add ?_ (.sum fun a _ => .sum fun b _ => ?_)
    · apply HasDifZ.const_smul (c := kZ x)
      exact HasDifZ.sum fun a _ => slide_D p q z i a
    · have n := joint_lower (slides p q).joint (slides_det p) i a b
      simpa using (rate_scalar n.time).mul ((slide_flaw p q).entryZ a b)
  · exact (slide_on p q).mono fun _ m => congrFun (divergence m z).symm i

theorem conditional (p : IsMetricAt F x) (q : SymAt H x) (z : 0 ≤ kZ x)
    (n : niceM (flaw F) x) (n' : niceM (dflaw F H) x) (e : flaw F x = 0) :
    drop F (dflaw F H) x = 0 := by
  funext i
  have b : nice (fee F H i) x :=
    nice_sum fun a => nice_sum fun b =>
      (joint_lower (slides p q).joint (slides_det p) i a b).diffTime.space.mul (n a b)
  have r := FG.side_eq ((nice_drop p n' i).add b) (nice_const 0) z (by
    filter_upwards [FG.side_le p.eventually,FG.side_le q.eventually,FG.side_pos]
      with _ p q z using correction p q z.ne' i)
  simpa [fee,e] using r

end Compat

/-! ## Contact with the wall and FG order -/

theorem z_nonneg : 0 ≤ kZ x ↔ krad (space x) ≤ 1 := by
  rw [kZ,sub_nonneg,KSph.factor,le_div_iff₀ (KSph.one_add_dot_pos _),
    ← krad_sq,← sq_le_sq₀ (krad_nonneg _) zero_le_one]
  constructor <;> intro <;> linarith

theorem wall_cases (e : kZ x = 0) : ∃ t, ∃ v : KS2, x = ktx t v.1 :=
  ⟨x 0,⟨space x, FG.z_eq_zero.mp e⟩,by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl⟩

theorem z_wall (t : K) (v : KS2) : kZ (ktx t v.1) = 0 :=
  FG.z_eq_zero.mpr (by change space _ ⬝ᵥ space _ = _; simpa using v.property)

theorem side_mem (e : kZ x = 0) (l : R < 1) :
    ∀ᶠ y in FG.side x, y ∈ shell R 1 := by
  have hx : x ∈ shell 1 1 := by
    obtain ⟨t,v,rfl⟩ := wall_cases e; exact shell_wall le_rfl t v
  have n : Cal.nice (fun y => krad (space y)) x := by
    apply Cal.nice_zoom.mpr
    apply PatchZ.holAt (s := {x}) _ rfl
    zpatch
    rintro _ rfl; exact space_ne one_pos hx
  filter_upwards [FG.side_le ((n.sub (Cal.nice_const R)).eventually_pos
    (sub_pos.mpr (l.trans_le hx.1))),FG.side_pos] with y h z
    using ⟨(sub_pos.mp h).le,z_nonneg.mp z.le⟩

theorem wall_here {P : K → KV 3 → Prop} {w} (p : ∀ t (v : KS2), P t v.1) : FG.Here t w P :=
  .of_forall (fun _ _ e => p _ ⟨_,e⟩)

theorem here_radial (p : FitG σ R g) (ν θ t w) :
    FG.Here t w (FG.Radial3 (stamp ν g θ)) := by
  obtain ⟨u,m,b⟩ := p.radial
  refine wall_here (fun s v => FG.radial3_side v.property
    (p.anchor.stamp_metric ν θ (shell_wall p.radii.2.le s v)).nice ?_)
  exact (side_mem (z_wall s v) m.2).mono fun _ hx => b _ _ hx

theorem here_radial_var (q : FitH σ R h) (ν θ t w) :
    FG.Here t w (FG.RadialVar3 (stamp ν h θ)) := by
  obtain ⟨u,m,b⟩ := q.radial
  refine wall_here (fun s v => FG.radialVar3_side v.property
    (q.layer.stamp_sym ν θ (shell_wall q.radii.2.le s v)).nice ?_)
  exact (side_mem (z_wall s v) m.2).mono fun _ hx => b _ _ hx

open Compat

variable {ν : Phase}

theorem wall_order (p : FitG σ R g) (ν θ t) (v : KS2) :
    FG.OrderM 4 (tau (stamp ν g θ)) (ktx t v.1) ↔
      FG.Here t v.1 (FG.Clean (stamp ν g θ)) :=
  let e := p.anchor.stamp_metric ν θ (shell_wall p.radii.2.le t v)
  FG.Theory.order_iff v.property (.of_metric e) (here_radial p ..)
    _ e.nice_vol (fun _ => e.vol_ne)

abbrev dtau (F H : FG.Disk K K) := WAction.dS kZ (EE.Spot.vol F) F H

theorem wall_dorder (p : FitG σ R g) (q : FitH σ R h) (c : Clean ν g) (θ t) (v : KS2) :
    FG.OrderM 4 (dtau (stamp ν g θ) (stamp ν h θ)) (ktx t v.1) ↔
      FG.Here t v.1 (FG.CleanVar (stamp ν g θ) (stamp ν h θ)) :=
  let hx := shell_wall p.radii.2.le t v
  let e := p.anchor.stamp_metric ν θ hx
  FG.Theory.order_var_iff v.property (.of_metric e) (here_radial p ..)
    (wall_here (c θ)) (.of_sym (q.layer.stamp_sym ν θ hx)) (here_radial_var q ..)
    _ e.nice_vol (fun _ => e.vol_ne)

theorem order_tau (p : FitG σ R g) (c : Clean ν g) (θ) (hx : x ∈ shell R 1) :
    FG.OrderM 4 (tau (stamp ν g θ)) x := by
  by_cases z : kZ x = 0
  · obtain ⟨t,v,rfl⟩ := wall_cases z
    exact (wall_order p ν θ t v).mpr (wall_here (c θ))
  · exact .of_ne z (nice_tau (p.anchor.stamp_metric ν θ hx)) _

theorem order_dtau (p : FitG σ R g) (q : FitH σ R h) (c : Clean ν g) (d : CleanVar ν g h)
    (θ) (hx : x ∈ shell R 1) :
    FG.OrderM 4 (dtau (stamp ν g θ) (stamp ν h θ)) x := by
  by_cases z : kZ x = 0
  · obtain ⟨t,v,rfl⟩ := wall_cases z
    exact (wall_dorder p q c θ t v).mpr (wall_here (d θ))
  · have e := p.anchor.stamp_metric ν θ hx
    exact .of_ne z (WAction.nice_dT _ Rate.z_nice e.nice_vol e.nice e.det_ne
      (q.layer.stamp_sym ν θ hx).nice) _

variable [WAction.Theory]

theorem div_res (p : FitG σ R g) (c : Clean ν g) (θ x) (hx : x ∈ shell R 1) :
    divB ν g (res ν g) θ x = 0 := by
  simp only [divB,stamped₂,unstamp,stamp_res]
  exact wall_divergence (p.anchor.stamp_metric _ _ hx) (z_nonneg.mpr hx.2)
    (order_tau p c _ hx).strip

theorem div_linRes (p : FitG σ R g) (q : FitH σ R h) (c : Clean ν g) (d : CleanVar ν g h)
    (θ x) (hx : x ∈ shell R 1) (e : res ν g θ x = 0) :
    divB ν g (linRes ν g h) θ x = 0 := by
  simp only [divB,stamped₂,unstamp,stamp_linRes]
  exact conditional (p.anchor.stamp_metric _ _ hx) (q.layer.stamp_sym _ _ hx)
    (z_nonneg.mpr hx.2) (order_tau p c _ hx).strip (order_dtau p q c d _ hx).strip e

/-! ## Regularity through the wall

Peel powers of z from a smooth field on the lab torus. To identify
with the desired field it suffices to use the interior quotient formula
and local regularity on fixed *stamped* slices. -/

variable {f : LabTen}

theorem stamp_inj {A : Type} (ν) : Function.Injective (stamp ν (A := A)) :=
  Function.LeftInverse.injective (unstamp_stamp ν)

def dilute (n : ℕ) (f : LabTen) : LabTen :=
  fun θ x => kZ x ^ n • f θ x

theorem res_off (z : kZ x ≠ 0) (θ) :
    res ν g θ x = (kZ x ^ 4)⁻¹ • S ν g θ x := FG.stripM_of_ne z

theorem lin_off (z : kZ x ≠ 0) (θ) :
    linRes ν g h θ x = (kZ x ^ 4)⁻¹ • dS ν g h θ x := FG.stripM_of_ne z

theorem wall_mem (l : R ≤ 1) (z : kZ x = 0) : x ∈ shell R 1 := by
  obtain ⟨t,v,rfl⟩ := wall_cases z
  exact shell_wall l t v

theorem nice_stamp (p : SmoothZ (Function.uncurry f) (plate R 1))
    (ν θ) (hx : x ∈ shell R 1) : Cal.niceM (stamp ν f θ) x := by
  apply Cal.niceM_zoom.mpr
  apply PatchZ.holAt (s := shell R 1) _ hx
  zpatch [p.patchZ]
  exact fun _ hx => ⟨trivial,hx⟩

structure Issued (R : K) (ν : Phase) (raw f : LabTen) : Prop where
  radius : R < 1
  basic : SmoothT raw (shell R 1)
  deck : DeckT raw (shell R 1)
  sym (θ x) (hx : x ∈ shell R 1) : (raw θ x).IsSymm
  nice (θ x) (hx : x ∈ shell R 1) : Cal.niceM (stamp ν f θ) x
  off {x : KV 4} : kZ x ≠ 0 → ∀ θ, f θ x = (kZ x ^ 4)⁻¹ • raw θ x

namespace Issued

variable {raw : LabTen} (p : Issued R ν raw f)
include p

theorem agree (n : ℕ) (q : SmoothZ (Function.uncurry g) (plate R 1))
    (e : ∀ θ x, kZ x ≠ 0 → dilute n f θ x = g θ x) :
    dilute n f = g := by
  apply stamp_inj ν
  funext θ x
  by_cases z : kZ x = 0
  · have hx := wall_mem p.radius.le z
    apply FG.side_eqM _ (nice_stamp q ν θ hx) z.ge
    · exact FG.side_pos.mono fun _ z => e _ _ z.ne'
    · exact (p.nice θ x hx).smul (Rate.z_nice.pow _)
  · exact e _ _ z

theorem scale : dilute 4 f = raw := by
  refine p.agree _ p.basic.smooth fun θ x z => ?_
  rw [dilute,p.off z,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ z),one_smul]

theorem peel (n : ℕ) (s : SmoothZ (Function.uncurry (dilute (n+1) f)) (plate R 1)) :
    SmoothZ (Function.uncurry (dilute n f)) (plate R 1) := by
  let F : LabTen := fun θ => kPeel (dilute (n+1) f θ)
  have h : SmoothZ (Function.uncurry F) (plate R 1) := by
    refine s.kPeel_snd (r := 0) (fun _ hx => (kTube_iff _).mpr (z_nonneg.mpr hx.2.2)) ?_
    intro x _ z
    simp [Function.uncurry,dilute,z]
  have e := p.agree n h (fun θ x z => by
    simp only [dilute,F,kPeel,ite_eq_right z,pow_succ',smul_smul,inv_mul_cancel_left₀ z])
  rwa [e]

theorem field : SmoothZ (Function.uncurry f) (plate R 1) := by
  rw [show f = dilute 0 f by funext θ x; simp [dilute]]
  refine p.peel _ (p.peel _ (p.peel _ (p.peel _ ?_)))
  change SmoothZ (Function.uncurry (dilute 4 f)) _
  rw [p.scale]
  exact p.basic.smooth

end Issued

theorem at_wall {F G : FG.Disk K K}
    (l : R < 1) (p : PatchZ F (shell R 1)) (q : PatchZ G (shell R 1))
    (e : ∀ x, x ∈ shell R 1 → kZ x ≠ 0 → F x = G x) (hx : x ∈ shell R 1) : F x = G x := by
  by_cases z : kZ x = 0
  · apply FG.side_eqM (Cal.niceM_zoom.mpr (p.holAt hx)) (Cal.niceM_zoom.mpr (q.holAt hx)) z.ge
    filter_upwards [side_mem z l,FG.side_pos] with _ h z using e _ h z.ne'
  · exact e x hx z

theorem z_move (x : KV 4) (s : K) : kZ (x + ktx s 0) = kZ x :=
  congrArg (fun v => KSph.factor v - 1) (ksp_add_time ..)

namespace Issued
variable {raw : LabTen} (p : Issued R ν raw f)
include p

theorem patch (θ) : PatchZ (f θ) (shell R 1) :=
  p.field.patchZ.right (fun _ hx => ⟨trivial,hx⟩)

theorem step {d s} (e : StepT raw (shell R 1) d s) : StepT f (shell R 1) d s := by
  intro θ x hx
  refine at_wall (F := fun y => f (θ+d) (y+ktx s 0)) p.radius ?_ (p.patch _) ?_ hx
  · zpatch [p.patch (θ+d)]
    exact fun _ hy => shell_move _ hy
  · intro y hy z
    have z' : kZ (y+ktx s 0) ≠ 0 := by rwa [z_move]
    rw [p.off z',p.off z,z_move,e _ _ hy]

theorem smooth : SmoothT f (shell R 1) :=
  ⟨perT_of_step (fun _ _ e => p.step (p.basic.step e)),p.field⟩

theorem output (i : InvtT f (shell R 1)) : Output R f := by
  refine ⟨p.smooth,?_,deckT_step.mpr (p.step (deckT_step.mp p.deck)),i⟩
  intro θ x hx
  refine at_wall (F := fun y => (f θ y)ᵀ) p.radius ?_ (p.patch θ) ?_ hx
  · zpatch [p.patch θ]
  · intro y hy z
    rw [p.off z]
    exact (p.sym _ _ hy).smul _

end Issued

theorem thick_deck (l : 0 ≤ R) (m : R < 1) (a : SmoothT g (shell R 1))
    (b : DeckT g (shell R 1)) : ∃ w, DeckT g (aisle w R 1) :=
  let ⟨w,j,k⟩ := ((eventually_shellWidth l m).and a.smooth.eventually).exists
  ⟨w,b.thick j k⟩

theorem smooth_S (p : Anchor R r g) (ν) : SmoothT (S ν g) (shell R r) := by
  obtain ⟨w,a,d⟩ := (p.pages.and p.aisle_det).exists
  refine smoothT (w := w) (perT_of_step ?_) ?_
  · exact fun _ _ l _ _ hx => (a.matchAt l ν _ hx).S.eq
  · zpatch [a.patch]
    · exact fun _ hx => hx
    · exact fun _ hx => d _ _ hx.2

theorem issued (p : FitG σ R g) (c : Clean ν g) : Issued R ν (S ν g) (res ν g) where
  radius := p.radii.2
  basic := smooth_S p.anchor _
  deck := by
    obtain ⟨_,a⟩ := thick_deck p.radii.1 p.radii.2 p.toSmoothT p.deck
    exact deckT_step.mpr fun _ _ hx => (a.matchAt ν _ (page_mem hx)).S.eq
  sym _ _ hx := by
    simp only [S,stamped,unstamp]
    exact (WAction.Theory.regular (by simp) Rate.z_nice (p.anchor.stamp_metric ν _ hx)).symm_T _ _
  nice _ _ hx := by rw [stamp_res]; exact (order_tau p c _ hx).strip
  off := res_off

theorem smooth_dS (p : Anchor R r g) (q : Layer R r h) (ν) :
    SmoothT (dS ν g h) (shell R r) := by
  obtain ⟨w,a,b,d⟩ := (p.pages.and (q.pages.and p.aisle_det)).exists
  refine smoothT (w := w) (perT_of_step ?_) ?_
  · exact fun _ _ l _ _ hx => ((a.matchAt l ν _ hx).dS (b.matchAt l ν _ hx)).eq
  · zpatch [a.patch,b.patch]
    · exact fun _ hx => hx
    · exact fun _ hx => d _ _ hx.2

theorem reissued (p : FitG σ R g) (q : FitH σ R h) (c : Clean ν g) (d : CleanVar ν g h) :
    Issued R ν (dS ν g h) (linRes ν g h) where
  radius := p.radii.2
  basic := smooth_dS p.anchor q.layer _
  deck := by
    obtain ⟨_,a⟩ := thick_deck p.radii.1 p.radii.2 p.toSmoothT p.deck
    obtain ⟨_,b⟩ := thick_deck p.radii.1 p.radii.2 q.toSmoothT q.deck
    exact deckT_step.mpr fun _ _ hx =>
      ((a.matchAt ν _ (page_mem hx)).dS (b.matchAt ν _ (page_mem hx))).eq
  sym _ _ hx := by
    simp only [dS,stamped₂,unstamp]
    exact (WAction.Theory.regular (by simp) Rate.z_nice (p.anchor.stamp_metric ν _ hx)).symm_dT
      _ _ (q.layer.stamp_sym ν _ hx)
  nice _ _ hx := by rw [stamp_linRes]; exact (order_dtau p q c d _ hx).strip
  off := lin_off

end

/-! ## Part: Rigid -/

section

open Filter ZoomCalc Ext
open scoped Matrix ZFast

variable [Environment]
variable [Request] [Design] [Block] [Loom]

variable {R r u : K} {g h : LabTen} {σ : Speed} {x : KV 4}

open Matrix Brush

def Oth {n} (A : KMat n n) := Aᵀ * A = 1

namespace Oth

variable {n : ℕ} {A : KMat n n} (p : Oth A)
include p

theorem left : Aᵀ * A = 1 := p
theorem right : A * Aᵀ = 1 := mul_eq_one_comm.mp p
theorem tr : Oth Aᵀ := by rw [Oth,transpose_transpose,p.right]
theorem inv : A⁻¹ = Aᵀ := inv_eq_left_inv p

theorem det_sq : A.det * A.det = 1 := by
  simpa using! congrArg det p.left

theorem mv (v) : Aᵀ *ᵥ A *ᵥ v = v := by rw [mulVec_mulVec,p.left,one_mulVec]
theorem vm (v) : (A *ᵥ v) ᵥ* A = v := by rw [← mulVec_transpose,p.mv]
theorem dot (v w) : (A *ᵥ v) ⬝ᵥ (A *ᵥ w) = v ⬝ᵥ w := by
  rw [dotProduct_mulVec,p.vm]

theorem kr (v) : krad (A *ᵥ v) = krad v := by
  rw [← sq_eq_sq₀ (krad_nonneg _) (krad_nonneg _),krad_sq,krad_sq,p.dot]

variable (g₁ g₂ : KMat n n)

theorem det : (setFrame A g₁).det = g₁.det := by
  rw [setFrame,det_mul,det_mul,det_transpose,mul_right_comm,p.det_sq,one_mul]

theorem finv : setFrame A g₁⁻¹ = (setFrame A g₁)⁻¹ := by
  unfold setFrame
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,p.inv,p.tr.inv,transpose_transpose,mul_assoc]

theorem fmul : setFrame A (g₁*g₂) = setFrame A g₁ * setFrame A g₂ := by
  unfold setFrame
  rw [mul_assoc,mul_assoc (Aᵀ*g₁),mul_assoc Aᵀ]
  rw [mul_assoc (Aᵀ) g₂ A,← mul_assoc A (Aᵀ),p.right,one_mul,mul_assoc g₁]

theorem fone : setFrame A 1 = 1 := by rw [setFrame,mul_one,p.left]

theorem frot : A * setFrame A g₁ = g₁ * A := by
  rw [setFrame,mul_assoc (Aᵀ),← mul_assoc,p.right,one_mul]

theorem ftr : (setFrame A g₁).trace = g₁.trace := by
  rw [setFrame,trace_mul_comm,←mul_assoc,p.right,one_mul]

theorem fvec (v w) : setFrame A (vecMulVec (A *ᵥ v) (A *ᵥ w)) = vecMulVec v w := by
  rw [setFrame,mul_vecMulVec,vecMulVec_mul,p.mv,p.vm]

end Oth

section
variable {n : ℕ} (A g₁ g₂ : KMat n n)

theorem frame_tr : setFrame A g₁ᵀ = (setFrame A g₁)ᵀ := by simp [setFrame,mul_assoc]

theorem frame_add : setFrame A (g₁+g₂) = setFrame A g₁ + setFrame A g₂ := by
  simp [setFrame,mul_add,add_mul]

theorem frame_sub : setFrame A (g₁-g₂) = setFrame A g₁ - setFrame A g₂ := by
  simp [setFrame,mul_sub,sub_mul]

theorem frame_mv (v) : setFrame A g₁ *ᵥ v = Aᵀ *ᵥ g₁ *ᵥ A *ᵥ v := by
  simp only [setFrame,←mulVec_mulVec]

theorem Oth.pair {A : KMat n n} (p : Oth A) (g₁ g₂) :
    EE.pair (setFrame A g₁) (setFrame A g₂) = EE.pair g₁ g₂ := by
  simp only [EE.pair_eq_trace,← frame_tr,← p.fmul,p.ftr]

end

section
variable {A : KMat 3 3}

theorem Oth.density (p : Oth A) (γ b) :
    setFrame A (wallDensity γ b) =
      wallDensity (setFrame A γ) (setFrame A b) := by
  simp only [wallDensity,setFrame_smul,frame_sub,p.det,EE.raise,p.fmul,← p.finv,p.pair]

theorem Oth.atf (p : Oth A) (v b) :
    setFrame A (ADS.atf (A *ᵥ v) b) = ADS.atf v (setFrame A b) := by
  have e (v : KV 3) : algebraMap K K ∘ v = v := rfl
  simp only [ADS.atf,e]
  rw [← p.ftr]
  simp only [frame_sub,setFrame_smul,p.fmul,frame_add,frame_tr,ATF.tang,
    p.fone,p.fvec]

open Collar

theorem Oth.tang (p : Oth A) (v y) :
    setFrame A (Collar.tang y (A *ᵥ v)) = Collar.tang y v := by
  simp only [Collar.tang,proj,nn,frame_add,setFrame_smul,frame_sub,p.fone,p.fvec]

theorem Oth.frame (p : Oth A) (y v) :
    border A * Collar.frame y v = Collar.frame y (A *ᵥ v) * border A := by
  simp [border,Collar.frame,block_mul,p.vm]
  simp [mulVec_smul,proj,nn,sub_mul,mul_sub,mul_vecMulVec,vecMulVec_mul,p.vm]

end

/-- Phase displacement, time translation and spatial isometry. -/
structure Rigid where
  d : Phase
  s : K
  O : KMat 3 3
  o : Oth O

namespace Rigid
variable (a : Rigid)

def L := Collar.border a.O
def base (x : KV 4) := ktx (x 0 + a.s) (a.O *ᵥ space x)
def sphere (v : KS2) : KS2 := ⟨_,(a.o.dot ..).trans v.property⟩
def bulk (f : LabTen) : LabTen :=
  fun θ x => setFrame a.L (f (θ+a.d) (a.base x))
def surf (f : WallTen) : WallTen :=
  fun θ x => setFrame a.O (f (θ+a.d) (x.1+a.s,a.sphere x.2))

theorem ortho : Oth a.L := by
  rw [L,Oth,Collar.border_transpose,Collar.border_mul,a.o.left,Collar.border_one]

theorem L_mv (t v) : a.L *ᵥ ktx t v = ktx t (a.O *ᵥ v) := by
  change Collar.border a.O *ᵥ Collar.put t v = Collar.put _ _
  simp [Collar.border,Collar.block_mulVec]

theorem split (x : KV 4) : ∃ t v, x = ktx t v :=
  ⟨x 0,space x,by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl⟩

theorem affine (x) : a.base x = a.L *ᵥ x + ktx a.s 0 := by
  obtain ⟨t,v,rfl⟩ := split x
  simp [base,L_mv,ktx_add_time]

theorem z (x) : kZ (a.base x) = kZ x := by simp [kZ,KSph.factor,base,a.o.dot]
theorem radius (x) : krad (space (a.base x)) = krad (space x) := by
  simp [base,a.o.kr]
theorem mem (hx : x ∈ shell R r) : a.base x ∈ shell R r := by
  simpa [shell,a.radius] using hx

theorem move (x t) : a.base (x + ktx t 0) = a.base x + ktx t 0 := by
  simp [affine,mulVec_add,L_mv,add_right_comm]

variable {w : ℝ}

theorem aisle_mem (hx : x ∈ aisle w R r) : a.base x ∈ aisle w R r := by
  obtain ⟨y,hy,m⟩ := hx
  refine ⟨_,a.mem hy,?_⟩
  change High w (a.base x - a.base y)
  rw [affine,affine,add_sub_add_right_eq_sub,← mulVec_sub,← high_krad_iff,a.ortho.kr,
    high_krad_iff]
  exact m

theorem step {U d s} (m : Set.MapsTo a.base U U) (p : StepT g U d s) :
    StepT (a.bulk g) U d s := by
  intro θ x hx
  rw [bulk,bulk,a.move,add_right_comm θ,p _ _ (m hx)]

theorem page (p : Page w R r g) : Page w R r (a.bulk g) where
  toPerT := perT_of_step (fun _ _ l => a.step (fun _ => a.aisle_mem) (p.step l))
  patch := by
    zpatch [p.patch] unfolding [bulk,setFrame,base]
    exact fun _ hx => ⟨trivial,a.aisle_mem hx.2⟩
  symm _ _ hx := setFrame_symm _ _ (p.symm _ _ (a.aisle_mem hx))

theorem layer (p : Layer R r g) : Layer R r (a.bulk g) :=
  ⟨p.pages.mono fun _ q => a.page q⟩

theorem anchor (p : Anchor R r g) : Anchor R r (a.bulk g) :=
  ⟨a.layer p.toLayer,fun _ _ hx => by rw [bulk,a.ortho.det]; exact p.det _ _ (a.mem hx)⟩

def spoke (x : KV 4) := ktx 0 (space x)
theorem radial_iff (G : FG.Disk K K) (x : KV 4) :
    FG.Radial G x ↔ G x *ᵥ spoke x = (kZ x + 1)^2 • spoke x := by
  have e : Collar.g x *ᵥ spoke x = (kZ x + 1)^2 • spoke x := by
    simp only [kZ,sub_add_cancel]
    funext i
    simp only [Collar.g,mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
    split
    · subst i; simp [spoke]
    · rfl
  change (G x - Collar.g x) *ᵥ spoke x = 0 ↔ _
  rw [sub_mulVec,e,sub_eq_zero]

theorem spoke_eq (x) : a.L *ᵥ spoke x = spoke (a.base x) := by simp [spoke,L_mv,base]

theorem radial_at {θ} (p : FG.Radial (g (θ+a.d)) (a.base x)) :
    FG.Radial (a.bulk g θ) x := by
  rw [radial_iff,bulk,frame_mv,a.spoke_eq,(radial_iff ..).mp p,
    mulVec_smul,← a.spoke_eq,a.z,a.ortho.mv]

theorem rad (p : radial g u) : radial (a.bulk g) u :=
  fun _ _ hx => a.radial_at (p _ _ (a.mem hx))

theorem conormal_eq (x) : a.L *ᵥ conormal x = conormal (a.base x) := by
  simp [conormal,L_mv,base,mulVec_neg,mulVec_smul,a.o.kr]

theorem timeLike (p : timelike R g) : timelike R (a.bulk g) := by
  intro l θ x hx
  rw [bulk,←a.ortho.finv,frame_mv,dotProduct_mulVec,vecMul_transpose,a.conormal_eq]
  exact p l _ _ (a.mem hx)

theorem pt (y t v) :
    a.base (Collar.pt y t v) = Collar.pt y (t+a.s) (a.O *ᵥ v) := by
  change a.base (ktx t (Collar.rad y • v)) = ktx _ _
  simp [base,mulVec_smul]

theorem gamma (θ y t v) :
    FG.gamma (a.bulk g θ) y t v =
      setFrame a.O (FG.gamma (g (θ+a.d)) y (t+a.s) (a.O *ᵥ v)) := by
  rw [FG.gamma_tg,FG.gamma_tg,← readFrame,readPack,readPack,bulk,a.pt,setFrame_smul,
    setFrame_setFrame,setFrame_setFrame,L,a.o.frame]

theorem coefficient (p : SmoothT g (shell R 1)) (l : R ≤ 1) (n) :
    coef n (a.bulk g) = a.surf (coef n g) := by
  funext θ x
  rcases x with ⟨t,v⟩
  simp only [surf,coef,FG.coef,a.gamma]
  exact setFrame_coeff _ (nice_gamma (p.nice _ (shell_wall l (t+a.s) (a.sphere v)))) _

def aligns (σ : Speed) : Prop :=
  ∀ v, cross3 σ.Ω (a.O *ᵥ v) = a.O *ᵥ cross3 σ.Ω v

theorem tilts (h : a.aligns σ) (v) : setFrame a.O (wCo σ (a.sphere v)) = wCo σ v := by
  simp only [wCo,sphere,Collar.wtilt,frame_add,a.o.fone]
  have e : Collar.spin σ.Ω (a.O *ᵥ v.1) = a.O *ᵥ Collar.spin σ.Ω v.1 := h _
  rw [e,← mulVec_smul,← mulVec_sub,a.o.fvec]

theorem surf_inert (h : a.aligns σ) (f) :
    a.surf (inert σ f) = inert σ (a.surf f) := by
  funext θ x
  simp only [surf,inert,a.o.fmul,frame_tr,a.o.finv,a.tilts h]

theorem surf_density (f b : WallTen) :
    a.surf (fun θ x => wallDensity (f θ x) (b θ x)) =
      fun θ x => wallDensity (a.surf f θ x) (a.surf b θ x) :=
  funext fun _ => funext fun _ => a.o.density ..

theorem surf_project (f) : a.surf (project f) = project (a.surf f) := by
  funext θ x
  simp only [surf,project,angular,oddW,sphere,setFrame_smul,frame_sub,a.o.atf,
    add_right_comm _ a.s K.pi]

theorem driven (h : a.aligns σ) (p : FitG σ R g) :
    drive σ (a.bulk g) = a.surf (drive σ g) := by
  unfold drive dDrive
  simp only [a.coefficient p.toSmoothT p.radii.2.le,← a.surf_inert h]
  funext θ x
  simp only [surf,sphere,frame_sub,a.o.tang]

theorem moment (h : a.aligns σ) (p : FitG σ R g) :
    mom σ (a.bulk g) = a.surf (mom σ g) := by
  change project (panel _ _) = a.surf (project (panel _ _))
  rw [surf_project]
  unfold panel dDrive
  simp only [a.coefficient p.toSmoothT p.radii.2.le,
    ← a.surf_inert h,a.surf_density]

variable {f : WallTen}

theorem surf_atf (p : ATFW f) : ATFW (a.surf f) := by
  intro θ x
  obtain ⟨b,c,d⟩ := p (θ+a.d) (x.1+a.s,a.sphere x.2)
  refine ⟨setFrame_symm _ _ b, ?_,(a.o.ftr _).trans d⟩
  simp only [surf,frame_mv]
  simp only [sphere] at c ⊢
  rw [c,mulVec_zero]

theorem surf_odd (p : OddW f) : OddW (a.surf f) := by
  intro θ t v
  simp only [surf,setFrame,add_right_comm t K.pi,p _ _ _,mul_neg,neg_mul]

theorem invt (p : InvtT g (shell R r)) : InvtT (a.bulk g) (shell R r) := by
  intro θ t v hx
  have hx' := a.mem hx
  have e : mirDisk * a.L = a.L * mirDisk := by
    rw [L,mirror_border,Collar.border_mul,Collar.border_mul]
    simp
  simp [base] at hx'
  simp [bulk,base,mulVec_neg,p _ _ _ hx',mirror_setFrame,setFrame_setFrame,e]

theorem fit (h : a.aligns σ) (p : FitG σ R g) : FitG σ R (a.bulk g) := by
  have q := a.anchor p.anchor
  have b := a.driven h p
  refine ⟨q.smooth,p.radii,p.pos,fun _ _ hx => (q.unstamped_sym _ hx).isSymm,q.det,
    a.timeLike p.timelike, deckT_step.mpr (a.step (fun _ => a.mem) (deckT_step.mp p.deck)),
    a.invt p.invt, ?_, ?_,b.symm ▸ a.surf_atf p.atf,b.symm ▸ a.surf_odd p.odd⟩
  · obtain ⟨u,m,b⟩ := p.radial
    exact ⟨u,m,a.rad b⟩
  · rw [a.coefficient p.toSmoothT p.radii.2.le,p.coef1]
    exact funext fun _ => funext fun _ => setFrame_zero _

/-! ## Pairing symmetry -/

theorem whole {f : WField K} (p : PatchZ (Function.uncurry f) Set.univ) (q : PerW f) :
    wholeW (fun θ x => f (θ+a.d) (x.1+a.s,a.sphere x.2)) = wholeW f := by
  rw [← whole_phase p q.phase a.d]
  let g : WField K := fun θ x => f (θ+a.d) x
  change _ = wholeW g
  rw [← whole_time (f := g) (by zpatch [p] unfolding [g]) (by
    intro _ _ _
    rw [← mul_one (2*K.pi)]
    exact q.time _ _ _ 1 .one) a.s]
  unfold wholeW
  congr 1
  funext θ
  congr 1
  funext t
  have k : PatchZ (fun v => g θ (t+a.s,v)) Set.univ := by zpatch [p] unfolding [g]
  exact kArea_comp_matrix a.O a.sphere ((k.smoothZ (compactZ_ksph 2)).liftsOn) (fun _ => rfl)

theorem pair {b} (p : SmoothW f) (q : SmoothW b) :
    pairW (a.surf f) (a.surf b) = pairW f b := by
  simp only [pairW_eq,surf,a.o.pair]
  refine a.whole (f := fun θ x => EE.pair (f θ x) (b θ x)) ?_ ?_
  · zpatch [p.patchZ,q.patchZ] unfolding [EE.pair]
  · exact perW_of_step fun _ _ h _ _ _ => congrArg₂ EE.pair (p.step h ..) (q.step h ..)

/-! ## Covariance of the equation -/

open WAction

theorem jac_affine (A : KMat 4 4) (b x : KV 4) :
    Cal.Jac (fun y => A *ᵥ y + b) x = A := by
  ext i j
  change Cal.D j (fun y => (∑ k, A i k * y k) + b i) x = A i j
  have p (k) := (Cal.nice_const (x := x) (A i k)).mul (Cal.nice_proj k)
  rw [Cal.D_add (Cal.nice_sum p) (Cal.nice_const _),Cal.D_const,add_zero,Cal.D_sum p]
  simp only [Cal.D_mul (Cal.nice_const _) (Cal.nice_proj _),Cal.D_proj,Cal.D_const]
  simp

theorem jac (x) : Cal.Jac a.base x = a.L := by rw [funext a.affine,jac_affine]

def tug (F : FG.Disk K K) : FG.Disk K K :=
  fun x => setFrame a.L (F (a.base x))

theorem pull (F : FG.Disk K K) :
    WAction.pull a.base (fun _ => 1) F = a.tug F := by
  funext x
  rw [WAction.pull,WAction.jac,a.jac,one_pow,one_smul]
  rfl

theorem den (F : FG.Disk K K) :
    WAction.pullT a.base (fun _ => 1) .den 1 F = a.tug F := by
  funext x
  have e : WAction.jac K a.base x = a.L := by rw [WAction.jac,a.jac]; rfl
  rw [WAction.pullT,e,a.ortho.inv,one_pow,one_smul,one_smul,transpose_transpose]
  rfl

theorem stamp_bulk (ν g θ) :
    stamp ν (a.bulk g) θ = a.tug (stamp ν g (θ+a.d-a.s • ν)) := by
  funext x
  have e : (a.base x) 0 = x 0+a.s := by simp [base]
  simp only [stamp,bulk,tug,e,add_smul,
    show θ+a.d-a.s • ν + (x 0 • ν+a.s • ν) = θ+x 0 • ν+a.d by abel]

variable [WAction.Theory]
open Ext.EE.Spot (vol IsMetricAt)
variable {F H : FG.Disk K K}

theorem covariant (p : IsMetricAt F (a.base x)) (z : kZ x ≠ 0) :
    Covariant a.base (fun _ => 1) kZ kZ F x (vol F) (vol (a.tug F)) 1 := by
  refine Theory.covariant (by simp) ?_ ?_ (Cal.nice_const _) one_ne_zero
    Rate.z_nice (by rwa [a.z]) (.of_forall fun y => by rw [one_mul,a.z]) p _ _ _ ?_
  · exact Cal.niceV_zoom.mpr ((show PatchZ a.base Set.univ by
      zpatch unfolding [base]).holAt trivial)
  · rw [a.jac]
    exact left_ne_zero_of_mul (a.ortho.det_sq.trans_ne one_ne_zero)
  · rw [vol,tug,a.ortho.det,one_pow,one_smul,one_mul]; rfl

theorem stamp_source_phase (θ ν x) :
    θ - x 0 • ν + a.d - a.s • ν = θ+a.d-(a.base x) 0 • ν := by
  simp [base,add_smul]
  abel

theorem move_S (p : Anchor R r g) (ν θ)
    (hx : x ∈ shell R r) (z : kZ x ≠ 0) :
    S ν (a.bulk g) θ x = a.bulk (S ν g) θ x := by
  conv_lhs => simp only [S,stamped,unstamp,stamp_bulk,stamp_source_phase]
  have m := p.stamp_metric ν (θ+a.d-(a.base x) 0 • ν) (a.mem hx)
  have e := (a.covariant m z).T_pull .den
  rw [a.pull,a.den] at e
  exact e

theorem move_dS (p : Anchor R r g) (q : Layer R r h) (ν θ)
    (hx : x ∈ shell R r) (z : kZ x ≠ 0) :
    dS ν (a.bulk g) (a.bulk h) θ x = a.bulk (dS ν g h) θ x := by
  conv_lhs => simp only [dS,stamped₂,unstamp,stamp_bulk,stamp_source_phase]
  have m := p.stamp_metric ν (θ+a.d-(a.base x) 0 • ν) (a.mem hx)
  have e := (a.covariant m z).dT_pull .den
    (q.stamp_sym ν (θ+a.d-(a.base x) 0 • ν) (a.mem hx))
  rw [a.pull,a.pull,a.den] at e
  exact e

end Rigid

/-! ## Inversion symmetry -/

def mirror : Rigid where
  d := 0
  s := 0
  O := -1
  o := by simp [Oth]

theorem mirror_action (θ t v) :
    mirror.bulk g θ (ktx t v) = setFrame mirDisk (g θ (ktx t (-v))) := by
  simp [mirror,Rigid.bulk,Rigid.L,Rigid.base,neg_mulVec,mirror_border]

theorem mirror_twice (x : KMat 4 4) :
    setFrame mirDisk (setFrame mirDisk x) = x := by
  rw [setFrame_setFrame,mirror_sq,setFrame_one]

theorem invt_iff {U} :
    InvtT g U ↔ ∀ θ, Set.EqOn (g θ) (mirror.bulk g θ) U := by
  constructor
  · intro e θ x hx
    obtain ⟨t,v,rfl⟩ := Rigid.split x
    rw [mirror_action,e _ _ _ hx,mirror_setFrame,mirror_twice]
  · intro e θ t v hx
    rw [mirror_setFrame,e θ hx,mirror_action,mirror_twice]

theorem mirror_sync (p : Layer R r g) (l : 0 ≤ R) (m : R < r)
    (e : InvtT g (shell R r)) :
    Synced Eq g (mirror.bulk g) R r :=
  synced_eq l m p.smooth (mirror.layer p).smooth (invt_iff.mp e)

variable [WAction.Theory]

theorem Issued.withMirror {ν raw f} (p : Issued R ν raw f)
    (e : ∀ θ x, x ∈ shell R 1 → kZ x ≠ 0 → raw θ x = mirror.bulk raw θ x) :
    Output R f := by
  apply p.output
  rw [invt_iff]
  intro θ x hx
  refine at_wall p.radius (p.patch θ) ?_ ?_ hx
  · zpatch [p.patch (θ+mirror.d)] unfolding [Rigid.bulk,setFrame,Rigid.base]
    exact fun _ hy => mirror.mem hy
  · intro y hy z
    have w : kZ (mirror.base y) ≠ 0 := by rwa [mirror.z]
    rw [p.off z,Rigid.bulk,p.off w,mirror.z,setFrame_smul,e θ _ hy z]
    rfl

theorem output_res (p : FitG σ R g) (c : Clean σ.ν g) : Output R (res σ.ν g) := by
  refine (issued p c).withMirror (fun θ _ hx z => ?_)
  have a := mirror_sync p.anchor.toLayer p.radii.1 p.radii.2 p.invt
  exact (a.matchAt (Relation.eq σ) rfl hx).S.eq.trans
    (mirror.move_S p.anchor _ _ hx z)

theorem output_linRes (p : FitG σ R g) (q : FitH σ R h)
    (c : Clean σ.ν g) (d : CleanVar σ.ν g h) :
    Output R (linRes σ.ν g h) := by
  refine (reissued p q c d).withMirror (fun θ _ hx z => ?_)
  have a := mirror_sync p.anchor.toLayer p.radii.1 p.radii.2 p.invt
  have b := mirror_sync q.layer p.radii.1 p.radii.2 q.invt
  exact ((a.matchAt (Relation.eq σ) rfl hx).dS (b.matchAt (Relation.eq σ) rfl hx)).eq.trans
    (mirror.move_dS p.anchor q.layer _ _ hx z)

/-! ## Regular vacuum is detected on the interior -/

theorem null_through {f : LabTen} (p : SmoothT f (shell R r))
    (l : 0 ≤ R) (m : R < r) (e : ∀ θ x, x ∈ shell R r → f θ x = 0)
    (ν θ) (hx : x ∈ shell R r) : stamp ν f θ =ᶠ[Cal.hood x] 0 := by
  obtain ⟨w,i,j⟩ := ((eventually_shellWidth l m).and p.smooth.eventually).exists
  rw [Cal.hood_zoom]
  filter_upwards [page_near (w := w) hx] with _ hy
    using i.eqOn (holT_right j _) (fun _ _ => Hol.const _) (fun _ hx => e _ _ hx) hy

structure Calm (σ : Speed) (R : K) (g : LabTen) : Prop extends FitG σ R g where
  quiet (θ x) : x ∈ shell R 1 → kZ x ≠ 0 → S σ.ν g θ x = 0

theorem calm (p : FitG σ R g)
    (e : ∀ θ x, x ∈ shell R 1 → res σ.ν g θ x = 0) : Calm σ R g := by
  refine ⟨p,fun θ _ hx z => ?_⟩
  have r := e θ _ hx
  rwa [res_off z,smul_eq_zero_iff_right (inv_ne_zero (pow_ne_zero _ z))] at r

theorem Calm.move (p : Calm σ R g) {a : Rigid} (h : a.aligns σ) :
    Calm σ R (a.bulk g) := by
  refine ⟨a.fit h p.toFitG,fun θ _ hx z => ?_⟩
  rw [a.move_S p.toFitG.anchor _ θ hx z,Rigid.bulk,p.quiet _ _ (a.mem hx) (by rwa [a.z]),
    setFrame_zero]

namespace Calm
variable (p : Calm σ R g)
include p

theorem null_S (θ x) (hx : x ∈ shell R 1) : S σ.ν g θ x = 0 :=
  at_wall p.radii.2 ((smooth_S p.toFitG.anchor σ.ν).patchZ.right
    (fun _ h => ⟨trivial,h⟩)) (.const _) (p.quiet θ) hx

theorem through_S (θ) (hx : x ∈ shell R 1) :
    Compat.tau (stamp σ.ν g θ) =ᶠ[Cal.hood x] 0 := by
  have e := null_through (smooth_S p.toFitG.anchor σ.ν) p.radii.1 p.radii.2 p.null_S σ.ν θ hx
  rwa [stamp_S] at e

theorem clean : Clean σ.ν g := by
  intro θ t v
  refine ((wall_order p.toFitG σ.ν θ t v).mp
    (.of_factor (Cal.niceM.const 0) ?_)).self v.property
  simpa using! p.through_S θ (shell_wall p.radii.2.le t v)

theorem null_res (θ x) (hx : x ∈ shell R 1) : res σ.ν g θ x = 0 :=
  at_wall p.radii.2 ((issued p.toFitG p.clean).patch θ) (.const 0) (fun _ hx z => by
    rw [res_off z,p.quiet _ _ hx z,smul_zero]) hx

end Calm

/-! ## Wind

Paths in the rigid motions. Use a representative of the velocity
through a given shell (the path acts on the whole field but the velocity
outside is immaterial). In particular, in an affine perturbation the
chosen velocity can be made exactly affine.
-/

def Rigid.id : Rigid where
  d := 0
  s := 0
  O := 1
  o := by simp [Oth]

theorem bulk_id : Rigid.id.bulk g = g := by
  funext θ x
  obtain ⟨t,v,rfl⟩ := Rigid.split x
  simp [Rigid.bulk,Rigid.id,Rigid.base,Rigid.L,Collar.border_one,setFrame_one]

theorem surf_id (f) : Rigid.id.surf f = f := by
  have e (v : KS2) : Rigid.id.sphere v = v := Subtype.ext (one_mulVec _)
  funext θ x
  rw [Rigid.surf,e]
  simp [Rigid.id,setFrame_one]

structure Wind where
  path : K → Rigid
  zero : path 0 = Rigid.id
  pd : PatchZ (fun t => (path t).d) {0}
  ps : PatchZ (fun t => (path t).s) {0}
  pO : PatchZ (fun t => (path t).O) {0}

namespace Wind

variable (w : Wind)

def Aligns (σ : Speed) : Prop := ∀ t, (w.path t).aligns σ

def act (g : LabTen) (t : K) := (w.path t).bulk g
def wall (f : WallTen) (t : K) := (w.path t).surf f

@[simp] theorem act_zero : w.act g 0 = g := by rw [act,w.zero,bulk_id]
@[simp] theorem wall_zero (f) : w.wall f 0 = f := by rw [wall,w.zero,surf_id]

def gust (g) := tangent (w.act g)
def drift (f : WallTen) : WallTen := fun θ x => difZ (fun s => w.wall f s θ x) 0 1

theorem patch_act {a : ℝ} (p : Page a R r g) :
    Pack (w.act g) {0} (floorT a R r) := by
  zpatch [w.pd,w.ps,w.pO,p.patch] unfolding [act,Rigid.bulk,setFrame,Rigid.L,Rigid.base]
  · exact fun _ hx => hx.1
  · exact fun _ hx => ⟨trivial,Rigid.aisle_mem _ hx.2.2⟩

theorem sphere (a : Rigid) (v) : a.sphere v = KSph.toSph (a.O *ᵥ v.1) :=
  (KSph.toSph_val_self (a.sphere v)).symm

theorem val_ne (v : KS2) : v.1 ≠ 0 :=
  fun e => zero_ne_one (by simpa only [e,zero_dotProduct] using v.property)

theorem patch_wall {f} (p : SmoothW f) :
    PatchZ (fun x : K × Phase × KCyl => w.wall f x.1 x.2.1 x.2.2) ({0} ×ˢ Set.univ) := by
  simp only [wall,Rigid.surf,sphere,setFrame]
  zpatch [w.pd,w.ps,w.pO,p.patchZ]
  · exact fun _ hx => hx.1
  · exact fun x _ => val_ne ((w.path x.1).sphere x.2.2.2)

variable {f b : WallTen}

theorem speed (p : SmoothW f) (θ x) :
    HasDifZ (fun s => w.wall f s θ x) 0 1 (w.drift f θ x) :=
  (((w.patch_wall p).left (a := (θ,x)) (s := {0}) (fun _ e => ⟨e,trivial⟩)).holAt rfl).hasDifZ _

abbrev Roll (f : K → WallTen) (t : K) :=
  PatchZ (fun x : K × Phase × KCyl => f x.1 x.2.1 x.2.2) ({t} ×ˢ Set.univ)

theorem difPair {F B : K → WallTen} {t} (p : Roll F t) (q : Roll B t)
    (d : ∀ θ x, HasDifZ (fun s => F s θ x) t 1 (f θ x))
    (e : ∀ θ x, HasDifZ (fun s => B s θ x) t 1 (b θ x)) :
    HasDifZ (fun s => pairW (F s) (B s)) t 1 (pairW f (B t) + pairW (F t) b) := by
  simp only [pairW_eq,← wholeW_add]
  refine difWhole ?_ fun _ _ => rate_pair (d _ _) (e _ _)
  unfold Roll at p q
  zpatch [p,q] unfolding [EE.pair]

theorem anti (p : SmoothW f) (q : SmoothW b) :
    pairW (w.drift f) b + pairW f (w.drift b) = 0 := by
  have e := difPair (w.patch_wall p) (w.patch_wall q) (w.speed p) (w.speed q)
  rw [wall_zero,wall_zero] at e
  exact e.uniq ((HasDifZ.const (pairW f b)).congr
    (.of_forall fun t => ((w.path t).pair p q).symm))

abbrev Test (R r) (g h) := Stroke R r (w.act g) 0 h

theorem test_of (p : Layer R r g)
    (d : ∀ᶠ a in atTop, ∀ θ x, x ∈ aisle a R r →
      HasDifZ (fun s => w.act g s θ x) 0 1 (h θ x)) :
    w.Test R r g h := by
  constructor
  filter_upwards [p.pages,d] with a q e
  exact ⟨w.patch_act q,e,.of_forall (fun t =>
    ⟨((w.path t).page q).toPerT,((w.path t).page q).symm⟩)⟩

theorem test (p : Layer R r g) : w.Test R r g (w.gust g) :=
  w.test_of p (p.pages.mono fun _ q θ x hx =>
    (((w.patch_act q).left (a := (θ,x)) (s := {0}) (fun _ e => ⟨e,trivial,hx⟩)).holAt rfl).hasDifZ _)

theorem test_bend {j k} (p : w.Test R r g j) (q : w.Test R r h k) (t) :
    w.Test R r (bend g h t) (bend j k t) := by
  have a := p.base
  have b := q.base
  rw [act_zero] at a b
  refine w.test_of (a.bent b t) ?_
  filter_upwards [p.pages,q.pages] with _ a b θ x hx
  have d := (a.2.1 θ x hx).add ((b.2.1 θ x hx).const_smul t)
  simpa only [act,Rigid.bulk,bend,Pi.add_apply,Pi.smul_apply,frame_add,setFrame_smul] using d

variable {w}

theorem Test.rad (t : w.Test R 1 g h) (l : R ≤ u) (p : radial g u) : radialVar h u :=
  t.radial_family l (.of_forall fun _ => Rigid.rad _ p)

theorem Test.speed_fit (t : w.Test R 1 g h) (a : w.Aligns σ) (p : FitG σ R g) :
    FitH σ R h := by
  obtain ⟨u,m,b⟩ := p.radial
  exact Stroke.fit t (.of_forall fun _ => Rigid.fit _ (a _) p) m
    (.of_forall fun _ => Rigid.rad _ b)

theorem Test.drives [LinearTheory] (t : w.Test R 1 g h) (a : w.Aligns σ) (p : FitG σ R g) :
    dDrive σ h = w.drift (drive σ g) := by
  funext θ x
  apply (t.drive_rate p.radii.2.le σ θ x).uniq
  exact (w.speed (drive_signal p).toSmoothW θ x).congr
    (.of_forall fun s => congrFun (congrFun ((w.path s).driven (a _) p).symm θ) x)

theorem Test.d_drives (t : w.Test R 1 g h) (a : w.Aligns σ) (p : FitH σ R g) :
    dDrive σ h = w.drift (dDrive σ g) := by
  funext θ x
  apply (t.inert_rate p.radii.2.le σ 0 θ x).uniq
  refine (w.speed (dDrive_signal p).toSmoothW θ x).congr (.of_forall fun s => ?_)
  simp only [dDrive,wall,act,(w.path s).coefficient p.toSmoothT p.radii.2.le,
    (w.path s).surf_inert (a _)]

theorem Test.moment (t : w.Test R 1 g h) (a : w.Aligns σ) (p : FitG σ R g) :
    dmom σ g h = w.drift (mom σ g) := by
  funext θ x
  have d := t.mom_rate (show FitG σ R (w.act g 0) from act_zero w ▸ p) θ x
  rw [act_zero] at d
  exact d.uniq ((w.speed (mom_signal p).toSmoothW θ x).congr
    (.of_forall fun s => congrFun (congrFun ((w.path s).moment (a _) p).symm θ) x))

theorem Test.hushed (t : w.Test R 1 g h) (a : w.Aligns σ) (p : Calm σ R g) :
    CleanVar σ.ν g h ∧ ∀ θ x, x ∈ shell R 1 → linRes σ.ν g h θ x = 0 := by
  have b : ∀ s, Calm σ R (w.act g s) := fun _ => p.move (a _)
  refine ⟨?_,fun θ x hx => ?_⟩
  · simpa using t.clean_var (b 0).toFitG σ.ν (.of_forall fun s => (b s).clean)
  · have d := t.res_rate (b 0).toFitG.anchor σ.ν θ hx
    rw [act_zero] at d
    exact d.uniq ((HasDifZ.const 0).congr (.of_forall fun s => ((b s).null_res θ _ hx).symm))

end Wind

end

/-! ## Infinitesimal rigid motions -/

open Filter ZoomCalc Ext
open scoped Matrix ZFast

variable [Environment]
variable [Request] [Design] [Block] [Loom]

open Matrix Brush
variable {R r : K} {g h : LabTen} {σ : Speed} {ν : Phase} {x : KV 4} {f : WallTen}
variable [WAction.Theory]

namespace Wind
variable (w : Wind)

def Helix (ν : Phase) := ∀ s, (w.path s).d = (w.path s).s • ν

def axis (x) := difZ (fun s => (w.path s).base x) 0 1

def axle := difZ (fun s => (w.path s).L) 0 1

theorem base0 (x) : (w.path 0).base x = x := by
  simp [w.zero,Rigid.affine,Rigid.L,Rigid.id,Collar.border_one]

theorem L0 : (w.path 0).L = 1 := by
  simp [w.zero,Rigid.L,Rigid.id,Collar.border_one]

theorem base_hol (x) : HolAt (fun s => (w.path s).base x) 0 := by
  apply PatchZ.holAt (s := {0}) _ rfl
  zpatch [w.pO,w.ps] unfolding [Rigid.base]

theorem dBase (x) : HasDifZ (fun s => (w.path s).base x) 0 1 (w.axis x) :=
  (w.base_hol x).hasDifZ _

theorem dL : HasDifZ (fun s => (w.path s).L) 0 1 w.axle := by
  apply HolAt.hasDifZ
  apply PatchZ.holAt (s := {0}) _ rfl
  zpatch [w.pO] unfolding [Rigid.L]

theorem affine (x) : w.axis x = w.axle *ᵥ x + w.axis 0 := by
  apply (w.dBase x).uniq
  have d := (w.dL.mulVecZ (.const x)).add (w.dBase 0)
  rw [mulVec_zero,add_zero] at d
  exact d.congr (.of_forall fun _ => by simp [Rigid.affine])

theorem jac_axis (x) : Cal.Jac w.axis x = w.axle := by
  rw [funext w.affine,Rigid.jac_affine]

theorem patch_axis : PatchZ w.axis Set.univ := by
  rw [funext w.affine]
  zpatch

theorem nice_axis (x) : Cal.niceV w.axis x :=
  Cal.niceV_zoom.mpr (w.patch_axis.holAt trivial)

theorem shift_axis (x t) : w.axis (x + ktx t 0) = w.axis x :=
  (w.dBase _).uniq (by
    have d := (w.dBase x).add (.const (ktx t 0))
    simpa only [Rigid.move,add_zero] using! d)

theorem tangent (x) : FG.dr x ⬝ᵥ w.axis x = 0 := by
  have d : HasDifZ (fun s => space ((w.path s).base x)) 0 1 (space (w.axis x)) :=
    hasDifZ_pi_iff.mpr fun i => (w.dBase x).apply i.succ
  have e := d.dotZ d
  rw [base0,dotProduct_comm (space (w.axis x))] at e
  have z := e.uniq ((HasDifZ.const (krad (space x) ^ 2)).congr
    (.of_forall fun _ => by simp only [← krad_sq,Rigid.radius]))
  have z' : Collar.tail x ⬝ᵥ Collar.tail (w.axis x) = 0 :=
    show space x ⬝ᵥ space (w.axis x) = 0 by linarith
  have sp : w.axis x = Collar.put (w.axis x 0) (Collar.tail (w.axis x)) := by
    ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  rw [sp,FG.dr,Collar.dot_put,Collar.unit,zero_mul,smul_dotProduct,z',smul_zero,add_zero]

open Ext.EE.Spot (lieCov)

theorem lie_tug {F : FG.Disk K K} (p : Cal.niceM F x) :
    HasDifZ (fun s => (w.path s).tug F x) 0 1 (lieCov w.axis F x) := by
  let b := fun s => (w.path s).base x
  have bx : b 0 = x := w.base0 _
  have nb : Cal.niceAtV b 0 := Cal.niceAtV_zoom.mpr (w.base_hol x)
  let C := of fun i j => ∑ k, w.axis x k * Cal.D k (fun y => F y i j) x
  have d (k) : Cal.dot (fun s => b s k) 0 = w.axis x k :=
    (rate_scalar (nb k)).uniq ((w.dBase x).apply _)
  have v : HasDifZ (fun s => F (b s)) 0 1 C := by
    refine hasDifZ_matrix_iffZ.mpr fun i j => ?_
    have h : Cal.nice (fun y => F y i j) (b 0) := by rw [bx]; exact p i j
    have a := rate_scalar (h.compAt nb)
    rw [Cal.dot_compV h nb] at a
    simpa only [d,bx] using! a
  have u := (w.dL.transposeZ.matMulZ v).matMulZ w.dL
  rw [bx,w.L0,transpose_one,one_mul,mul_one,one_mul] at u
  convert! u using 1
  rw [← w.jac_axis x]
  ext i j
  simp only [lieCov,EE.lieCov,of_apply,Matrix.add_apply,mul_apply,C,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => congrArg₂ (· + ·) (add_comm ..) (mul_comm ..)

variable {w}

theorem helix_phys (e : w.Helix ν) (s θ x) :
    stamp ν (phys (w.act g s)) θ x =
      (w.path s).tug (stamp ν (phys g) θ) x := by
  rw [stamp_phys,act,Rigid.stamp_bulk,e s,add_sub_cancel_right,
    stamp_phys,Rigid.tug,WAction.phys,WAction.phys]
  rw [Rigid.tug,setFrame_smul,Rigid.z]

theorem Test.helix (t : w.Test R r g h) (p : Anchor R r g) (e : w.Helix ν)
    (θ) (hx : x ∈ shell R r) (z : kZ x ≠ 0) :
    stamp ν (phys h) θ x = lieCov w.axis (stamp ν (phys g) θ) x := by
  refine HasDifZ.uniq (f := fun s => stamp ν (phys (w.act g s)) θ x) (x := 0) (v := 1) ?_ ?_
  · exact (Stroke.speed t _ hx).const_smul _
  · simp only [helix_phys e]
    exact w.lie_tug (p.region_metric ν θ hx z).nice

/-! ## Time and phase -/

def phase (b : Phase) : Wind where
  path s := { Rigid.id with d := s • b }
  zero := by rw [zero_smul]; rfl
  pd := by change PatchZ (fun s : K => s • b) _; zpatch
  ps := .const _
  pO := .const _

def clock (ν : Phase) : Wind where
  path s := { Rigid.id with d := s • ν, s := s }
  zero := by rw [zero_smul]; rfl
  pd := (phase ν).pd
  ps := by change PatchZ (fun s : K => s) _; zpatch
  pO := .const _

theorem phase_aligns (b σ) : (phase b).Aligns σ :=
  fun _ _ => by simp [phase,Rigid.id]
theorem clock_aligns (ν σ) : (clock ν).Aligns σ :=
  fun _ _ => by simp [clock,Rigid.id]
theorem clock_helix (ν) : (clock ν).Helix ν := fun _ => rfl

theorem phase_act (b g) : (phase b).act g = roam b g := by
  funext s θ x
  simp [act,phase,roam,Rigid.bulk,Rigid.affine,Rigid.L,Rigid.id,
    Collar.border_one,setFrame_one]

theorem phase_test (b) (p : Layer R r g) : (phase b).Test R r g (dPhase b g) := by
  rw [Test,phase_act]
  exact p.roaming b

theorem drift_diagonal {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {F : K × K → A} (p : HolAt F (0,0))
    {a b} (x : HasDifZ (fun s => F (s,0)) 0 1 a) (y : HasDifZ (fun s => F (0,s)) 0 1 b) :
    HasDifZ (fun s => F (s,s)) 0 1 (a+b) := by
  have d := HasDifZ.id (x := (0:K)) (v := 1)
  rw [x.uniq ((d.pair (.const 0)).comp p),
      y.uniq (((HasDifZ.const 0).pair d).comp p),← p.difZ_dir_add]
  simpa using (d.pair d).comp p

theorem wall_shift (a : Rigid) (e : a.O = 1) (f θ x) :
    a.surf f θ x = f (θ+a.d) (x.1+a.s,x.2) := by
  have eq : a.sphere x.2 = x.2 := Subtype.ext (by change a.O *ᵥ _ = _; rw [e,one_mulVec])
  rw [Rigid.surf,eq,e,setFrame_one]

theorem phase_drift (b) : (phase b).drift f = dPhase b f := by
  funext θ x
  simp only [drift,wall,wall_shift ((phase b).path _) rfl]
  simp only [phase,Rigid.id,add_zero,Prod.mk.eta]
  exact difZ_line (f := fun θ => f θ x)

theorem clock_drift (ν) (p : SmoothW f) :
    (clock ν).drift f = wTime f + dPhase ν f := by
  funext θ x
  simp only [drift,wall,wall_shift ((clock ν).path _) rfl,Pi.add_apply]
  refine (drift_diagonal (F := fun u => f (θ+u.2 • ν) (x.1+u.1,x.2)) ?_ ?_ ?_).difZ
  · apply PatchZ.holAt (s := Set.univ) _ trivial
    zpatch [p.patchZ]
  · simp only [zero_smul,add_zero]
    have n : PatchZ (fun s => f θ (s,x.2)) Set.univ := by zpatch [p.patchZ]
    simpa only [smul_eq_mul,mul_one] using!
      (hasDifZ_line_iff.mpr ((n.holAt (x := x.1) trivial).hasDifZ 1))
  · simp only [add_zero]
    exact difPhase (p.patchZ.left (a := x) (fun _ _ => trivial)) θ ν

/-! ## Rotation via Cayley -/

namespace Rotation
variable (b : KV 3)

theorem skew_mv (v) : skewAxle b *ᵥ v = cross3 b v := by
  funext i
  fin_cases i <;> simp [mulVec,dotProduct,skewAxle,Fin.sum_univ_succ,cross3] <;> ring

theorem skew_tr : (skewAxle b)ᵀ = -skewAxle b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewAxle,cross3]

theorem skew_comm (Ω) (e : cross3 b Ω = 0) :
    skewAxle b * skewAxle Ω = skewAxle Ω * skewAxle b := by
  refine mulVec_injective (funext fun v => ?_)
  simp only [← mulVec_mulVec,skew_mv,kcross3_cross3,dotProduct_comm b Ω]
  have h := kcross3_cross3' b Ω v
  rw [e,zero_kcross3] at h
  rw [sub_eq_zero.mp h.symm]

def hub (s : K) := 1 - (s * (2:K)⁻¹) • skewAxle b

def wheel (s) := (2:K) • (hub b s)⁻¹ - 1

theorem hub_tr (s) : (hub b s)ᵀ = (2:K) • (1:KMat 3 3) - hub b s := by
  simp only [hub,transpose_sub,transpose_one,transpose_smul,skew_tr,two_smul,smul_neg]
  abel

theorem unit (s) : (hub b s).det ≠ 0 := by
  intro e
  obtain ⟨v,n,h⟩ := exists_mulVec_eq_zero_iff.mpr e
  have d := dotProduct_mulVec v ((hub b s)ᵀ) v
  rw [vecMul_transpose,h,hub_tr,sub_mulVec,h,sub_zero,smul_mulVec,one_mulVec,
    dotProduct_smul,zero_dotProduct] at d
  have z := (smul_eq_zero.mp d).resolve_left two_ne_zero
  rw [← krad_sq] at z
  exact (pow_ne_zero 2 (KSph.krad_ne n)) z

theorem action (s) : wheel b s * hub b s = (hub b s)ᵀ := by
  rw [wheel,sub_mul,smul_mul_assoc,nonsing_inv_mul _ (unit b s).isUnit,one_mul,hub_tr]

theorem back (s) : (wheel b s)ᵀ * (hub b s)ᵀ = hub b s := by
  have h : hub b s * wheel b s = (hub b s)ᵀ := by
    rw [wheel,mul_sub,mul_smul_comm,mul_nonsing_inv _ (unit b s).isUnit,mul_one,hub_tr]
  rw [← transpose_mul,h,transpose_transpose]

theorem cancel (s) {A B} (h : A * hub b s = B * hub b s) : A = B :=
  ((isUnit_iff_isUnit_det _).mpr (unit b s).isUnit).mul_right_cancel h

theorem orth (s) : Oth (wheel b s) := by
  apply cancel b s
  rw [mul_assoc,action,back,one_mul]

theorem comm {Ω} (e : cross3 b Ω = 0) (s) :
    skewAxle Ω * wheel b s = wheel b s * skewAxle Ω := by
  have h : skewAxle Ω * hub b s = hub b s * skewAxle Ω := by
    rw [hub,mul_sub,mul_one,mul_smul_comm,sub_mul,one_mul,smul_mul_assoc,skew_comm b Ω e]
  apply cancel b s
  rw [mul_assoc,mul_assoc (wheel b s),h,←mul_assoc (wheel b s),action,hub_tr,
    mul_sub,sub_mul,h,mul_smul_comm,mul_one,smul_mul_assoc,one_mul]

@[simp] theorem hub_zero : hub b 0 = 1 := by simp [hub]
@[simp] theorem wheel_zero : wheel b 0 = 1 := by simp [wheel,two_smul]

theorem rate : HasDifZ (wheel b) 0 1 (skewAxle b) := by
  have h : HasDifZ (hub b) 0 1 (- ((2:K)⁻¹ • skewAxle b)) := by
    simpa using! (HasDifZ.const (1:KMat 3 3)).sub
      (((HasDifZ.id (x := (0:K)) (v := 1)).mul (.const (2:K)⁻¹)).smul (.const (skewAxle b)))
  have d := ((h.matrix_invZ (unit b 0)).const_smul 2).sub (.const 1)
  simpa [smul_smul] using! d

theorem speed (v) : HasDifZ (fun s => wheel b s *ᵥ v) 0 1 (cross3 b v) := by
  simpa [skew_mv] using! (rate b).mulVecZ (.const v)

end Rotation

open Rotation

def spin (b : KV 3) : Wind where
  path s := { Rigid.id with O := wheel b s, o := orth b s }
  zero := by simp [Rigid.id]
  pd := .const _
  ps := .const _
  pO := by
    change PatchZ (wheel b) _
    zpatch unfolding [wheel,hub]
    exact fun _ _ => unit b _

theorem spin_aligns {b} (e : cross3 b σ.Ω = 0) : (spin b).Aligns σ := by
  intro s v
  change cross3 _ (wheel b s *ᵥ v) = wheel b s *ᵥ _
  rw [← skew_mv,← skew_mv,mulVec_mulVec,mulVec_mulVec,comm b e]

theorem spin_helix (b ν) : (spin b).Helix ν := fun _ => (zero_smul _ _).symm

theorem spin_axis (b) :
    (spin b).axis = fun x => ktx 0 (cross3 b (space x)) := by
  funext x
  apply ((spin b).dBase x).uniq
  refine hasDifZ_pi_iff.mpr (Fin.cases ?_ (fun i => ?_))
  · exact .const (x 0 + 0)
  · exact (Rotation.speed b _).apply i

theorem spin_drift (b) (p : SmoothW f) : (spin b).drift f = wAxle b f := by
  funext θ x
  obtain ⟨t,v⟩ := x
  let F := fun y => f θ (t,KSph.toSph y)
  let c := difZ F v.1 (cross3 b v.1)
  have h : HolAt F (wheel b 0 *ᵥ v.1) := by
    rw [wheel_zero,one_mulVec]
    exact hol_sphere p θ (t,v)
  have d := (Rotation.speed b v.1).comp h
  rw [wheel_zero,one_mulVec] at d
  have u := ((rate b).transposeZ.matMulZ d).matMulZ (rate b)
  have e : F (wheel b 0 *ᵥ v.1) = f θ (t,v) := by
    rw [wheel_zero,one_mulVec]; simp [F,KSph.toSph_val_self]
  rw [e,wheel_zero,transpose_one,one_mul,mul_one,one_mul] at u
  simp only [drift,wall,Rigid.surf,sphere,spin,Rigid.id,add_zero,setFrame]
  rw [u.difZ]
  change (skewAxle b)ᵀ * _ + c + _ = c + (_ + _)
  abel

theorem spin_test (b) (p : Layer R r g) : (spin b).Test R r g (axial b g) := by
  apply test_of _ p
  filter_upwards [p.pages] with _ q θ x hx
  have n : Cal.niceM (g θ) x :=
    Cal.niceM_zoom.mpr ((q.patch.right (fun _ h => ⟨trivial,h⟩)).holAt hx)
  have d := (spin b).lie_tug n
  rw [spin_axis] at d
  simpa only [Rigid.tug,act,Rigid.bulk,spin,Rigid.id,add_zero] using! d

theorem spin_radial (b) (p : Layer R r g) (θ t)
    {s} (hs : s ∈ Set.Icc R r)
    (e : ∀ x, krad x = s → FG.Radial (g θ) (ktx t x)) :
    ∀ x, krad x = s → FG.RadialVar (axial b g θ) (ktx t x) := by
  intro x hx
  have h : ktx t x ∈ shell R r := by simpa [shell,hx] using hs
  apply (spin_test b p).radial_var h
  refine .of_forall fun s => ((spin b).path s).radial_at ?_
  simp [spin,Rigid.base,Rigid.id]
  exact e _ (((orth b s).kr x).trans hx)

end Wind

theorem axial_laws {b} (p : FitG σ 0 g)
    (e : ∀ θ x, x ∈ shell 0 1 → res σ.ν g θ x = 0)
    (h : cross3 b σ.Ω = 0) :
    FitH σ 0 (axial b g) ∧ CleanVar σ.ν g (axial b g) ∧
    (∀ θ x, x ∈ shell 0 1 → linRes σ.ν g (axial b g) θ x = 0) ∧
    dmom σ g (axial b g) = wAxle b (mom σ g) ∧
    ∀ θ t, ∀ r ∈ Set.Icc (0 : K) 1,
      (∀ x, krad x = r → FG.Radial (g θ) (ktx t x)) →
      ∀ x, krad x = r → FG.RadialVar (axial b g θ) (ktx t x) := by
  have q := p.anchor.toLayer
  have t := Wind.spin_test b q
  have a := Wind.spin_aligns h
  obtain ⟨c,d⟩ := t.hushed a (calm p e)
  exact ⟨t.speed_fit a p,c,d,(t.moment a p).trans
    (Wind.spin_drift b (mom_signal p).toSmoothW),fun θ s _ l => Wind.spin_radial b q θ s l⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.Weigh
