module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Face
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KCanvas.WaveTraceTransit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Trim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The undisturbed filling in exponential coordinates

The compact canvas metric through the wall. This will give a sheet
for all our body comparisons near the axis and a global filling,
on composition with frame changes. We record the pointwise Einstein
equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal sequence of lemmas sharing theory assumptions.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped RealArith
open ZoomCalc AxK Ext Wave Wave.Lab Echo
open scoped Matrix
open KCanvas

/-! ## Disk geometry -/

section
variable [Zoom] [AxK.Theory] {p : ℝ} {x y : KV 4}

abbrev hall (p : ℝ) := KCanvas.band p

lemma event {x y : KV 4} (t : x 0 = y 0) (s : ksp x = ksp y) : x = y :=
  (ktx_ksp x).symm.trans (by rw [t,s,ktx_ksp])

lemma high_rad : High p (srad x) ↔ High p (ksp x) :=
  exists_congr fun _ => and_congr_right' price_srad_iff

lemma rad_smul (a : K) (x : KV 4) : srad (a • x) = |a| * srad x := by
  rw [srad_krad, srad_krad x, ksp_smul, krad_smul]

lemma rad_zero : srad x = 0 ↔ ksp x = 0 := by rw [srad_krad,krad_eq_zero]

lemma rad_dir (x : KV 4) : srad x • sdir x = ksp x := by
  by_cases h : srad x = 0
  · rw [h, zero_smul, rad_zero.mp h]
  · exact smul_inv_smul₀ h _

lemma hall_same (hx : x ∈ hall p) (h : srad y = srad x) : y ∈ hall p := by
  change srad y ≤ _ ∨ _
  rw [h]
  exact hx

lemma quarter : ExactPrice 0 (K.pi / 2) := by zprice []

lemma hall_of_high (h : High 0 (srad x)) : x ∈ hall p :=
  .inl ((le_abs_self _).trans ((abs_of_pos (half_pos K.pi_pos)) ▸ (h.abs_lt quarter.low).le))

lemma center_hall (h : srad x = 0) : x ∈ hall p := hall_of_high (by rw [h]; exact .zero)

lemma tube : x ∈ kTube ↔ srad x ≤ 1 := by
  rw [← sq_le_sq₀ (srad_nonneg x) zero_le_one, one_pow, srad_krad, krad_sq]; rfl

lemma tube_thick : srad x ≤ 1 ∨ High p (srad x - 1) → x ∈ kThick p kTube := by
  rintro (hx|hx)
  · exact subset_kThick (tube.mpr hx)
  let n := KSph.toSph (ksp x)
  refine ⟨ktx (x 0) n.val, ?_, ?_⟩
  · change ksp _ ⬝ᵥ ksp _ ≤ 1
    rw [ksp_ktx, n.property]
  · change High p (x - ktx _ _)
    rw [← ktx_ksp (x - _), Pi.sub_apply, ktx_zero, sub_self, ksp_sub,ksp_ktx]
    apply High.zero.ktx
    have h := hx.smul_price (KSph.price_iff.mp (KSph.price_zero n))
    rw [add_zero, sub_smul, one_smul, srad_krad] at h
    exact KSph.krad_smul_toSph (ksp x) ▸ h

lemma tube_hall (hp : 0 ≤ p) (hx : x ∈ hall p) : toDisk x ∈ kThick p kTube :=
  tube_thick (through hp hx)

lemma tube_high (h : High 0 (srad x)) : x ∈ kTube :=
  tube.mpr ((le_abs_self _).trans ((abs_of_pos (zero_lt_one' K)) ▸ (h.abs_lt ExactPrice.one.low).le))

lemma space_hall (hx : x ∈ hall 0) : Price 0 (ksp x) := by
  apply price_srad_iff.mp
  rcases hx with h | h
  · exact quarter.price.of_le (srad_nonneg _) h
  exact recover h.price quarter.price

lemma space_thick (hx : x ∈ kThick 0 kTube) : Price 0 (ksp x) :=
  let ⟨y,h,h'⟩ := hx
  recover (y := ksp y) (by rw [← ksp_sub]; exact (High.price h').ksp) (Trim.space_tube h)

def diskR (r : K) := K.sin (r/2) / K.cos (r/2)

variable [Transit]

lemma disk_rad (h : x ∈ hall 0) : srad (toDisk x) = diskR (srad x) := by
  rw [diskR, ← Transit.radius h, mul_div_cancel_left₀ _ two_ne_zero, K.tan_arctan]

lemma disk_space (h : x ∈ hall 0) :
    ksp (toDisk x) = (diskR (srad x) / srad x) • ksp x := by
  rw [← rad_dir (toDisk x), Transit.direction h, disk_rad h, sdir, smul_smul, div_eq_mul_inv]

lemma disk_center (h : srad x = 0) : toDisk x = x := by
  refine event (by rfl) ?_
  rw [disk_space (center_hall h), rad_zero.mp h, smul_zero]

lemma disk_parity (h : x ∈ hall 0) : toDisk (parity x) = parity (toDisk x) := by
  refine event (by rfl) ?_
  rw [disk_space (hall_same h (srad_parity x)), srad_parity, parity, parity,
    ksp_ktx, ksp_ktx, smul_neg, disk_space h]

lemma disk_shift (h : x ∈ hall 0) (b : K) : toDisk (shiftT b x) = shiftT b (toDisk x) := by
  refine event (by rfl) ?_
  rw [disk_space (hall_same h (srad_shiftT b x)), srad_shiftT, shiftT, shiftT,
    ksp_ktx, ksp_ktx, disk_space h]

def line (t : K) : KV 4 := ktx t 0

lemma rad_line (t : K) : srad (line t) = 0 := rad_zero.mpr (ksp_ktx t _)

lemma line_disc (hx : High p (srad x)) : x ∈ disc p (line (x 0)) := by
  change High p (x - _)
  rw [← ktx_ksp (x - _), Pi.sub_apply, line, ktx_zero, sub_self, ksp_sub,ksp_ktx,sub_zero]
  exact High.zero.ktx (high_rad.mp hx)

lemma disk_high (hp : 0 ≤ p) (hx : High p (srad x)) : High p (srad (toDisk x)) := by
  have h := Transit.maps_disc hp (center_hall (rad_line _)) (line_disc hx)
  rw [disk_center (rad_line _)] at h
  have h' := High.ksp h
  rwa [ksp_sub,line,ksp_ktx,sub_zero, ←high_rad] at h'

lemma disk_interior (h : srad x < K.pi / 2) : toDisk x ∈ kTube ∧ factor x ≠ 0 := by
  have hx : x ∈ hall 0 := .inl h.le
  have r : 0 ≤ factor x := by
    rw [factor, srad_eq]
    rw [srad_eq] at h
    have r := (Reads.rep (ksp x)).krad
    refine r.cos.nonneg ?_
    exact (r.ev_lt ((Reads.real Real.pi).div (.ofNat 2) two_ne_zero) h).mono fun h =>
      (Real.cos_pos_of_mem_Ioo
        ⟨lt_of_lt_of_le (neg_neg_of_pos (half_pos Real.pi_pos)) (rad_nonneg _), h⟩).le
  refine ⟨tube.mpr (by nlinarith only [r, disk_eqn hx]), ?_⟩
  rw [factor]
  intro hz
  have ha := K.arctan_tan ((abs_of_nonneg (srad_nonneg x)).trans_lt h)
  rw [hz,div_zero,K.arctan_zero] at ha
  rw [←ha,K.cos_zero] at hz
  exact one_ne_zero hz

lemma disk_at (h : x ∈ hall 0) : HolAt toDisk x :=
  ⟨_, Transit.regular_toDisk.hol _ h⟩

lemma factor_high (h : High 0 (srad x)) : ExactPrice 0 (factor x) := by
  obtain ⟨_, hp, hp'⟩ := h
  exact exact_one ((cos_price hp').high (by rarith [hp]))

end

/-! ## Local changes of coordinates -/

section
open Ext.EE.Spot Cal Filter
variable [Zoom] [ArcTheory] [Cal.ZoomTheory] [AxK.Theory]

/-- Pointwise vacuum. -/
structure Air (Λ : K) (g : KV 4 → KMat 4 4) (x : KV 4) : Prop where
  metric : IsMetricAt g x
  eqn : einstein Λ g x = 0

variable {f h : KV 4 → KV 4} {g : KV 4 → KMat 4 4} {Λ : K} {x : KV 4}

lemma Air.congr {g' : KV 4 → KMat 4 4} (ha : Air Λ g x) (e : g =ᶠ[hood x] g') :
    Air Λ g' x where
  metric := ha.metric.congr e
  eqn := by
    rw [← ha.eqn, einstein, einstein, hood_self e, dm_congr ha.metric.nice e,
      ddm_congr ha.metric.nice e]

lemma Air.ricci (ha : Air Λ g x) : ricci g x = Λ • g x :=
  (ha.metric.isMetric.einstein_zero_iff (Fintype.card_fin _) Λ _ _).mp ha.eqn

lemma ee_pull (f : KV 4 → KV 4) (g) : pullback f g = EE.Spot.pull f g := by
  funext
  rw [EE.Spot.pull, jac_self]
  rfl

lemma Air.pull [EE.Theory] (ha : Air Λ g (f x)) (hf : HolAt f x)
    (det : (Jac f x).det ≠ 0) : Air Λ (pullback f g) x := by
  have hf' : IsChartAt f x := ⟨niceV_zoom.mpr hf, det⟩
  rw [ee_pull]
  refine ⟨ha.metric.pull hf', ?_⟩
  rw [hf'.einstein_pull ha.metric, EE.Spot.pull, ha.eqn, EE.pull, mul_zero, zero_mul]

lemma dye_pull (f : KV 4 → KV 4) (g x) :
    pullback f g x = dye (Jac f x) (g (f x)) := rfl

lemma pull_pull (g) (hh : HolAt h (f x)) (hf : HolAt f x) :
    pullback f (pullback h g) x = pullback (fun y => h (f y)) g x := by
  rw [dye_pull,dye_pull,dye_dye,dye_pull,jac_comp hh hf]

lemma matrix_eq (hf : HolAt f x) (he : f =ᶠ[hood x] h) : Jac f x = Jac h x := by
  ext i j
  exact D_congr (niceV_zoom.mpr hf i)
    (he.mono fun y e => congrFun e i) j

lemma pull_eq (g) (hf : HolAt f x) (he : f =ᶠ[hood x] h) :
    pullback f g x = pullback h g x := by
  rw [dye_pull,dye_pull,matrix_eq hf he,hood_self he]

lemma pull_parity (hf : HolAt f x) (hp : HolAt f (parity x))
    (he : (fun y => f (parity y)) =ᶠ[hood x] (fun y => parity (f y)))
    (hg : g (parity (f x)) = dye parityM (g (f x))) :
    pullback f g (parity x) = dye parityM (pullback f g x) := by
  have pp (y) : HolAt parity y := ⟨0, hol_parity.mono (Set.subset_univ _)⟩
  have e : pullback parity (pullback f g) x = pullback f (pullback parity g) x := by
    rw [pull_pull _ hp (pp _), pull_eq _ (hp.comp (pp _)) he, pull_pull _ (pp _) hf]
  rw [dye_pull parity (pullback f g), dye_pull f (pullback parity g), dye_pull parity g,
    jac_parity, jac_parity, hg, dye_twice] at e
  rw [dye_pull f g x, ←e, dye_twice]

lemma pull_time {t : K} (hf : HolAt f x)
    (he : h =ᶠ[hood x] (fun y => shiftT t (f y)))
    (hg : g (shiftT t (f x)) = g (f x)) :
    pullback h g x = pullback f g x := by
  have hp : HolAt (shiftT t) (f x) := ⟨0, fun _ a _ => arc_shift (.const _) a⟩
  rw [← pull_eq _ (hp.comp hf) he.symm, dye_pull, dye_pull, jac_comp hp hf,
    jac_shiftT, one_mul, hg]

lemma pull_shift (t : K) (hf : HolAt f (shiftT t x)) (g) :
    pullback f g (shiftT t x) = pullback (fun y => f (shiftT t y)) g x := by
  have hp : HolAt (shiftT t) x := ⟨0, fun _ a _ => arc_shift (.const _) a⟩
  rw [dye_pull,dye_pull,jac_comp hf hp,jac_shiftT,mul_one]

variable [TransferTheory] [FilterTheory] {p q : ℝ} {U V : Set (KV 4)}

lemma regular_jac (hf : RegularZ p f U) : RegularZ p (Jac f) U where
  lifts := jac_lifts hf.lifts fun _ hx =>
    ⟨by
      obtain ⟨z,hz,hz'⟩ := hx
      exact fun _ hy => ⟨z,hz,High.sub_trans hy hz'⟩, hf.thick.hol _ hx⟩
  hol _ hx := jac_hol (hf.hol _ hx) ⟨p, fun _ h _ hh => High.sub_trans hh h⟩

lemma regular_pull (hg : RegularZ q g V) (hf : RegularZ p f U)
    (m : Set.MapsTo f U V)
    (w : ∀ y ∈ U, Set.MapsTo f (disc p y) (disc q (f y))) :
    RegularZ p (pullback f g) U :=
  have a := regular_jac hf
  have b := hg.comp hf m w
  ⟨dye_lifts a.lifts b.lifts, fun _ hy => dye_hol (a.hol _ hy) (b.hol _ hy)⟩

end

section
open Ext.EE.Spot Cal
variable [Zoom] [Cal.ZoomTheory] [WAction.Theory] [Collar.Theory]

lemma air_res {g : KV 4 → KMat 4 4} {x : KV 4}
    (hg : IsMetricAt g x) (hz : kZ x ≠ 0) (he : FG.res (vol g) g x = 0) :
    Air (-3) (WAction.phys kZ g) x := by
  change Collar.z x ≠ 0 at hz
  have e : WAction.S Collar.z (vol g) g x = 0 := by
    ext i j
    have h := Matrix.ext_iff.mpr he i j
    rw [FG.res, FG.stripM, Matrix.of_apply, FG.strip, ite_eq_right hz, Matrix.zero_apply] at h
    exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero (pow_ne_zero _ hz))
  have i := WAction.Theory.interior (Fintype.card_fin _) (Collar.nice_z _) hg hz
  have v : WAction.physVol Collar.z (vol g) x ≠ 0 :=
    mul_ne_zero (inv_ne_zero (pow_ne_zero _ hz)) hg.vol_ne
  rw [i.phys_S] at e
  have h := (smul_eq_zero.mp e).resolve_left (pow_ne_zero _ hz)
  exact ⟨i.phys_metric, (i.phys_metric.isMetric.density_zero_iff _ (isUnit_iff_ne_zero.mpr v)
    _ _).mp h⟩

end

namespace Shuttle

variable [Request] [Design] [Block] [Loom] [Tidy]
variable (R : Shuttle)

/-- Compact stamped fill. -/
def velvet := Lab.stamp R.σ.ν R.g₀ 0

def canvas := pullback toDisk R.velvet

variable [ArcTheory] [ElemTheory] [AxK.Theory] [AFTheory]
variable [BellTheory] [TidyTheory] [Tip.TiltTheory]
variable [GenericTheory] [Cal.ZoomTheory]
variable [TransferTheory] [FilterTheory]
variable [SS.ToolsTheory]
variable [Kin.BridgeTheory]
variable [KmanTheory] [PaletteTheory] [Transit]
variable [SecNorm] [SolverOps] [SolverTheory]

lemma echoRun : R.P.Run R.k R.σ :=
  ⟨R.valid, R.speed.mono (by price [R.base.ceiling])⟩

lemma reg₀ : RegularZ (2*R.k) (Function.uncurry R.g₀) (Set.univ ×ˢ kTube) :=
  (R.fill.metric.bulk.regularZ.add R.echoRun.solver.bg_bulk.regularZ).congr
    (fun _ _ => sub_add_cancel _ _)

lemma stamp_regular (g : LabTen)
    (hg : RegularZ (2*R.k) (Function.uncurry g) (Set.univ ×ˢ kTube)) :
    RegularZ (2*R.k) (Lab.stamp R.σ.ν g 0) kTube := by
  apply hg.comp (_ : RegularZ (2*R.k) (fun x : KV 4 => (0 + x 0 • R.σ.ν, x)) kTube)
  · exact fun _ h => ⟨Set.mem_univ _, h⟩
  · intro x hx y hy
    refine mem_kBall_prod.mpr ⟨?_, hy⟩
    change High _ ((0 + _ • _) - (0 + _ • _))
    rw [zero_add, zero_add, ← sub_smul]
    have p : Price 0 R.σ.ν := (Speed.price_iff.mp (R.speed.mono (by fare))).2.2
    exact ((High.apply hy 0).smul_price p).mono (add_zero _).ge
  · exact RegularZ.pair
      ⟨(LiftsOn.const _).add ((LiftsOn.id.apply _).smul (.const _)),
        fun _ _ _ h _ i => (Arc.const 0).add ((h.apply 0).smul (.const (R.σ.ν i)))⟩ .id'

lemma velvet_reg : RegularZ (2*R.k) R.velvet kTube :=
  R.stamp_regular _ R.reg₀

variable {x : KV 4}

lemma velvet_hol (hx : x ∈ kThick (2*R.k) kTube) :
    Hol R.velvet (disc (2*R.k) x) := R.velvet_reg.thick.hol _ hx

lemma velvet_gap (hx : x ∈ kThick (2*R.k) kTube) :
    Price (49*lumen/100) (R.velvet x - kBg x) := by
  have h₁ := space_thick (kThick_anti (by fare) hx)
  refine Price.sub_trans ?_ ((Trim.bg_price R.speed (by fare) 0 h₁).mono (by fare))
  obtain ⟨z,hz,hzx⟩ := hx
  have m := (R.stamp_regular _ R.fill.metric.bulk.regularZ).hol z hz
  exact ((throughSet_tube (by fare)).through z hz).price_of m (fun _ hy =>
    (R.fill.metric.price _ _ hy.2).mono (by price [R.base.ceiling])) _ hzx

lemma velvet_symm (hx : x ∈ kThick (2*R.k) kTube) : (R.velvet x).IsSymm := by
  obtain ⟨z,hz,hzx⟩ := hx
  have m := R.velvet_reg.hol z hz
  have t : Hol (fun y => (R.velvet y)ᵀ) (disc (2*R.k) z) :=
    fun _ a h i j => m a h j i
  exact ((throughSet_tube (by fare)).through z hz).unique t m
    (fun _ hy => R.fill.metric.ready.symm _ _ (Trim.shell_full.symm ▸ hy.2)) hzx

lemma velvet_parity (hx : x ∈ kThick (2*R.k) kTube) :
    R.velvet (parity x) = dye parityM (R.velvet x) := by
  obtain ⟨z,hz,hzx⟩ := hx
  have m := R.velvet_reg.hol _ (show parity z ∈ kTube by rwa [tube,srad_parity,←tube])
  refine ((throughSet_tube (by fare)).through z hz).unique
    (m.comp (hol_parity.mono (Set.subset_univ _)) ?_)
    (dye_hol (.const _) (R.velvet_reg.hol z hz))
    (fun _ h => invt (fun _ _ e => R.fill.metric.ready.invt _ _ _ e) (Trim.shell_full.symm ▸ h.2)) hzx
  intro y hy
  change High _ (ktx _ _ - ktx _ _)
  rw [← ktx_sub, neg_sub_neg, ← ksp_sub]
  exact (High.apply hy 0).ktx (High.ksp (High.sub_symm hy))

private lemma velvet_crate (hx : x ∈ kThick (2*R.k) kTube) :
    Crate (R.velvet x) :=
  (Trim.Near.mk (space_thick (kThick_anti (by fare) hx))
    ((R.velvet_gap hx).high (by fare))).crate

lemma velvet_neutral (hx : High R.k (srad x)) (θ) : R.g₀ θ x = R.velvet x := by
  have e := R.fill.metric.bulk.neutral_core R.valid (R.valid.central (high_rad.mp hx))
  change ∀ i, _ - _ = _ - bgT _ _ _ at e
  exact sub_left_inj.mp ((e θ).trans (e _).symm)

private theorem int_parts {j : K} (hj : IntK j) :
    ∃ n, IntK n ∧ (j = n+n ∨ j = n+n+1) := by
  obtain ⟨n,hn,lo,hi⟩ := IntK.exists_floor (j/2)
  refine ⟨n,hn,?_⟩
  have h₁ : n+n ≤ j := by linarith only [lo]
  rcases h₁.eq_or_lt with e|e
  · exact .inl e.symm
  rcases ((hn.add hn).add_one_le hj e).eq_or_lt with b|b
  · exact .inr b.symm
  · have := ((hn.add hn).add .one).add_one_le hj b
    linarith only [this,hi]

lemma velvet_period (hx : High R.k (srad x)) {j} (hj : IntK j) :
    R.velvet (shiftT (K.pi*j) x) = R.velvet x := by
  have rad (s) : High R.k (srad (shiftT s x)) := by rwa [srad_shiftT]
  have mem {y} (h : High R.k (srad y)) : y ∈ shell 0 1 :=
    Trim.shell_full.symm ▸ tube_high (h.mono (by fare))
  obtain ⟨n, hn, e⟩ := int_parts hj
  have e₀ : R.g₀ 0 (shiftT (K.pi*(n+n)) x) = R.velvet x := by
    rw [show K.pi*(n+n) = 2*K.pi*n by ring, shiftT,
      R.fill.metric.ready.time _ _ _ (by rw [ktx_ksp]; exact mem hx) n hn, ktx_ksp,
      R.velvet_neutral hx]
  rcases e with rfl|rfl
  · rw [←R.velvet_neutral (rad _) 0, e₀]
  · rw [←R.velvet_neutral (rad _) (0+Phase.deck), shiftT, mul_add, mul_one, ←add_assoc,
      R.fill.metric.ready.deck _ _ _ (mem (rad _))]
    exact e₀

lemma canvas_reg : RegularZ (2*R.k) R.canvas (hall (2*R.k)) :=
  have h : (0:ℝ) ≤ 2*R.k := by fare
  regular_pull R.velvet_reg.thick
    ((Transit.regular_toDisk.weaken h).mono (band_anti h)) (fun _ => tube_hall h)
    (fun _ hx => Transit.maps_disc h (band_anti h hx))

lemma canvas_gap (hx : x ∈ hall (2*R.k)) :
    Price (49*lumen/100) (R.canvas x - emptyMetric x) := by
  rw [canvas, emptyMetric, dye_pull,dye_pull,←dye_sub]
  exact dye_price (Transit.price_jac (band_anti (by fare) hx))
    (R.velvet_gap (tube_hall (by fare) hx))

lemma canvas_cost (hx : x ∈ hall (2*R.k)) : Price 0 (R.canvas x) :=
  dye_price (Transit.price_jac (band_anti (by fare) hx))
    (R.velvet_crate (tube_hall (by fare) hx)).price

lemma canvas_det (hx : x ∈ hall (2*R.k)) : ExactPrice 0 (R.canvas x).det := by
  rw [canvas, dye_pull,dye_det]
  zprice [Transit.unit_jac (band_anti (by fare) hx),
    (R.velvet_crate (tube_hall (by fare) hx)).det]

lemma canvas_symm (hx : x ∈ hall (2*R.k)) : (R.canvas x).IsSymm :=
  dye_symm (R.velvet_symm (tube_hall (by fare) hx)) _

lemma canvas_parity (hx : x ∈ hall (2*R.k)) :
    R.canvas (parity x) = dye parityM (R.canvas x) := by
  have hx' : x ∈ hall 0 := band_anti (by fare) hx
  exact pull_parity (disk_at hx') (disk_at (hall_same hx' (srad_parity x)))
    ⟨0, fun _ h => disk_parity (disc_band hx' h)⟩ (R.velvet_parity (tube_hall (by fare) hx))

lemma canvas_period (hx : High R.k (srad x)) {j} (hj : IntK j) :
    R.canvas (shiftT (K.pi*j) x) = R.canvas x := by
  have hx' : x ∈ hall 0 := hall_of_high (hx.mono R.kpos.le)
  rw [canvas, pull_shift _ (disk_at (hall_same hx' (srad_shiftT _ x)))]
  exact pull_time (disk_at hx') ⟨0, fun _ h => disk_shift (disc_band hx' h) _⟩
    (R.velvet_period (disk_high R.kpos.le hx) hj)

/-! ### Interior equation -/

open Ext.EE.Spot Cal
variable [WAction.Theory] [Collar.Theory] [EE.Theory]

lemma velvet_metric (hx : x ∈ kThick (2*R.k) kTube) :
    IsMetricAt R.velvet x :=
  ⟨niceM_zoom.mpr ⟨_, R.velvet_hol hx⟩, by
    obtain ⟨z,hz,hzx⟩ := hx
    exact ⟨_, fun _ h => R.velvet_symm ⟨_,hz,High.sub_trans h hzx⟩⟩,
    (R.velvet_crate hx).det.ne_zero⟩

lemma velvet_air (hx : x ∈ kTube) (hz : kZ x ≠ 0) :
    Air (-3) (WAction.phys kZ R.velvet) x := by
  apply air_res (R.velvet_metric (subset_kThick hx)) hz
  have r := R.fill.vac.res (x 0 • R.σ.ν) x hx
  rw [Lab.res, stamped, unstamp, sub_self] at r
  exact r

lemma canvas_phys (hx : x ∈ hall 0) :
    KCanvas.phys R.canvas x = pullback toDisk (WAction.phys kZ R.velvet) x := by
  rw [KCanvas.phys,canvas,dye_pull,dye_pull,WAction.phys,wall_factor hx,dye_smul]

lemma canvas_air (hx : srad x < K.pi / 2) : Air (-3) (KCanvas.phys R.canvas) x := by
  obtain ⟨ht,hz⟩ := disk_interior hx
  have h : x ∈ hall 0 := .inl hx.le
  exact ((R.velvet_air ht (by rwa [wall_factor h])).pull (disk_at h)
    (Transit.unit_jac h).ne_zero).congr ⟨0, fun _ hh => (R.canvas_phys (disc_band h hh)).symm⟩

end Shuttle

/-! ## Elementary block operations -/

section
variable [Zoom]
variable (a b : K) (U V : KMat 3 3)

def head : KMat 4 4 := Matrix.of (Fin.cons (ktx a 0) (fun i => ktx 0 (U i)))

@[simp] lemma head_tt : head a U 0 0 = a := rfl
@[simp] lemma head_tx (j : Fin 3) : head a U 0 j.succ = 0 := by simp [head,ktx]
@[simp] lemma head_xt (i : Fin 3) : head a U i.succ 0 = 0 := by simp [head,ktx]
@[simp] lemma head_xx (i j : Fin 3) : head a U i.succ j.succ = U i j := by simp [head,ktx]

lemma head_one : head 1 1 = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]

lemma head_mul : head a U * head b V = head (a*b) (U*V) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.mul_apply]

lemma head_transpose : (head a U)ᵀ = head a Uᵀ := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp

lemma head_spatial : KESU.spatialBlock U = head 1 U := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma head_det : (head a U).det = a * U.det := by
  have e : (head a U).submatrix Fin.succ Fin.succ = U := by ext; simp
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp [e]

lemma head_vec (x : KV 4) : head a U *ᵥ x = ktx (a*x 0) (U *ᵥ ksp x) := by
  ext i
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  cases i using Fin.cases <;> simp [Matrix.mulVec,dotProduct,ksp]

variable {a U}

lemma head_price {p : ℝ} (ha : Price p a) (hu : Price p U) : Price p (head a U) := by
  intro i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp [ha, Price.zero]
  exact hu _ _

lemma orth_price (hu : Uᵀ * U = 1) : Price 0 U := by
  intro i j
  have e : ∑ k, U k j * U k j = 1 :=
    (congrArg (fun m => m j j) hu).trans (Matrix.one_apply_eq j)
  apply Price.one.of_abs_le (sq_le_sq.mp _)
  rw [one_pow,sq,←e]
  exact Finset.single_le_sum (f := fun k => U k j * U k j) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

lemma orth_unit (hu : Uᵀ * U = 1) : ExactPrice 0 U.det := by
  have e : U.det ^2 = 1^2 := by rw [sq,
    one_pow, ← Matrix.det_one (n := Fin 3), ←hu, Matrix.det_mul, Matrix.det_transpose]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · rw [h]; exact .one
  rw [h]; exact ExactPrice.one.neg

variable {n m : ℕ} (M : KMat m n) (v : KV m)

lemma affine_hol {S} : Hol (fun y => v + M *ᵥ y) S :=
  fun _ a _ => (Arc.const _).add (arc_vec (.const _) a)

lemma affine_jac [ArcTheory] [Cal.ZoomTheory] (x) :
    Cal.Jac (fun y => v + M *ᵥ y) x = M := by
  ext i j
  have h : difZ (fun y => v + M *ᵥ y) x (Pi.single j 1) = M.col j := by
    rw [← Matrix.mulVec_single_one]
    rw [← zero_add (M *ᵥ _)]
    exact ((HasDifZ.const v).add (HasDifZ.id.linear M.mulVecLin)).difZ
  rw [jac_apply ⟨0,affine_hol M v⟩,h]; rfl

end

/-! ## A flexible moving frame -/

namespace Shuttle

variable [Request] [Design] [Block] [Loom] [Tidy]

/-- A macro chart, rotating and changing time. -/
structure Frame where
  time : KV 4 → K
  basis : KV 4 → KMat 3 3

def Frame.map (W : Frame) (x : KV 4) : KV 4 := ktx (W.time x) (W.basis x *ᵥ ksp x)

/-- Compact metric in macro chart. -/
def sheet (R : Shuttle) (W : Frame) := pullback W.map R.canvas

/-- Physical metric. -/
def raw (R : Shuttle) (W : Frame) := KCanvas.phys (R.sheet W)

structure Good (R : Shuttle) (W : Frame) : Prop where
  orth (x) : (W.basis x)ᵀ * W.basis x = 1
  wide : RegularZ (2*R.k) W.map (hall (2*R.k))
  clock {x y} : x ∈ hall (2*R.k) → y ∈ disc (2*R.k) x →
    Price (445*lumen/1000) (W.time y - W.time x - (y 0 - x 0))
  change {x y} : x ∈ hall (2*R.k) → y ∈ disc (2*R.k) x →
    Price (445*lumen/1000) (W.basis y - W.basis x)

end Shuttle

section
variable [Zoom] [AxK.Theory] [Transit] {x : KV 4}

def glow : Set (KV 4) := {x | High 0 (srad x)}

lemma thick_glow : kThick 0 glow ⊆ glow := by
  rintro y ⟨z,hz,h⟩
  have hh : High 0 (ksp y - ksp z) := by rw [←ksp_sub]; exact High.ksp h
  exact high_rad.mpr (sub_add_cancel (ksp y) (ksp z) ▸ hh.add (high_rad.mp hz))

lemma glow_lt (hx : x ∈ glow) : srad x < K.pi/2 :=
  (le_abs_self _).trans_lt ((abs_of_pos (half_pos K.pi_pos)) ▸ High.abs_lt hx quarter.low)

lemma glow_regular [ArcTheory] :
    RegularZ 0 (fun x => (factor x ^ 2)⁻¹) glow :=
  ((Transit.regular_factor.mono (fun _ => hall_of_high)).pow 2).inv
    (fun _ hx => (factor_high (thick_glow hx)).pow _)

lemma phys_price {a : KMat 4 4} {p : ℝ} (hx : x ∈ glow) (h : Price p a) :
    Price p ((factor x ^ 2)⁻¹ • a) :=
  psmulr (by zprice [factor_high hx]) h

end

namespace Shuttle.Good
open Cal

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

variable {R : Shuttle} {W : Frame} (g : R.Good W) {x y : KV 4}
include g

lemma rad (x) : srad (W.map x) = srad x := by
  rw [Frame.map,srad_krad,ksp_ktx,krad_orth (g.orth x),←srad_krad]

lemma factor_eq (x) : factor (W.map x) = factor x := by rw [factor,g.rad]; rfl

lemma maps (hx : x ∈ hall (2*R.k)) : W.map x ∈ hall (2*R.k) := hall_same hx (g.rad x)

lemma head_cost (x) : Price 0 (head 1 (W.basis x)) :=
  head_price Price.one (orth_price (g.orth x))

lemma change_x (hx : x ∈ hall (2*R.k)) (hy : y ∈ disc (2*R.k) x) :
    Price (445*lumen/1000) (W.map y - W.map x - head 1 (W.basis x) *ᵥ (y-x)) := by
  rw [Frame.map,Frame.map,head_vec,one_mul,ksp_sub,←ktx_sub,←ktx_sub,
    Matrix.mulVec_sub, sub_sub_sub_cancel_right, ← Matrix.sub_mulVec]
  have p := space_hall (band_anti (by fare) (disc_band hx hy))
  exact (g.clock hx hy).ktx (((g.change hx hy).mulVec p).mono (add_zero _).ge)

lemma move (hx : x ∈ hall (2*R.k)) :
    Set.MapsTo W.map (disc (2*R.k) x) (disc (2*R.k) (W.map x)) := by
  intro y hy
  change High _ _
  have p : High (2*R.k) (_ - _) := (g.change_x hx hy).high (by fare)
  simpa only [sub_add_cancel] using p.add (hvecr (g.head_cost x) hy)

lemma at_hall (hx : x ∈ hall (2*R.k)) : HolAt W.map x :=
  ⟨_,g.wide.hol _ hx⟩

lemma regular : RegularZ (2*R.k) (R.sheet W) (hall (2*R.k)) :=
  regular_pull R.canvas_reg g.wide (fun _ => g.maps) (fun _ => g.move)

lemma jac_err (hx : x ∈ hall (2*R.k)) :
    Price (44*lumen/100) (Jac W.map x - head 1 (W.basis x)) := by
  let L := head 1 (W.basis x)
  let v := W.map x - L *ᵥ x
  change Price _ (_ - L)
  rw [← affine_jac L v x]
  refine (jac_gap (g.wide.hol _ hx) (affine_hol L v)
    (q := 445*lumen/1000) (fun y hy => ?_)).mono (by fare)
  rw [show W.map y - (v + L *ᵥ y) = W.map y - W.map x - L *ᵥ (y-x) by
    rw [Matrix.mulVec_sub]
    dsimp [v]; abel]
  exact g.change_x hx hy

lemma jac_cost (hx : x ∈ hall (2*R.k)) : Price 0 (Jac W.map x) :=
  recover ((g.jac_err hx).mono (by fare)) (g.head_cost x)

lemma jac_det (hx : x ∈ hall (2*R.k)) : ExactPrice 0 (Jac W.map x).det :=
  exact_move (by rw [head_det,one_mul]; exact orth_unit (g.orth x))
    ((det_gap (by fare) (g.head_cost x) (g.jac_err hx)).high (by fare))

lemma cost (hx : x ∈ hall (2*R.k)) : Price 0 (R.sheet W x) :=
  dye_price (g.jac_cost hx) (R.canvas_cost (g.maps hx))

lemma unit (hx : x ∈ hall (2*R.k)) : ExactPrice 0 (R.sheet W x).det := by
  rw [sheet,dye_pull,dye_det]
  zprice [g.jac_det hx,R.canvas_det (g.maps hx)]

lemma symm (hx : x ∈ hall (2*R.k)) : (R.sheet W x).IsSymm :=
  dye_symm (R.canvas_symm (g.maps hx)) _

lemma gap (hx : x ∈ hall (2*R.k)) :
    Price (44*lumen/100) (R.sheet W x - emptyMetric x) := by
  have e := Transit.invariant (band_anti (by fare) hx) (g.orth x) (W.time x)
  rw [head_spatial] at e
  rw [← e]
  have a := R.canvas_gap (g.maps hx)
  exact dye_err (by fare) (g.head_cost x)
    (recover (a.sub_symm.mono (by fare)) (R.canvas_cost (g.maps hx))) (g.jac_err hx)
    (a.mono (by fare))

lemma mirror (hx : x ∈ hall (2*R.k)) (h : ∀ y, W.map (parity y) = parity (W.map y)) :
    R.sheet W (parity x) = dye parityM (R.sheet W x) :=
  pull_parity (g.at_hall hx) (g.at_hall (hall_same hx (srad_parity x)))
    (Filter.Eventually.of_forall h) (R.canvas_parity (g.maps hx))

lemma physical : R.raw W = pullback W.map (KCanvas.phys R.canvas) := by
  funext z
  rw [raw,KCanvas.phys,sheet,dye_pull,dye_pull,KCanvas.phys,g.factor_eq,dye_smul]

lemma air (hx : srad x < K.pi / 2) : Air (-3) (R.raw W) x := by
  have h : x ∈ hall (2*R.k) := .inl hx.le
  rw [g.physical]
  exact (R.canvas_air (by rwa [g.rad])).pull (g.at_hall h) (g.jac_det h).ne_zero

lemma raw_regular : RegularZ (2*R.k) (R.raw W) glow :=
  (glow_regular.weaken (by fare)).smul (g.regular.mono (fun _ => hall_of_high))

lemma raw_cost (hx : x ∈ glow) : Price 0 (R.raw W x) :=
  phys_price hx (g.cost (hall_of_high hx))

lemma raw_gap (hx : x ∈ glow) :
    Price (44*lumen/100) (R.raw W x - phys emptyMetric x) := by
  rw [raw,KCanvas.phys,KCanvas.phys,←smul_sub]
  exact phys_price hx (g.gap (hall_of_high hx))

lemma compare (hx : x ∈ hall (2*R.k)) {V : Frame} (g' : R.Good V)
    {a : ℝ} (ha : 2*R.k < a)
    (h : ∀ y ∈ disc (2*R.k) x, Price a (W.map y - V.map y)) :
    Price (a - 2*R.k) (R.sheet W x - R.sheet V x) := by
  refine dye_err (sub_pos.mpr ha).le (g'.jac_cost hx)
    (R.canvas_cost (g'.maps hx))
    (jac_gap (g.wide.hol _ hx) (g'.wide.hol _ hx) h) ?_
  have e := h x mem_disc_self
  exact ((R.canvas_reg.hol _ (g'.maps hx)).price_sub_disc
    (fun _ hy => R.canvas_cost (disc_band (g'.maps hx) hy))
    (e.high ha) mem_disc_self e).mono (by rarith)

end Shuttle.Good

/-! ## Launch the moving frames

The live frame `fleet` uses the full dial motion, including tilt.
The comparator `spring` uses the simpler normalization on the exact
regular axis; it has exact first-order normalization there and will
let us subtract an exact quadratic top.
-/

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

lemma orth_mul {U V : KMat 3 3} (h : Uᵀ * U = 1) (k : Vᵀ * V = 1) :
    (U * V)ᵀ * (U * V) = 1 := by
  rw [Matrix.transpose_mul,mul_assoc,←mul_assoc Uᵀ,h,one_mul,k]

variable (R : Shuttle)

def plus (i : Mark) (x : KV 4) : Mark := (i.1 + x 0, i.2)

def tiltAt (i : Mark) := Tip.pinion (-R.α (R.hand i))
def rose (i : Mark) := R.Q * turntable (R.bearing i)
def helm (i : Mark) := R.Q * (R.tiltAt i * turntable (R.bearing i))

def fleet (i : Mark) : Frame where
  time x := R.hand (plus i x)
  basis x := R.helm (plus i x)

def spring (i : Mark) : Frame where
  time x := R.hand i + x 0 / R.ℓ
  basis x := R.rose i * turntable (-(R.ω * (x 0 / R.ℓ)))

lemma Q_orth : R.Qᵀ * R.Q = 1 := R.picture.valid.axes.1

lemma Q_det : R.Q.det = 1 := R.picture.valid.axes.2

lemma Q_cost : Price 0 R.Q := orth_price R.Q_orth

lemma rose_orth (i) : (R.rose i)ᵀ * R.rose i = 1 := orth_mul R.Q_orth (turn_orth _)
lemma rose_cost (i) : Price 0 (R.rose i) := orth_price (R.rose_orth i)

lemma hand_regular : RegularZ (2*R.k) R.hand Set.univ :=
  ⟨R.hand_lifts.mono (Set.subset_univ _), fun _ _ => R.hand_hol _⟩

lemma bearing_regular : RegularZ (2*R.k) R.bearing Set.univ :=
  ⟨R.bearing_lifts.mono (Set.subset_univ _), fun _ _ => R.bearing_hol _⟩

lemma turn_regular : RegularZ 0 turntable Set.univ :=
  ⟨turn_lifts.mono (Set.subset_univ _), fun _ _ => turn_hol _⟩

lemma rose_regular : RegularZ (2*R.k) R.rose Set.univ :=
  (RegularZ.const _).mul (turn_regular.comp R.bearing_regular (fun _ _ => Set.mem_univ _)
    (fun _ _ _ h => High.mono (R.bearing_disc h) (by fare)))

lemma tilt_regular : RegularZ (2*R.k) R.tiltAt Set.univ := by
  have a := ((R.picture.tilt.regularZ R.valid).comp R.hand_regular (fun _ _ => Set.mem_univ _)
    (fun _ _ _ h => R.hand_disc h)).neg
  refine ⟨Tip.pinion_lifts.comp a.lifts (fun _ _ => Set.mem_univ _), fun i hi =>
    (Tip.pinion_hol Price.zero).comp (a.hol i hi) ?_⟩
  intro j _
  change High 0 (-R.α (R.hand j) - 0)
  rw [sub_zero]; exact ((R.price_alpha _).high (by fare)).neg

lemma helm_regular : RegularZ (2*R.k) R.helm Set.univ :=
  (RegularZ.const _).mul (R.tilt_regular.mul (turn_regular.comp R.bearing_regular (by simp)
    (fun _ _ _ h => High.mono (R.bearing_disc h) (by fare))))

lemma frame_wide {p : ℝ} {s} {W : Frame}
    (t : RegularZ p W.time s) (b : RegularZ p W.basis s) :
    RegularZ p W.map s :=
  ⟨lifts_ktx t.lifts (b.lifts.mulVec (lifts_space .id)),
    fun _ hx _ a h => (t.hol _ hx a h).ktx (arc_vec (b.hol _ hx a h) a.ksp)⟩

lemma plus_regular {p} (i) : RegularZ p (plus i) Set.univ :=
  ((RegularZ.const _).add (RegularZ.id'.apply _)).pair (.const _)

lemma plus_disc {p x y} (i) (h : y ∈ disc p x) : plus i y ∈ disc p (plus i x) := by
  refine High.pair ?_ ?_
  · change High p (i.1 + _ - (i.1+_))
    rw [add_sub_add_left_eq_sub]; exact High.apply h 0
  · change High p (i.2-i.2)
    rw [sub_self]; exact .zero

lemma fleet_time (i) : RegularZ (2*R.k) (R.fleet i).time Set.univ :=
  R.hand_regular.comp (plus_regular i) (by simp) (fun _ _ _ => plus_disc i)

lemma fleet_basis (i) : RegularZ (2*R.k) (R.fleet i).basis Set.univ :=
  R.helm_regular.comp (plus_regular i) (by simp) (fun _ _ _ => plus_disc i)

lemma spring_time (i) : RegularZ (2*R.k) (R.spring i).time Set.univ := by
  change RegularZ _ (fun _ => _ + _ / _) _
  simp only [div_eq_mul_inv]
  exact (RegularZ.const _).add ((RegularZ.id'.apply _).mul (.const _))

lemma pan_gap {a b : K} (h : Price 0 (a-b)) :
    Price (9*lumen/10) (-(R.ω*(a/R.ℓ)) - -(R.ω*(b/R.ℓ))) := by
  rw [neg_sub_neg,←mul_sub,←sub_div]
  exact pmull R.omega (pdivl h.sub_symm R.lapse_price.low)

lemma spring_basis (i) : RegularZ (2*R.k) (R.spring i).basis Set.univ := by
  have c : RegularZ (2*R.k) (fun x : KV 4 => -(R.ω*(x 0 / R.ℓ))) Set.univ := by
    simp only [div_eq_mul_inv]
    exact ((RegularZ.const _).mul ((RegularZ.id'.apply _).mul (.const _))).neg
  exact (RegularZ.const _).mul (turn_regular.comp c (by simp)
    (fun _ _ _ h => (R.pan_gap ((High.price (High.apply h 0)).mono (by fare))).high (by fare)))

lemma div_lapse {a : K} (h : Price 0 a) :
    Price (9*lumen/10) (a/R.ℓ-a) := by
  rw [div_sub' R.lapse_price.ne_zero, ←one_sub_mul]
  exact pdivl (pmull R.lapse_dif.sub_symm h) R.lapse_price.low

lemma lab_gap {a b : K} (h : Price 0 (a-b)) :
    Price (9*lumen/10) (R.lab 1 a - R.lab 1 b - (a-b)) :=
  ((R.lab_change .one .one h).mono (by fare)).sub_trans (R.div_lapse h)

lemma tilt_err (i) : Price (life - lumen - R.fee) (R.tiltAt i - 1) := by
  rw [tiltAt,← Tip.pinion_zero]
  exact pinion_sub (by fare) .zero (by rw [sub_zero]; exact (R.price_alpha _).neg)

lemma helm_err (i) : Price (life - lumen - R.fee) (R.helm i - R.rose i) := by
  rw [helm,rose,←mul_sub,←sub_one_mul]
  exact pmatr R.Q_cost (pmatl (R.tilt_err _) (turn_price _))

lemma good_fleet (i) : R.Good (R.fleet i) where
  orth _ := orth_mul R.Q_orth (orth_mul (Tip.pinion_orth _) (turn_orth _))
  wide := (frame_wide (R.fleet_time i) (R.fleet_basis i)).mono (Set.subset_univ _)
  clock {x y} _ h := by
    rw [show y 0 - x 0 = (i.1+y 0)-(i.1+x 0) by abel]
    exact (R.lab_gap (((High.fst (plus_disc i h)).price).mono (by fare))).mono (by fare)
  change {x y} _ h := by
    refine ((R.helm_err _).mono (by fare)).sub_trans
      (Price.sub_trans ?_ ((R.helm_err _).mono (by fare)).sub_symm)
    rw [rose,rose,←mul_sub]
    refine pmatr R.Q_cost (turn_sub (by fare) ?_)
    rw [bearing,bearing,show (plus i y).2 = (plus i x).2 from rfl,
      sub_sub_sub_cancel_left]
    exact (R.angle_sub .one .one
      ((High.price (R.hand_disc (plus_disc i h))).sub_symm.mono (by fare))).mono (by fare)

lemma good_spring (i) : R.Good (R.spring i) where
  orth _ := orth_mul (R.rose_orth _) (turn_orth _)
  wide := (frame_wide (R.spring_time i) (R.spring_basis i)).mono (Set.subset_univ _)
  clock _ h := by
    change Price _ (_ + _ / _ - (_ + _ / _) - _)
    rw [add_sub_add_left_eq_sub,←sub_div]
    exact (R.div_lapse ((High.apply h 0).price.mono (by fare))).mono (by fare)
  change _ h := by
    change Price _ (_ * _ - _ * _)
    rw [←mul_sub]
    exact pmatr (R.rose_cost _) (turn_sub (by fare)
      ((R.pan_gap ((High.apply h 0).price.mono (by fare))).mono (by fare)))

lemma move_hand {x} (t : Price 0 (x 0)) (i) :
    Price (life-R.fee) (R.hand (plus i x) - R.hand i - x 0 / R.ℓ) := by
  have e : (plus i x).1 - i.1 = x 0 := add_sub_cancel_left ..
  rw [← e]
  exact R.lab_change .one .one (by rwa [e])

lemma move_bearing {x} (t : Price 0 (x 0)) (i) :
    Price (life-R.fee) (R.bearing (plus i x) - (R.bearing i + -(R.ω * (x 0 / R.ℓ)))) := by
  have h := R.move_hand t i
  have p : Price 0 (R.hand (plus i x) - R.hand i) :=
    recover (h.mono (by fare)) (pdivl t R.lapse_price.low)
  rw [bearing,bearing,show (plus i x).2 = i.2 from rfl]
  have u := Price.sub_trans (R.angle_change .one .one p) (show Price (life-R.fee)
    (R.ω * (R.hand (plus i x) - R.hand i) - R.ω * (x 0 / R.ℓ)) by
      rw [←mul_sub]
      exact pmulr (R.omega.mono (by fare)) h)
  convert u.sub_symm using 1
  abel

lemma frame_match {x} (hx : x ∈ hall (2*R.k)) (t : Price 0 (x 0)) (i) :
    Price (life-lumen-R.fee) ((R.fleet i).map x - (R.spring i).map x) := by
  rw [Frame.map,Frame.map,←ktx_sub, ← Matrix.sub_mulVec]
  have m : Price (life-lumen-R.fee) ((R.fleet i).basis x - (R.spring i).basis x) := by
    refine (R.helm_err _).sub_trans ?_
    change Price _ (R.rose _ - R.rose _ * turntable _)
    rw [rose,rose,mul_assoc,←turn_add,←mul_sub]
    exact pmatr R.Q_cost (turn_sub (by fare) ((R.move_bearing t i).mono (by fare)))
  have p := space_hall (band_anti (by fare) hx)
  refine Price.ktx ?_ ((m.mulVec p).mono (add_zero _).ge)
  change Price _ (_ - (_+_))
  rw [← sub_sub]
  exact (R.move_hand t i).mono (by fare)

abbrev live (i) := R.raw (R.fleet i)
abbrev refPane (i) := R.raw (R.spring i)

lemma frame_gap {x} (hx : x ∈ glow) (t : Price 0 (x 0)) (i) :
    Price (life-2*lumen) (R.live i x - R.refPane i x) := by
  have hm : x ∈ hall (2*R.k) := hall_of_high hx
  rw [live,refPane,raw,raw,KCanvas.phys,KCanvas.phys,←smul_sub]
  exact phys_price hx (((R.good_fleet i).compare hm (R.good_spring i) (by fare)
    (fun _ h => R.frame_match (disc_band hm h) (recover ((High.apply h 0).price.mono
      (by fare)) t) i)).mono (by fare))

/-! ### Mark transitions for the comparator -/

lemma spring_parity (i) (x) :
    (R.spring i).map (parity x) = parity ((R.spring i).map x) := by
  rw [parity,parity,Frame.map,Frame.map,ksp_ktx,ksp_ktx,ktx_zero,Matrix.mulVec_neg]
  rfl

lemma ref_mirror (i) {x} (hx : x ∈ glow) :
    R.refPane i (parity x) = dye parityM (R.refPane i x) := by
  rw [refPane,raw,KCanvas.phys,KCanvas.phys,
    (R.good_spring i).mirror (hall_of_high hx) (R.spring_parity i), dye_smul,
    factor,srad_parity]
  rfl

lemma spring_basis_eq (i x) :
    (R.spring i).basis x = R.Q *
      turntable (R.bearing i - R.ω * (x 0 / R.ℓ)) := by
  rw [sub_eq_add_neg,turn_add,←mul_assoc]; rfl

lemma spring_cycle {z} (hz : IntK z) (i x) :
    (R.spring (i+R.cycle z)).map x = shiftT (K.pi*z) ((R.spring i).map x) := by
  rw [shiftT,Frame.map,Frame.map,ksp_ktx,ktx_zero,
    R.spring_basis_eq,R.spring_basis_eq,R.bearing_cycle hz]
  congr 1
  change R.hand _ + _ = R.hand _ + _ + _
  rw [R.hand_cycle hz,add_right_comm]

lemma ref_cycle {z} (hz : IntK z) {x} (hx : High R.k (srad x)) (i) :
    R.refPane (i+R.cycle z) x = R.refPane i x := by
  have g := R.good_spring i
  have h : x ∈ glow := hx.mono R.kpos.le
  have p := pull_time (g.at_hall (hall_of_high h))
    (Filter.Eventually.of_forall (R.spring_cycle hz i)) (R.canvas_period (by rwa [g.rad]) hz)
  rw [refPane,refPane,raw,raw,KCanvas.phys,KCanvas.phys,sheet,sheet,p]

lemma spring_aim {i j t β}
    (ht : R.hand j = R.hand i + t / R.ℓ)
    (hb : R.bearing j = R.bearing i - R.ω * (t / R.ℓ) + β)
    (x) : (R.spring j).map x = (R.spring i).map (aim t β x) := by
  have a : (R.spring j).time x = (R.spring i).time (aim t β x) := by
    change R.hand _ + _ = R.hand _ + (aim t β x 0) / _
    rw [time_aim,ht,add_div]; abel
  have e : R.bearing j - R.ω * (x 0 / R.ℓ) =
      R.bearing i - R.ω * (aim t β x 0 / R.ℓ) + β := by
    rw [time_aim,hb,add_div,mul_add]; abel
  rw [Frame.map,Frame.map,a,space_aim,Matrix.mulVec_mulVec,
    R.spring_basis_eq,R.spring_basis_eq,e,turn_add,mul_assoc]

lemma aim_glow {x} (hx : x ∈ glow) (t β) : aim t β x ∈ glow := by
  change High 0 (srad _)
  rwa [rad_aim]

lemma ref_aim {i j t β}
    (ht : R.hand j = R.hand i + t / R.ℓ)
    (hb : R.bearing j = R.bearing i - R.ω * (t / R.ℓ) + β)
    {x} (hx : x ∈ glow) :
    R.refPane j x = dye (rotM β) (R.refPane i (aim t β x)) := by
  have g := R.good_spring i
  have h := g.at_hall (hall_of_high (aim_glow hx t β))
  rw [refPane,refPane,g.physical,(R.good_spring j).physical, funext (R.spring_aim ht hb),
    ← pull_pull _ h (aim_at t β x), dye_pull,aim_jac]

lemma ref_angle (i β) {x} (hx : x ∈ glow) :
    R.refPane (i+(0,β)) x = dye (rotM β) (R.refPane i (rot β x)) := by
  have h : R.hand (i+(0,β)) = R.hand i := by simp [hand]
  have b : R.bearing (i+(0,β)) = R.bearing i + β := by
    rw [bearing,bearing,h]; exact add_sub_right_comm ..
  rw [R.ref_aim (i:=i) (t:=0) (β:=β) (by rw [h, zero_div,add_zero])
    (by rw [b,zero_div,mul_zero,sub_zero]) hx, aim]
  simp [shiftT]

def go (i j : Mark) := (R.hand j - R.hand i) * R.ℓ
def spinTo (i j : Mark) := R.bearing j - R.bearing i + R.ω * (R.hand j - R.hand i)

lemma ref_go (i j) {x} (hx : x ∈ glow) :
    R.refPane j x =
      dye (rotM (R.spinTo i j)) (R.refPane i (aim (R.go i j) (R.spinTo i j) x)) := by
  apply R.ref_aim _ _ hx <;>
    rw [go,mul_div_cancel_right₀ _ R.lapse_price.ne_zero]
  · abel
  rw [spinTo]
  abel

lemma go_reg (i) : RegularZ (2*R.k) (R.go i) Set.univ :=
  (R.hand_regular.sub (.const _)).mul (.const _)

lemma spin_reg (i) : RegularZ (2*R.k) (R.spinTo i) Set.univ :=
  (R.bearing_regular.sub (.const _)).add
    ((RegularZ.const _).mul (R.hand_regular.sub (.const _)))

lemma glow_move {x y} (hx : x ∈ glow) (hy : y ∈ disc (2*R.k) x)
    {t β : K} (ht : High (2*R.k) t) (hb : High (2*R.k) β) :
    aim t β y ∈ disc (2*R.k) x := by
  have yg : y ∈ glow := thick_glow ⟨_,hx,High.mono hy (by fare)⟩
  have u : High (2*R.k) (turntable β - 1) := by
    rw [←turn_zero]
    obtain ⟨_,p,h⟩ := hb
    exact (turn_sub (by rarith [p,R.size]) (by rw [sub_zero]; exact h)).high p
  refine High.sub_trans ?_ hy
  rw [←ktx_ksp (aim t β y - y),Pi.sub_apply,time_aim,add_sub_cancel_left,ksp_sub,space_aim]
  apply ht.ktx
  obtain ⟨_,p,h⟩ := u
  have q := h.mulVec (high_rad.mp yg).price
  rw [Matrix.sub_mulVec, Matrix.one_mulVec,add_zero] at q
  exact q.high p

lemma ref_joint : RegularZ (2*R.k) (Function.uncurry R.refPane)
    (Set.univ ×ˢ glow) where
  lifts := by
    let S := kThick (2*R.k) ((Set.univ : Set Mark) ×ˢ glow)
    have m (p) (hp : p ∈ S) : p.2 ∈ glow :=
      let ⟨_,h,h'⟩ := hp
      thick_glow ⟨_,h.2, kBall_anti (by fare) (mem_kBall_prod.mp h').2⟩
    have t : LiftsOn (fun p => R.go 0 p.1) S :=
      (R.go_reg 0).liftsOn.comp LiftsOn.id.fst (fun _ _ => Set.mem_univ _)
    have b : LiftsOn (fun p => R.spinTo 0 p.1) S :=
      (R.spin_reg 0).liftsOn.comp LiftsOn.id.fst (fun _ _ => Set.mem_univ _)
    have l := model_rot.lifts.comp (b.pair
      (model_shiftT.lifts.comp (t.pair LiftsOn.id.snd)
        (fun _ _ => Set.mem_univ _))) (fun _ _ => Set.mem_univ _)
    exact (dye_lifts (model_rotM.lifts.comp b (fun _ _ => Set.mem_univ _))
      ((R.good_spring 0).raw_regular.liftsOn.comp l (fun p hp => aim_glow (m p hp) _ _))).congr
      (fun p hp => (R.ref_go 0 _ (m p hp)).symm)
  hol := by
    rintro ⟨i,x⟩ ⟨-,hx⟩
    let U := kBall (2*R.k) (i,x)
    have m {p} (hp : p ∈ U) : p.1 ∈ disc (2*R.k) i := (mem_kBall_prod.mp hp).1
    have s {p} (hp : p ∈ U) : p.2 ∈ disc (2*R.k) x := (mem_kBall_prod.mp hp).2
    have t := ((R.go_reg i).hol i (Set.mem_univ _)).comp Hol.id.fst (@m)
    have b := ((R.spin_reg i).hol i (Set.mem_univ _)).comp Hol.id.fst (@m)
    have mt {p} (hp : p ∈ U) : High (2*R.k) (R.go i p.1) :=
      (High.mul_price (R.hand_disc (m hp)) R.lapse_price.price).mono (add_zero _).ge
    have mb {p} (hp : p ∈ U) : High (2*R.k) (R.spinTo i p.1) :=
      High.add (R.bearing_disc (m hp)) ((R.omega.mul_high (R.hand_disc (m hp))).mono (by fare))
    have f {p} (hp : p ∈ U) : R.spinTo i p.1 ∈ disc 0 0 := by
      rw [mem_disc,sub_zero]; exact (mb hp).mono (by fare)
    have a : Hol (fun p => aim (R.go i p.1) (R.spinTo i p.1) p.2) U :=
      fun _ h g => arc_rot (b h g) (arc_shift (t h g) h.snd) (fun _ hz => f (g hz))
    have v := ((R.good_spring i).raw_regular.hol _ hx).comp a
      (fun _ h => R.glow_move hx (s h) (mt h) (mb h))
    exact (dye_hol ((hol_rotM _).comp b (@f)) v).congr
      (fun _ h => (R.ref_go i _ (thick_glow ⟨_,hx,High.mono (s h) (by fare)⟩)).symm)

end Shuttle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge
