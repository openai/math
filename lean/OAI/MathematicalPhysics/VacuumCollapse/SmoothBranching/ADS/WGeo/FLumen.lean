module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.KAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MicroLees
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIInstall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.SiteBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCorePhaseSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Footing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.KCoreFock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyAreaPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoRealAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Input
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.FluxTheory

/-!
# Localization of linear curvature

The focus part of the installed waveform is the primary-cell packet;
the sum of all other packets already has small curvature by coarse
bandwidth (the large gap between membrane depths). Thus at focus
time, outside tiny polar caps, curvature is small by diamond support.
And we have symbol bounds on the focus ensuring persistence on scales
a little finer than the primary depth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

public section
noncomputable section

section

open ZoomCalc Wave Pack Diamond

variable [Request] [Design] [Block]

/-- Bounds needed, stated for the graviton and stable under
adding its conjugate reflection. -/
structure Reflash (f : KESU → KSpin.CMat 3) : Prop where
  bound (x) : Price (-2.51*Bb) (f x)
  dark (q) : ¬ Price (0.99*Bb) (KS3.xyz q) → Price (-0.1*Bb) (f (0,q))
  variation (x y : KESU) : Price (1.19*Bb) (x.1-y.1) → Price (1.19*Bb) (x.2.val-y.2.val) →
    Price (-2.35*Bb) (f x - f y)

variable {f g : KESU → KSpin.CMat 3}

theorem Reflash.add (hf : Reflash f) (hg : Reflash g) : Reflash (f + g) where
  bound x := (hf.bound x).add (hg.bound x)
  dark q h := (hf.dark q h).add (hg.dark q h)
  variation x y ht hd := by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact (hf.variation x y ht hd).add (hg.variation x y ht hd)

private theorem Reflash.antipodal (hf : Reflash f) :
    Reflash (fun x => f (x.1, -x.2)) where
  bound _ := hf.bound _
  dark q h := hf.dark (-q) (by
    rw [KS3.xyz_neg]; exact fun hh => h (by simpa using hh.neg))
  variation x y ht hd := hf.variation _ _ ht (by
    change Price _ (-x.2.val - -y.2.val)
    rw [neg_sub_neg]
    exact hd.sub_symm)

private theorem Reflash.quiet (h : Price (-0.1*Bb) f) : Reflash f where
  bound x := (h x).mono (by price [])
  dark q _ := h _
  variation x y _ _ := ((h x).sub (h y)).mono (by price [])

section ray

local notation "P" => (c 65 : ℝ)
local notation "U" => (Bb + Jj)
local notation "RR" => (U+20*P)

variable [ArcTheory] [KGeom]

private theorem lumen_mk
    (hb : ∀ x, Price (-2.51*Bb) (f x))
    (hd : ∀ q, ¬ Price (0.99*Bb) (KS3.xyz q) → Price (-0.1*Bb) (f (0,q)))
    (ha : ∀ (t : K → K) (r : K → KS3), Arc t → Arc r →
      (∀ s ∈ delta, High RR (t s - t 0)) →
      (∀ s ∈ delta, High RR ((r s).1 - (r 0).1)) →
      Arc (fun s => f (t s,r s))) : Reflash f where
  bound := hb
  dark := hd
  variation x y ht hd := by
    have hR : 0 ≤ RR := by price []
    let X := (x.1, x.2.val)
    let Y := (y.1, y.2.val)
    have h : Hol (fun z => f (z.1, KSph.toSph z.2)) (disc RR Y) := by
      intro z hz m
      have close t (h : t ∈ delta) := mem_disc.mp (m h)
      have near t (h : t ∈ delta) : High RR ((z t).2-y.2.val) := (close _ h).snd
      have ex := exactPrice_ksph_val y.2
      have near' t (h : t ∈ delta) :
          High RR ((KSph.toSph (z t).2).val-y.2.val) := by
        have hh := (tightZ_toSph 3).mapsTo hR _ ex (show (z t).2 ∈ kBall RR _ from near _ h)
        rw [KSph.toSph_val_self] at hh
        exact hh
      refine ha _ _ hz.fst (hz.snd.toSph (p := 0) fun t h => ?_) ?_ ?_
      · simpa using ex.add ((near _ h).mono hR)
      · exact fun _ h => ((close _ h).sub_trans (close _ zero_mem_delta).sub_symm).fst
      · exact fun _ h => (near' _ h).sub_trans (near' _ zero_mem_delta).sub_symm
    have cp : Price (1.19*Bb) (X - Y) := ht.pair hd
    have v := h.price_sub_disc (fun _ _ => hb _) (cp.high (by price [])) (mem_disc_self ..) cp
    simp only [X, Y, KSph.toSph_val_self] at v
    exact v.mono (by price [])

variable [Diamond.ZoomAPI]

private theorem lumen_ray {u : K} {x : WallOsc} (hf : Fan P U u x) (hp : Price (-P) x) :
    Reflash (fun y => K.sqrt u • ray u x y.1 y.2) := by
  apply lumen_mk
  · rintro ⟨t,q⟩
    rw [← KS3.polar_chi q]
    have h := hf.price hp t q.chi (KSph.toSph q.xyz)
    have hl := hf.u_price.low
    have hl' : Low U (u+|K.sin q.chi|) := hl.of_abs_le (by
      rw [abs_of_pos hf.u_pos]; exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_abs_self _))
    have lo := (hl.pow 2).mul hl'
    have hr := lo.inv.smul h
    rw [inv_smul_smul₀ lo.ne_zero] at hr
    exact ((hf.u_price.sqrt hf.u_pos.le).price.smul hr).mono (by norm_num; price [])
  · intro q
    rw [← KS3.polar_chi q]
    generalize q.chi = χ, KSph.toSph q.xyz = n
    rw [KS3.xyz_polar]
    intro hd
    suffices ray u x 0 (KS3.polar χ n) = 0 by simp [this]
    by_contra hn
    apply hd
    have h : Price (U-4*P) (K.sin (χ/2)) := by
      rcases hf.support hn with h|h
      · rw [zero_sub, neg_div, K.sin_neg] at h
        simpa using h.neg
      simpa using h
    rw [show χ = 2*(χ/2) from by ring, K.sin_two_mul]
    exact ((((Price.ofNat 2).mul h).mul (.cos _)).smul (exactPrice_ksph_val n).price).mono
      (by price [])
  · intro t r ht hr dt dr
    have p : FanPath P U (fun _ => u) (fun _ => x) :=
      ⟨fun _ _ => hf, fun _ _ => by rw [sub_self]; exact .zero, .const _, .const _⟩
    exact (.smul (.const _) (p.arc ht hr dt dr))

variable [TT.KTheory] [InstallTheory]

private theorem lumen_primary {u : K} {g : Rad}
    (hu : Narrow Vv U u) (hg : RadSmall P g) (flip : rflip g = g) :
    Reflash (kGraviton (K.sqrt u • inst 0 u g)) := by
  let x : WallOsc := fun z => g z 0
  have fan : Fan P U u x :=
    ⟨by price [], by price [], hu.pos, hu.exactPrice, hg.band.apply _, fun z hn =>
      hg.annular z fun h => hn (congrFun h 0)⟩
  have L := lumen_ray fan (fun z => hg.price z _)
  have hz : (fun z => g (antip z) 1) = x :=
    funext fun z => congrFun (congrFun flip z) 0
  rw [← IsScalarTower.algebraMap_smul KC,
    TT.KTheory.graviton_smul _ ((install 0 hu.pos).soft hg.band.softZ),
    IsScalarTower.algebraMap_smul]
  refine Eq.mpr (congrArg Reflash ?_) (L.add L.antipodal)
  funext ⟨t,q⟩
  rw [Pi.smul_apply, kGraviton_inst hu.pos hg.ess, hz, sub_zero, smul_add]
  rfl

end ray

variable [Loom] [IntegrationTheory] [GenericTheory] [SiteTheory] [TT.KTheory]

private theorem lumen_sum (x : Site → WallOsc) (hl : LiftPacket x Set.univ)
    (hs : SoftZ (x 0)) (hp : Reflash (kGraviton (x 0)))
    (ho : ∀ i, i ≠ 0 → Band Vv (x i) ∧ Price (-2*Vv) (x i)) :
    Reflash (kGraviton (fun z => ∫ᶻ i, x i z ∂siteZ)) := by
  let w (i : Site) : WallOsc := fun z => if i = 0 then 0 else x i z
  have h i : Band Vv (w i) ∧ Price (-2*Vv) (w i) := by
    by_cases e : i = 0
    · simp only [w, ite_eq_left e]
      exact ⟨PhaseBand.zero, (fun _ => Price.zero)⟩
    simpa only [w, ite_eq_right e] using ho i e
  have hw : LiftPacket w Set.univ := by
    obtain ⟨y, hy⟩ := hl
    exact ⟨fun a => if round a.1 = round (rep (0 : Site)) then 0 else y a,
      fun _ h _ ha => reads_ite (Site.eq_ev ha.fst (.rep _)) .zero (hy h ha)⟩
  let y : WallOsc := fun z => ∫ᶻ i, w i z ∂siteZ
  have hb : Band Vv y :=
    phaseBand_integralZ (fun i _ => (h i).1) (hw.mono (fun _ h => h.1))
      ⟨_, Site.compact, Set.Subset.rfl, fun _ _ _ h _ => h⟩
  have py : Price (-2*Vv - Jj) y := fun z => price_siteZ
    (hw.comp (.pair .id (.const z)) (fun _ h => h)) (fun i => (h i).2 z)
  have e : (fun z => ∫ᶻ i, x i z ∂siteZ) = x 0 + y := by
    funext z
    change _ = _ + ∫ᶻ i, w i z ∂siteZ
    rw [← siteZ_spike 0 (x 0 z), ← integralZ_add]
    exact integralZ_congr fun i _ => by by_cases e : i = 0 <;> simp [w, e]
  rw [e, TT.KTheory.graviton_add hs hb.softZ]
  exact hp.add (.quiet ((TT.KTheory.price (by price []) hb py).mono (by price [])))

variable [ArcTheory] [KmanTheory] [Diamond.ZoomAPI] [InstallTheory]

variable [Book] [Prime]

private theorem Lees.lumen {v θ g φ} (h : Lees v θ g φ) :
    Reflash (kGraviton (v.wave θ)) := by
  have hp : 0 ≤ (c 65 : ℝ) := by price []
  rw [h.wave]
  apply lumen_sum _ h.joint
  · exact (((install _ h.primary.pos).band hp h.primary.exactPrice (h.small 0).band).const_smul
      (K.sqrt _)).softZ
  · rw [h.start]
    exact lumen_primary h.primary (h.small 0) h.flip
  · intro i hi
    obtain ⟨U,hU,hu⟩ := h.ordinary hi
    have ha := abs_of_nonneg ((show 0 ≤ Vv by price []).trans hu.width)
    have j := install (v.grid.q i) hu.pos
    constructor
    · have he : (c 65 : ℝ) + |U| / 2 ≤ Vv := by rw [ha]; price [hU]
      exact ((j.band hp hu.exactPrice (h.small i).band).mono he he).const_smul (K.sqrt _)
    exact ((hu.exactPrice.sqrt hu.pos.le).price.smul
      (j.price hp hu.exactPrice (h.small i).band (h.small i).price)).mono (by rw [ha]; price [hU])

variable [Loft] [Vapor] [Cleared]

class LumenTheory : Prop where
  lumen (θ) : Reflash (kGraviton (Cleared.x.boat.wave θ))

theorem lit [LeesTheory] : LumenTheory where
  lumen θ := by
    obtain ⟨_,_,h⟩ := LeesTheory.data θ
    exact h.lumen

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.lit

end

/-!
# Polarization and transfer
-/

section

open ZoomCalc Wave Pack Ultra Matrix

variable [Request] [Design] [Block]

namespace Reflash
variable [KGeom]

private abbrev Mx := KSpin.CMat 3
private def r (q : KS3) : Mx := (-KS3.rotate q⁻¹).map KC.ofK

private theorem rp (q : KS3) : Price 0 (r q) := by
  intro i j
  let e : KS2 := ⟨Pi.single j 1, by simp⟩
  have h := (exactPrice_ksph_val (KS2.rotate q⁻¹ e)).price i
  change Price _ (((KS3.rotate q⁻¹) *ᵥ Pi.single j 1) i) at h
  rw [mulVec_single_one] at h
  exact h.neg.ofK

private theorem dr {p : ℝ} {x y : KS3} (hp : 0 ≤ p)
    (h : High p (x.val - y.val)) : Price p (r x - r y) := by
  have t := (tightZ_ks3_rotate.comp_univ tightZ_ks3_inv).mapsTo hp y (Set.mem_univ _)
    (show x ∈ kBall p y from h)
  rw [kBall_eq_disc, mem_disc] at t
  intro i j
  change Price _ (KC.ofK (-KS3.rotate x⁻¹ i j) - KC.ofK (-KS3.rotate y⁻¹ i j))
  rw [← KC.ofK_sub, neg_sub_neg]
  exact (t.price.sub_symm i j).ofK

private theorem shift {p : ℝ} {x y : KS3} (hp : 0 < p)
    (h : Price p (x.val - y.val)) :
    Price p ((KS3.mirror x).val - (KS3.mirror y).val) := by
  by_contra hn
  obtain ⟨q,hq,l⟩ := not_price_iff.mp hn
  let b := max q 0
  have t := tightZ_ks3_mirror.mapsTo (le_max_right q 0) y (Set.mem_univ _)
    (show x ∈ kBall b y from h.high (max_lt hq hp))
  exact (l.mono (le_max_left q 0)) t

private theorem mp (q : KS3) {p : ℝ} {A : Mx} (h : Price p A) :
    Price p (TT.kMirrorPoint q A) := by
  have ht : Price 0 (r q)ᵀ := fun i j => rp q j i
  change Price p ((r q)ᵀ * A * r q)
  simpa using (ht.mul h).mul (rp q)

omit [KGeom] in
private theorem compare {A B x y : Mx} (px : Price 0 x) (py : Price 0 y)
    (d : Price Bb (x-y))
    (b : Price (-2.51*Bb) B)
    (v : Price (-2.35*Bb) (A-B)) :
    Price (-2.35*Bb) (xᵀ * A * x - yᵀ * B * y) := by
  have dt : Price Bb (xᵀ - yᵀ) := fun i j => d j i
  have t : Price 0 yᵀ := fun i j => py j i
  have t' : Price 0 xᵀ := fun i j => px j i
  refine .sub_trans (b := xᵀ * B * x) ?_ ?_
  · rw [← sub_mul, ← mul_sub]
    simpa using (t'.mul v).mul px
  refine .sub_trans (b := yᵀ * B * x) ?_ ?_
  · rw [← sub_mul, ← sub_mul]
    exact ((dt.mul b).mul px).mono (by price [])
  rw [← mul_sub]
  exact ((t.mul b).mul d).mono (by price [])

private theorem reflect {f : KESU → Mx} (h : Reflash f) : Reflash (TT.kFlip f) where
  bound _ := mp _ (h.bound _)
  dark q hp := mp _ (h.dark (KS3.mirror q) (by
    rw [KS3.mirror, KS3.xyz_neg, KS3.xyz_inv, neg_neg]; exact hp))
  variation x y ht hd := by
    have v := h.variation (KESU.mirror x) (KESU.mirror y) ht (shift (by price []) hd)
    have b := h.bound (KESU.mirror y)
    have d := dr (p := Bb) (by price []) (hd.high (by price []))
    exact compare (rp _) (rp _) d b v

omit [KGeom] in
private theorem conj {f : KESU → Mx} (h : Reflash f) :
    Reflash (fun x => (f x).map (starRingEnd KC)) where
  bound x i j := (h.bound x i j).conj
  dark q hp i j := (h.dark q hp i j).conj
  variation x y ht hd i j := by
    rw [Matrix.sub_apply, map_apply, map_apply, ← map_sub]
    exact (h.variation x y ht hd i j).conj

theorem polar {a : WallOsc} (h : Reflash (kGraviton a)) :
    Reflash (Grav.kPolar a a) :=
  h.add h.reflect.conj

end Reflash

variable [TT.KTheory]

theorem reads_polar {a : WallOsc} {g : Hy GravOsc} (h : RapLift a g)
    {x : KESU} {y : Hy ESU} (hx : Reads x y) :
    Reads (Grav.kPolar a a x) (Grav.polar g g y) := by
  have hxy := TT.KTheory.models h (Set.mem_univ _) hx.kesu_mirror
  have r : Reads ((-KS3.rotate x.2⁻¹).map KC.ofK) ((Reflection.rot y.2).map Complex.ofReal) :=
    fun i j => (hx.snd.ks3_inv.rotate_entry i j).neg.ofK
  have r' : Reads ((-KS3.rotate x.2⁻¹).map KC.ofK)ᵀ ((Reflection.rot y.2).map Complex.ofReal)ᵀ :=
    fun i j => r j i
  exact (TT.KTheory.models h (Set.mem_univ _) hx).add
    (fun i j => ((r'.matMul hxy).matMul r i j).conj)

end

/-!
# The linear signal

Real-array argument in a window, before scaling by the packet
amplitude. On a focus slice the positive and negative frequency
contributions to the slice mass are orthogonal and give a large mass
by the cubic moment. Nearly all this is on the two tiny caps; detect
a strong signal near the north pole (using a half-period shift if
necessary). By variation estimates it then persists on a slightly
smaller cube.
-/

section
open Ultra.Extensions

open ZoomCalc Wave Pack Ultra Matrix MeasureTheory Metric Set
open scoped Matrix.Norms.Elementwise

private def caps (r : ℝ) : Set S3 := closedBall 1 r ∪ closedBall (-1) r

private theorem dist_neg_one (q : S3) : dist (-q) 1 = dist q (-1) :=
  show dist (-q.val) (1:S3).val = dist q.val (-(1:S3).val) by
    rw [← dist_neg_neg, neg_neg]

private theorem caps_mem {r : ℝ} {q : S3} (hq : rad (S3.xyz q) ≤ r) : q ∈ caps r := by
  suffices north : ∀ x : S3, 0 ≤ S3.z x → dist x 1 ≤ rad (S3.xyz x) by
    rcases le_total 0 (S3.z q) with h|h
    · exact Or.inl ((north q h).trans hq)
    apply Or.inr
    rw [mem_closedBall, ← dist_neg_one]
    exact (north (-q) (neg_nonneg.mpr h)).trans ((rad_neg _).trans_le hq)
  intro x hx
  rw [Subtype.dist_eq, dist_eq_norm, pi_norm_le_iff_of_nonneg (rad_nonneg _)]
  refine Fin.lastCases ?_ (fun i => ?_)
  · change ‖S3.z x - S3.z 1‖ ≤ _
    rw [S3.z_one, Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (rad_nonneg _), sq_abs]
    have e := S3.sq_xyz_add_sq_z x
    have : S3.z x ≤ 1 := by nlinarith [sq_nonneg (S3.z x - 1)]
    nlinarith
  · change ‖S3.xyz x i - S3.xyz 1 i‖ ≤ _
    rw [S3.xyz_one, Pi.zero_apply, sub_zero]
    exact (norm_le_pi_norm _ _).trans (norm_le_rad _)

section
variable [Request] [Design] [Block] [TT.KTheory] [KGeom]
variable {a : WallOsc} {g : Hy GravOsc}

private theorem dim (hl : Reflash (kGraviton a)) (hr : RapLift a g) :
    Ev (∀ q, q ∉ caps (stepR (0.98*Bb)) →
      ‖Grav.polar g g (0,q)‖ ≤ stepR (-0.2*Bb)) := by
  refine ev_forall.mpr fun q => ev_imp.mpr fun h => ?_
  have hq := KSph.reads_of q
  refine ((reads_polar hr (Reads.zero.pair hq)).price_norm_raw_iff.mp (hl.polar.dark _ ?_)
    _ (by price [])).mono fun l => l.le
  intro hp
  have he := hq.xyz.krad.ev_lt (.mon (0.98*Bb)) ((le_abs_self _).trans_lt
    ((price_krad_iff.mpr hp).high (by price [])).abs_lt_mon)
  exact ev_not.mp h (he.mono fun h => caps_mem h.le)

end

private theorem trace_bound {A : CM 3} {b : ℝ} (h : ‖A‖ ≤ b) :
    ‖(Aᴴ * A).trace‖ ≤ 9 * b^2 := by
  have e : 9 * b^2 = ∑ _ : Fin 3, ∑ _ : Fin 3, b^2 := by simp; ring
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply]
  rw [e]
  refine norm_sum_le_of_le _ (fun i _ => norm_sum_le_of_le _ (fun j _ => ?_))
  rw [norm_mul, norm_star, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_entry_le_entrywise_sup_norm A).trans h) _

private theorem trace_cap {r a b : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1)
    {f : S3 → CM 3} (hi : ∀ q ∈ caps r, ‖f q‖ ≤ a) (ho : ∀ q ∉ caps r, ‖f q‖ ≤ b) :
    ‖TT.sliceIP f f‖ ≤ (1024*r^3) * (9*a^2) + area3.real univ * (9*b^2) := by
  have ha : area3.real (caps r) ≤ 1024*r^3 :=
    (measureReal_union_le _ _).trans ((add_le_add (S3.area_closedBall _ r0 r1).2
      (S3.area_closedBall _ r0 r1).2).trans_eq (by ring))
  have hm : MeasurableSet (caps r) :=
    measurableSet_closedBall.union measurableSet_closedBall
  have ia := (integrable_const (μ := area3) (9*a^2)).indicator hm
  have ib := integrable_const (μ := area3) (9*b^2)
  unfold TT.sliceIP
  refine (norm_integral_le_of_norm_le (ia.add ib) (Filter.Eventually.of_forall fun q => ?_)).trans ?_
  · rw [Pi.add_apply]
    by_cases h : q ∈ caps r
    · rw [indicator_of_mem h]
      exact (trace_bound (hi _ h)).trans (le_add_of_nonneg_right (by positivity))
    rw [indicator_of_notMem h, zero_add]
    exact trace_bound (ho _ h)
  · rw [integral_add' ia ib, integral_indicator hm, setIntegral_const, integral_const]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (by positivity)) le_rfl

open scoped ComplexConjugate

local notation "rCap" => (0.98*Bb)
local notation "strong" => (-2.44*Bb)
local notation "faint" => (-0.2*Bb)

section
variable [TT.Theory]

private theorem mass {g : GravOsc} (hg : Grav.State g) (t : ℝ) :
    let f := TT.slice t (Grav.polar g g)
    |(ip2 g (TT.cube g)).re| ≤ ‖TT.sliceIP f f‖ := by
  dsimp only
  rw [TT.Theory.IP_polar hg hg hg hg, norm_mul]
  refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg _) ?_)
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.add_re, Complex.conj_re, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith [Real.two_le_pi]))

section
variable [Request] [Design] [Block]
variable [TT.KTheory] [KGeom] [RawTheory] [RotateTheory] [BridgeTheory]
variable {a : WallOsc} {g : Hy GravOsc}

private theorem detect (hl : Reflash (kGraviton a)) (hr : RapLift a g)
    (hs : SoftZ a) (hd : Deep a) (he : Ev (Grav.State g)) :
    Ev (∃ q ∈ caps (stepR rCap), stepR strong ≤ ‖Grav.polar g g (0,q)‖) := by
  let E := wEnergy a
  let C := wEnergy (wEnergy E) - E
  have hc : RapLift C (TT.cube g) :=
    hr.wEnergy.wEnergy.wEnergy.sub hr.wEnergy
  have rr := (hr.reads_kip2 hc hs (hs.wEnergy.wEnergy.wEnergy.sub hs.wEnergy)).re
  have low : Low (-2*Bb+c 99) (kip2 a C).re := by
    unfold C
    rw [kip2_sub_right, KC.sub_re]
    exact hd.cube.sub (hd.price.high (by price []))
  let A := area3.real univ
  let M := 1024*mon rCap^3 * (9*mon strong^2) + K.real A * (9*mon faint^2)
  have h : High (-2*Bb+c 99) M := by
    apply High.add
    · exact (((Price.ofNat 1024).mul ((Price.mon _).pow _)).mul
        ((Price.ofNat 9).mul ((Price.mon _).pow _))).high (by norm_num; price [])
    · exact ((Price.real _).mul ((Price.ofNat 9).mul ((Price.mon _).pow _))).high
        (by norm_num; price [])
  by_contra hn
  suffices |(kip2 a C).re| ≤ M from (low.of_abs_le (this.trans (le_abs_self _))) h
  have capSmall : Ev (stepR rCap < 1) :=
    (Reads.mon _).ev_lt .one (by rw [← mon_zero]; exact mon_strictAnti (by price []))
  refine rr.abs.le
    ((((Reads.ofNat 1024).mul ((Reads.mon _).pow _)).mul
      ((Reads.ofNat 9).mul ((Reads.mon _).pow _))).add
      ((Reads.real _).mul ((Reads.ofNat 9).mul ((Reads.mon _).pow _)))) ?_
  exact (((ev_not.mpr hn).and he).and ((dim hl hr).and capSmall)).mono fun ⟨⟨no,state⟩,out,small⟩ =>
    (mass state 0).trans (trace_cap (stepR_pos _).le small.le
      (fun q h => le_of_not_ge (fun h' => no ⟨q,h,h'⟩)) out)

end

private theorem free {g : GravOsc} (hg : Grav.State g) : TT.Free (Grav.polar g g) := by
  have h : GravPair.State (g,star g) := ⟨hg, by simpa using hg⟩
  simpa only [GravPair.field, star_star] using TT.Theory.free_field h

private theorem periodic {g : GravOsc} (hg : Grav.State g) (n : ℤ) (x : ESU) :
    Grav.polar g g (x.1 + n*(2*Real.pi), x.2) = Grav.polar g g x := by
  have h : Function.Periodic (fun t : ℝ => Grav.polar g g (t,x.2)) (2*Real.pi) := by
    have e (t : ℝ) (q : S3) : Grav.polar g g (t + Real.pi, -q) = -Grav.polar g g (t,q) :=
      TT.Theory.projective (free hg) (t,q)
    intro t
    have hh : - -x.2 = x.2 := Subtype.ext (neg_neg x.2.val)
    dsimp only
    rw [two_mul, ← add_assoc, ← hh, e, e, hh, neg_neg]
  exact h.int_mul n _

end

open Topology

private theorem near_step [Zoom] {p : ℝ} (hp : 0 < p) : Near (𝓝 0) (stepR p) := by
  rw [Near, Metric.tendsto_nhds]
  intro ε h
  have a : Ev (stepR p < ε) :=
    (Reads.mon _).ev_lt (.real _) ((ExactPrice.real h.ne').low.mon_lt_abs hp |>.trans_eq
      (abs_of_nonneg (Reads.zero.le (.real ε) (.of_forall h.le))))
  exact a.mono fun h => by simpa [Real.dist_eq, abs_of_pos (stepR_pos _)] using h

theorem near_ball [Zoom] {X : Type} [PseudoMetricSpace X] {x y : Hy X} {c : X} {p : ℝ}
    (hx : Near (𝓝 c) x) (hp : 0 < p) (h : Ev (y ∈ closedBall x (stepR p))) : Near (𝓝 c) y :=
  hx.trans_dist (squeeze_zero' (.of_forall (fun _ => dist_nonneg))
    (h.mono fun h => (dist_comm _ _).trans_le h) (near_step hp).tendsto)

private theorem step_lt [Zoom] (c : ℝ) {p q : ℝ} (h : q < p) :
    Ev (c * stepR p < stepR q) :=
  ((Reads.real c).mul (.mon _)).ev_lt (.mon _) ((le_abs_self _).trans_lt
    ((((Price.real _).mul (Price.mon _)).high (by rwa [zero_add])).abs_lt_mon))

local notation "J" => (1.19*Bb)
local notation "U" => (1.2*Bb)

private theorem to_disk {q : Hy S3} (hq : Near (𝓝 1) q) :
    ∃ z : Hy (V 3), Near (𝓝 0) z ∧ Ev ((sph.stereo true).symm z = q) := by
  have h : (1:S3) ∈ (sph.stereo true).source := by
    change 1 + 1 * S3.z 1 ≠ 0
    rw [S3.z_one]; norm_num
  have e : sph.stereo true (1:S3) = 0 := by
    change (sph.denom true (1:S3).val)⁻¹ • S3.xyz 1 = 0
    rw [S3.xyz_one, smul_zero]
  refine ⟨sph.stereo true q, ?_, ?_⟩
  · rw [← e]
    exact hq.map ((sph.stereo true).continuousAt h)
  · exact (hq.mem ((sph.stereo true).open_source.mem_nhds h)).mono
      (fun h => (sph.stereo true).left_inv h)

variable [Request] [Design] [Block]

private theorem spatial_price {z w : Hy (V 3)} (hz : Near (𝓝 0) z)
    (hw : Ev (w ∈ closedBall z (stepR U)))
    {q : Hy S3} (he : Ev ((sph.stereo true).symm z = q)) :
    Price J ((KSph.of ((sph.stereo true).symm w)).val - (KSph.of q).val) := by
  obtain ⟨C,s,hs,lip⟩ := ((sph.contDiff_param (n := 3) true 1).contDiffAt
    (x := 0)).exists_lipschitzOnWith
  have e := ((hz.mem hs).and ((near_ball hz (by price []) hw).mem hs)).and (hw.and he)
  refine ((KSph.reads_of _).ksph_val.sub (KSph.reads_of q).ksph_val).price_norm_raw_iff.mpr
    fun _ h => ?_
  refine (e.and (step_lt C (h.trans (show J < U by price [])))).mono ?_
  rintro _ ⟨⟨⟨hz, hw⟩, near, eq⟩, low⟩
  rw [← eq, ← dist_eq_norm]
  exact ((lip.dist_le_mul _ hw _ hz).trans (mul_le_mul_of_nonneg_left near C.2)).trans_lt low

private theorem time_price {s t : Hy ℝ} (ht : Ev (|t| ≤ Real.pi))
    (hs : Ev (|s-t| ≤ stepR U)) :
    ∃ b c : K, Reads b s ∧ Reads c t ∧ Price J (b-c) := by
  have m : Moderate t := (Moderate.const Real.pi).of_bound
    (.of_abs_le (ht.mono fun h => h.trans (le_abs_self _)))
  have a := (Reads.mon U).moderate.of_bound
    (.of_abs_le (hs.mono fun h => h.trans (le_abs_self _)))
  have b : Moderate s := by simpa using a.add m
  refine ⟨_,_,b.reads,m.reads,(b.reads.sub m.reads).price_raw_iff.mpr fun _ h => ?_⟩
  exact (hs.and (step_lt 1 (h.trans (show J < U by price [])))).mono fun h => h.1.trans_lt (by simpa using h.2)

variable [TT.Theory]

private theorem center {g : Hy GravOsc} (T : Hy ℝ) (he : Ev (Grav.State g))
    (hd : Ev (∃ q ∈ caps (stepR rCap), stepR strong ≤ ‖Grav.polar g g (0,q)‖)) :
    ∃ (t : Hy ℝ) (q : Hy S3) (n : Hy ℤ), Near (𝓝 1) q ∧ Ev (|t| ≤ Real.pi) ∧
      Ev (stepR strong ≤ ‖Grav.polar g g (t,q)‖) ∧ Ev (|t+n*(2*Real.pi)-T| ≤ 10) := by
  have hy : Ev (∃ t : ℝ, ∃ q : S3, q ∈ closedBall 1 (stepR rCap) ∧ |t| ≤ Real.pi ∧
      stepR strong ≤ ‖Grav.polar g g (t,q)‖) := by
    refine (he.and hd).mono ?_
    rintro _ ⟨hg,q,(h|h),lo⟩
    · exact ⟨0,q,h,by simpa using Real.pi_pos.le, lo⟩
    have e : Grav.polar g g (Real.pi,-q) = -Grav.polar g g (0,q) := by
      rw [← zero_add Real.pi]
      exact TT.Theory.projective (free hg) (0,q)
    exact ⟨Real.pi,-q,(dist_neg_one q).trans_le h,(abs_of_pos Real.pi_pos).le,
      by simpa only [e, norm_neg]⟩
  obtain ⟨t,ht⟩ := ev_exists.mp hy
  obtain ⟨q,hq⟩ := ev_exists.mp ht
  have hn : Ev (∃ n : ℤ, |t+n*(2*Real.pi)-T| ≤ 10) := by
    refine .of_forall ?_
    intro
    obtain ⟨n,⟨l,u⟩,-⟩ := existsUnique_add_zsmul_mem_Ico
      (show 0 < 2*Real.pi by positivity) t T
    rw [zsmul_eq_mul] at l u
    exact ⟨n, abs_le.mpr ⟨by linarith,by linarith [Real.pi_le_four]⟩⟩
  obtain ⟨n,h⟩ := ev_exists.mp hn
  exact ⟨t,q,n,near_ball (.const _) (p := rCap) (by price []) (hq.mono And.left),
    hq.mono (fun h => h.2.1), hq.mono (fun h => h.2.2), h⟩

set_option genSizeOf false in
set_option genInjectivity false in
/-- A cube on which the chiral field converges to a nonzero tensor in
the compact frame after rescaling. The time argument `T` here is the
desired disk time; `x` coordinates include actual (possibly very
large) time. -/
structure Flash (T : Hy ℝ) (g : Hy GravOsc)
    (p : Hy (V 4)) (m : Hy ℝ) (C : CM 3) : Prop where
  time : Ev (|p 0 - T| ≤ 10)
  strong_signal : Ev (stepR strong ≤ m)
  nonzero : C ≠ 0
  disk {x : Hy (V 4)} : Ev (x ∈ closedBall p (stepR U)) →
    Near (𝓝 0) (space x) ∧ Near (𝓝 C) (m⁻¹ • Grav.polar g g (ESU.stereo.symm x))

variable [TT.KTheory] [KGeom] [RawTheory] [RotateTheory] [BridgeTheory]

theorem reflected_flash (T : Hy ℝ) {a : WallOsc} {g : Hy GravOsc}
    (hl : Reflash (kGraviton a)) (hr : RapLift a g)
    (hs : SoftZ a) (hd : Deep a) (he : Ev (Grav.State g)) :
    ∃ p m C, Flash T g p m C := by
  obtain ⟨t,q,n,hq,ht,lo,time⟩ := center T he (detect hl hr hs hd he)
  obtain ⟨z,hz,ze⟩ := to_disk hq
  let p : Hy (V 4) := vecT (t+n*(2*Real.pi)) z
  let v : Hy (CM 3) := Grav.polar g g (t,q)
  let m : Hy ℝ := ‖v‖
  have mp : Ev (0 < m) := lo.mono fun h => (stepR_pos _).trans_le h
  have unit : Ev (m⁻¹ • v ∈ sphere 0 1) :=
    mp.mono fun h => by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h)]
      exact inv_mul_cancel₀ h.ne'
  obtain ⟨C,big,near⟩ := (isCompact_sphere _ _).exists_near unit
  refine ⟨p,m,C,time,lo,fun e => by simp [e] at big,?_⟩
  intro x hx
  have hw : Ev (space x ∈ closedBall z (stepR U)) := hx.mono fun h => by
    rw [← space_vecT (t+n*(2*Real.pi)) z, mem_closedBall,
      dist_pi_le_iff (stepR_pos _).le]
    exact fun i => (dist_le_pi_dist x p i.succ).trans h
  refine ⟨near_ball hz (by price []) hw, ?_⟩
  let s : Hy ℝ := x 0 - n*(2*Real.pi)
  let y : Hy S3 := (sph.stereo true).symm (space x)
  have hs : Ev (|s-t| ≤ stepR U) := hx.mono fun h => by
    rw [show s-t = x 0 - p 0 by simp only [p, s, vecT_zero]; ring]
    exact (dist_le_pi_dist x p 0).trans h
  obtain ⟨_,_,bs,bt,dp⟩ := time_price ht hs
  have rr := (reads_polar hr (bs.pair (KSph.reads_of y))).sub
    (reads_polar hr (bt.pair (KSph.reads_of q)))
  have hp := rr.price_norm_raw_iff.mp (hl.polar.variation _ _ dp (spatial_price hz hw ze))
    (strong+0.05*Bb) (by price [])
  refine near_ball near (p := 0.05*Bb) (by price []) ?_
  refine ((hp.and he).and (mp.and lo)).mono ?_
  rintro _ ⟨⟨d,hg⟩,hm,hm'⟩
  have e : Grav.polar g g (ESU.stereo.symm x) = Grav.polar g g (s,y) := by
    rw [← periodic hg n (s,y), ESU.stereo_symm]
    congr 2
    exact (sub_add_cancel _ _).symm
  rw [e, mem_closedBall, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hm), inv_mul_le_iff₀ hm]
  rw [stepR_add] at d
  exact d.le.trans (mul_le_mul_of_nonneg_right hm' (stepR_pos _).le)

end

/-!
# Disk Weyl meters

Convert the linear cube signal to disk components and combine with
the metric-level statements.
-/

open Ultra Wave Ext Matrix Topology WCart
open scoped Matrix.Norms.Elementwise

private def color : CM 3 →ₗ[ℝ] R4 ℝ where
  toFun A := pack (A.map Complex.re) (-(A.map Complex.im))
  map_add' A B := by
    rw [← pack_add, ← neg_add]
    rfl
  map_smul' t A := by
    simp only [RingHom.id_apply, ← pack_smul, smul_neg]
    congr 1
    · ext; simp
    · congr 1; ext; simp

theorem near_defZ {x : Hy (V 4)} (hx : Near (𝓝 0) (space x)) :
    Near (𝓝 1) (defZ x) := by
  have h : sph.factor (0 : V 3) - 1 = 1 := by norm_num [sph.factor]
  rw [← h]
  exact (hx.map (sph.contDiff_factor 1).continuous.continuousAt).tendsto.sub_const _

variable [Hyp.API]

private theorem near_coframe {x : Hy (V 4)} (hx : Near (𝓝 0) (space x)) :
    Near (𝓝 (Hyp.coframe (0 : V 4))) (Hyp.coframe x) := by
  let y : Hy (V 4) := vecT 0 (space x)
  have hy : Near (𝓝 0) y := by
    refine tendsto_pi_nhds.mpr (Fin.cases ?_ (fun i => ?_))
    · exact tendsto_const_nhds
    · simp only [y, vecT_succ]
      exact tendsto_pi_nhds.mp hx i
  refine (hy.map (Cal.niceM_real.mp (Hyp.nice_coframe _)).continuousAt).congr ?_
  exact .of_forall (by
    intro
    simp only [Hyp.coframe, Hyp.axes, Collar.z, show Collar.tail y = Collar.tail x from
      space_vecT ..])

private theorem near_disk {x : Hy (V 4)} (hx : Near (𝓝 0) (space x))
    {r : Hy (R4 ℝ)} {R : R4 ℝ} (hr : Near (𝓝 R) r) :
    Near (𝓝 (WCart.disk (0 : V 4) R)) (WCart.disk x r) := by
  have c : Continuous (fun p : Mat 4 4 × R4 ℝ => WCart.pull p.1 p.2) := by
    unfold WCart.pull
    fun_prop
  exact ((near_coframe hx).prodMk hr).map c.continuousAt

private theorem disk_color_ne {C : CM 3} (h : C ≠ 0) :
    WCart.disk (0 : V 4) (color C) ≠ 0 := by
  intro e
  have hz : pack (C.map Complex.re) (-(C.map Complex.im)) = 0 :=
    show color C = 0 by rw [← frameR_disk (0 : V 4) (color C), e, frameR, WCart.pull_zero]
  apply h
  have a := congrArg electric hz
  have b := congrArg magnetic hz
  rw [electric_pack] at a
  rw [magnetic_pack] at b
  refine Matrix.ext fun i j => Complex.ext ?_ ?_
  · exact congrArg (fun x : Mat 3 3 => x i j) a
  · exact neg_eq_zero.mp (congrArg (fun x : Mat 3 3 => x i j) b)

open ZoomCalc

variable [Request] [Design] [Block]

theorem Flash.lin {T : Hy ℝ} {g : Hy GravOsc} {p : Hy (V 4)} {m : Hy ℝ} {C} (h : Flash T g p m C)
    {a b : Hy Rep} (hi : Ev (Delay.Input g a b)) :
    ∃ R : R4 ℝ, R ≠ 0 ∧ ∀ x : Hy (V 4), Ev (x ∈ Metric.closedBall p (stepR (1.2*Bb))) →
      Near (𝓝 R) (m⁻¹ • EE.Spot.linWeyl bg a x) := by
  refine ⟨_, disk_color_ne h.nonzero, fun x hx => ?_⟩
  obtain ⟨sx, fy⟩ := h.disk hx
  have z := near_defZ sx
  have n := near_disk sx (fy.map color.continuous_of_finiteDimensional.continuousAt)
  have ny := z.tendsto.smul n.tendsto
  rw [one_smul] at ny
  refine ny.congr' ?_
  have zp : Ev (0 < defZ x) := z.mem (Ioi_mem_nhds zero_lt_one)
  change Ev (defZ x • WCart.disk x (color (m⁻¹ • Grav.polar g g (ESU.stereo.symm x))) = _)
  refine (hi.and zp).mono ?_
  rintro _ ⟨hi,zp⟩
  rw [hi.wave x zp, map_smul, disk_smul, smul_comm]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
