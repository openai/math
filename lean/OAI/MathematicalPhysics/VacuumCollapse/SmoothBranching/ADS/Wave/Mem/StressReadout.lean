module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Cylinder.StressEnergy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemFreight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ImagePigment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Stress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTruncSingle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBeamAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeGradient
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.LatticeFace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Stress expansion for actual ordinary cells

Reflecting proof, ADS and following transverse and
longitudinal calculations. Here we obtain the stress recipe by
combining principal estimates with cylinder estimates for actual
profiles.

* `Reel.Station.stress_body`: express the stress of interest as a
  combination of the horizontal and axial body stresses.
  `Reel.Sweep.after_stress` gives analytic dependence along tuning arcs.
* `Tone.Concert.reading`: in a cone of prices including both regimes
  of interest, get the actual stress estimates from (a) cylinder
  estimates, (b) image/tilt estimates, (c) principal model and tilt test.
* `Tone.Screened.belt`, `.pol`: regime conclusions on stress.
* `Tone.Screened.rem_speck`: linearization error for the transverse
  coefficient. Use actual stress at a reference configuration to get
  a regular choice, with just secant estimates on the Hartree side.
* `Tone.providesStress`: final recipe.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section
open scoped KArith

section
open ZoomCalc Ultra Set Matrix Cylinder
open scoped ZFast

variable [Request] [Design] [Block] [Loom] [Through]

namespace Stem

structure Readout (x : Stem) : Prop where
  density : EvenZ 1.1 x.bodyρ
  moment : RegularZ 1.1 x.bodyImpact univ
  tangent (n : KS2) : n.1 ⬝ᵥ x.bodyImpact n = 0
  price : Price (-(c 25 : ℝ)) x.bodyρ

section
omit [Through]
variable [SingleTheory] [FitTheory] [KmanTheory]
open SingleTheory

lemma Ready.readout {x : Stem} {p} (h : x.Ready false p) : x.Readout := by
  let r := x.can.frm
  let f := KS2.rotate r
  have house := h.deck.housed le_rfl
  have plain := (h.fits.X.cased house).plain
  have tri := (moments.fits house (fun a => (a h.lam).elim) h.fits.X).weaken h.deck.tier.2
  have fit := KS2.rot_tight r
  have pull := tri.third.pre fit (by norm_num) (mapsTo_univ ..)
  constructor
  · refine ⟨fun n => ?_, tri.first.reg.pre fit (by norm_num) (mapsTo_univ ..)⟩
    change x.ρ (f (-n)) = _
    rw [show f (-n) = -(f n) from Subtype.ext (mulVec_neg n.val r.rotate)]
    exact tri.first.even _
  · refine .pi fun a => ?_
    unfold bodyImpact mulVec dotProduct
    exact .sum fun i _ => (.const _ : RegularZ ..).mul (pull.apply i)
  · intro n
    rw [bodyImpact, dotProduct_mulVec, vecMul_transpose]
    exact moments.tangent _ plain (f n)
  · have pl : Price 0 x.lam := h.lam ▸ .zero
    have px : Price (-(c 24 : ℝ)) x.X := h.price.1.2.2.2.2.2
    have pt := (Trio.price_iff.mp (moments.price plain le_rfl pl px)).1
    exact fun n => (pt.apply (f n)).mono (by unfold Single.fee; price [])

end

def bodyStress (x : Stem) : Fin 3 → K := Through.stressVec x.bodyρ x.bodyImpact

lemma Ready.stress_frame [PressFrame] {x : Stem} {p} (h : x.Ready false p) :
    x.stress = (x.can.frm.rotate 2) ⬝ᵥ x.bodyStress := by
  have a : x.toBud.Air := ⟨_, _, _, _, h.deck, le_rfl, h.fits⟩
  exact congrFun (PressFrame.frame a x.can.frm) 2

lemma Film.arc_bodyStress [ThroughTheory] [IntegrationTheory] [KmanTheory] [KBridgeTheory]
    {x : K → Stem} (h : Film x) (hn : ∀ t ∈ delta, (x t).Readout) :
    Arc (fun t => (x t).bodyStress) := by
  intro i
  have hr : (0:ℝ) ≤ 1.1 := by norm_num
  have den := fun t ht => (hn t ht).density.reg
  have reg := fun t ht => (den t ht).op (kRderiv i) hr
  have pri := fun t ht => GradCalc.price_deriv hr (den t ht) (hn t ht).price i
  have good := Through.smooth_poisson
  have ph := fun t ht => (good.good 0).reg hr (reg t ht)
  have go := KS2.grad_arc hr ph (good.arc hr (.const 0) (by simp) (GradCalc.arc_deriv hr den h.ρ i)
    reg pri)
  apply arc_integralZ
  · intro n _
    exact .sum fun j _ => ((h.impact.apply n).apply j).mul ((go.apply n).apply j)
  · intro t ht
    have ga := KS2.grad_reg hr (ph t ht)
    have m := (hn t ht).moment
    apply Lifts.integrableZ
    exact .sum fun j _ => (m.apply j).liftsOn.mul (ga.apply j).liftsOn

end Stem

namespace Reel
open WGeo Hart Tone

variable [Book] [Prime] [Limit] [Selection] [Hart.Theory]
variable [PressFrame]

lemma Station.stress_body {p : Reel} (h : p.Station 0) :
    p.stress 0 = p.s * (p.stem 0).bodyStress 0 + p.c * (p.stem 0).bodyStress 2 := by
  rw [Reel.stress, h.ready.stress_frame]
  change (p.pose 0).rotate 2 ⬝ᵥ _ = _
  have pose : (p.pose 0).rotate 2 = arr3 p.s 0 p.c :=
    (funext (vertical_az 0 p.frm)).trans
      (funext (vertical_frame h.reach.circle (by linarith only [h.reach.cosine])))
  rw [pose, dotProduct, Fin.sum_univ_three]
  simp

variable [Deck] [Image] [SingleTheory] [FitTheory] [KmanTheory] [KBridgeTheory]
variable [ThroughTheory] [IntegrationTheory]

lemma Sweep.after_stress [ArcTheory] {p : K → Reel} (h : Sweep 3 p) :
    After (fun t => (p t).stress 0) := by
  have sta (t) (ht : t ∈ patch) := Deck.station (h.reach _ (patch_subset ht)) 0
  have u (i) : After (fun t => ((p t).stem 0).bodyStress i) :=
    ((h.film 0).arc_bodyStress (fun _ ht => (sta _ (mul_mem_patch ht)).ready.readout)).apply i
  exact (((After.of_arc h.s.arc).mul (u 0)).add ((After.of_arc h.c.arc).mul (u 2))).congr
    fun t ht => (sta t ht).stress_body.symm

end Reel
end

/-! ## Bands -/

section
namespace Reel
open ZoomCalc Ultra Set Tone Cylinder WGeo Hart
open scoped ZFast

variable [Request] [Design] [Block]

namespace StageStress
open scoped ZPatch

def cutoff : K := mon (-flare)

/-- Profile regularity, without estimates. -/
structure Line (f : K → K → K) : Prop where
  patch : PatchZ (Function.uncurry f) univ
  per (y) : PeriodicAngle (f y)
  out (y φ) : cutoff ≤ |y| → f y φ = 0

lemma cutoff_pos : 0 < cutoff := mon_pos _

lemma cutoff_width : Price (-flare) cutoff := Price.mon _

lemma inside {y : K} (hy : Price 0 y) : |y| < cutoff := by
  rw [← abs_of_pos cutoff_pos]
  exact (hy.high (neg_neg_of_pos flare_pos)).abs_lt (ExactPrice.mon _).low

private lemma small {a : K} (h : High 0 a) : |a| < 1 :=
  (h.abs_lt ExactPrice.one.low).trans_eq abs_one

private lemma declamp {z φ : K} (h : High 0 ((KS2.longitude φ z).1 2)) :
    (KS2.longitude φ z).1 2 = z := by
  rw [KS2.longitude_val', arr3_2] at *
  have lr := abs_lt.mp (small h)
  rw [min_eq_right_of_lt ((min_lt_iff.mp lr.2).resolve_left (lt_irrefl _))]
  exact max_eq_right_of_lt ((lt_max_iff.mp ((lt_min_iff.mp lr.1).2)).resolve_left (lt_irrefl _))

variable [Selection] {p : Reel}

lemma gap (h : p.Reach) : flare < p.r := lt_of_lt_of_le (by unfold flare; price []) h.r_lo

lemma bandHeight {y : K} (h : p.Reach) (hy : |y| ≤ cutoff) : High 0 (p.ell*y) :=
  (h.ell_price.price.mul (price_in cutoff_width hy)).high (sub_pos.mpr (gap h))

lemma line [GenericTheory] [ArcTheory] [ElemTheory] [KmanTheory]
    (h : p.Reach) {f : K → K → K}
    (hf : PatchZ (Function.uncurry f) (aisle p.ell ×ˢ univ))
    (pr : ∀ y, PeriodicAngle (f y))
    (z : ∀ y φ, cutoff ≤ |y| → f y φ = 0) : Line f :=
  ⟨patch_confined hf fun y φ hn => bandHeight h (le_of_not_ge fun le => hn (z y φ le)), pr, z⟩

variable [Book] [Loom] [Prime] [Through] [Limit] [Theory]
variable [Image] [Deck]
variable (h : p.Reach)
include h

lemma outside (y φ : K) (hy : cutoff ≤ |y|) :
    (p.stem 0).bodyρ (KS2.longitude φ (p.ell*y)) = 0 ∧
    (p.stem 0).bodyImpact (KS2.longitude φ (p.ell*y)) = 0 := by
  by_contra a
  have w : Price p.r ((KS2.longitude φ (p.ell*y)).1 2) :=
    (Deck.station h 0).portrait.support _ (not_and_or.mp a)
  rw [declamp (w.high (flare_pos.trans (gap h)))] at w
  have b := w.div h.ell_price.low
  rw [mul_div_cancel_left₀ _ h.ell_pos.ne', sub_self] at b
  exact (inside b).not_ge hy

variable [KmanTheory] [SingleTheory] [FitTheory]

omit [Image] in
lemma readout : (p.stem 0).Readout := (Deck.station h 0).ready.readout

variable [GenericTheory] [ArcTheory] [ElemTheory]

omit [Image] in
lemma patch_impact :
    PatchZ (fun a => (p.stem 0).bodyImpact (loc p.ell a.1 a.2)) (aisle p.ell ×ˢ univ) :=
  (readout h).moment.smoothZ.patchZ.comp (patch_loc _) (mapsTo_univ ..)

lemma q_line : Line ((p.stem 0).bandQ p.ell) := by
  apply line h
  · exact .mul (.const _) ((readout h).density.reg.smoothZ.patchZ.comp
      (patch_loc p.ell) (mapsTo_univ ..))
  · intro y φ n hn
    rw [Stem.bandQ, Angle.band, Angle.band, mul_comm _ n, KS2.longitude_int _ _ hn]
  · intro y φ hy
    rw [Stem.bandQ, Angle.band, (outside h y φ hy).1, mul_zero]

lemma u_line : Line ((p.stem 0).bandU p.ell) := by
  apply line h
  · have e : PatchZ (fun a => arr3 (-K.sin a.2) (K.cos a.2) 0) (aisle p.ell ×ˢ univ) := by
      zpatch
    exact .div (.mul (.const _) (e.dot (patch_impact h)))
      ((patch_rim p.ell).comp PatchZ.id.fst (fun _ ha => ha.1)) (fun _ ha => (rim_pos ha.1).ne')
  · intro y φ n hn
    rw [Stem.bandU, Angle.bandU, Angle.bandU, mul_comm _ n, KS2.longitude_int _ _ hn,
      K.sin_add_int_mul_two_pi _ hn, K.cos_add_int_mul_two_pi _ hn]
  · intro y φ hy
    rw [Stem.bandU, Angle.bandU, (outside h y φ hy).2, dotProduct_zero, mul_zero, zero_div]

lemma v_line : Line ((p.stem 0).bandL p.ell) := by
  apply line h
  · exact ((patch_impact h).apply 2).div (.const 2) (by norm_num)
  · intro y φ n hn
    rw [Stem.bandL, Angle.bandL, Angle.bandL, mul_comm _ n, KS2.longitude_int _ _ hn]
  · intro y φ hy
    rw [Stem.bandL, Angle.bandL, (outside h y φ hy).2, Pi.zero_apply, zero_div]

end StageStress
end Reel
end

/-! ## Pricing

Both regimes we use are in the cone `inclination ≤ height`.
Thus the displacement exponent is
`D = r - height + inclination`. We can recover an additional factor
in forcing errors away from the edge of the cone.
-/

section
namespace Tone
open ZoomCalc Ultra Reel Hart
open scoped ZFast

variable [Request] [Design] [Block]

namespace ScreenCost

variable (p : Reel)

/-- Accuracy after charging the image loss. -/
def acc : ℝ := p.r - p.height + p.inclination - 40*flare

/-- Extra gain, tapering towards the cone boundary. -/
def g : ℝ := min (p.height - p.inclination) (2000*flare)

/-- Price of longitude derivatives. -/
def n : ℝ := min p.height (p.inclination + 2*a₀/5)

/-- Unified price on the stress error. -/
def net : ℝ := acc p + g p + p.inclination - 3*flare

lemma size_pos : 0 < p.size :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) plume_pos

lemma exact_val {x : K} (hx : x ≠ 0) : ExactPrice (valZ x).toReal x := by
  obtain ⟨r,h⟩ := exists_exact hx
  rw [exactPrice_iff_valZ.mp h, EReal.toReal_coe]
  exact h

lemma exact_size : ExactPrice p.inclination p.size := exact_val (size_pos p).ne'

lemma cost_s : Price p.inclination p.s :=
  (exact_size p).price.of_abs_le
    ((le_add_of_nonneg_right plume_pos.le).trans (le_abs_self p.size))

lemma i_upper : p.inclination ≤ 1-a₀ :=
  (exact_size p).price.le (plume_price.low.of_abs_le (by
    rw [abs_of_pos plume_pos, abs_of_pos (size_pos p)]
    exact le_add_of_nonneg_left (abs_nonneg _)))

lemma cost_of {q : ℝ} {x y : K} (h : Price q y) (k : x ≲ₖ[thin] y) : Price q x :=
  price_iff_kbound.mpr (k.trans (price_iff_kbound.mp h))

lemma budget {q : ℝ} {x y : K} (h : Price q x) (k : Low q y) : x ≲ₖ[thin] y :=
  (price_iff_kbound.mp h).trans (low_iff_kbound.mp k)

variable [Selection] {p} (h : p.Reach)
include h

lemma cost_c : Price 0 p.c := by
  refine Price.one.of_abs_le (sq_le_sq.mp ?_)
  rw [one_pow, ← h.circle]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma i_lower : 0 ≤ p.inclination := by
  have s : Price 0 p.s := by
    refine Price.one.of_abs_le (sq_le_sq.mp ?_)
    karith [h.circle, sq_nonneg p.c]
  exact (s.abs.add (plume_price.price.mono (by price []))).le (exact_size p).low

lemma exact_k : ExactPrice (-p.height) p.k := by
  simpa [height] using exact_val h.k_ne

lemma inv_k : ExactPrice p.height p.k⁻¹ := by simpa using (exact_k h).inv

lemma cost_w : Price (-p.height) p.w :=
  cost_of (exact_k h).price (h.tube.mono haze_le_thin)

lemma h_upper : p.height ≤ 1-a₀/2 := by
  linarith only [h.k_price.le (exact_k h).low]

lemma h_lower : 0 ≤ p.height := by
  simpa using (cost_of (exact_k h).price (h.k_large.bound.mono haze_le_thin)).le ExactPrice.one.low

lemma exact_mass : ExactPrice 0 p.σ := by
  have lo : ExactPrice 0 (0.5 : K) := by
    have b : ExactPrice 0 (2 : K) := by
      simpa only [map_ofNat] using ExactPrice.real (by norm_num : (2:ℝ) ≠ 0)
    rw [show (0.5 : K) = 2⁻¹ by norm_num]
    simpa using b.inv
  have pos : 0 < p.σ := lt_of_lt_of_le (by norm_num) h.mass.1
  constructor
  · refine (Price.ofNat 2).of_abs_le ?_
    rw [abs_of_pos pos]; exact h.mass.2.trans (le_abs_self _)
  refine lo.low.of_abs_le ?_
  rw [abs_of_pos (by norm_num : (0:K) < 0.5)]
  exact h.mass.1.trans (le_abs_self _)

end ScreenCost
open ScreenCost

variable [Selection]

structure Concert (p : Reel) : Prop where
  reach : p.Reach
  cone : p.inclination ≤ p.height
  tuned : Price (g p) p.j

namespace Concert

variable {p : Reel} (h : Concert p)
include h

lemma g_nonneg : 0 ≤ g p :=
  le_min (sub_nonneg.mpr h.cone) (by linarith only [flare_pos])

omit [Selection] h in
lemma g_i : g p + p.inclination ≤ n p := by
  refine le_min ((le_sub_iff_add_le ..).mp (min_le_left ..)) ?_
  rw [add_comm]
  exact add_le_add (le_refl _) ((min_le_right ..).trans (by unfold flare; price []))

lemma g_n : g p ≤ n p :=
  (le_add_of_nonneg_right (i_lower h.reach)).trans g_i

lemma n_d : n p ≤ acc p :=
  (min_le_right ..).trans (by unfold acc flare; price [h_upper h.reach, h.reach.r_lo])

omit [Selection] h in
lemma cap : acc p + g p ≤ p.r := by
  unfold acc; linarith only [flare_pos, show g p ≤ _ from min_le_left ..]

lemma D : p.meter.D = p.r - p.height + p.inclination :=
  min_eq_right (by linarith only [h.cone] : _ ≤ p.r)

lemma accuracy : p.meter.D - 40*p.meter.H = acc p := by rw [h.D]; rfl

lemma accuracy_tilt : acc p + g p ≤ p.meter.R - 40*p.meter.H := by
  change _ ≤ min p.r (p.meter.D + 2000*flare) - 40*flare
  rw [h.D]
  unfold acc
  apply le_sub_iff_add_le.mpr
  exact le_min (by linarith only [show g p ≤ _ from min_le_left ..])
    (by linarith only [show g p ≤ _ from min_le_right ..])

lemma accuracy_slope : n p ≤ p.meter.B - 40*p.meter.H := by
  change _ ≤ min (min p.meter.D (p.r + p.inclination - (1-a₀)))
    (p.meter.D - (p.r-p.height) + p.r - (1-a₀)) - 40*flare
  rw [h.D]
  have k : n p + 40*flare ≤ p.r + p.inclination - (1-a₀) := by
    unfold flare
    price [h.reach.r_lo, show n p ≤ _ from min_le_right ..]
  exact le_sub_iff_add_le.mpr (le_min (le_min (le_sub_iff_add_le.mp h.n_d) k)
    (by linarith only [k]))

lemma center : Price (g p) (|p.j| + |p.k|⁻¹) := by
  rw [← abs_inv]
  exact h.tuned.abs.add ((inv_k h.reach).price.abs.mono (h.g_n.trans (min_le_left ..)))

end Concert
end Tone
end

/-! ## Comparing stresses -/

section
namespace Tone
open ZoomCalc Ultra Reel Hart Cylinder ScreenCost
open Reel.StageStress
open scoped ZFast

variable [Request] [Design] [Block]

lemma Still.out {f : K → K → K} (hf : Still f) (y φ : K) (hy : cutoff ≤ |y|) :
    f y φ = 0 :=
  by_contra fun a => (inside (hf.support a)).not_ge hy

variable [Selection] {p : Reel}

lemma TuneLine.ink (h : p.Reach) {f : K → K → K} (hf : TuneLine p f) :
    Ink cutoff (n p) f where
  smooth := hf.smooth.patchZ
  per := hf.periodic
  value := hf.value
  slope y φ := (cost_of (inv_k h).price (hf.slope y φ)).mono (min_le_left ..)
  out := hf.out

namespace Concert
variable (h : Concert p)
include h

lemma value_diff {a f t} (k : ImageEstimate p.meter a f t) (y φ : K) :
    Price (acc p) (a y φ - f y φ) := by
  rw [← h.accuracy]
  exact (k.val.apply y).apply φ

lemma tilt_diff {a f t} (k : ImageEstimate p.meter a f t) (y φ : K) :
    Price (acc p + g p) (a y φ - f y φ - t y φ) :=
  ((k.tilt.apply y).apply φ).mono h.accuracy_tilt

lemma n_nonneg : 0 ≤ n p := h.g_nonneg.trans h.g_n

lemma ink [ArcTheory] [GenericTheory] {a f t} (k : ImageEstimate p.meter a f t)
    (hf : TuneLine p f) (ha : StageStress.Line a) : Ink cutoff (n p) a := by
  refine ⟨ha.patch, ha.per, ?_, ?_, ha.out⟩
  · intro y φ
    have e := (h.value_diff k y φ).mono (h.n_nonneg.trans h.n_d)
    simpa using e.add (hf.value y φ)
  · intro y φ
    have u := hf.ink h.reach
    have da := ((patch_row ha.patch y).holAt (Set.mem_univ φ)).hasDifZ 1
    have df := ((patch_row u.smooth y).holAt (Set.mem_univ φ)).hasDifZ 1
    obtain ⟨r,dr⟩ := da.sub df (n p)
    have w := dr _ (Price.mon r) (mon_pos r).ne'
    rw [smul_eq_mul, smul_eq_mul, mul_one, ← div_eq_inv_mul] at w
    have z := ((k.lip y φ (mon r)).mono h.accuracy_slope).sub w
    simp only [Pi.sub_apply, sub_sub_cancel] at z
    simpa using z.add (u.slope y φ)

end Concert

open WGeo

variable [Book] [Loom] [Prime] [Through] [Limit] [Theory]

structure Album (p : Reel) where
  concert : Concert p
  center : K → K
  photo : Picture p (p.front 0) ((p.front 0).resolvent true (-(p.front 0).tilt)) center

namespace Album
variable [Image] [Deck]
variable [FitTheory] [SingleTheory]
variable [KmanTheory] [ArcTheory] [GenericTheory] [ElemTheory]
variable [ThroughTheory] [IntegrationTheory] [KBridgeTheory]

variable (b : Album p)

def test : Test :=
  have h := b.concert
  have hp := h.reach
  have rho := (readout hp).density
  have i := (Deck.station hp 0).portrait
  have q := h.ink i.bandQ b.photo.paint (q_line hp)
  {
    Y := cutoff
    ell := p.ell
    r := p.r
    a := flare
    n := n p
    a_nonneg := flare_pos.le
    thin := gap hp
    gain := h.n_nonneg
    ell_pos := hp.ell_pos
    cost := hp.ell_price.price
    Y_pos := cutoff_pos
    width := cutoff_width
    q := (p.stem 0).bandQ p.ell
    u := (p.stem 0).bandU p.ell
    v := (p.stem 0).bandL p.ell
    q_ink := q
    u_ink := h.ink i.bandU b.photo.u (u_line hp)
    v_ink := h.ink i.bandL b.photo.l (v_line hp)
    p := Through.poisson (p.stem 0).bodyρ
    μ := integralZ kProb2 (p.stem 0).bodyρ
    smooth := ((Through.smooth_poisson.good 0).smooth rho.reg.smoothZ).patchZ
    mass := by
      rw [← add_zero (-flare)]
      exact price_mass hp.ell_pos (small (bandHeight hp (abs_of_pos cutoff_pos).le)) cutoff_width
        rho.reg.liftsOn (fun y φ hy => (outside hp y φ hy).1) q.value
    lap := by
      intro y φ _
      rw [Through.lap_poisson rho, Stem.bandQ, Angle.band, loc]
      karith
  }

lemma body_stress (i : Fin 3) : (p.stem 0).bodyStress i = b.test.stress i := by
  have hp := b.concert.reach
  have u := readout hp
  rw [Stem.bodyStress, Through.stressVec,
    (Through.smooth_poisson.good 0).deriv u.density.reg.smoothZ]
  exact stress_eq b.test u.moment.smoothZ.patchZ u.tangent
    (fun y φ hy => (outside hp y φ hy).2) (fun _ _ => rfl) (fun _ _ => rfl) i

def copy : Copy b.test :=
  have h := b.concert
  have hp := h.reach
  have i := (Deck.station hp 0).portrait
  have k := b.photo
  let s := p.front 0
  let t := s.resolvent true (-s.tilt)
  {
    d := acc p
    g := g p
    g_nonneg := h.g_nonneg
    g_le := h.g_n
    gain_le := h.n_d
    cap := Concert.cap
    q := s.paint 0 0
    u := s.paintU 0 0
    v := s.paintL 0 0
    q_ink := k.paint.ink hp
    u_ink := k.u.ink hp
    v_ink := k.l.ink hp
    q_half := k.paint.half
    u_half := k.u.half
    v_half := k.l.half
    low := fun y φ => (cost_of (inv_k hp).price (k.rise y φ)).mono (min_le_left ..)
    dq := h.value_diff i.bandQ
    du := h.value_diff i.bandU
    dv := h.value_diff i.bandL
    C := b.center
    U := s.traceU 0 t
    V := s.traceL 0 t
    lift_C := k.center
    lift_U := k.traceU.lifts
    lift_V := k.traceL.lifts
    out_U := k.traceU.out
    out_V := k.traceL.out
    symmetry := k.even
    centered := fun y φ => cost_of h.center (k.value y φ)
    trace_U := h.tilt_diff i.bandU
    trace_V := h.tilt_diff i.bandL
  }

end Album

def lyric (p : Reel) : K :=
  Dens.beat (chord ((p.front 0).paintU 0 0)) (chord ((p.front 0).paint 0 0))

/-- Coefficient from asymmetric response at the Hartree level. -/
def asym (p : Reel) : K := Hart.Theory.stress p.freq p.z

structure Reading (p : Reel) : Prop where
  frame : p.stress 0 = p.s * (p.stem 0).bodyStress 0 + p.c * (p.stem 0).bodyStress 2
  side : Price (acc p + g p - 3*flare)
    ((p.stem 0).bodyStress 0 - p.σ^2 * p.ell * p.w * p.s * asym p)
  axial : Price (net p) ((p.stem 0).bodyStress 2 - lyric p)
  axial_size : Price (2*n p - 3*flare) ((p.stem 0).bodyStress 2)

variable [Image] [Deck] [PressFrame]
variable [FitTheory] [SingleTheory]
variable [KmanTheory] [ArcTheory] [GenericTheory] [ElemTheory]
variable [ThroughTheory] [IntegrationTheory] [KBridgeTheory] [FourierTheory]
variable [Poster]

theorem Concert.reading (h : Concert p) : Reading p := by
  have hp := h.reach
  obtain ⟨q,hq⟩ := Poster.picture hp
  let b : Album p := ⟨h, q, hq⟩
  refine ⟨(Deck.station hp 0).stress_body, ?_, ?_, ?_⟩
  · rw [b.body_stress]
    apply b.copy.side.sub_trans
    change Price (acc p + g p - 3*flare) _
    have e := (((hp.ell_price.price.mul (cost_w hp)).mul (cost_s p)).mul h.center)
    exact (cost_of e hq.accent).mono (by unfold acc; linarith only [flare_pos])
  · rw [b.body_stress]
    refine b.copy.axial.mono ?_
    change net p ≤ acc p + n p - 3*flare
    unfold net; linarith only [Concert.g_i (p := p)]
  · rw [b.body_stress]
    exact b.test.axial_size (h.n_d.trans ((le_add_of_nonneg_right h.g_nonneg).trans Concert.cap))

end Tone
end

/-! ## Regimes

Specialize the conical reading to each regime. Leave the transverse
coefficient unspecified up to power gain; we will choose with good
regularity.
-/

section
namespace Tone
open ZoomCalc Ultra Hart Reel WGeo ScreenCost
open scoped ZFast

namespace ScreenCost

variable [Request] [Design] [Block]

/-- Scale from the transverse stress test, including both sine factors. -/
def skewRate (p : Reel) : ℝ :=
  p.r - p.height + 2*p.inclination

/-- Overall scale, when also using the longitudinal stress test. -/
def dualRate (p : Reel) : ℝ :=
  min (skewRate p) (3*p.height)

/-- If the sine is appreciable at valuation scale. -/
lemma i_eq [Selection] {p : Reel} (hp : p.Reach) (h : Low 0 p.s) :
    p.inclination = 0 :=
  le_antisymm ((cost_s p).le h) (i_lower hp)

variable [Selection] [Limit] [Theory] {p : Reel}

lemma belt_i (h : Belt p) : p.inclination = 0 := by
  apply i_eq h.reach
  rw [low_iff_kbound, mon_zero]
  exact h.sine.2.up

lemma belt_concert (h : Belt p) : Concert p := by
  have i := belt_i h
  refine ⟨h.reach, by rw [i]; exact h_lower h.reach, ?_⟩
  have t := (cost_of Price.one h.jk.up).div (exact_k h.reach).low
  rw [mul_div_cancel_right₀ _ h.reach.k_ne, zero_sub, neg_neg] at t
  apply t.mono
  unfold g
  rw [i, sub_zero]
  exact min_le_left ..

lemma belt_target (h : Belt p) : 500*flare + dualRate p ≤ net p := by
  unfold dualRate skewRate net acc g
  rw [belt_i h]
  unfold flare; price [h.reach.r_lo]

lemma belt_low (h : Belt p) : Low (dualRate p) (p.ell * |p.k| + 1/|p.k|^3) := by
  have a := h.reach.ell_price.low.mul (exact_k h.reach).abs.low
  have b := (exact_k h.reach).abs.pow 3 |>.inv.low
  rw [one_div]
  unfold dualRate skewRate
  rw [belt_i h, mul_zero, add_zero]
  have pos := h.reach.ell_pos
  rcases min_choice (p.r - p.height) (3*p.height) with e|e <;> rw [e]
  · refine a.of_abs_le ?_
    rw [abs_of_nonneg (by positivity)]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_abs_self _)
  · norm_num at b
    refine b.of_abs_le ?_
    rw [abs_of_nonneg (by positivity)]
    exact (le_add_of_nonneg_left (by positivity)).trans (le_abs_self _)

lemma pol_h (h : Pol p) : p.height = 1-a₀/2 := by
  have w := cost_w h.reach
  rw [h.wind] at w
  linarith only [w.le (ExactPrice.mon _).low, h_upper h.reach]

lemma pol_w (h : Pol p) : ExactPrice (-p.height) p.w := by
  rw [h.wind, pol_h h, neg_sub, sub_eq_add_neg, add_comm (_/2)]
  exact ExactPrice.mon _

lemma pol_concert (h : Pol p) : Concert p := by
  refine ⟨h.reach, ?_, h.imbal.mono ?_⟩
  · rw [pol_h h]
    exact (i_upper p).trans (by price [])
  · exact (min_le_right ..).trans (by unfold flare; price [])

lemma pol_target (h : Pol p) :
    500*flare + skewRate p ≤ net p ∧ 500*flare + skewRate p ≤ 2*n p - 3*flare := by
  unfold net skewRate acc g n flare
  rw [pol_h h]
  price [i_upper p, h.reach.r_hi]

lemma pol_low (h : Pol p) : Low (skewRate p) (p.size^2 * p.ell * p.w) := by
  have l := (((exact_size p).pow 2).mul h.reach.ell_price).mul (pol_w h)
  convert l.low using 1
  unfold skewRate; ring

end ScreenCost

variable [Request] [Design] [Book] [Block] [Selection] [Loom] [Limit] [Theory]
  [Through] [Prime]

/-- The actual stress estimates available, before sharpening by regime. -/
structure Screened : Prop where
  arc {p : K → Reel} : Reel.Sweep 3 p → After (fun t => (p t).stress 0)
  compare {p : Reel} : Concert p → Reading p

namespace Screened

variable {p : Reel}

lemma expansion (hp : p.Reach) (r : Reading p) {q : ℝ} {l a : K}
    (hn : q ≤ net p) (hs : q ≤ 500*flare + skewRate p)
    (hl : Price q ((p.stem 0).bodyStress 2 - p.σ^2 * p.s^2 * l))
    (ha : Price (500*flare) (a - asym p)) :
    Price q (p.stress 0/p.σ^2 - p.s^2 * (p.c * l + p.ell * p.w * a)) := by
  have ax := (cost_c hp).mul hl
  rw [zero_add] at ax
  have side := ((cost_s p).mul r.side).mono (hn.trans (by unfold net; linarith only))
  have m : ExactPrice 0 (p.σ^2) := by simpa using (exact_mass hp).pow 2
  have j := (ax.add side).div m.low
  rw [sub_zero] at j
  have t := ((((cost_s p).pow 2).mul hp.ell_price.price).mul (cost_w hp)).mul ha
  convert j.sub (t.mono (hs.trans (by unfold skewRate; push_cast; linarith only))) using 1
  rw [r.frame]
  field_simp [(exact_mass hp).ne_zero]
  karith

lemma belt (w : Screened) (hp : Belt p) {l a : K}
    (hl : lyric p = p.σ^2 * p.s^2 * l)
    (ha : Price (500*flare) (a - asym p)) :
    Price (500*flare + dualRate p)
      (p.stress 0/p.σ^2 - p.s^2 * (p.c * l + p.ell * p.w * a)) := by
  have r := w.compare (belt_concert hp)
  have t := belt_target hp
  refine expansion hp.reach r t (add_le_add le_rfl (min_le_left ..)) ?_ ha
  rw [← hl]
  exact r.axial.mono t

lemma pol (w : Screened) (hp : Pol p) {a : K} (ha : Price (500*flare) (a - asym p)) :
    Price (500*flare + skewRate p)
      (p.stress 0/p.σ^2 - p.s^2 * (p.ell * p.w * a)) := by
  have r := w.compare (pol_concert hp)
  have t := pol_target hp
  rw [show p.ell * p.w * a = p.c * 0 + p.ell * p.w * a by rw [mul_zero, zero_add]]
  exact expansion hp.reach r t.1 le_rfl (by rw [mul_zero, sub_zero]; exact r.axial_size.mono t.2) ha

end Screened
end Tone
end

/-! ## Reading a regular proxy

The `asym` coefficient works pointwise for the stress. We make a
regular proxy for it: actual stress read at a reference configuration
in the polar regime, using precisely the tuning weight and widths
of the reel of interest.
-/

section
namespace Tone.Screened
open ZoomCalc Ultra Hart Reel WGeo ScreenCost
open scoped ZFast

variable [Request] [Design] [Block]

def ref (p : Reel) : Reel :=
  { p with s := 3/5, c := 4/5, j := 0, σ := 1, w := mon (-1+a₀/2) }

lemma ref_k (p : Reel) : (ref p).k = (ref p).w * (ref p).c := by
  rw [k, show (ref p).j = 0 from rfl, zero_mul, zero_div, zero_add]

lemma ref_s (p : Reel) : ExactPrice 0 (ref p).s := by
  change ExactPrice _ (3/5:K)
  simpa only [map_div₀, map_ofNat] using ExactPrice.real (by norm_num : (3:ℝ)/5 ≠ 0)

lemma ref_c (p : Reel) : (ref p).c ≐ₖ[haze] 1 := by
  change (4/5:K) ≐ₖ[haze] 1
  simpa only [map_div₀, map_ofNat] using KSame.real (b := haze) (by norm_num : (4:ℝ)/5 ≠ 0)

lemma ref_tube (p : Reel) : (ref p).w ≲ₖ[haze] (ref p).k := by
  rw [ref_k]
  nth_rw 1 [← mul_one (ref p).w]
  exact .mul .rfl (ref_c p).2

lemma sqrt_cost (p : Reel) : Price 0 (K.sqrt p.Λ) := by
  simpa only [zero_div, Reel.Λ] using (Price.log p.ell).neg.sqrt

variable [Selection] {p : Reel}

lemma ref_reach (h : p.Reach) : (ref p).Reach where
  widths := h.widths
  circle := by norm_num [ref]
  sine := by norm_num [ref]
  cosine := by norm_num [ref]
  mass := by constructor <;> norm_num [ref]
  imbal := by rw [show (ref p).j = 0 from rfl, zero_mul]; exact .zero
  left := by
    have w := ExactPrice.mon (-1+a₀/2)
    exact (KBound.of_abs_le (((sqrt_cost (ref p)).high (by price [])).abs_lt w.low).le).trans
      (ref_tube p)
  right := Price.mon _
  tube := ref_tube p
  tune := h.tune

lemma ref_sweep [GenericAPI.SizeTheory] {p : K → Reel} (h : Sweep 3 p) :
    Sweep 3 (fun t => ref (p t)) where
  reach t ht := ref_reach (h.reach t ht)
  ell := h.ell
  ts := h.ts
  j := .zero
  w := Fog.constK (ref_tube (p 0))
  s := by
    let q := ref (p 0)
    have b : |q.s| ≤ q.size := le_add_of_nonneg_right plume_pos.le
    exact Fog.constK (.of_abs_le (b.trans (le_abs_self _)))
  c := Fog.constK (ref_c (p 0)).1
  σ := Fog.constK .rfl
  z := h.z

variable [Limit] [Theory]

lemma ref_pol (hp : Cross p) : Pol (ref p) where
  reach := ref_reach hp.reach
  zeta := hp.zeta
  wind := rfl
  cos := by norm_num [ref]
  imbal := .zero

variable [Book] [Loom] [Through] [Prime]

def proxy (p : Reel) : K :=
  let q := ref p
  q.stress 0 / (q.s^2 * (q.ell * q.w))

lemma proxy_cost (w : Screened) (hp : Cross p) : Price (500*flare) (proxy p - asym p) := by
  let q := ref p
  have k : Pol q := ref_pol hp
  have s : ExactPrice q.inclination q.s := by
    rw [i_eq k.reach (ref_s p).low]
    exact ref_s p
  have d : ExactPrice (skewRate q) (q.s^2 * (q.ell * q.w)) := by
    convert (s.pow 2).mul (k.reach.ell_price.mul (pol_w k)) using 1
    unfold skewRate; ring
  have b := (w.pol k (a := asym q) (by rw [sub_self]; exact .zero)).div d.low
  rw [add_sub_cancel_right, show q.σ = 1 from rfl, one_pow, div_one,
    ← mul_assoc (q.s^2), sub_div, mul_div_cancel_left₀ _ d.ne_zero] at b
  exact b

lemma proxy_arc [GenericAPI.SizeTheory] (w : Screened) {p : K → Reel} (h : Sweep 3 p) :
    After (fun t => proxy (p t)) := by
  let q := ref (p 0)
  have a := w.arc (ref_sweep h)
  apply (a.mul (.const (q.s^2 * (q.ell * q.w))⁻¹)).congr
  intro t ht
  change _ = (ref (p t)).stress 0 / (q.s^2 * ((p t).ell * q.w))
  rw [h.ell t (patch_subset ht), div_eq_mul_inv]
  rfl

end Tone.Screened
end

/-! ## Linearization

For the tilt remainder Speck test, we need small values and *one*
derivative after restricting the patch. We test at `t` of price
between the patch-scale losses and the stress power gain.
Thus Hartree secant estimates suffice.
-/

section
namespace Tone.Screened
open ZoomCalc Ultra Hart Reel WGeo ScreenCost
open scoped ZFast

variable [Request] [Design] [Block]

lemma tiny {a : ℝ} {t x : K} (ht : ExactPrice a t) (hx : High a x) : x ≺ₖ t :=
  ((high_iff_kstrict.mp hx).trans_bound (low_iff_kbound.mp ht.low)).down

lemma test_speck [ArcTheory] {f : K → K} (hf : After f)
    (v : ∀ t ∈ patch, f t ≺ₖ 1)
    (s : ∀ t ∈ patch, ExactPrice (300*flare) t → f t - f 0 ≺ₖ t) :
    Speck f := by
  refine ⟨hf, v 0 zero_mem_patch, ?_⟩
  let t := mon (300*flare)
  have et : ExactPrice (300*flare) t := ExactPrice.mon _
  have ht := mem_patch.mpr (et.price.high (by linarith only [flare_pos]))
  have cost (x) (h : x ∈ patch) : Price 0 (f x) := cost_of Price.one (v x h).bound.up
  have p := hf.hol.price_sub_difZ_disc cost ht (by rw [sub_zero]; exact et.price)
  have d := ((hf.holAt.hasDifZ 1).dir_smul t).difZ
  rw [smul_eq_mul, mul_one, smul_eq_mul] at d
  rw [sub_zero, d] at p
  have j := (s t ht et).sub (tiny et (p.high (by linarith only [flare_pos])))
  rw [sub_sub_cancel] at j
  intro a
  apply j
  simpa only [mul_one] using (KBound.rfl (x := t)).mul a

lemma fog_diff [GenericAPI.SizeTheory] [ArcTheory] {f : K → K}
    (h : Fog Budget.base 1 1 f) {t} (ht : t ∈ patch) : f t - f 0 ≲ₖ t := by
  rw [← smul_shiftZ, smul_eq_mul]
  exact KBound.mul_right .rfl (h.shift.val (patch_subset ht))

variable [Selection] [Limit] [Theory]

/-- Normalization for the linear stress test. -/
def scale (p : Reel) : K :=
  K.sqrt p.Λ * mu / Theory.slope

omit [Selection] [Limit] [Theory] in
lemma cost_mu : ExactPrice 0 mu := by
  simpa only [mu, zero_div, neg_zero] using (halo_price.sqrt halo_pos.le).inv

lemma cost_scale (p : Reel) : Price 0 (scale p) := by
  have d : ExactPrice 0 Theory.slope := by
    rw [exactPrice_iff_ksame, mon_zero]
    exact Theory.laws.slope.mono (Budget.base_le _)
  simpa only [scale, add_zero, sub_zero] using ((sqrt_cost p).mul cost_mu.price).div d.low

variable [Loom] [Stages]
variable {p : Reel}

lemma stress_secant (h : p.Reach) {z t : K} (ht : t ≠ 0)
    (hz : |z| ≤ Selection.margin) (dist : K.sqrt p.Λ * (p.z-z) ≲ₖ t) :
    scale p * (asym p - Theory.stress p.freq z) - K.sqrt p.Λ * (p.z-z) ≺ₖ t := by
  by_cases e : p.z = z
  · subst z
    simp only [asym, sub_self, mul_zero]
    exact kstrict_zero_iff.mpr ht
  have sec :
      mu * (asym p - Theory.stress p.freq z) - Theory.slope * (p.z-z) ≺ₖ p.z-z :=
    (Theory.laws.stress (Stages.tuned h)).secant h.tune hz e
  have d := Theory.laws.slope_pos.ne'
  have small := Theory.laws.slope.inv.1
  rw [inv_one] at small
  have v := sec.mul_bound
    (KBound.mul_right (KBound.rfl (x := K.sqrt p.Λ)) small)
    (K.sqrt_pos.mpr h.Λ_pos).ne'
  rw [mul_comm (p.z-z)] at v
  convert v.trans_bound dist using 1
  unfold scale
  field_simp

lemma stress_value (hp : Cross p) :
    scale p * asym p - p.ζ ≺ₖ 1 := by
  have h := Theory.laws.stress (Stages.tuned hp.reach)
  have nz : 0 ≤ Selection.margin := (abs_nonneg _).trans hp.reach.tune
  have z := stress_secant hp.reach (z := Theory.root p.freq) one_ne_zero
    (h.size.trans (by change Selection.margin / 4 ≤ _; karith [nz])) hp.zeta
  have k : Theory.stress p.freq (Theory.root p.freq) = 0 := h.zero
  rw [k, sub_zero] at z
  exact z

omit [Limit] [Theory] [Loom] [Stages] in
lemma freq_eq {q : Reel} (ht : q.ts = p.ts) : q.freq = p.freq := by
  funext i
  simp only [freq, ghost, ht]

lemma stress_pair (hp : Cross p) {q : Reel} (hq : Cross q)
    (l : q.Λ = p.Λ) (a : q.ts = p.ts) {t} (ht : t ≠ 0)
    (dist : p.ζ - q.ζ ≲ₖ t) :
    scale p * asym p - p.ζ - (scale q * asym q - q.ζ) ≺ₖ t := by
  have sz : scale q = scale p := by rw [scale, scale, l]
  have az : asym q = Theory.stress p.freq q.z := by rw [asym, freq_eq a]
  have e : p.ζ - q.ζ = K.sqrt p.Λ * (p.z - q.z) := by
    rw [ζ, ζ, l, freq_eq a]
    karith
  rw [sz, az, sub_sub_sub_comm, ← mul_sub, e]
  rw [e] at dist
  exact stress_secant hp.reach ht hq.reach.tune dist

variable [Book] [Through] [Prime]

def rem (p : Reel) : K := scale p * proxy p - p.ζ

omit [Stages] in
lemma tiny_rem (w : Screened) (hp : Cross p) {a : ℝ} (ha : a < 500*flare)
    {t} (ht : ExactPrice a t) :
    rem p - (scale p * asym p - p.ζ) ≺ₖ t := by
  rw [rem, sub_sub_sub_cancel_right, ← mul_sub]
  exact tiny ht (((cost_scale p).mul (w.proxy_cost hp)).high (by rwa [zero_add]))

lemma rem_value (w : Screened) (hp : Cross p) : rem p ≺ₖ 1 := by
  simpa only [sub_add_cancel] using
    (w.tiny_rem hp (by linarith only [flare_pos]) ExactPrice.one).add (stress_value hp)

lemma rem_speck [GenericAPI.SizeTheory] [ArcTheory] (w : Screened)
    {p : K → Reel} (h : Sweep 3 p) (hp : ∀ t ∈ delta, Cross (p t))
    (hz : Fog Budget.base 1 1 (fun t => (p t).ζ)) :
    Speck (fun t => rem (p t)) := by
  have l (t) (ht : t ∈ delta) : (p t).Λ = (p 0).Λ := by rw [Λ, Λ, h.ell t ht]
  have k : After (fun t => scale (p t)) := by
    apply (After.const (scale (p 0))).congr
    intro t ht
    simp only [scale, l t (patch_subset ht)]
  refine test_speck ((k.mul (w.proxy_arc h)).sub (After.of_arc hz.arc))
    (fun t ht => w.rem_value (hp t (patch_subset ht))) ?_
  intro t ht et
  have d := patch_subset ht
  have c := hp t d
  have z := hp 0 zero_mem_delta
  have e : 300*flare < 500*flare := by linarith only [flare_pos]
  have r := (w.tiny_rem c e et).sub (w.tiny_rem z e et)
  rw [sub_sub_sub_comm] at r
  simpa only [sub_add_cancel] using
    r.add (stress_pair c z (l t d).symm (h.ts t d).symm et.ne_zero (fog_diff hz ht))

/-- Keep the late remainder from the sonata; use the proxy prescription for tilt. -/
def finish (r : Recipe) : Recipe := { r with tilt := rem }

omit [Stages] in
lemma skew (r : Recipe) (hp : p.Reach) :
    (finish r).skew p = p.ell * p.w * proxy p := by
  change p.ell * p.w * (Theory.slope / mu) / K.sqrt p.Λ * (p.ζ + rem p) = _
  rw [rem, add_sub_cancel, scale]
  field_simp [Theory.laws.slope_pos.ne', cost_mu.ne_zero, (K.sqrt_pos.mpr hp.Λ_pos).ne']

lemma grain [GenericAPI.SizeTheory] [ArcTheory] (w : Screened)
    {r : Recipe} {ell ts} (h : Sonata r ell ts) : Grain (finish r) ell ts where
  D_pos := h.D_pos
  D := h.D
  d := h.d
  C := h.C
  late := h.late
  tilt := fun k j _ _ z => w.rem_speck k j z
  eq {p} hp he ht := by
    rw [skew r hp.reach]
    exact budget (w.belt hp (l := r.long p) (h.beat hp he ht) (w.proxy_cost hp.toCross))
      ((ExactPrice.mon _).low.mul (belt_low hp))
  pol {p} hp _ _ := by
    rw [skew r hp.reach]
    exact budget (w.pol hp (w.proxy_cost hp.toCross))
      ((ExactPrice.mon _).low.mul (pol_low hp))

end Tone.Screened
end

section
namespace Tone
open ZoomCalc Ultra Reel Hart WGeo

theorem providesStress
    [Request] [Design] [Book] [Block] [Selection] [Loom] [Limit] [Theory]
    [Prime] [Through] [ThroughTheory]
    [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory]
    [KmanTheory] [KBridgeTheory]
    [FitTheory] [SingleTheory] [PressFrame] [Stages] [Image] [Deck] [Poster] :
    Stress := by
  have h : Screened := ⟨fun k => k.after_stress, Concert.reading⟩
  refine ⟨h.arc, fun ell ts => ?_⟩
  obtain ⟨_, s⟩ := Poster.sonata ell ts
  exact ⟨_, h.grain s⟩

end Tone
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Tone.providesStress

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
