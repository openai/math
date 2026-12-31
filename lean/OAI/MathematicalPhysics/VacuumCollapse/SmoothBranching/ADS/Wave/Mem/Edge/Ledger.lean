module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge.Apart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge.Ring

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Slot density

Push the shuttered mass weighted by detSq/2 into either of the
two complex coordinates (determinant or inner product). These
pushes have soft densities; in fact the drifts are affine-linear
in one fiber with good right inverse. We derive price control,
angular bandwidth and normalization.

We also need mixed-mass gains. These are for chords where *both*
dyads have small mass. For such chords the total determinant mass
even gains two powers of ℓ, and either slot density also has
small first moments. This is because the determinant weight is a
constant plus functions of individual legs of size ℓ (modulo
terms of size ℓ²); similarly the drifts are sums of functions on
individual legs, modulo size ℓ. We implement the argument
via arc calculus, avoiding explicit expansions of the polynomials.

Finally we set up the common density interface `Cloud` with the properties
needed for log and angular estimates. Besides the two slots we also see
that the mixer gives rise to such a density.

# Exact logarithmic representations

All parts of the paired kernel (after removing large mixers) are
expressed in terms of three log integrals. This also takes care of
normalizations: in particular including the constant term in the
diagonal and the precise finite-part and log conventions, not just
principal singularities. We work with exact identities over K.
Estimates can then deal only with log integrals of the common form
`scroll`, using good bandwidth, price and longitudinal regularity of
the densities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge

set_option autoImplicit false

noncomputable section
@[expose] public section
open scoped RealArith

section
open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side

open ZoomCalc Pack Set
open scoped ComplexConjugate

variable [Zoom] {r m n p q : ℝ} {ℓ s : K} {d : Dyad} {c : Chord}

namespace Chord

open Edge.Slot ZoomCalc.Characteristic

def swirl (c : Chord) (ℓ : K) (i : Slot) (v : Y) : KC :=
  push (c.gauze ℓ) (c.drift ℓ i) (ph v)

/-- The slot density. -/
def halo (c : Chord) (ℓ : K) (i : Slot) : Y → KC :=
  density (c.swirl ℓ i)

theorem lifts_drift (c : Chord) (ℓ : K) (i : Slot) : Lifts (c.drift ℓ i) :=
  (LiftsOn.const _).smul (xy_free.lifts
    ((i.free.lifts LiftsOn.id.fst ((LiftsOn.const _).add ((LiftsOn.const _).smul
      LiftsOn.id.snd))).add (i.free.lifts (.const _) LiftsOn.id.snd)))

theorem lifts_tip (c : Chord) (ℓ : K) : Lifts (c.tip ℓ) := by
  unfold tip site siteX siteY
  zmove [lifts_detSq]
  zside

theorem hol_tip (c : Chord) (ℓ : K) : Hol (c.tip ℓ) univ := by
  unfold tip site siteX siteY
  zmove [hol_detSq]
  zside

namespace Good

variable [RotateTheory] [WarpTheory] (hc : c.Good m n) (h : EdgePitch r m n ℓ s)
include hc h

theorem band_gauze : Band (10000*n) (c.gauze ℓ) where
  lifts := (c.lifts_tip ℓ).smul (hc.cells h).lifts
  support _ hz := (hc.cells h).support _ (right_ne_zero_of_smul hz)
  hol a _ hg hm := (c.hol_tip ℓ hg (mapsTo_univ _ _)).smul ((hc.cells h).hol a hg hm)

theorem cells_price (z : Duo) : Price (-44000*n) (c.cells ℓ z) :=
  ((hc.x.cell_cost h z.1).mul (hc.y.cell_cost h z.2)).mono (by rarith)

theorem gauze_price {z : Duo} (hz : Price (-(10000*n)) z) :
    Price (-45000*n) (c.gauze ℓ z) :=
  ((hc.tip_price h hz).smul (hc.cells_price h z)).mono (by epay h)

end Good

theorem low4 : Low 0 (4 : K) := by
  rw [show (4 : K) = 2*2 by norm_num]
  simpa using lowTwo.mul lowTwo

theorem erg_near (h : EdgePitch r m n ℓ s) {p : Post} (hp : p.Mild m)
    {x : Sp} (hx : Price (-(10000*n)) x) :
    High (3*m) (erg (p.Z + ℓ • x) - p.f) := by
  let z := p.Z + ℓ • x
  have u := price_Z h.nonneg hp
  have v := h.price.price.smul hx
  have w : Price (-m) z := u.add (v.mono (by epay h))
  rw [← erg_Z hp, erg_eq, erg_eq, ← sub_div]
  have d : pairZ z z - pairZ p.Z p.Z =
      pairZ (ℓ • x) z + pairZ p.Z (ℓ • x) := by
    conv_lhs =>
      unfold z; rw [pairZ_add_left, pairZ_add_right]
    dsimp [z]; ring
  rw [d]
  exact (((v.pairZ w).add ((u.pairZ v).mono (by rarith))).div low4).high (by epay h)

theorem erg_low (h : EdgePitch r m n ℓ s) {p : Post} (hp : p.Mild m)
    {x : Sp} (hx : Price (-(10000*n)) x) : Low m (erg (p.Z + ℓ • x)) := by
  intro hn
  apply hp.freq.low
  simpa using hn.sub ((erg_near h hp hx).mono (by rarith [h.nonneg]))

/-! ## Band via a fiber -/

theorem covector (f : Sp →ₗ[K] K) : ∃ w : Sp, ∀ x, pairZ w x = f x := by
  refine ⟨fun j => f (Pi.single j 1), fun x => ?_⟩
  have e : (∑ j : Fin 4, x j • (Pi.single j 1 : Sp)) = x := by
    ext j; simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [← e]
  simp [map_sum, pairZ_pi, mul_comm]

theorem fiber_test [FourierTheory] {w : Sp → KC} (hw : Band n w)
    (v : Y) (f : Sp →ₗ[K] Y) (y : Y)
    (ne : (∫ᶻ x, w x * ph v (f x + y)) ≠ 0)
    {a : Sp} (ha : Price p a) : Price (p-n) (pairZ v (f a)) := by
  obtain ⟨ξ,hξ⟩ := covector ((pairZLinear v).comp f)
  change ∀ x, pairZ ξ x = pairZ v (f x) at hξ
  simp only [ph, pairZ_add_right, KC.phase_add, ← mul_assoc, integralZ_mul_const_c,
    ← hξ] at ne
  have nc : cf w ξ ≠ 0 := left_ne_zero_of_mul ne
  have g := hw.fourierZ.support (-ξ) (by
    rw [fourier_eq_cf, neg_neg]
    exact smul_ne_zero (ExactPrice.fourierScale _).low.ne_zero nc)
  rw [← hξ]
  exact (((show Price (-n) ξ from by simpa using g.neg)).pairZ ha).mono (by rarith)

lemma witness {A : Type} {f : A → KC} {μ : MeasureZ A}
    (h : integralZ μ f ≠ 0) : ∃ a, f a ≠ 0 := by
  by_contra! g
  exact h (by simp [show f = fun _ => 0 from funext g])

lemma fiber [IntegrationTheory] [GenericTheory] {f : Duo → KC}
    (hf : Tight p f) (h : (∫ᶻ z, f z) ≠ 0) :
    ∃ y, Price (-p) y ∧ (∫ᶻ x, f (x,y)) ≠ 0 := by
  rw [volumeZ_prod hf.integrable, integralZ_swap] at h
  · obtain ⟨y,hy⟩ := witness h
    obtain ⟨x,hx⟩ := witness hy
    exact ⟨y,(hf.support _ hx).snd, hy⟩
  · exact hf.lifts.restrict _
  · rw [volumeZ_set, univ_prod_univ]
    exact hf.integrable.boundSupport.hasCompactSupport

lemma fiber_band {f : Duo → KC} (hf : Band n f) (y : Sp) : Band n (fun x => f (x,y)) where
  lifts := (LiftsOn.id.pair (.const y)).post hf.lifts
  support _ hx := (hf.support _ hx).fst
  hol a _ hg hm := hf.hol (a,y) (hg.pair (.const _))
    (by rw [disc_prod]; exact fun _ ht => ⟨hm ht,mem_disc_self⟩)

lemma axis_price (j : Fin 2) : Price 0 (yAxis j) := by
  intro i
  by_cases j = i <;> simp_all [yAxis, Price.one, Price.zero]

lemma axis_pair (j : Fin 2) (y : Y) : pairZ y (yAxis j) = y j := by
  simp [pairZ_pi, yAxis, Pi.single_apply]

namespace Good

variable (hc : c.Good m n) (h : EdgePitch r m n ℓ s)
include hc h

theorem lift_fiber (i : Slot) {y : Sp} (hy : Price (-(10000*n)) y)
    (j : Fin 2) :
    ∃ x, Price (-3*m) x ∧ c.mark⁻¹ • xy (i.form x (c.siteY ℓ y)) = yAxis j := by
  obtain ⟨x,hx,e⟩ := i.spread (c.siteY ℓ y)
  have low := low4.mul (erg_low h hc.y.mild hy)
  let b := xc (yAxis j)
  let t := c.mark / (4*erg (c.siteY ℓ y))
  refine ⟨spC (t • b) x,
    (free_spC.price (((hc.mark_freq.price).div low).smul
      (price_xc.mpr (axis_price j))) (hx _ (hc.siteY_price h hy))).mono (by rarith), ?_⟩
  have eq : (4*erg (c.siteY ℓ y)) * t = c.mark :=
    mul_div_cancel₀ _ low.ne_zero
  rw [e, smul_smul (4*_) t, eq, map_smul, inv_smul_smul₀ hc.mark_freq.pos.ne']
  exact xy_xc _

variable [RotateTheory] [WarpTheory]

theorem tight_swirl (i : Slot) (v : Y) :
    Tight (10000*n) (fun z => c.gauze ℓ z * ph v (c.drift ℓ i z)) := by
  simp_rw [mul_comm (c.gauze ℓ _)]
  exact (Tight.band (hc.band_gauze h)).mul ((LiftsOn.const v).pairZ (c.lifts_drift ℓ i)).phase

variable [IntegrationTheory]

theorem swirl_price (i : Slot) : Price (-(10^6*n)) (c.swirl ℓ i) := by
  intro v
  exact ((hc.tight_swirl h i v).priceDuo (fun _ hz =>
    (hc.gauze_price h hz).mul (Price.phase _))).mono (by rarith [h.nn])

variable [GenericTheory] [ElemTheory] [FourierTheory]

theorem band_swirl (i : Slot) : Band (11000*n) (c.swirl ℓ i) := by
  have b := hc.band_gauze h
  refine band_cf_push b.lifts b.softZ.boundSupportZ (c.lifts_drift ℓ i) ?_
    (fun z hz => (hc.drift_price h i (b.support z hz)).mono (by rarith))
  intro v hv
  obtain ⟨y,hy,ne⟩ := fiber (hc.tight_swirl h i v) hv
  let f : Sp →ₗ[K] Y := c.mark⁻¹ • xy.comp (i.free.symm.toBilin (c.siteY ℓ y))
  let t := c.mark⁻¹ • xy (i.form c.coreX y)
  have e x : c.drift ℓ i (x,y) = f x + t := by
    rw [drift, map_add, smul_add]; rfl
  simp only [e] at ne
  intro j
  obtain ⟨x,hx,ex⟩ := hc.lift_fiber h i hy j
  rw [← axis_pair j v, ← ex]
  exact (fiber_test (fiber_band b y) v f t ne hx).mono (by epay h)

theorem band_halo (i : Slot) : Band (11000*n) (c.halo ℓ i) :=
  band_density (hc.band_swirl h i)

theorem push_halo (i : Slot) {f : Y → K} (hf : Lifts f) :
    (∫ᶻ y, f y • (c.halo ℓ i y)) = ∫ᶻ z, f (c.drift ℓ i z) • (c.gauze ℓ z) := by
  have b := hc.band_gauze h
  have eq := push_density b.lifts b.softZ.boundSupportZ (c.lifts_drift ℓ i)
    (hc.band_swirl h i).softZ (fun _ => rfl) hf.ofK
  simp_rw [KC.smul_def, mul_comm (KC.ofK _)]
  exact eq.symm

theorem int_halo (i : Slot) :
    (∫ᶻ y, c.halo ℓ i y) = ∫ᶻ z, c.gauze ℓ z := by
  simpa using hc.push_halo h i (.const 1)

end Good
end Chord

open ZoomCalc.Characteristic

/-! ## Density lemmas -/

theorem rate_density [FourierTheory] {f : Y → KC} (hf : Band q f) (hp : Price p f) :
    Price (p-2*q) (density f) := by
  have e : Nat.card (Cart.Index Y) = 2 := by
    change Nat.card ((_ : Fin 2) × Unit) = 2
    simp [Nat.card_eq_fintype_card]
  simpa only [e, Nat.cast_ofNat, mul_neg, ← sub_eq_add_neg] using
    price_density hf.lifts hf.support hp

/-! ## Smooth testing of cells

Costs for the smooth test are given on the disc of radius zero.
The argument passed in is ℓ times the pair of spinors.
-/

section Testing

variable [RotateTheory] [WarpTheory] [IntegrationTheory] [ArcTheory] [PhaseTheory]

theorem Dyad.Good.small_test (hd : d.Good m n) (h : EdgePitch r m n ℓ s)
    (hs : Price (r-n) d.mass) {f : Sp → KC} (hf : Lifts f) (ha : Hol f univ)
    (hp : ∀ x ∈ disc 0 0, Price p (f x)) :
    Price (r+p-10^5*n) (∫ᶻ x, f (ℓ • x) * d.cell ℓ x) := by
  let v := f 0 * (∫ᶻ x, d.cell ℓ x)
  rw [← sub_add_cancel (integralZ _ _) v]
  refine Price.add ?_ (((hp 0 mem_disc_self).mul (hd.radial_small h hs)).mono (by rarith))
  simp only [v, ← integralZ_const_mul_c, ← integralZ_sub, ← sub_mul]
  refine (((Tight.band (hd.cell h)).mul
    ((((LiftsOn.const ℓ).smul .id).post hf).sub (.const (f 0)))).priceSp
    (q := r+p-32000*n) ?_).mono (by rarith [h.nn])
  intro x hx
  have g : Price (r + -(10000*n)) (ℓ • x - 0) := by
    rw [sub_zero]; exact h.price.price.smul hx
  have df := (ha.mono (subset_univ _)).price_sub_disc hp
    (mem_disc.mpr (g.high (by epay h))) mem_disc_self g
  exact (df.mul (hd.cell_cost h x)).mono (by rarith)

namespace Chord.Good

variable (hc : c.Good m n) (h : EdgePitch r m n ℓ s)
include hc h

theorem tiny_test [GenericTheory]
    (hx : Price (r-n) c.x.mass) (hy : Price (r-n) c.y.mass)
    {f : Duo → KC} (hf : Lifts f) (ha : Hol f univ)
    (hp : ∀ z ∈ disc 0 0, Price p (f z)) :
    Price (2*r+p-2*10^5*n) (∫ᶻ z, f (ℓ • z) * c.cells ℓ z) := by
  rw [volumeZ_prod (((Tight.band (hc.cells h)).mul
    (((LiftsOn.const ℓ).smul .id).post hf)).integrable)]
  simp_rw [Chord.cells, mul_comm (c.x.cell ℓ _), ← mul_assoc, integralZ_mul_const_c]
  let g x := ∫ᶻ y, f (x, ℓ • y) * c.y.cell ℓ y
  have b := Tight.band (hc.y.cell h)
  change Price _ (∫ᶻ x, g (ℓ • x) * _)
  refine (hc.x.small_test h hx (p := r+p-10^5*n) ?_ ?_ ?_).mono (by rarith)
  · refine lifts_vol ?_ (fun _ _ y ne => b.support y (right_ne_zero_of_mul ne))
    exact ((LiftsOn.id.fst.pair ((LiftsOn.const ℓ).smul LiftsOn.id.snd)).post hf).mul
      (LiftsOn.id.snd.post b.lifts)
  · intro a hg _
    refine arc_integralZ (fun _ _ => (ha (hg.pair (.const _)) (mapsTo_univ _ _)).mul
      (.const _)) (fun t _ => ?_)
    exact (b.mul (((LiftsOn.const (a t)).pair ((LiftsOn.const ℓ).smul .id)).post hf)).integrable
  · intro x x0
    refine hc.y.small_test h hy (f := fun y => f (x,y)) (((LiftsOn.const x).pair .id).post hf) ?_ ?_
    · exact fun _ hg _ => ha ((Arc.const x).pair hg) (mapsTo_univ _ _)
    · exact fun y y0 => hp _ (by rw [disc_prod]; exact ⟨x0,y0⟩)

omit [ArcTheory] in
theorem total_cells :
    Price (r-2*10^5*n) ((∫ᶻ z, c.cells ℓ z) - c.x.mass*c.y.mass) := by
  rw [volumeZ_prod (hc.cells h).softZ.integrableZ]
  simp only [Chord.cells, integralZ_const_mul_c, integralZ_mul_const_c]
  refine Price.sub_trans (b := c.x.mass * (∫ᶻ y, c.y.cell ℓ y)) ?_ ?_
  · rw [← sub_mul]
    exact ((hc.x.mass_match h).mul (hc.y.radial h)).mono (by rarith [h.nn])
  · rw [← mul_sub]
    exact ((hc.x.mass_cost h).mul (hc.y.mass_match h)).mono (by rarith [h.nn])

end Chord.Good
end Testing

namespace Chord

open Edge.Slot

lemma tip_scale (c : Chord) (ℓ : K) (z : Duo) :
    c.tip 1 (ℓ • z) = c.tip ℓ z := by
  simp [tip, site, siteX, siteY]

lemma drift_scale (c : Chord) (ℓ : K) (i : Slot) (z : Duo) :
    c.drift 1 i (ℓ • z) = ℓ • c.drift ℓ i z := by
  simp only [drift, siteY, Prod.smul_fst, Prod.smul_snd, one_smul]
  rw [i.free.smul_left, i.free.smul_right ℓ, ← smul_add, map_smul, smul_comm c.mark⁻¹]

lemma hol_drift (c : Chord) (ℓ : K) (i : Slot) : Hol (c.drift ℓ i) univ :=
  fun _ hg _ => (Arc.const _).smul (xy_free.arc
    ((i.free.arc hg.fst ((Arc.const _).add ((Arc.const ℓ).smul hg.snd))).add
      (i.free.arc (.const _) hg.snd)))

namespace Good

theorem site_disc (hc : c.Good m n) (hm : 0 ≤ m)
    (z : Duo) (hz : z ∈ disc 0 0) : Price (-m) (c.site 1 z) := by
  rw [mem_disc, sub_zero] at hz
  have g := hz.price.mono (show -m ≤ 0 from neg_nonpos.mpr hm)
  simp only [site, siteX, siteY, one_smul]
  exact ⟨(price_Z hm hc.x.mild).add g.fst, (price_Z hm hc.y.mild).add g.snd⟩

theorem tip_disc (hc : c.Good m n) (hm : 0 ≤ m)
    (z : Duo) (hz : z ∈ disc 0 0) : Price (-(4*m)) (c.tip 1 z) :=
  ((price_detSq (hc.site_disc hm z hz)).div lowTwo).mono (by rarith)

theorem drift_disc (hc : c.Good m n) (hm : 0 ≤ m)
    (i : Slot) (z : Duo) (hz : z ∈ disc 0 0) : Price (-(2*m)) (c.drift 1 i z) := by
  have sy := (hc.site_disc hm z hz).snd
  rw [mem_disc, sub_zero] at hz
  have x := i.free.price hz.price.fst sy
  have y := i.free.price (price_Z hm hc.x.mild) hz.price.snd
  exact (hc.mark_freq.low.inv.smul (xy_free.price (x.add (y.mono (by rarith))))).mono (by rarith)

variable [ArcTheory] (hc : c.Good m n) (h : EdgePitch r m n ℓ s)
include hc h

theorem tip_swing {z : Duo} (hz : Price (-(10000*n)) z) :
    Price (r-11000*n) (c.tip ℓ z - c.wt) := by
  have v : Price (r + -(10000*n)) (ℓ • z - 0) := by rw [sub_zero]; exact h.price.price.smul hz
  rw [← tip_scale, ← hc.tip_zero 1]
  exact (((c.hol_tip 1).mono (subset_univ _)).price_sub_disc (hc.tip_disc h.nonneg)
    (mem_disc.mpr (v.high (by epay h))) mem_disc_self v).mono (by epay h)

variable [RotateTheory] [WarpTheory] [IntegrationTheory] [PhaseTheory]

theorem lead_gauze :
    Price (r-10^6*n) ((∫ᶻ z, c.gauze ℓ z) - c.wt • (c.x.mass*c.y.mass)) := by
  refine Price.sub_trans (b := c.wt • (∫ᶻ z, c.cells ℓ z)) ?_ ?_
  · simp only [gauze, ← integralZ_smul, ← integralZ_sub, ← sub_smul]
    exact (((Tight.band (hc.cells h)).smul ((c.lifts_tip ℓ).sub (.const _))).priceDuo
      (fun _ hz => (hc.tip_swing h hz).smul (hc.cells_price h _))).mono (by rarith [h.nn])
  · rw [← smul_sub]
    exact (hc.wt_price.smul (hc.total_cells h)).mono (by epay h)

variable [GenericTheory] (hx : Price (r-n) c.x.mass) (hy : Price (r-n) c.y.mass)
include hx hy

theorem tiny_gauze : Price (2*r-10^6*n) (∫ᶻ z, c.gauze ℓ z) := by
  have g := hc.tiny_test h hx hy (c.lifts_tip 1).ofK
    (fun _ hg hm => (c.hol_tip 1 hg hm).ofK)
    (fun z hz => (hc.tip_disc h.nonneg z hz).ofK)
  simp only [tip_scale, ← KC.smul_def] at g
  exact g.mono (by epay h)

theorem first_halo [ElemTheory] [FourierTheory] (i : Slot) {v : Y} (hv : Price 0 v) :
    Price (r-10^6*n) (∫ᶻ y, pairZ y v • c.halo ℓ i y) := by
  have g := hc.tiny_test h hx hy
    (((c.lifts_drift 1 i).pairZ (.const v)).mul (c.lifts_tip 1)).ofK
    (fun _ hg hm => (((c.hol_drift 1 i hg hm).bilinear (.const v) pairZLinear).mul
      (c.hol_tip 1 hg hm)).ofK)
    (fun z hz => (((hc.drift_disc h.nonneg i z hz).pairZ hv).mul
      (hc.tip_disc h.nonneg z hz)).ofK)
  simp only [tip_scale, drift_scale, pairZ_smul_left, ← KC.smul_def, mul_smul,
    integralZ_smul] at g
  rw [hc.push_halo h i (LiftsOn.id.pairZ (.const v))]
  have l := h.price.low.inv.smul g
  rw [inv_smul_smul₀ h.pos.ne'] at l
  exact l.mono (by epay h)

end Good

/-! ## Extra suppression at parallel angles -/

namespace Good

variable (hc : c.Good m n) (h : EdgePitch r m n ℓ s) (hs : Price (r-n) (K.sin (c.θ/2)))
include hc h hs

theorem tip_parallel {z : Duo} (hz : Price (-(10000*n)) z) :
    Price (2*r-10^5*n) (c.tip ℓ z) := by
  rw [tip_eq, hc.unfold_form, map_add, xc_pole, map_smul]
  have x := h.price.price.smul (price_xc.mpr (hc.drift_price h det hz))
  have f := (Price.ofNat 2).mul hs
  have l : Low 0 (8 : K) := by
    rw [show (8 : K) = 4*2 by norm_num]; simpa using low4.mul lowTwo
  exact (((hc.mark_freq.price.smul ((f.ofK.mono (by rarith [h.nn])).add x)).normSq).div
    l).mono (by epay h)

variable [RotateTheory] [WarpTheory] [IntegrationTheory] [GenericTheory]
  [ElemTheory] [FourierTheory]

theorem halo_parallel (i : Slot) : Price (2*r-10^6*n) (c.halo ℓ i) := by
  refine (rate_density (p := 2*r-3*10^5*n) (hc.band_swirl h i) ?_).mono (by rarith [h.nn])
  intro v
  exact ((hc.tight_swirl h i v).priceDuo (fun z hz =>
    ((hc.tip_parallel h hs hz).smul (hc.cells_price h z)).mul (Price.phase _))).mono
    (by rarith [h.nn])

end Good

/-! ## Angular regularity -/

variable [RotateTheory] [WarpTheory] [IntegrationTheory] [GenericTheory]

theorem Good.lifts_swirl (hc : c.Good m n) (h : EdgePitch r m n ℓ s) (i : Slot) :
    Lifts (fun z : K × Y => (c.set z.1).swirl ℓ i z.2) := by
  have x : Lifts (fun t => (c.set t).coreX) := c.lifts_Zx
  have y : Lifts (fun t => (c.set t).coreY) := .const c.coreY
  have a : Lifts (fun t => (c.set t).mark⁻¹) := .const c.mark⁻¹
  have l : Lifts (fun z : K × Duo => (c.set z.1).tip ℓ z.2) := by
    unfold tip site siteX siteY
    have X : Lifts (fun z : K × Duo => (c.set z.1).coreX) := LiftsOn.id.fst.post x
    have Y' : Lifts (fun z : K × Duo => (c.set z.1).coreY) := LiftsOn.id.fst.post y
    zmove [X,Y',lifts_detSq]
    zside
  have d : Lifts (fun z : K × Duo => (c.set z.1).drift ℓ i z.2) := by
    unfold drift siteY
    refine (LiftsOn.id.fst.post a).smul (xy_free.lifts ?_)
    exact (i.free.lifts LiftsOn.id.snd.fst ((LiftsOn.id.fst.post y).add
      ((LiftsOn.const ℓ).smul LiftsOn.id.snd.snd))).add
      (i.free.lifts (LiftsOn.id.fst.post x) LiftsOn.id.snd.snd)
  refine lifts_vol ?_ (fun z _ => ((hc.on_set z.1).tight_swirl h i z.2).support)
  exact (((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post
    (l.smul (hc.lifts_cells h)))).mul (LiftsOn.id.fst.snd.pairZ
      ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post d)).phase

theorem Motion.arc_swirl [ArcTheory] [ElemTheory] [FourierTheory] {e : K → Chord}
    (he : Motion e (10^6*n)) (hg : ∀ t ∈ delta, (e t).Good m n)
    (h : EdgePitch r m n ℓ s) (i : Slot) :
    Arc (fun t => (e t).swirl ℓ i) := by
  intro v
  by_cases hv : Price (-(11000*n)) v
  swap
  · exact (Arc.const 0).congr (fun t ht => (not_ne_iff.mp
      (mt (((hg t ht).band_swirl h i).support v) hv)).symm)
  refine arc_integralZ (fun z _ => ?_) (fun t ht => ((hg t ht).tight_swirl h i v).integrable)
  by_cases hz : Price (-(10000*n)) z
  swap
  · exact (Arc.const 0).congr (fun t ht => (not_ne_iff.mp
      (mt (((hg t ht).tight_swirl h i v).support z) hz)).symm)
  have d := he.stir_drift hg h (by epay h) i hz
  have g := he.decrease (q := 10000*n) (by rarith [h.nn])
  refine ((he.arc_tip hg (by epay h) h.nonneg ℓ z).smul
    ((g.x.arc_cell (fun t ht => (hg t ht).x) h z.1).mul
      (g.y.arc_cell (fun t ht => (hg t ht).y) h z.2))).mul ?_
  have a : Arc (fun t => pairZ v ((e t).drift ℓ i z)) :=
    (Arc.const v).bilinear d.arc pairZLinear
  refine a.phase (fun t ht => ?_)
  rw [← pairZ_sub_right]
  exact (hv.pairZ (d.step t ht)).mono (by rarith [h.nn])

end Chord

/-! ## Density common law -/

/-- Shared conditions on each density. Includes the mixer as well as the two
slots. -/
structure Cloud (r m n : ℝ) (ℓ : K) (ρ : Chord → Y → KC) : Prop where
  band {c : Chord} (hc : Chord.Good c m n) : Band (10^18*n) (ρ c)
  price {c : Chord} (hc : Chord.Good c m n) : Price (-(10^18*n)) (ρ c)
  mass {c : Chord} (hc : Chord.Good c m n) : (∫ᶻ y, ρ c y) = c.detMass ℓ
  arc {e : K → Chord} (he : Chord.Motion e (10^18*n)) (hg : ∀ t ∈ delta, (e t).Good m n) :
    Arc (fun t => ρ (e t))
  lifts {c : Chord} (hc : Chord.Good c m n) : Lifts (fun z : K × Y => ρ (c.set z.1) z.2)
  par {c : Chord} (hc : Chord.Good c m n) (hs : Price (r-n) (K.sin (c.θ/2))) :
    Price (2*r-10^18*n) (ρ c)
  quiet {c : Chord} (hc : Chord.Good c m n) (he : c.Matched)
    (hx : Price (r-n) c.x.mass) (hy : Price (r-n) c.y.mass) :
    Quiet (2*r-10^18*n) (r/2-10^18*n) (ρ c)

open Classical in
def slotCloud (ℓ : K) (i : Slot) (c : Chord) : Y → KC :=
  if c.Matched then c.halo ℓ i else 0

theorem Chord.Matched.slotCloud_eq (he : c.Matched) (ℓ : K) (i : Slot) :
    slotCloud ℓ i c = c.halo ℓ i := by rw [slotCloud, ite_eq_left he]

theorem noCloud (he : ¬ c.Matched) (ℓ : K) (i : Slot) :
    slotCloud ℓ i c = 0 := by rw [slotCloud, ite_eq_right he]

theorem switchCloud (he : c.Matched) (ℓ : K) (i : Slot) (j k : Fin 2) :
    slotCloud ℓ i (c.switch j k) = slotCloud ℓ i c := by
  rw [(c.matched_switch j k).slotCloud_eq, he.slotCloud_eq]; rfl

theorem Chord.Motion.matched {e : K → Chord} (he : Chord.Motion e q)
    (t : K) (ht : t ∈ delta) : (e t).Matched ↔ (e 0).Matched := by
  unfold Matched
  simp only [he.x.index_i t ht, he.y.index_i t ht, he.x.index_j t ht, he.y.index_j t ht]

theorem density_arc [FourierTheory] {F : K → Y → KC} (hb : ∀ t ∈ delta, Band p (F t))
    (ha : Arc F) : Arc (fun t => density (F t)) :=
  arc_density (fun t ht => (hb t ht).lifts) (fun t ht => (hb t ht).softZ.boundSupportZ) ha

theorem density_lifts [FourierTheory] {F : K → Y → KC} (hb : ∀ t, Band p (F t))
    (hl : Lifts (Function.uncurry F)) :
    Lifts (fun z : K × Y => density (F z.1) z.2) :=
  liftsOn_density (N := fun z => F z.1)
    ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post hl)
    ⟨_, fun z _ => (hb z.1).support⟩ LiftsOn.id.snd

section

variable [RotateTheory] [WarpTheory] [IntegrationTheory] [GenericTheory]
  [DispatchTheory] [LinChangeTheory]

theorem Chord.Good.detMass (hc : c.Good m n) (h : EdgePitch r m n ℓ s)
    (he : c.Matched) : c.detMass ℓ = ∫ᶻ z, c.gauze ℓ z := by
  unfold Chord.detMass
  rw [hc.shutter h he]
  · simp only [gauze, tip, c.site_land h.pos.ne', detSq_smul, mul_div_assoc]
  · zmove [lifts_detSq]
  · exact fun _ _ _ _ => by rw [detSq_phase]

variable [ArcTheory] [PhaseTheory]

theorem Chord.Good.det_small (hc : c.Good m n) (h : EdgePitch r m n ℓ s)
    (he : c.Matched) (hx : Price (r-n) c.x.mass) (hy : Price (r-n) c.y.mass) :
    Price (2*r-10^18*n) (c.detMass ℓ) := by
  rw [hc.detMass h he]
  exact (hc.tiny_gauze h hx hy).mono (by rarith [h.nn])

variable [ElemTheory] [FourierTheory]

theorem EdgePitch.slot (h : EdgePitch r m n ℓ s) (i : Slot) :
    Cloud r m n ℓ (slotCloud ℓ i) where
  band hc := by
    unfold slotCloud; split
    · have e : 11000*n ≤ 10^18*n := by rarith [h.nn]
      exact (hc.band_halo h i).mono e e
    · exact .zero
  price hc := by
    unfold slotCloud; split
    · exact (rate_density (hc.band_swirl h i) (hc.swirl_price h i)).mono (by rarith [h.nn])
    · intro; exact .zero
  mass {c} hc := by
    by_cases he : c.Matched
    · rw [he.slotCloud_eq, hc.int_halo h, hc.detMass h he]
    · rw [noCloud he, Chord.detMass, Chord.miss he]; simp
  arc {e} he hg := by
    by_cases hm : (e 0).Matched
    · refine (density_arc (fun t ht => (hg t ht).band_swirl h i)
        ((he.decrease (by rarith [h.nn])).arc_swirl hg h i)).congr ?_
      exact fun t ht => (((he.matched t ht).mpr hm).slotCloud_eq ..).symm
    · exact (Arc.const 0).congr (fun t ht => (noCloud (mt (he.matched t ht).mp hm) ..).symm)
  lifts {c} hc := by
    by_cases he : c.Matched
    · simp_rw [fun t => (he.on_set t).slotCloud_eq]
      exact density_lifts (fun t => (hc.on_set t).band_swirl h i) (hc.lifts_swirl h i)
    · simp_rw [fun t => noCloud (c := c.set t) he]
      exact .const _
  par hc hs := by
    unfold slotCloud; split
    · exact (hc.halo_parallel h hs i).mono (by rarith [h.nn])
    · intro; exact .zero
  quiet hc he hx hy := by
    rw [he.slotCloud_eq]
    refine ⟨?_, fun hv => (hc.first_halo h hx hy i hv).mono (by epay h)⟩
    rw [hc.int_halo h, ← hc.detMass h he]
    exact hc.det_small h he hx hy

def mixerCloud (M : Chord → Y → KC) (c : Chord) : Y → KC :=
  density (M c)

omit [ElemTheory] in
theorem CoreLaw.cloud {M : Chord → Y → KC}
    (law : CoreLaw r m n ℓ s M) (h : EdgePitch r m n ℓ s) :
    Cloud r m n ℓ (mixerCloud M) where
  band hc :=
    have e : 10^16*n ≤ 10^18*n := by rarith [h.nn]
    (band_density (law.band hc)).mono e e
  price hc := (rate_density (law.band hc) (law.price hc)).mono (by rarith [h.nn])
  mass hc := by
    unfold mixerCloud
    rw [← cf_zero, cf_density (law.band hc).softZ, law.mass hc]
  arc he hg := density_arc (fun t ht => law.band (hg t ht))
    (law.arc (he.decrease (by rarith [h.nn])) hg)
  lifts hc := density_lifts (fun t => law.band (hc.on_set t)) (law.lifts hc)
  par hc hs := (rate_density (law.band hc) (law.parallel hc hs)).mono (by rarith [h.nn])
  quiet hc he hx hy := by
    unfold mixerCloud
    have d := band_density (law.band hc)
    have e := cf_density (law.band hc).softZ
    constructor
    · rw [← cf_zero, e, law.mass hc]
      exact hc.det_small h he hx hy
    · intro v hv
      refine (price_first (p := r-10^16*n) (r := r/2) d.lifts
        (fun y hy => (d.support y hy).mono (by epay h)) ?_ hv).mono (by rarith [h.nn])
      intro ξ hs
      rw [e]
      exact law.two_small hc he hx hy hs.price

end

namespace Cloud

variable {ρ : Chord → Y → KC} (w : Cloud r m n ℓ ρ)
include w

theorem sheet (hc : c.Good m n) :
    Sheet (10^18*n) (fun t => ρ (c.set t)) where
  lifts := w.lifts hc
  price t := w.price (hc.on_set t)
  band t := w.band (hc.on_set t)
  support t := (w.band (hc.on_set t)).support
  hol _ _ hg hm := w.arc (c.motion_set hg (fun _ ht =>
      (mem_disc.mp (hm ht)).sub_trans (mem_disc.mp (hm zero_mem_delta)).sub_symm))
    (fun _ _ => hc.on_set _)

variable [IntegrationTheory]

theorem mass_arc {e : K → Chord} (he : Chord.Motion e (10^18*n))
    (hg : ∀ t ∈ delta, (e t).Good m n) :
    Arc (fun t => (e t).detMass ℓ) := by
  have a : Arc (fun t => ∫ᶻ y, ρ (e t) y) :=
    arc_integralZ (fun y _ => (w.arc he hg).apply y)
      (fun t ht => (w.band (hg t ht)).softZ.integrableZ)
  exact a.congr (fun t ht => w.mass (hg t ht))

theorem mass_price (hc : c.Good m n) (hn : 0 ≤ n) :
    Price (-(10^19*n)) (c.detMass ℓ) := by
  rw [← w.mass hc]
  exact ((Tight.band (w.band hc)).priceY (fun y _ => (w.price hc).apply y)).mono (by rarith [hn])

variable (h : EdgePitch r m n ℓ s) [Mem.PolarTheory]
include h

theorem scroll_cost [CLogTheory] (hc : c.Good m n) (a : K) :
    Price (-(10^19*n)) (scroll ℓ a (ρ c)) :=
  (scroll_price h.pos.ne' (Tight.band (w.band hc)) (w.price hc)).mono (by rarith [h.nn])

theorem center [CLogTheory] (hc : c.Good m n) (a : K) :
    Price (r - 10^19*n) ((ℓ+|a|) •
      (scroll ℓ a (ρ c) - clipL (ℓ^10) a • c.detMass ℓ)) := by
  rw [← w.mass hc]
  exact (scroll_estimate h.pos h.price.price (by rarith [h.nn]) (pow_pos h.pos _)
    ((h.price.price.pow _).mono (by norm_num; epay h))
    (Tight.band (w.band hc)) (w.price hc)).mono (by rarith [h.nn])

theorem fixed_arc [ArcTheory] [ElemTheory] {e : K → Chord}
    (he : Chord.Motion e (10^18*n)) (hg : ∀ t ∈ delta, (e t).Good m n) (a : K) :
    Arc (fun t => scroll ℓ a (ρ (e t))) :=
  arc_scroll h.pos (by rarith [h.nn]) (w.arc he hg) (fun t ht => w.band (hg t ht))
    (.const a) (fun _ _ => by rw [sub_self,zero_div]; exact .zero)

end Cloud
end

open ZoomCalc Pack Set Filter Edge.Slot
open scoped ComplexConjugate

variable [Zoom] {r m n p q : ℝ} {ℓ s ε : K} {c : Chord}

namespace Chord
open scoped KArith

def fee (c : Chord) (ℓ : K) : K :=
  K.log (c.mark / ℓ^2) - K.real Bessel.eulerJ

def page (c : Chord) (ℓ : K) (i : Slot) : KC :=
  scroll ℓ (i.focus c.θ) (slotCloud ℓ i c)

def bend (c : Chord) (ℓ : K) (M : Chord → Y → KC) : KC :=
  scroll ℓ c.sep (mixerCloud M c)

def rad (c : Chord) (ℓ : K) (i : Slot) (z : Duo) : K :=
  knorm (pole (i.focus c.θ) + ℓ • c.drift ℓ i z)

def stamp (c : Chord) (ℓ : K) (i : Slot) (ε : K) (z : Duo) : K :=
  clipL ε (c.rad ℓ i z)

def stampVal (c : Chord) (ℓ : K) (i : Slot) (ε : K) : KC :=
  ∫ᶻ z, c.stamp ℓ i ε z • c.gauze ℓ z

theorem lifts_stamp [CLogTheory] (c : Chord) (ℓ : K) (i : Slot) (he : 0 < ε) :
    Lifts (c.stamp ℓ i ε) :=
  (c.lifts_drift ℓ i).post (lifts_smoothLog he)

theorem Good.rad_sq (hc : c.Good m n) (ℓ : K) (i : Slot) (z : Duo) :
    (c.formAt ℓ i z).normSq = c.mark^2 * (c.rad ℓ i z)^2 := by
  rw [hc.unfold_form, KC.smul_def, KC.normSq_mul, KC.normSq_ofK,
    ← KC.sq_abs, xc_norm]
  rfl

theorem no_page (he : ¬ c.Matched) (ℓ : K) (i : Slot) :
    c.page ℓ i = 0 := by
  rw [page, noCloud he, ← sub_self (0 : Y → KC), scroll_sub, sub_self]

namespace Good

section

variable [RotateTheory] [WarpTheory] [IntegrationTheory] [GenericTheory]
  [ElemTheory] [FourierTheory] [CLogTheory] [Mem.PolarTheory]

theorem stamp_lim (hc : c.Good m n) (h : EdgePitch r m n ℓ s) (he : c.Matched)
    (i : Slot) {a : K} (ha : 0 < a) :
    LimZ atTop (fun t => c.stampVal ℓ i (a*mon t)) (c.page ℓ i) := by
  have b := hc.band_halo h i
  have pr := rate_density (hc.band_swirl h i) (hc.swirl_price h i)
  change Price _ (c.halo ℓ i) at pr
  rw [page, he.slotCloud_eq]
  intro p
  filter_upwards [smoothScroll_uniform h.pos.ne' ha (11000*n)
    (-(10^6*n)-2*(11000*n)) 0 p] with t ht
  have hon := ht (Tight.band b) pr _ (i.focus_price c.θ)
  rw [smoothScroll, hc.push_halo h i (lifts_smoothLog (mul_pos ha (mon_pos t)))] at hon
  exact hon

end

/-! ## Diagonal -/

lemma raw_error [ArcTheory] [ElemTheory] (he : Price p ε) (x : K) :
    Price (p+p) (x^2 * (K.log x - clipL ε x)) := by
  have d : Price (p+p) (x^2 - (ε^2+x^2)) := by simpa [sq] using (he.mul he).neg
  have u : Price (p+p) (x^2 * (K.log (x^2) - K.log (ε^2+x^2))) := by
    rcases eq_or_ne (x^2) 0 with hz|hz
    · rw [hz,zero_mul]; exact .zero
    obtain ⟨v,hv⟩ := exists_exact hz
    rcases lt_or_ge v (p+p) with vm|vm
    · exact (hv.price.mul ((hol_log hv.low).price_sub_disc (fun _ _ => Price.log _)
        mem_disc_self (mem_disc.mpr (d.high vm).sub_symm) d)).mono (by rarith)
    · exact (hv.price.mul ((Price.log _).sub (Price.log _))).mono (by rarith [vm])
  rw [K.log_pow] at u
  rw [clipL, sub_div' (by norm_num : (2:K) ≠ 0), ← mul_div_assoc, mul_comm x.log]
  norm_num only [Nat.cast_ofNat] at u
  exact (u.div lowTwo).mono (by rarith)

variable (hc : c.Good m n) (h : EdgePitch r m n ℓ s)
include hc h

lemma rad_diag (z : Duo) :
    2*K.sqrt (detSq (c.land ℓ z)) = (c.mark / ℓ^2) * c.rad ℓ det z := by
  have g := c.tip_eq ℓ z
  rw [hc.rad_sq, tip, c.site_land h.pos.ne', detSq_smul] at g
  have nn : 0 ≤ (c.mark / ℓ^2) * c.rad ℓ det z :=
    mul_nonneg (div_nonneg hc.mark_freq.pos.le (sq_nonneg _)) (knorm_nonneg _)
  refine (sq_eq_sq₀ (mul_nonneg (by norm_num) (K.sqrt_nonneg _)) nn).mp ?_
  rw [mul_pow, K.sq_sqrt (detSq_nonneg _), mul_pow, div_pow, div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero _ (pow_ne_zero _ h.pos.ne'))]
  linear_combination 8*g

lemma diag_stamp (z : Duo) :
    ℓ^4 * afWeight 0 (c.land ℓ z) =
      c.tip ℓ z * (c.fee ℓ - 1 + K.log (c.rad ℓ det z)) := by
  rw [afWeight, ← mul_assoc, ← mul_div_assoc, ← detSq_smul,
    ← c.site_land h.pos.ne', hc.rad_diag h]
  change c.tip ℓ z * _ = _
  rcases eq_or_ne (c.rad ℓ det z) 0 with e|e
  · simp [tip_eq, hc.rad_sq, e]
  · rw [K.log_mul (div_ne_zero hc.mark_freq.pos.ne' (pow_ne_zero _ h.pos.ne')) e, fee]
    congr 1; ring

theorem diag_error [ArcTheory] [ElemTheory] (he : Price p ε) (z : Duo) :
    Price (p+p-2*m)
      (ℓ^4 * afWeight 0 (c.land ℓ z) -
        (c.fee ℓ - 1 + c.stamp ℓ det ε z) * c.tip ℓ z) := by
  rw [hc.diag_stamp h, mul_comm _ (c.tip ℓ z), ← mul_sub,
    add_sub_add_left_eq_sub, tip_eq, hc.rad_sq, div_mul_eq_mul_div, mul_assoc]
  have low8 : Low 0 (8:K) := by
    rw [show (8:K) = 4*2 by norm_num]; simpa using low4.mul lowTwo
  exact ((((hc.mark_freq.price.pow 2).mul (raw_error he _))).div low8).mono
    (by norm_num)

section

variable [RotateTheory] [WarpTheory] [IntegrationTheory] [GenericTheory]
  [DispatchTheory] [LinChangeTheory]
  [ElemTheory] [FourierTheory] [CLogTheory] [Mem.PolarTheory]

theorem diag_eq [AFTheory] [ArcTheory] :
    c.diag ℓ = (c.fee ℓ - 1) • (c.detMass ℓ) + c.page ℓ det := by
  by_cases he : c.Matched
  swap
  · rw [no_page he, Chord.detMass, miss he, smul_zero, add_zero]
    exact miss he (afWeight 0) ℓ
  have g := hc.stamp_lim h he det one_pos
  simp only [one_mul] at g
  apply LimZ.uniq _ ((LimZ.const _).add g)
  intro p
  filter_upwards [eventually_ge_atTop (p/2+10^6*n)] with t ht
  have l : Lifts (afWeight 0) := ((LiftsOn.const 0).pair .id).post lifts_afWeight
  have d : c.diag ℓ = _ := hc.shutter h he l (fun θ θ' x y => by simp [afWeight, detSq_phase])
  apply Price.sub_symm
  rw [hc.detMass h he, stampVal, d, ← integralZ_smul, ← integralZ_add, ← integralZ_sub]
  simp_rw [← add_smul, gauze, smul_smul, ← sub_smul]
  exact (((Tight.band (hc.cells h)).smul
      (((LiftsOn.const _).mul ((c.lifts_land ℓ).post l)).sub
        (((LiftsOn.const _).add (c.lifts_stamp ℓ det (mon_pos t))).mul (c.lifts_tip ℓ)))).priceDuo
    (fun z _ => (hc.diag_error h (.mon t) z).smul (hc.cells_price h z))).mono
      (by rarith [ht,h.nn,h.mn])

end

/-! ## Through

The clipped logs after rewriting the through multiplier in terms of
the drifts have a variable regularization scale. It's enough to know
that this scale is within a fixed factor of the original one.
The error in replacing it can then be treated by positivity.
-/

omit hc h in
lemma erg_range (h : EdgePitch r m n ℓ s) {u : Post} (hu : u.Mild m)
    {x : Sp} (hx : Price (-(10000*n)) x) :
    u.f/2 ≤ erg (u.Z + ℓ • x) ∧ erg (u.Z + ℓ • x) ≤ 2*u.f := by
  have l : Low m (u.f/2) := by
    simpa using hu.freq.low.div (Price.ofNat 2)
  have d := ((erg_near h hu hx).mono (by rarith [h.nonneg])).abs_lt l
  rw [abs_of_pos (half_pos hu.freq.pos), abs_lt] at d
  constructor <;> karith [d.1,d.2]

theorem ratio_region {z : Duo} (hz : Price (-(10000*n)) z) :
    let D := ℓ^4 * (erg (c.land ℓ z).1 * erg (c.land ℓ z).2)
    c.ff ≤ 4*D ∧ D ≤ 4*c.ff := by
  have scale (x : Sp) : erg (ℓ • x) = ℓ^2 * erg x := by
    rw [erg_eq, pairZ_smul_left, pairZ_smul_right, erg_eq]; ring
  have e : erg (c.site ℓ z).1 * erg (c.site ℓ z).2 =
      ℓ^4 * (erg (c.land ℓ z).1 * erg (c.land ℓ z).2) := by
    rw [c.site_land h.pos.ne', Prod.smul_fst, Prod.smul_snd, scale, scale]; ring
  rw [← e]
  simp only [ff,site,siteX,siteY,coreX,coreY]
  obtain ⟨lx,ux⟩ := erg_range h hc.x.mild hz.fst
  obtain ⟨ly,uy⟩ := erg_range h hc.y.mild hz.snd
  constructor
  · have p := mul_le_mul lx ly (half_pos hc.fy.pos).le (erg_nonneg _)
    karith [p]
  · exact (mul_le_mul ux uy (erg_nonneg _) (mul_pos (by norm_num) hc.fx.pos).le).trans
      (le_of_eq (by ring))

theorem rad_scale (i : Slot) (z : Duo) :
    c.mark^2 * c.rad ℓ i z ^ 2 =
      ℓ^4 * (i.form (c.land ℓ z).1 (c.land ℓ z).2).normSq := by
  rw [← hc.rad_sq]
  change (i.form (c.site ℓ z).1 (c.site ℓ z).2).normSq = _
  rw [c.site_land h.pos.ne', Prod.smul_fst, Prod.smul_snd, i.free.smul_left, i.free.smul_right,
    smul_smul, KC.smul_def, KC.normSq_mul, KC.normSq_ofK]; ring

omit hc h in
lemma clip_factor {a x u : K} (ha : 1 ≤ a) (he : 0 < ε) (e : x^2 = a*u) :
    clipL (K.sqrt a*ε) x = (K.log a + K.log (ε^2+u))/2 := by
  have pos := lt_of_lt_of_le zero_lt_one ha
  have nn : 0 ≤ u := nonneg_of_mul_nonneg_right (e ▸ sq_nonneg x) pos
  rw [clipL, e, mul_pow, K.sq_sqrt pos.le, ← mul_add,
    K.log_mul pos.ne' (add_pos_of_pos_of_nonneg (pow_pos he _) nn).ne']

theorem variableClip (he : 0 < ε) {z : Duo} (hz : Price (-(10000*n)) z) :
    ∃ b, ε ≤ b ∧ b ≤ 4*ε ∧ ℓ^4 * throughWeight ε (c.land ℓ z) =
      (c.stamp ℓ det b z - c.stamp ℓ graze b z - 1/2) * c.tip ℓ z := by
  let x := (c.land ℓ z).1
  let y := (c.land ℓ z).2
  let t := (Pack.dir x).1 ⬝ᵥ (Pack.dir y).1
  let D := ℓ^4 * (erg x * erg y)
  let a := 4*D/c.ff
  have pos := hc.ff_freq.pos
  have hh : c.ff ≤ 4*D ∧ D ≤ 4*c.ff := hc.ratio_region h hz
  have l : 1 ≤ a := (one_le_div pos).mpr hh.1
  have u : a ≤ 4^2 := (div_le_iff₀ pos).mpr (by karith [hh.2])
  refine ⟨K.sqrt a*ε, le_mul_of_one_le_left he.le ?_,
    mul_le_mul_of_nonneg_right ?_ he.le, ?_⟩
  · rw [← sq_le_sq₀ zero_le_one (K.sqrt_nonneg _), K.sq_sqrt (zero_le_one.trans l), one_pow]
    exact l
  · rw [← sq_le_sq₀ (K.sqrt_nonneg _) (by norm_num), K.sq_sqrt (zero_le_one.trans l)]
    exact u
  have r (i : Slot) (v : K)
      (g : (i.form x y).normSq = 8 * erg y * erg x * v) :
      (c.rad ℓ i z)^2 = a * (v/2) := by
    have e := hc.rad_scale h i z
    change _ = _ * (i.form x y).normSq at e
    rw [g,hc.mark_sq] at e
    dsimp only [a,D]
    rw [div_mul_eq_mul_div, eq_div_iff pos.ne']
    linear_combination e/4
  have ed := normSq_spdet y x
  have eg := normSq_spIP y x
  rw [dotProduct_comm] at ed eg
  rw [stamp, clip_factor l he (r det (1-t) ed),
    stamp, clip_factor l he (r graze (1+t) eg)]
  rw [tip,c.site_land h.pos.ne', detSq_smul, detSq, normSq_spdet]
  change ℓ^4 * (erg x * erg y * Through.kernel ε t) = _
  unfold Through.kernel
  ring

end Good

/-- Error integrand when replacing the variable cutoff scale. -/
def slips (c : Chord) (ℓ ε : K) (z : Duo) : KC :=
  (ℓ^4 * throughWeight ε (c.land ℓ z)) • c.cells ℓ z -
    (c.stamp ℓ det ε z - c.stamp ℓ graze ε z - 1/2) • c.gauze ℓ z

def width (c : Chord) (ℓ ε : K) (z : Duo) : K :=
  (c.stamp ℓ det (4*ε) z - c.stamp ℓ det ε z) +
  (c.stamp ℓ graze (4*ε) z - c.stamp ℓ graze ε z)

def margin (c : Chord) (ℓ ε : K) (z : Duo) : KC :=
  c.width ℓ ε z • c.gauze ℓ z

lemma stamp_mono (c : Chord) (ℓ : K) (i : Slot) (z : Duo) (he : 0 < ε)
    {b : K} (hb : ε ≤ b) :
    c.stamp ℓ i ε z ≤ c.stamp ℓ i b z := by
  unfold stamp clipL
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact K.log_le_log (by positivity) (by gcongr)

lemma width_nonneg (c : Chord) (ℓ : K) (z : Duo) (he : 0 < ε) : 0 ≤ c.width ℓ ε z :=
  add_nonneg (sub_nonneg.mpr (c.stamp_mono ℓ det z he (by karith [he])))
    (sub_nonneg.mpr (c.stamp_mono ℓ graze z he (by karith [he])))

theorem Good.slips_le [RotateTheory] [WarpTheory]
    (hc : c.Good m n) (h : EdgePitch r m n ℓ s)
    (he : 0 < ε) (z : Duo) :
    (c.slips ℓ ε z).abs ≤ c.width ℓ ε z * (c.gauze ℓ z).abs := by
  unfold slips
  rcases eq_or_ne (c.cells ℓ z) 0 with hz|hz
  · simp [gauze,hz]
  obtain ⟨b,l,u,g⟩ := hc.variableClip h he ((hc.cells h).support z hz)
  rw [g,mul_smul, ← gauze, ← sub_smul, KC.smul_def, KC.abs_mul, KC.abs_ofK]
  refine mul_le_mul_of_nonneg_right ?_ (KC.abs_nonneg _)
  have ha i := c.stamp_mono ℓ i z he l
  have hd i := c.stamp_mono ℓ i z (he.trans_le l) u
  unfold width
  rw [abs_le]
  constructor <;> karith [ha det, ha graze, hd det, hd graze]

/-- Positive comparisons: retain just the u (resp. v) profile
on each leg. -/
def bright (c : Chord) : Chord :=
  ⟨{ c.x with v := c.x.u }, { c.y with v := c.y.u }⟩

def dark (c : Chord) : Chord :=
  ⟨{ c.x with u := c.x.v }, { c.y with u := c.y.v }⟩

theorem Good.sun (hc : c.Good m n) : c.bright.Good m n :=
  ⟨⟨hc.x.mild, hc.x.band_u, hc.x.band_u, hc.x.price_u, hc.x.price_u⟩,
    ⟨hc.y.mild, hc.y.band_u, hc.y.band_u, hc.y.price_u, hc.y.price_u⟩, hc.frame⟩

theorem Good.shade (hc : c.Good m n) : c.dark.Good m n :=
  ⟨⟨hc.x.mild, hc.x.band_v, hc.x.band_v, hc.x.price_v, hc.x.price_v⟩,
    ⟨hc.y.mild, hc.y.band_v, hc.y.band_v, hc.y.price_v, hc.y.price_v⟩, hc.frame⟩

lemma abs_pairs (a b c d : KC) :
    (kip b a * kip d c).abs ≤ (kip a a * kip c c).re + (kip b b * kip d d).re := by
  have k (u v w x : KC) : kip v u * kip x w = kip (v*x) (u*w) := by
    rw [kip_kc, kip_kc, kip_kc, map_mul, mul_mul_mul_comm]
  have l (x : KC) : (kip x x).re = x.abs^2 := by
    rw [kip_kc, KC.sq_abs]
    simp [KC.normSq_apply, sq]
  rw [k,k,k,l,l,kip_kc,KC.abs_mul, KC.abs_conj]
  karith [sq_nonneg ((a*c).abs - (b*d).abs),sq_nonneg (a*c).abs,sq_nonneg (b*d).abs]

lemma margin_bound (c : Chord) (ℓ : K) (he : 0 < ε) (z : Duo) :
    c.width ℓ ε z * (c.gauze ℓ z).abs ≤
      (c.bright.margin ℓ ε z + c.dark.margin ℓ ε z).re := by
  change _ ≤ (c.width ℓ ε z • (c.tip ℓ z • c.bright.cells ℓ z) +
    c.width ℓ ε z • (c.tip ℓ z • c.dark.cells ℓ z)).re
  have ht : 0 ≤ c.tip ℓ z := div_nonneg (detSq_nonneg _) (by norm_num)
  rw [gauze, ← smul_add, ← smul_add]
  simp only [KC.smul_def, KC.abs_mul, KC.abs_ofK, abs_of_nonneg ht,
    KC.mul_re, KC.ofK_re, KC.ofK_im, zero_mul, sub_zero, KC.add_re]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_pairs ..) ht)
    (c.width_nonneg ℓ z he)

namespace Good

variable (hc : c.Good m n) (h : EdgePitch r m n ℓ s)
include hc h

variable [RotateTheory] [WarpTheory] [IntegrationTheory] [CLogTheory]

theorem integ_margin (he : 0 < ε) : IntegrableZ (c.margin ℓ ε) volumeZ :=
  have hp : 0 < 4*ε := by positivity
  ((Tight.band (hc.band_gauze h)).smul
    (((c.lifts_stamp ℓ det hp).sub (c.lifts_stamp ℓ det he)).add
      ((c.lifts_stamp ℓ graze hp).sub (c.lifts_stamp ℓ graze he)))).integrable

theorem integ_slips (he : 0 < ε) : IntegrableZ (c.slips ℓ ε) volumeZ :=
  (((Tight.band (hc.cells h)).smul ((LiftsOn.const _).mul
      ((c.lifts_land ℓ).post (ThroughBox.lifts_weight he)))).sub
    ((Tight.band (hc.band_gauze h)).smul
      (((c.lifts_stamp ℓ det he).sub (c.lifts_stamp ℓ graze he)).sub (.const _)))).integrable

variable [GenericTheory] [ElemTheory] [FourierTheory] [Mem.PolarTheory]

theorem margin_lim (he : c.Matched) :
    LimZ atTop (fun t => integralZ volumeZ (c.margin ℓ (mon t))) 0 := by
  have u i := (hc.stamp_lim h he i (by norm_num : (0:K)<4)).sub
    (hc.stamp_lim h he i one_pos)
  have g := (u det).add (u graze)
  unfold margin width
  simp_rw [add_smul, sub_smul, integralZ_add, integralZ_sub]
  simp only [one_mul,sub_self,add_zero] at g
  exact g

theorem slips_lim (he : c.Matched) :
    LimZ atTop (fun t => integralZ volumeZ (c.slips ℓ (mon t))) 0 := by
  intro p
  filter_upwards [((hc.sun.margin_lim h he).add (hc.shade.margin_lim h he)) p] with t ht
  rw [add_zero, sub_zero, ← integralZ_add] at ht
  rw [sub_zero, ← price_norm_iff]
  have hp := mon_pos t
  refine ht.re.of_le (KC.abs_nonneg _)
    ((norm_integralZ_le_integralZ_norm (hc.integ_slips h hp)).trans ?_)
  rw [re_integralZ]
  exact integralZ_mono ((hc.integ_slips h hp).comp LiftsOn.id.norm (by simp))
    (((hc.sun.integ_margin h hp).add (hc.shade.integ_margin h hp)).comp LiftsOn.id.re (by simp))
    (fun z _ => (hc.slips_le h hp z).trans (c.margin_bound ℓ hp z))

variable [DispatchTheory] [ThroughBoxTheory] [LinChangeTheory]

theorem through_eq :
    c.through ℓ = c.page ℓ det - c.page ℓ graze - (1/2:K) • c.detMass ℓ := by
  have L : LimZ atTop
      (fun t => c.box (duoBox (throughWeight (mon t))) ℓ) (c.through ℓ) := by
    unfold through box
    refine LimZ.smul (LimZ.const ((2*K.pi/ℓ)^2)) ?_
    intro p
    obtain ⟨q,g⟩ := throughBox_approx (hc.x.ket h) (hc.y.ket h) (hc.x.bra h) (hc.y.bra h) p
    exact (eventually_ge_atTop q).mono (fun t ht => g _ (mon_pos t) ((Price.mon t).mono ht))
  apply L.uniq
  by_cases he : c.Matched
  swap
  · rw [no_page he,no_page he,Chord.detMass,miss he,smul_zero,sub_zero,sub_zero]
    simp_rw [miss he]
    exact .const _
  have e i := hc.stamp_lim h he i one_pos
  have g := (hc.slips_lim h he).add
    (((e det).sub (e graze)).sub (LimZ.const ((1/2:K) • c.detMass ℓ)))
  rw [zero_add] at g
  convert g using 1
  funext t
  rw [hc.shutter h he (ThroughBox.lifts_weight (mon_pos t)) (by
    intro θ φ x y; simp [throughWeight, erg_phase, dir_phase])]
  rw [hc.detMass h he, ← integralZ_smul]
  unfold slips
  simp only [one_mul, stampVal, sub_smul, integralZ_sub, sub_add_cancel]

end Good
end Chord

/-! ## Mixer -/

namespace CoreLaw

open ZoomCalc.Characteristic

variable [PlaneTheory] [IntegrationTheory] [GenericTheory] [Mem.PolarTheory]
  [ElemTheory] [FourierTheory]
variable {M : Chord → Y → KC} (law : CoreLaw r m n ℓ s M)
  (h : EdgePitch r m n ℓ s) (hc : c.Good m n)
include law h hc

theorem mix_eq :
    c.mixPart ℓ s = - ((c.fee ℓ) • c.detMass ℓ) - c.bend ℓ M := by
  have soft := (law.band hc).softZ
  let y := pole (c.sep/ℓ)
  let G (v : Y) := KC.phase (pairZ y v) • M c v
  have g0 : G 0 = c.detMass ℓ := by simp [G,law.mass hc]
  have pos := div_pos hc.mark_freq.pos h.pos
  have spt v (nv : G v ≠ 0) : knorm v < c.mark/ℓ := by
    have w := (law.band hc).support v (right_ne_zero_of_smul nv)
    have g := ((price_knorm_iff.mpr w).high (show m-r < _ by epay h)).abs_lt
      (hc.mark_freq.low.div h.price.price h.pos.ne')
    rwa [abs_of_pos pos, abs_of_nonneg (knorm_nonneg _)] at g
  have pair v : pairZ y v = c.sep/ℓ * v 0 := by
    unfold y pole; rw [pairZ_smul_left, pairZ_comm, Chord.axis_pair]
  have d : density G = fun z => density (M c) (z-y) :=
    funext fun z => congrArg (fourierScale Y • ·) (fourierZ_modulate (M c) y z)
  rw [law.finite_part hc]
  simp_rw [← pair]
  change finitePart (c.mark/ℓ) G = _
  have softG : SoftZ G := soft.modulate y
  rw [finitePart_log softG pos spt,g0,logCF,d]
  have cost : Plane.eulerJ - K.log (c.mark/ℓ) = -c.fee ℓ - K.log ℓ := by
    rw [Chord.fee, sq, ← div_div, K.log_div pos.ne' h.pos.ne', Plane.eulerJ]
    ring
  unfold Chord.bend scroll mixerCloud
  rw [cost, sub_smul, neg_smul, ← cf_zero, cf_density soft, law.mass hc, ← sub_sub]

end CoreLaw

/-! ## Summary -/

/-- Ledger with the three scrolls (two spinor slot profiles and the mixer
disruption). Captures all needed dependencies with the kernel
construction. -/
structure Ledger (r m n : ℝ) (ℓ s : K) (M : Chord → Y → KC) : Prop where
  pitch : EdgePitch r m n ℓ s
  core : CoreLaw r m n ℓ s M
  slot (i : Slot) : Cloud r m n ℓ (slotCloud ℓ i)
  mixer : Cloud r m n ℓ (mixerCloud M)
  mix_eq {c : Chord} (hc : c.Good m n) :
    c.mixPart ℓ s = - ((c.fee ℓ) • c.detMass ℓ) - c.bend ℓ M
  diag_eq {c : Chord} (hc : c.Good m n) :
    c.diag ℓ = (c.fee ℓ - 1) • (c.detMass ℓ) + c.page ℓ det
  through_eq {c : Chord} (hc : c.Good m n) :
    c.through ℓ = c.page ℓ det - c.page ℓ graze - (1/2:K) • c.detMass ℓ
  lead {c : Chord} (hc : c.Good m n) (he : c.Matched) :
    Price (r-10^6*n) (c.detMass ℓ - c.wt • (c.x.mass*c.y.mass))

theorem EdgePitch.ledger
    [RotateTheory] [PhaseTheory] [WarpTheory] [DispatchTheory] [AFTheory]
    [IntegrationTheory] [GenericTheory] [ElemTheory] [ArcTheory]
    [FourierTheory] [LinChangeTheory] [PlaneTheory] [Mem.PolarTheory]
    [ThroughBoxTheory] [WarpCore] [CLogTheory]
    (h : EdgePitch r m n ℓ s) :
    ∃ M, Ledger r m n ℓ s M := by
  obtain ⟨M,g⟩ := WarpCore.core h
  refine ⟨M, h, g, h.slot, g.cloud h, g.mix_eq h,
    (fun hc => hc.diag_eq h), (fun hc => hc.through_eq h), fun hc he => ?_⟩
  rw [hc.detMass h he]
  exact hc.lead_gauze h

namespace Ledger

variable {M : Chord → Y → KC} (g : Ledger r m n ℓ s M)

section Chord

variable (hc : c.Good m n)
include g hc

theorem flat_eq :
    c.flat ℓ s = c.page ℓ det - c.bend ℓ M - c.detMass ℓ := by
  rw [← sub_add_cancel (c.flat ℓ s) (c.diag ℓ), ← Chord.mixPart,
    g.mix_eq hc, g.diag_eq hc, sub_smul, one_smul]
  abel

theorem periodic_det : PeriodicAngle (fun t => (c.set t).page ℓ det) := by
  have e t : (c.set t).page ℓ det =
      (c.set t).diag ℓ - (c.fee ℓ - 1) • (c.set t).detMass ℓ := by
    rw [g.diag_eq (hc.on_set t), show (c.set t).fee ℓ = c.fee ℓ by rfl, add_sub_cancel_left]
  simp_rw [e]
  exact (c.periodic_box _ ℓ).sub ((PeriodicAngle.const _).smul (c.periodic_box _ ℓ))

theorem periodic_bend : PeriodicAngle (fun t => (c.set t).bend ℓ M) := by
  have e t : (c.set t).bend ℓ M =
      (c.set t).page ℓ det - (c.set t).detMass ℓ - (c.set t).flat ℓ s := by
    rw [g.flat_eq (hc.on_set t)]; abel
  simp_rw [e]
  exact ((g.periodic_det hc).sub (c.periodic_box _ ℓ)).sub (c.periodic_box _ ℓ)

theorem det_switch (he : c.Matched) (j k : Fin 2) :
    (c.switch j k).detMass ℓ = c.detMass ℓ := by
  rw [← (g.slot det).mass (hc.on_switch j k), ← (g.slot det).mass hc, switchCloud he]

omit g hc in
lemma page_switch (he : c.Matched) (ℓ : K) (i : Slot) (j k : Fin 2) :
    (c.switch j k).page ℓ i = c.page ℓ i := by
  unfold Chord.page
  rw [switchCloud he]; rfl

theorem through_switch (he : c.Matched) (j k : Fin 2) :
    (c.switch j k).through ℓ = c.through ℓ := by
  rw [g.through_eq (hc.on_switch j k),g.through_eq hc, page_switch he, page_switch he,
    g.det_switch hc he]

theorem through_mismatch (he : ¬ c.Matched) : c.through ℓ = 0 := by
  rw [g.through_eq hc, Chord.no_page he, Chord.no_page he, Chord.detMass, Chord.miss he]
  simp

variable [IntegrationTheory] [CLogTheory] [Mem.PolarTheory]

theorem flat_price : Price (-(10^29*n)) (c.flat ℓ s) := by
  rw [g.flat_eq hc]
  exact ((((g.slot det).scroll_cost g.pitch hc _).sub
    (g.mixer.scroll_cost g.pitch hc _)).sub
    (g.mixer.mass_price hc g.pitch.nn)).mono (by rarith [g.pitch.nn])

theorem through_price : Price (-(10^29*n)) (c.through ℓ) := by
  rw [g.through_eq hc]
  have p := (Price.one.div lowTwo).smul (g.mixer.mass_price hc g.pitch.nn)
  exact ((((g.slot det).scroll_cost g.pitch hc _).sub
    ((g.slot graze).scroll_cost g.pitch hc _)).sub
    (p.mono (by rarith))).mono (by rarith [g.pitch.nn])

theorem diag_price : Price (-(10^29*n)) (c.diag ℓ) := by
  rw [g.diag_eq hc]
  have f : Price 0 (c.fee ℓ - 1) :=
    ((Price.log _).sub (Price.real _)).sub Price.one
  have p := f.smul (g.mixer.mass_price hc g.pitch.nn)
  rw [zero_add] at p
  exact (p.add ((g.slot det).scroll_cost g.pitch hc _)).mono (by rarith [g.pitch.nn])

theorem flat_mismatch [FourierTheory] (he : ¬ c.Matched) :
    Price (8*r - 10^29*n) (c.flat ℓ s) := by
  rw [g.flat_eq hc, Chord.no_page he, Chord.detMass, Chord.miss he, sub_zero, zero_sub]
  exact (scroll_price g.pitch.pos.ne' (Tight.band (g.mixer.band hc))
    (rate_density (g.core.band hc) (g.core.mismatch hc he))).neg.mono (by rarith [g.pitch.nn])

end Chord

section Arc

variable [ElemTheory] {e : K → Chord} (he : Chord.Motion e (10^29*n))
  (hc : ∀ t ∈ delta, (e t).Good m n)
include g he hc

theorem fee_arc : Arc (fun t => (e t).fee ℓ) := by
  have a := he.stir_mark hc (by epay g.pitch)
  refine ((a.arc.log (hc _ zero_mem_delta).mark_freq.low
    (fun t ht => (a.step t ht).mono (by epay g.pitch))).sub
    (.const (K.log (ℓ^2) + K.real Bessel.eulerJ))).congr ?_
  intro t ht
  dsimp only
  rw [Chord.fee, K.log_div (hc t ht).mark_freq.pos.ne' (pow_ne_zero _ g.pitch.pos.ne')]
  exact (sub_sub ..).symm

omit hc in
theorem sep_arc : Arc (fun t => (e t).sep) := by
  have x := he.x.move.arc
  have y := he.y.move.arc
  have a : Arc (fun t => (e t).θ/2) := by
    simp only [Chord.θ, div_eq_mul_inv]
    exact (x.2.1.sub y.2.1).mul (.const _)
  have d t (ht : t ∈ delta) : Price 0 ((e t).θ/2 - (e 0).θ/2) := by
    rw [← sub_div, Chord.θ, Chord.θ, sub_sub_sub_comm]
    exact (((he.x.move.angle t ht).price.sub (he.y.move.angle t ht).price).div lowTwo).mono
      (by rarith [g.pitch.nn])
  exact ((x.1.2.2.add y.1.2.2).mul (a.sin d)).sub
    ((x.1.2.1.sub y.1.2.1).mul (a.cos d))

variable [ArcTheory] [IntegrationTheory] [Mem.PolarTheory]

theorem mixPart_arc
    (ha : ∀ t ∈ delta, High (10^29*n) (((e t).sep - (e 0).sep)/(ℓ + |(e 0).sep|))) :
    Arc (fun t => (e t).mixPart ℓ s) := by
  have d : Chord.Motion e (10^18*n) := he.decrease (by rarith [g.pitch.nn])
  exact (((g.fee_arc he hc).smul (g.mixer.mass_arc d hc)).neg.sub
    (arc_scroll g.pitch.pos (by rarith [g.pitch.nn]) (g.mixer.arc d hc)
      (fun t ht => g.mixer.band (hc t ht)) (g.sep_arc he)
      (fun t ht => (ha t ht).mono (by rarith [g.pitch.nn])))).congr
    (fun t ht => (g.mix_eq (hc t ht)).symm)

variable (ha : ∀ t ∈ delta, (e t).θ = (e 0).θ)
include ha

lemma page_arc (i : Slot) : Arc (fun t => (e t).page ℓ i) := by
  refine ((g.slot i).fixed_arc g.pitch (he.decrease (by rarith [g.pitch.nn])) hc
    (i.focus (e 0).θ)).congr ?_
  intro t ht
  simp only [Chord.page, ha t ht]

theorem diag_arc : Arc (fun t => (e t).diag ℓ) :=
  ((((g.fee_arc he hc).sub (.const _)).smul
    (g.mixer.mass_arc (he.decrease (by rarith [g.pitch.nn])) hc)).add
      (g.page_arc he hc ha det)).congr (fun t ht => (g.diag_eq (hc t ht)).symm)

theorem through_arc : Arc (fun t => (e t).through ℓ) :=
  (((g.page_arc he hc ha det).sub (g.page_arc he hc ha graze)).sub
    ((Arc.const _).smul (g.mixer.mass_arc (he.decrease (by rarith [g.pitch.nn])) hc))).congr
      (fun t ht => (g.through_eq (hc t ht)).symm)

end Arc

end Ledger

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge
