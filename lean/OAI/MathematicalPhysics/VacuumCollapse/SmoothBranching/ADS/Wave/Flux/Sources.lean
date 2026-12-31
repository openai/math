module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeGradient
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticePlayed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeSpinFar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeWhirl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeIncline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeFluxLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBoard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTruncAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Torque forms and axial cancellation

Reflecting proof; cf. ADS torque flux lemma.
A smooth angular field paired against the axial rotation derivative
of another. We test after applying a symmetric, invariant through
operator; the resulting bilinear form is skew. Sums versus slow
rotating profiles vanish, by exact angular averaging.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Flux

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc Set

section
variable [Zoom]
open scoped Matrix

abbrev Field2 := KS2 → K
abbrev Op := Field2 → Field2
abbrev Band (f : Field2) := RegularZ 1.1 f univ
abbrev R (f : Field2) := kRderiv 2 f

omit [Zoom] in theorem band_ok : (0 : ℝ) ≤ 1.1 := by norm_num

/-- Active rotation. -/
def rot (t : K) (f : Field2) : Field2 := f ∘ KS2.rotate (KS3.az (-t))

@[simp] theorem rot_zero (f : Field2) : rot 0 f = f := by
  funext x
  simp only [rot, Function.comp_apply, neg_zero, azimuth_zero, KS2.rotate_one]

theorem rot_rot (t u : K) (f : Field2) : rot t (rot u f) = rot (t + u) f := by
  funext x
  simp only [rot, Function.comp_apply, neg_add_rev, azimuth_add, KS2.rotate_mul]

theorem rot_smul (t a : K) (f : Field2) : rot t (a • f) = a • rot t f := rfl

theorem rot_sub (t : K) (f g : Field2) : rot t (f - g) = rot t f - rot t g := rfl

variable {p q : ℝ} {f g : Field2}

theorem axial_iff : KS2.Axial f ↔ ∀ t, rot t f = f := by
  refine ⟨fun h t => funext (h _), fun h t x => ?_⟩
  simpa only [rot, neg_neg, Function.comp_apply] using congrFun (h (-t)) x

theorem price_rot (h : Price p f) (t : K) : Price p (rot t f) := fun _ => h _

/-- Small nonaxial part, measured by rotation defect. -/
structure Charge (p : ℝ) (f : Field2) : Prop where
  band : Band f
  defect (t : K) : Price p (rot t f - f)

private theorem dif_orbit [ElemTheory] (x : KS2) :
    HasDifZ (fun t => (KS2.rotate (KS3.az t) x).1) 0 1 (kRframe 2 x) := by
  change HasDifZ (fun t => KS3.rotate (KS3.az t) *ᵥ x.1) _ _ _
  simp only [KS3.az_mulVec]
  have i : HasDifZ (fun t : K => t) 0 1 1 := .id
  apply hasDifZ_pi_iff.mpr
  intro j
  fin_cases j
  · simpa [kRframe, cross3] using
      (i.cos.mul (.const (x.1 0))).sub (i.sin.mul (.const (x.1 1)))
  · simpa [kRframe, cross3] using
      (i.sin.mul (.const (x.1 0))).add (i.cos.mul (.const (x.1 1)))
  · simp [kRframe, cross3]
    exact .const _

section
variable [KmanTheory]

theorem Band.rot (hf : Band f) (t : K) : Band (rot t f) :=
  hf.pre (KS2.rot_tight _) band_ok (mapsTo_univ ..)

theorem Band.R (hf : Band f) : Band (R f) :=
  hf.op (kRderiv 2) band_ok

theorem axial_R [ArcTheory] [ElemTheory] (hf : Band f) (ha : KS2.Axial f) :
    R f = 0 := by
  funext x
  unfold KS2.Axial at ha
  have d := (dif_orbit x).comp (hf.hol _ (mem_univ _)).pull_ksph_at
  simp only [KSph.toSph_val_self, ha, azimuth_zero, KS2.rotate_one] at d
  exact d.uniq (.const _)

theorem R_rot (hf : Band f) (t : K) : R (rot t f) = rot t (R f) := by
  funext x
  have h := congrFun (KS2.rotate_kRderiv hf.smoothZ (KS3.az (-t)) x) 2
  have e : (KS3.rotate (KS3.az (-t)))ᵀ = KS3.rotate (KS3.az t) := by
    rw [← KS3.rotate_inv]
    congr 1
    exact inv_eq_of_mul_eq_one_right (by rw [← azimuth_add, neg_add_cancel, azimuth_zero])
  rw [e, KS3.az_mulVec] at h
  exact h

private theorem R_mul (hf : Band f) (hg : Band g) (x : KS2) :
    R (fun y => f y * g y) x = R f x * g x + f x * R g x := by
  have d := (KS2.frame_dif hf.smoothZ 2 x).mul (KS2.frame_dif hg.smoothZ 2 x)
  rw [KSph.toSph_val_self] at d
  exact d.difZ

end

/-! ## Pairing against R -/

def test (f g : Field2) : K := ∫ᶻ x, R f x * g x ∂kProb2

theorem test_add (f g h : Field2) : test f (g + h) = test f g + test f h := by
  simp only [test, Pi.add_apply, mul_add, integralZ_add]

theorem test_sub (f g h : Field2) : test f (g - h) = test f g - test f h := by
  simp only [test, Pi.sub_apply, mul_sub, integralZ_sub]

theorem test_smul (f : Field2) (a : K) (g : Field2) : test f (a • g) = a * test f g := by
  simp only [test, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, integralZ_const_mul]

section
variable [KmanTheory] [KBridgeTheory]

theorem test_skew (hf : Band f) (hg : Band g) : test f g = -test g f := by
  have p : Band (fun y => f y * g y) := hf.mul hg
  rw [← add_eq_zero_iff_eq_neg, test, test, ← integralZ_add,
    integralZ_congr' (g := R (fun y => f y * g y))
      (fun x _ => by rw [R_mul hf hg, mul_comm (R g x)]),
    kProb_integral p.R.liftsOn, kArea2_kRderiv _ p.smoothZ, smul_zero]

theorem test_axial [ArcTheory] [ElemTheory]
    (hf : Band f) (hg : Band g) (ha : KS2.Axial g) : test f g = 0 := by
  rw [test_skew hf hg, test, axial_R hg ha]
  simp only [Pi.zero_apply, zero_mul, integralZ_zero, neg_zero]

theorem test_const [ArcTheory] [ElemTheory] (hf : Band f) (a : K) :
    test f (fun _ => a) = 0 :=
  test_axial hf (RegularZ.const _) (fun _ _ => rfl)

theorem test_rot (hf : Band f) (hg : Band g) (t : K) :
    test (rot t f) (rot t g) = test f g := by
  rw [test, test, kProb_integral ((hf.rot t).R.liftsOn.mul (hg.rot t).liftsOn),
    kProb_integral (hf.R.liftsOn.mul hg.liftsOn), R_rot hf]
  exact congrArg _ (kArea2_rotate (KS3.az (-t)) (hf.R.liftsOn.mul hg.liftsOn))

end

variable {L : Op}

theorem test_through_skew [KmanTheory] [KBridgeTheory]
    (h : Through.Good L) (hf : Band f) (hg : Band g) :
    test f (L g) = -test g (L f) := by
  rw [test, ← h.pair hf.R.smoothZ hg.smoothZ, h.deriv hf.smoothZ]
  exact test_skew (h.reg band_ok hf) hg

/-! ## The Poisson form -/

section
variable [Through]

def shear (f g : Field2) : K := test f (Through.poisson g)

variable [ThroughTheory]

theorem shear_smul (f : Field2) (a : K) (hg : Band g) :
    shear f (a • g) = a * shear f g := by
  rw [shear, shear, (Through.smooth_poisson.good 0).smul hg.smoothZ, test_smul]

theorem shear_sub (f : Field2) (hg : Band g) {h : Field2} (hh : Band h) :
    shear f (g - h) = shear f g - shear f h := by
  have e := (Through.smooth_poisson.good 0).add (f := g - h) (hg.sub hh).smoothZ hh.smoothZ
  rw [sub_add_cancel] at e
  rw [shear, shear, shear, e, test_add, add_sub_cancel_right]

variable [KmanTheory]

theorem shear_stress (hf : Band f) {J : KS2 → Fin 3 → K} (hJ : RegularZ 1.1 J univ) :
    shear f (Through.gradAdj J) = Through.stress f J := by
  have h := Through.smooth_poisson.good 0
  rw [shear, test, ← h.pair hf.R.smoothZ (Through.gradAdj_smooth hJ.smoothZ)]
  exact Through.gradAdj_pair (h.smooth hf.R.smoothZ) hJ.smoothZ

variable [KBridgeTheory]

theorem shear_skew (hf : Band f) (hg : Band g) : shear f g = -shear g f :=
  test_through_skew (Through.smooth_poisson.good 0) hf hg

theorem shear_rot (hf : Band f) (hg : Band g) (t : K) :
    shear (rot t f) (rot t g) = shear f g := by
  have h := Through.smooth_poisson.good 0
  have e : Through.poisson (rot t g) = rot t (Through.poisson g) := h.rotate hg.smoothZ _
  rw [shear, shear, e, test_rot hf (h.reg band_ok hg)]

theorem price_shear [GenericTheory] (hf : Band f) (hg : Band g)
    (pf : Price p f) (pg : Price q g) :
    Price (p + q - 5.5) (shear f g) := by
  have h := Through.smooth_poisson
  rw [shear, test, show p + q - 5.5 = 0 + ((p - 1.1) + (q - 4 * 1.1)) by ring]
  apply price_integralZ_finite _ (hf.R.liftsOn.mul ((h.good 0).reg band_ok hg).liftsOn)
  · exact fun x _ => ((GradCalc.price_deriv band_ok hf pf 2).apply x).mul
      ((h.price band_ok 0 hg pg).apply x)
  rw [kProb_mass]
  exact .one

end

/-! ## Joint liftability -/

variable {A S B T : Type} [Reps A S] [Reps B T]

structure Family (F : A → Field2) : Prop where
  band (a : A) : Band (F a)
  joint : Lifts (Function.uncurry F)

variable {F G : A → Field2} {u : A → K}

theorem Family.const (hf : Band f) : Family (fun _ : A => f) :=
  ⟨fun _ => hf, (LiftsOn.id.snd).post hf.liftsOn⟩

theorem Family.pre (h : Family F) {e : B → A} (he : Lifts e) : Family (fun b => F (e b)) :=
  ⟨fun _ => h.band _, ((LiftsOn.id.fst.post he).pair LiftsOn.id.snd).post h.joint⟩

theorem Family.smul (h : Family F) (hu : Lifts u) : Family (fun a => u a • F a) :=
  ⟨fun _ => .smul (.const _) (h.band _), (LiftsOn.id.fst.post hu).mul h.joint⟩

theorem Family.rot [KmanTheory] (h : Family F) (hu : Lifts u) :
    Family (fun a => rot (u a) (F a)) :=
  ⟨fun _ => (h.band _).rot _,
    (LiftsOn.id.fst.pair ((((LiftsOn.id.fst.post hu).neg.post KS3.lifts_az).pair
      LiftsOn.id.snd).post KS2.lifts_rotate)).post h.joint⟩

theorem Family.through (h : Family F) {M : K → Op} (hm : Through.SmoothOp M) (hu : Lifts u) :
    Family (fun a => M (u a) (F a)) :=
  ⟨fun _ => (hm.good _).reg band_ok (h.band _), (hm.lifts hu (fun _ _ => h.band _)
    (h.joint.restrict _)).mono fun _ _ => ⟨trivial, trivial⟩⟩

variable [GenericTheory]

theorem Family.integral [IntegrationTheory] (h : Family F) (μ : MeasureZ A) [μ.Finite] :
    Band (fun x => ∫ᶻ i, F i x ∂μ) :=
  regularZ_integralZ_finite
    ((LiftsOn.id.snd.pair LiftsOn.id.fst).post h.joint)
    (fun x hx i _ => (h.band i).hol x hx)

variable [KBridgeTheory] [KmanTheory]

theorem test_integral (hf : Band f) (h : Family F) (μ : MeasureZ A) [μ.Finite] :
    test f (fun x => ∫ᶻ i, F i x ∂μ) = ∫ᶻ i, test f (F i) ∂μ := by
  symm
  unfold test
  rw [integralZ_swap_finite]
  · simp only [integralZ_const_mul]
  exact (LiftsOn.id.snd.post hf.R.liftsOn).mul (h.joint.restrict _)

theorem lifts_test (hf : Family F) (hg : Family G) :
    Lifts (fun a => test (F a) (G a)) :=
  LiftsOn.integralZ_finite
    ((GradCalc.lifts_deriv band_ok (fun a _ => hf.band a) (hf.joint.restrict _) 2).mul
      (hg.joint.restrict _))

theorem lifts_shear [Through] [ThroughTheory] (hf : Family F) (hg : Family G) :
    Lifts (fun a => shear (F a) (G a)) :=
  lifts_test hf (hg.through Through.smooth_poisson (.const 0))

end

/-! ## Angular averaging -/

section
variable [Request] [Design] [Block]

private theorem rot_periodic (f : Field2) (t : K) {n : K} (hn : IntK n) (x : KS2) :
    rot (t + 4 * K.pi * n) f x = rot t f x := by
  unfold rot Function.comp
  refine congrArg f (Subtype.ext ?_)
  simp only [KS2.rotate]
  rw [KS3.az_mulVec, KS3.az_mulVec]
  have hs : IntK (-(n+n)) := (hn.add hn).neg
  rw [show -(t + 4 * K.pi * n) = -t + -(n+n) * (2 * K.pi) by ring,
    K.cos_add_int_mul_two_pi _ hs, K.sin_add_int_mul_two_pi _ hs]

private theorem rot_arc [KPolarAPI] [KmanTheory] {f : Field2} (hf : Band f) (s : K) (x : KS2) :
    Arc (fun z => rot (s + mon (0.004 * Jj) * z) f x) := by
  let t z := -(s + mon (0.004 * Jj) * z)
  have hp : ∀ z ∈ delta, High 1.1 (t z - t 0) := by
    intro z hz
    simp only [t, ← neg_sub', mul_zero, add_zero, add_sub_cancel_left]
    exact (((Price.mon _).mul_high (show High 0 z from hz)).mono (by price [])).neg
  have ha : Arc (fun z => KS3.az (t z)) :=
    azimuth_arc (.neg (.add (.const _) (.mul (.const _) .id)))
      (fun _ hz => ((hp _ hz).mono band_ok).price)
  have h := hf.pre tightZ_ks2_rotate band_ok (mapsTo_univ ..)
  apply (h.hol (KS3.az (t 0), x) (mem_univ _)).arc (ha.pair (.const x))
  rw [kBall_prod]
  exact fun _ hz => ⟨azimuth_high band_ok (hp _ hz), mem_kBall⟩

abbrev pace : ℝ := 0.01 * Jj

omit [Block] in theorem pace_pos : 0 < pace := by price []
omit [Block] in theorem pace_slow : pace ≤ slowRate := by price []

variable [Loom]

theorem Family.price [GenericTheory] [SiteTheory] [KBridgeTheory]
    {F : Site → Field2} (h : Family F) : ∃ p, Price p F := by
  have c : CompactZ (univ : Set (Site × KS2)) := by
    rw [← univ_prod_univ]
    exact siteZ.compact_set.prod kProb2.compact_set
  obtain ⟨p, hp⟩ := (c.image h.joint).exists_price
  exact ⟨p, fun i x => hp _ ⟨(i, x), trivial, rfl⟩⟩

/-- Remove the step rotation. -/
def strip (F : Site → Field2) (i : Site) := rot (-i.spin) (F i)

variable [Loft]

abbrev Active (i : Site) := Loft.tilt i ≠ 0

/-- Family to which the exact axial averaging argument applies. -/
structure Ensemble (F : Site → Field2) : Prop extends Family F where
  quiet {i} : Loft.tilt i = 0 → KS2.Axial (F i)
  plays {i} : Active i → PlaysAt pace i (strip F)

structure Weight (w : Site → K) : Prop where
  lifts : Lifts w
  plays {i} : Active i → PlaysAt pace i w

variable {F : Site → Field2}

theorem Ensemble.smul (h : Ensemble F) {w} (hw : Weight w) :
    Ensemble (fun i => w i • F i) :=
  ⟨h.toFamily.smul hw.lifts, fun hi t x => congrArg (_ * ·) (h.quiet hi t x),
    fun hi => (hw.plays hi).smul (h.plays hi)⟩

/-- Clock with small variation on samples. -/
structure Delay (d : Site → K) : Prop extends Weight d where
  move {i} : Active i → ∀ n, IntK n → High (-pace) n →
    Price 1.1 (d (i.offset n) - d i)

theorem Delay.const (a : K) : Delay (fun _ => a) :=
  ⟨⟨.const _, fun _ => .const _⟩, fun _ _ _ _ => (sub_self a).symm ▸ Price.zero⟩

variable [GenericTheory] [SiteTheory] [KBridgeTheory] [KmanTheory]

theorem Ensemble.through [PlayLaw] (h : Ensemble F)
    {M : K → Op} (hm : Through.SmoothOp M) {d} (hd : Delay d) :
    Ensemble (fun i => M (d i) (F i)) where
  toFamily := h.toFamily.through hm hd.lifts
  quiet hi := (hm.good _).axial (h.band _).smoothZ (h.quiet hi)
  plays {i} hi := by
    have g := hd.plays hi
    have f := h.plays hi
    refine (g.map₂ f M ?_).congr (fun _ _ _ => (hm.good _).rotate (h.band _).smoothZ _)
    obtain ⟨p, hp⟩ := h.toFamily.price
    have b : ∀ n, IntK n → High (-pace) n → Price p (strip F (i.offset n)) :=
      fun _ _ _ => price_rot (hp _) _
    refine hm.arc band_ok g.arc ?_ f.arc ?_ (fun _ => f.price pace_pos b)
    · rw [g.zero]
      simp only [Site.offset_zero]
      exact fun _ => g.price_center pace_pos (hd.move hi)
    · intro _ ht
      refine f.closed pace_pos b (P := Band) (fun _ _ => RegularZ.add)
        (fun _ _ _ => RegularZ.smul (.const _)) ?_ (fun _ _ _ => (h.band _).rot _) ht
      intro _ _ hs hb
      refine .limit fun q => ?_
      obtain ⟨n, hq⟩ := (hs q).exists
      exact ⟨_, hb n, fun _ _ => hq _⟩

variable [Vapor] [Through] [Script] [PlayedAD] [KPolarAPI] [SpinFar]

theorem Ensemble.axial (h : Ensemble F) :
    KS2.Axial (fun x => ∫ᶻ i, F i x ∂siteZ) := by
  rw [axial_iff]
  intro t
  funext x
  obtain ⟨p, hp⟩ := h.toFamily.price
  have e : Lifts (fun z : Site × K => rot z.2 (F z.1) x) :=
    (LiftsOn.id.pair (.const x)).post ((h.toFamily.pre (.fst .id)).rot (.snd .id)).joint
  have g := SpinFar.sum (f := fun i a => rot a (F i) x) Active e
    (fun i a => (price_rot (hp i) a).apply x)
    (fun _ a _ hn => rot_periodic _ a hn x)
    (fun i a => rot_arc (h.band i) a x)
    (fun i hi a => by rw [rot_zero, axial_iff.mp (h.quiet (not_ne_iff.mp hi))])
  refine (g ?_ ?_ t).trans (integralZ_congr fun _ _ => by rw [rot_zero])
  · intro i hi
    have pane := PlayedAD.pane hi
    have e : mon (-pace) ≤ mon (-Jj + c 69) := mon_strictAnti.antitone (by price [])
    exact ⟨e.trans pane.far₁, (add_le_add le_rfl e).trans pane.far₂⟩
  · intro i hi a
    let y := KS2.rotate (KS3.az (-(a + i.spin))) x
    apply ((h.plays hi).apply y).congr
    intro n hn h'
    have he := ((PlayedAD.pane hi).offset hn (h'.mono (neg_le_neg pace_slow))).1
    change rot (a + i.spin) (rot (-(i.offset n).spin) _) x = _
    rw [rot_rot, Site.spin, Site.spin, he, mul_add, neg_add_rev]
    congr 2
    abel

theorem Ensemble.zero_test [ArcTheory] [ElemTheory] [IntegrationTheory]
    (h : Ensemble F) {f} (hf : Band f) :
    (∫ᶻ i, test f (F i) ∂siteZ) = 0 := by
  rw [← test_integral hf h.toFamily]
  exact test_axial hf (h.toFamily.integral _) h.axial

end

/-! ## Projection trick and price of the form

A fan of angles with nonnegative weights averages to axial.
In pricing the skew form, this lets us replace either argument
by its rotation defect. Use twice for the inclination-squared.
-/

variable [Request] [Design] [Block] [Loom]

theorem lifts_spin : Lifts Site.spin := .mul (.const _) Site.lifts_val

variable [Loft]

/-- Weight for averaging the stepped rotations near `k`. -/
structure Fan (k : Site) (w : Site → K) : Prop extends Weight w where
  pos : 0 < w k
  nonneg (i : Site) : 0 ≤ w i
  active {i : Site} : w i ≠ 0 → Active i

variable {k : Site} {w : Site → K} {p q : ℝ} {f g : Field2}

namespace Fan

theorem ensemble [KmanTheory] (h : Fan k w) (hg : Band g) :
    Ensemble (fun i => w i • rot (i.spin - k.spin) g) where
  toFamily := ((Family.const hg).rot (lifts_spin.sub (.const _))).smul h.lifts
  quiet {i} hi := by
    have e : w i = 0 := by_contra fun hn => h.active hn hi
    rw [e, zero_smul]
    exact fun _ _ => rfl
  plays {i} hi := by
    rw [show strip _ = fun i => w i • rot (-k.spin) g from funext fun i => by
      rw [strip, rot_smul, rot_rot, neg_add_eq_sub, sub_right_comm, sub_self, zero_sub]]
    exact (h.plays hi).smul (.const _)

variable [GenericTheory] [SiteTheory]

open Ultra in
private theorem sign (h : Fan k w) {m : Site → K} (hm : Lifts m)
    (he : (∫ᶻ i, w i * m i ∂siteZ) = 0) : ∃ i, m i ≤ 0 := by
  by_contra! hall
  apply (mul_pos h.pos (hall k)).not_ge
  rw [← he, ← siteZ_spike k (w k * m k)]
  refine integralZ_mono_finite siteZ_mass_pos.le ?_ (h.lifts.mul hm) ?_
  · exact ⟨fun x => if round x = round (rep k) then rep (w k * m k) else 0,
      fun _ _ _ hx => reads_ite (Site.eq_ev hx (.rep k)) (.rep _) .zero⟩
  intro i _
  split
  · subst i; exact le_rfl
  exact mul_nonneg (h.nonneg i) (hall i).le

private theorem mean (h : Fan k w) {m : Site → K} (hm : Lifts m)
    (he : (∫ᶻ i, w i * m i ∂siteZ) = 0)
    {x : K} (hp : ∀ i, Price p (m i - x)) : Price p x := by
  rcases le_total 0 x with hx|hx
  · obtain ⟨i, hi⟩ := h.sign hm he
    apply (hp i).sub_symm.of_abs_le
    rw [abs_of_nonneg hx]
    exact (le_sub_iff_add_le.mpr (add_le_of_nonpos_right hi)).trans (le_abs_self _)
  obtain ⟨i, hi⟩ := h.sign hm.neg (by simp only [mul_neg, integralZ_neg, he, neg_zero])
  apply (hp i).of_abs_le
  rw [abs_of_nonpos hx, sub_eq_add_neg]
  exact (le_add_of_nonneg_left (neg_nonpos.mp hi)).trans (le_abs_self _)

variable [KmanTheory] [KBridgeTheory] [ArcTheory] [ElemTheory]
variable [KPolarAPI] [IntegrationTheory] [PlayLaw] [SpinFar]
variable [Vapor] [Through] [Script] [PlayedAD] [ThroughTheory]

theorem average (h : Fan k w) (hf : Band f) (hg : Band g) :
    (∫ᶻ i, w i * shear f (rot (i.spin - k.spin) g) ∂siteZ) = 0 := by
  have a := (h.ensemble hg).through Through.smooth_poisson (Delay.const 0)
  refine (integralZ_congr (fun i _ => ?_)).trans (a.zero_test hf)
  exact (shear_smul f (w i) (hg.rot _)).symm

private theorem defect (h : Fan k w) (hf : Band f) (hg : Band g)
    (hp : ∀ t, Price p (shear f (rot t g - g))) : Price p (shear f g) := by
  apply h.mean _ (h.average hf hg)
  · intro i
    rw [← shear_sub f (hg.rot _) hg]
    exact hp _
  exact lifts_shear (.const hf) ((Family.const hg).rot (lifts_spin.sub (.const _)))

theorem bound (h : Fan k w) (hf : Charge p f) (hg : Charge q g) :
    Price (p + q - 5.5) (shear f g) := by
  apply h.defect hf.band hg.band
  intro t
  have b : Band (rot t g - g) := (hg.band.rot _).sub hg.band
  rw [shear_skew hf.band b]
  refine Price.neg (h.defect b hf.band fun u => ?_)
  rw [add_comm p]
  exact price_shear b ((hf.band.rot u).sub hf.band) (hg.defect t) (hf.defect u)

end Fan

/-! ## Slow charged profiles and freezing -/

/-- Shapes used in the singular terms. -/
structure Profile (F : Site → Field2) : Prop extends Family F where
  slow : Slow (strip F)
  charge {i b} : Price b (Loft.tilt i) → Charge (b - c 70) (F i)

omit [Loft] [Loom] in
theorem Charge.rot [KmanTheory] (h : Charge p f) (t : K) : Charge p (rot t f) where
  band := h.band.rot _
  defect u := by
    rw [rot_rot, ← sub_sub_sub_cancel_right _ _ f]
    exact (h.defect _).sub (h.defect _)

/-- Window (radius of the near interaction is about mon (-span)). -/
abbrev span : ℝ := 0.04 * Jj

def Local (k i : Site) := Price (-span) ((i : K) - k)

variable {i j : Site} {b : ℝ} {F G : Site → Field2}

omit [Loft] in
theorem Local.high (hi : Local k i) : High (-slowRate) ((i : K) - k) :=
  Price.high hi (by price [])

omit [Loft] in
theorem Local.symm (hi : Local k i) : Local i k := Price.sub_symm hi

variable [ArcTheory]

theorem Profile.ensemble (h : Profile F) : Ensemble F where
  toFamily := h.toFamily
  plays hi := (h.slow _ hi).weaken pace_slow
  quiet {i} hi := by
    rw [axial_iff]
    intro t
    refine eq_of_price fun q => ?_
    have ha : Price (q + c 70) (Loft.tilt i) := hi.symm ▸ Price.zero
    simpa only [add_sub_cancel_right] using (h.charge ha).defect t

variable [Vapor] [Through] [Script] [PlayedAD]

omit [ArcTheory] in
theorem Local.halo (hi : Local k i) (hk : Active k) : k.Halo i :=
  (PlayedAD.pane hk).halo (hi.high.price.mono (by price []))

omit [ArcTheory] in
theorem Local.active (hi : Local k i) (hk : Active k) : Active i :=
  (hi.halo hk).tilt_ne

omit [ArcTheory] [Vapor] [Through] [PlayedAD] in
private theorem price_halo (hi : k.Halo i) (hk : Active k) (hp : Price b (Loft.tilt k)) :
    Price b (Loft.tilt i) := by
  have h := ((hi.tilt.mono pace_pos.le).add Price.one).mul hp
  rwa [sub_add_cancel, div_mul_cancel₀ _ hk, zero_add] at h

variable [PlayLaw] [KmanTheory]

theorem Profile.variation (h : Profile F) (hi : Local k i)
    (hk : Active k) (hp : Price b (Loft.tilt k)) :
    Charge (b + 0.25 * Jj) (strip F i - strip F k) where
  band := ((h.band i).rot _).sub ((h.band k).rot _)
  defect t := by
    let H n := rot t (strip F (k.offset n)) - strip F (k.offset n)
    have a : Plays slowRate H :=
      ((h.slow k hk).map (rot t) (fun _ => (h.slow k hk).arc.apply _)).sub (h.slow k hk)
    have p n hn hh : Price (b - c 70) (H n) :=
      ((h.charge (price_halo ((PlayedAD.pane hk).offset hn hh).2 hk hp)).rot _).defect t
    have z := a.price_sub_zero (by price []) p (i.int.sub k.int) hi.high hi
    rw [rot_sub, sub_sub_sub_comm]
    simp only [H, Site.offset_zero, Site.offset_sub] at z
    exact z.mono (by price [])

variable [KBridgeTheory] [GenericTheory] [SiteTheory] [ElemTheory]
  [KPolarAPI] [IntegrationTheory] [SpinFar] [ThroughTheory]

/-- Freeze the singular-form numerator on pairs near a cut. -/
theorem Fan.freeze (wgt : Fan k w) (h : Profile F) (g : Profile G)
    (hi : Local k i) (hj : Local k j)
    (hk : Active k) (hp : Price b (Loft.tilt k)) :
    Price (2 * b + 0.24 * Jj)
      (shear (F i) (G j) - shear (F k) (rot (j.spin - i.spin) (G k))) := by
  rw [← shear_rot (h.band _) (g.band _) (-i.spin),
    ← shear_rot (h.band k) ((g.band k).rot (j.spin - i.spin)) (-k.spin)]
  let t := j.spin - i.spin
  have a : rot (-i.spin) (G j) = rot t (strip G j) := by
    rw [strip, rot_rot, show t + -j.spin = -i.spin by unfold t; abel]
  rw [a, rot_rot (-k.spin), add_comm (-k.spin), ← rot_rot]
  change Price _ (shear (strip F i) (rot t (strip G j)) - shear (strip F k) (rot t (strip G k)))
  have gj : Charge (b - c 70) (rot t (strip G j)) :=
    ((g.charge (price_halo (hj.halo hk) hk hp)).rot _).rot t
  have f₀ : Charge (b - c 70) (strip F k) := (h.charge hp).rot _
  apply Price.sub_trans (b := shear (strip F k) (rot t (strip G j)))
  · have bi : Band (strip F i) := (h.band i).rot _
    rw [shear_skew bi gj.band, shear_skew f₀.band gj.band, ← neg_sub', ← shear_sub _ bi f₀.band]
    exact (wgt.bound gj (h.variation hi hk hp)).neg.mono (by price [])
  · have bg : Band (rot t (strip G k)) := ((g.band k).rot _).rot t
    rw [← shear_sub _ gj.band bg, ← rot_sub]
    exact (wgt.bound f₀ ((g.variation hj hk hp).rot t)).mono (by price [])

end

/-!
# Torque expansion for truncated sources

Reflecting proof; cf. ADS torque flux lemma.
Slow rotation and inclination of the moment profiles, and
exchange identities for interactions on these sources.
-/

open ZoomCalc Set SingleTheory

section
variable [Request] [Design] [Block] [Loom]

def source (x : Sh) (i : Site) : Trio := budTrio (x.lam i) (x.X i)

abbrev massF (x : Sh) (i : Site) : Field2 := (source x i).first

variable [Loft]

def timeF (x : Sh) (i : Site) : Field2 :=
  Loft.beta i • (source x i).second

def dipF (x : Sh) (i : Site) : Field2 :=
  Loft.beta i • Through.gradAdj (source x i).third

/-! ## Point classes at station inputs -/

section
variable [Vapor] [Through] [RawAD] [LoftLaws] {r : ℝ} {x : Sh}

section
variable {ext : Bool} (hx : Sh.Near ext r x)
include hx

theorem day_truncated : x.day.Truncated x.lam :=
  hx.day_deck.truncated (x.sloop_one ▸ hx.cabin 1) hx.occ

theorem housed (i : Site) : (Loft.tray i).Housed (ext && decide (i = 0)) r :=
  let d := hx.day_deck
  ⟨d.tier, (d.valid i (hx.ledger.u_pos i).ne').firm ⟨d.tier.1.trans d.tier.2, le_rfl⟩
    (by cases ext <;> cases decide (i = 0) <;> decide), d.drop i⟩

theorem cased (i : Site) : Sheaf.Cased (x.X i) :=
  (hx.fits.X.site i).cased (housed hx i)

theorem source_good [SingleTheory] (i : Site) : (source x i).Good 1.1 :=
  (moments.fits (housed hx i) (hx.stays i) (hx.fits.X.site i)).weaken hx.day_deck.tier.2

end

end

/-! ## Co-rotating profiles -/

section
omit [Loft] [Loom]

def wheel (t : K) : Trio → Trio := Trio.act (KS3.az t)

theorem az_inv (t : K) : (KS3.az t)⁻¹ = KS3.az (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← azimuth_add, add_neg_cancel, azimuth_zero])

private theorem wheel_first (t : K) (Y : Trio) : (wheel t Y).first = rot t Y.first := by
  simp only [wheel, Trio.act, az_inv, Trio.mk_first, rot]

private theorem wheel_second (t : K) (Y : Trio) : (wheel t Y).second = rot t Y.second := by
  simp only [wheel, Trio.act, az_inv, Trio.mk_second, rot]

open scoped Matrix in
private theorem wheel_dip [KmanTheory] (t : K) {Y : Trio} (hy : Y.Good 1.1) :
    Through.gradAdj (wheel t Y).third = rot t (Through.gradAdj Y.third) := by
  have h : KS3.rotate (KS3.az t) = (KS3.rotate (KS3.az (-t)))ᵀ := by
    rw [← KS3.rotate_inv, az_inv, neg_neg]
  funext x
  simp only [wheel, Trio.act, az_inv, Trio.mk_third, h]
  exact Through.gradAdj_rotate hy.third.smoothZ _ _

private theorem gradAdj_sub [KmanTheory] {J L : KS2 → Fin 3 → K}
    (hj : SmoothZ J univ) (hl : SmoothZ L univ) :
    Through.gradAdj J - Through.gradAdj L = Through.gradAdj (J - L) := by
  rw [sub_eq_iff_eq_add, ← Through.gradAdj_add (J := J - L) (hj.sub hl) hl, sub_add_cancel]

end

variable [FitTheory] {p : ℝ} {i : Site}

omit [FitTheory] in
theorem clock_solid [PlayLaw] {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
    [Gauze E] {P : E → Prop} (h : Solid P) {F : Site → E} (hf : Slow F)
    (hf' : ∀ j, P (F j)) (hp : Price p F) (hi : Active i) {t} (ht : t ∈ delta) :
    P (i.clock F t) :=
  ((hf i hi).wallet (W := h.wallet) (pace_pos.trans_le pace_slow)
    (fun _ _ _ => ⟨hf' _, hp _⟩) ht).1

theorem clock_plain [PlayLaw] {X : Bank} (hx : SpinSlow X)
    (gf : ∀ j, Sheaf.Plain (X j)) (hp : Price p X) (hi : Active i) {t} (ht : t ∈ delta) :
    Sheaf.Plain (i.clock (fun j => j.unturn (X j)) t) :=
  clock_solid Sheaf.solid_plain hx (fun j => (gf j).act _ _)
    (fun j => Sheaf.price_act (hp j) _ _) hi ht

variable [Vapor] [Through] [RawAD] [LoftLaws] [HullLaw] [SingleTheory] {r : ℝ} {x : Sh}

section
variable (hx : Sh.Coast r x)
include hx

theorem joint_source : Lifts (Function.uncurry (source x)) :=
  (moments.joint (fun i _ => (cased hx.near i).plain) hx.near.fits.lam
    (hx.near.fits.X.lifts.mono (fun _ hj => hj.2))).mono fun _ _ => trivial

theorem source_price : Price (-c 50) (source x) :=
  let m := Sh.price_iff.mp hx.self_regular.price
  fun i => (moments.price (cased hx.near i).plain (by price []) (m.2.1 i) (m.1 i)).mono
    (by price [])

private theorem source_charge {b} (hp : Price b (Loft.tilt i)) (t : K) :
    Price (b - c 50) (wheel t (source x i) - source x i) := by
  have m := Sh.price_iff.mp hx.self_regular.price
  have g := (cased hx.near i).plain
  have d : Price (b + -c 40) (Sheaf.turn (Loft.wind i) t (x.X i) - x.X i) := by
    obtain ⟨_, h, e⟩ := hx.self_regular.tip i t
    exact e.symm ▸ hp.smul h
  have e : wheel t (source x i) = budTrio (x.lam i) (Sheaf.turn (Loft.wind i) t (x.X i)) :=
    (moments.act _ _ _ g).symm
  rw [e]
  exact (moments.price_sub (g.act _ _) g (by price []) (m.2.1 i) (m.2.1 i)
    (Sheaf.price_act (m.1 i) _ _) (m.1 i) (by rw [sub_self]; exact Price.zero) d).mono (by price [])

variable [PlayLaw]

private theorem source_slow : Slow (fun i => wheel (-i.spin) (source x i)) := by
  intro i hi
  have m := hx.self_regular
  refine ((m.lam i hi).map₂ (m.spin i hi) budTrio ?_).congr
    (fun _ _ _ => moments.act _ _ _ (cased hx.near _).plain)
  exact moments.arc
    (fun _ => clock_plain m.spin (fun _ => (cased hx.near _).plain)
      (Sh.eye_X.price m.price) hi)
    (m.lam.arc hi) ((m.spin i hi).arc)

theorem mass_profile : Profile (massF x) where
  band i := (source_good hx.near i).first.reg
  joint := (joint_source hx).fst
  charge {i _} hp := by
    refine ⟨(source_good hx.near i).first.reg, fun t => ?_⟩
    have h := (Trio.price_iff.mp (source_charge hx hp t)).1
    rw [Trio.sub_first, wheel_first] at h
    exact h.mono (by price [])
  slow i hi :=
    let h := source_slow hx i hi
    (h.map Trio.first (Trio.arc_iff.mp h.arc).1).congr (fun _ _ _ => wheel_first ..)

variable [Script] [PlayedAD] [ArcTheory]

omit hx [SingleTheory] [FitTheory] [RawAD] [LoftLaws] [HullLaw] [PlayLaw] in
theorem slow_beta : Slow Loft.beta :=
  fun _ hi => (PlayedAD.pane hi).beta.weaken (by price [])

theorem time_profile : Profile (timeF x) := by
  have f : Family (fun i => (source x i).second) :=
    ⟨fun i => (source_good hx.near i).second.reg, (joint_source hx).snd.fst⟩
  have g := f.smul LoftLaws.beta_lifts
  refine ⟨g, ?_, fun hp => ⟨g.band _, fun t => ?_⟩⟩
  · intro i hi
    have h := source_slow hx i hi
    exact (slow_beta i hi).smul ((h.map Trio.second (Trio.arc_iff.mp h.arc).2.1).congr
      (fun _ _ _ => wheel_second ..))
  · have h := (Trio.price_iff.mp (source_charge hx hp t)).2.1
    rw [Trio.sub_second, wheel_second] at h
    rw [timeF, rot_smul, ← smul_sub]
    exact ((LoftLaws.beta_price.apply _).smul h).mono (by price [])

theorem dip_profile [KmanTheory] : Profile (dipF x) := by
  have reg i := (source_good hx.near i).third
  have r₁ : (0 : ℝ) < 1.1 := by norm_num
  have good i t : (wheel t (source x i)).Good 1.1 :=
    trios.act_good r₁ _ (source_good hx.near i)
  have f : Family (fun i => Through.gradAdj (source x i).third) :=
    ⟨fun i => Through.gradAdj_regular band_ok (reg i),
      (Through.gradAdj_lifts band_ok (s := univ) (fun i _ => reg i)
        ((joint_source hx).snd.snd.restrict _)).mono fun _ _ => ⟨trivial, trivial⟩⟩
  have g := f.smul LoftLaws.beta_lifts
  refine ⟨g, ?_, ?_⟩
  · intro i hi
    have h := source_slow hx i hi
    refine (slow_beta i hi).smul ((h.map (fun Y => Through.gradAdj Y.third) ?_).congr
      (fun _ _ _ => wheel_dip _ (source_good hx.near _)))
    apply Through.gradAdj_arc band_ok _ (Trio.arc_iff.mp h.arc).2.2
    exact fun _ ht => (clock_solid (trios.solid r₁) (source_slow hx)
      (fun _ => good _ _) (fun _ => trios.act_price _ (source_price hx _)) hi ht).third
  · intro i b hp
    refine ⟨g.band _, fun t => ?_⟩
    have h := (Trio.price_iff.mp (source_charge hx hp t)).2.2
    rw [dipF, rot_smul, ← smul_sub, ← wheel_dip t (source_good hx.near i),
      gradAdj_sub (good i t).third.smoothZ (reg i).smoothZ]
    exact ((LoftLaws.beta_price.apply _).smul (Through.gradAdj_price band_ok
      ((good i t).third.sub (reg i)) h)).mono (by price [])

end

end

/-! ## Exchange -/

variable [Request] [Design] [Block] [Through]

def pairTorque (Y Z : Trio) (t u v : K) : K :=
  (Y.rTurn axisZ).pair (Z.share t u v)

section

omit [Through] in
private theorem pair_scalar (Y : Trio) (f : Field2) :
    (Y.rTurn axisZ).pair (Trio.scalar f) = -test Y.first f := by
  rw [Trio.pair_comm, Trio.scalar_pair, test, ← integralZ_neg]
  apply integralZ_congr'
  intro x _
  rw [mul_comm]
  simp [Trio.rTurn, axisZ, Pi.single_apply, R]

private theorem torque_dip (Y Z : Trio) (t u v : K) :
    pairTorque Y Z t u v = pairTorque Y Z t u 0 -
      v * test Y.first (Through.dipAdj (-t) Z.second Z.third) := by
  have e : Z.share t u v = Z.share t u 0 +
      v • Trio.scalar (Through.dipAdj (-t) Z.second Z.third) := by
    apply Trio.ext <;> simp [Trio.share]
  rw [pairTorque, e, Trio.pair_add, Trio.pair_smul, pair_scalar, mul_neg, ← sub_eq_add_neg]
  rfl

variable [Loom] [SingleTheory]

private theorem reciprocal (s : Trunc.Shares) {Y Z : Trio}
    (hy : Y.Good 1.1) (hz : Z.Good 1.1) (t u v : K) :
    pairTorque Y Z t u v = -pairTorque Z Y (-t) v u := by
  have r : (0 : ℝ) < 1.1 := by norm_num
  rw [pairTorque, s.pair t u v r (trios.rTurn_good r _ hy) hz, s.turn _ _ _ _ r hy,
    pairTorque, trios.rTurn_pair r _ hz (s.good _ _ _ r hy), neg_neg]

variable [KmanTheory] [KBridgeTheory] [ArcTheory] [ElemTheory]

private theorem exchange (s : Trunc.Shares) {Y Z : Trio}
    (hy : Y.Good 1.1) (hz : Z.Good 1.1) (t u v : K) :
    pairTorque Y Z t u v =
      (-test Y.first (Through.val t Z.first)
        + u * test Z.first (Through.dipAdj t Y.second Y.third))
      - v * test Y.first (Through.dipAdj (-t) Z.second Z.third) := by
  rw [torque_dip, reciprocal s hy hz, torque_dip, neg_sub', sub_neg_eq_add,
    ← reciprocal s hy hz, neg_neg]
  have e : Z.share t 0 0 = Trio.scalar
      ((fun _ => Through.scalar t * integralZ kProb2 Z.first) + Through.val t Z.first) := by
    simp only [Trio.share, zero_smul, add_zero]
    rfl
  rw [pairTorque, e, pair_scalar, test_add, test_const hy.first.reg, zero_add]

end

variable [Loom] [Loft] [Vapor]

def τ (x : Sh) (i j : Site) := x.q i - x.q j

omit [Through] [Loft] in
theorem τ_swap (x : Sh) (i j : Site) : τ x i j = -τ x j i := (neg_sub ..).symm

def width (x : Sh) := x.Δ * mon Vv

/-- Numerator in the pole term. -/
def D (x : Sh) (i j : Site) := shear (massF x i) (dipF x j)

/-- Partner dipole term. -/
def jet (x : Sh) (i j : Site) := Loft.beta j *
  test (massF x i) (Through.dipAdj (τ x j i) (source x j).second (source x j).third)

def monoJet (x : Sh) (i j : Site) :=
  test (massF x i) (Through.val (τ x i j) (massF x j))

def cot (t : K) := K.cos t / K.sin t

omit [Loom] [Loft] [Vapor] [Through] in
theorem cot_neg (t : K) : cot (-t) = -cot t := by
  rw [cot, K.cos_neg, K.sin_neg, div_neg, cot]

/-! ## The complete stroke -/

variable [RawAD] [LoftLaws] [HullLaw] [SingleTheory]
variable {r : ℝ} {x : Sh}

section
variable [OptNorm] [SecNorm] [Screen.Tidy] [Screen.Portal] [TruncTheory]
variable [KmanTheory] [KBridgeTheory] [ArcTheory] [ElemTheory]

private theorem stroke_expand [SiteTheory] (hx : Sh.Coast r x) (i : Site) :
    x.stroke i = ∫ᶻ j,
      (-monoJet x i j + width x * jet x j i) - width x * jet x i j ∂siteZ := by
  have a := TruncTheory.point (day_truncated hx.near)
  have g := source_good hx.near
  change Trio.pair _ ((source x i).rTurn axisZ) = _
  rw [Trio.pair_comm, Boat.sumField, Trio.pair_add, Boat.selfField, pair_scalar,
    test_const (g i).first.reg, neg_zero, zero_add,
    trios.pair_integral (trios.rTurn_good (by norm_num) _ (g i)).lifts (a.share_joint true i)]
  refine integralZ_congr' fun j _ => ?_
  trans pairTorque (source x i) (source x j) (τ x i j) (x.u i) (x.u j)
  · rw [Boat.share]
    by_cases h : i = j
    · subst j
      rw [ite_eq_right (fun e => e.1 rfl), Trio.pair_zero, τ, sub_self]
      have e := reciprocal TruncTheory.shares (g i) (g i) 0 (x.u i) (x.u i)
      rw [neg_zero] at e
      exact (eq_zero_of_neg_eq e.symm).symm
    · rw [ite_eq_left ⟨h, (hx.near.ledger.u_pos i).ne', (hx.near.ledger.u_pos j).ne'⟩]
      rfl
  rw [exchange TruncTheory.shares (g i) (g j), jet, jet, Sh.u, Sh.u,
    mul_assoc, mul_assoc _ (Loft.beta j), τ_swap x j i]
  rfl

end

variable [KmanTheory] [KBridgeTheory] [ArcTheory] [ElemTheory] [ThroughTheory]

private theorem jet_expand (hx : Sh.Coast r x) (i j : Site) :
    jet x i j =
      test (massF x i) (Through.time (τ x j i) (timeF x j))
      + test (massF x i) (Through.reg (τ x j i) (dipF x j))
      - 2 * cot (τ x j i) * D x i j := by
  have g := source_good hx.near
  have b := Through.gradAdj_smooth (g j).third.smoothZ
  have e (t : K) (f : Field2) :
      Through.totalTime t f = (fun _ => -cot t * integralZ kProb2 f) + Through.time t f :=
    rfl
  rw [jet, Through.dipAdj, test_add, e, test_add, test_const (g i).first.reg, zero_add,
    Through.impact, test_add, D, shear, timeF, dipF,
    (Through.smooth_time.good _).smul (g j).second.reg.smoothZ,
    (Through.smooth_reg.good _).smul b,
    (Through.smooth_poisson.good 0).smul b]
  simp only [test_smul, cot]
  ring

variable [GenericTheory] [IntegrationTheory] [SiteTheory] [PlayLaw]
  [FitTheory] [Script] [PlayedAD] [KPolarAPI] [SpinFar]
variable (hx : Sh.Coast r x)
include hx

private theorem mono_sum (i : Site) (d : Delay (τ x i)) :
    (∫ᶻ j, monoJet x i j ∂siteZ) = 0 :=
  let h := (mass_profile hx).ensemble
  (h.through Through.smooth_val d).zero_test (h.band i)

private theorem jet_sum (i : Site) (d : Delay (fun j => τ x j i)) :
    (∫ᶻ j, jet x i j ∂siteZ) = ∫ᶻ j, 2 * cot (τ x i j) * D x i j ∂siteZ := by
  simp only [jet_expand hx, integralZ_sub, integralZ_add]
  have m := (mass_profile hx).band i
  rw [((time_profile hx).ensemble.through Through.smooth_time d).zero_test m,
      ((dip_profile hx).ensemble.through Through.smooth_reg d).zero_test m,
      add_zero, zero_sub, ← integralZ_neg]
  exact integralZ_congr' fun j _ => by rw [τ_swap x j i, cot_neg, mul_neg, neg_mul, neg_neg]

private theorem jet_sum_swap (i : Site) (d : Delay (τ x i)) :
    (∫ᶻ j, jet x j i ∂siteZ) = -∫ᶻ j, 2 * cot (τ x i j) * D x j i ∂siteZ := by
  have m := (mass_profile hx).ensemble
  have e {M : K → Op} (hm : Through.SmoothOp M) {f} (hf : Band f) :
      (∫ᶻ j, test (massF x j) (M (τ x i j) f) ∂siteZ) = 0 := by
    rw [← neg_zero, ← (m.through hm d).zero_test hf, ← integralZ_neg]
    exact integralZ_congr' fun j _ => test_through_skew (hm.good _) (m.band j) hf
  simp only [jet_expand hx, integralZ_sub, integralZ_add]
  rw [e Through.smooth_time ((time_profile hx).band i),
      e Through.smooth_reg ((dip_profile hx).band i), add_zero, zero_sub]

private theorem discard (i : Site) {w} (hw : Weight w) :
    (∫ᶻ j, w j * (D x i j + D x j i) ∂siteZ) = 0 := by
  have e {f} (hf : Band f) {G} (h : Ensemble G) :
      (∫ᶻ j, w j * shear f (G j) ∂siteZ) = 0 := by
    rw [← ((h.through Through.smooth_poisson (Delay.const 0)).smul hw).zero_test hf]
    exact integralZ_congr' fun _ _ => (test_smul ..).symm
  have m := (mass_profile hx).ensemble
  have g := (dip_profile hx).ensemble
  simp only [mul_add, D, integralZ_add]
  rw [e (m.band i) g, zero_add, ← neg_zero, ← e (g.band i) m, ← integralZ_neg]
  exact integralZ_congr' fun j _ => by rw [shear_skew (m.band j) (g.band i), mul_neg]

variable [OptNorm] [SecNorm] [Screen.Tidy] [Screen.Portal] [TruncTheory]

theorem stroke_localize (i : Site)
    (d : Delay (τ x i)) (d' : Delay (fun j => τ x j i))
    (χ : Site → K) (far : Weight (fun j => (1 - χ j) * cot (τ x i j))) :
    x.stroke i =
      -2 * width x * ∫ᶻ j, χ j * cot (τ x i j) * (D x i j + D x j i) ∂siteZ := by
  rw [stroke_expand hx, integralZ_sub, integralZ_add, integralZ_neg, mono_sum hx _ d,
    neg_zero, zero_add, integralZ_const_mul, integralZ_const_mul,
    jet_sum hx _ d', jet_sum_swap hx _ d]
  conv_rhs => rhs; rw [← add_zero (integralZ _ _), ← discard hx i far]
  rw [← integralZ_neg, ← integralZ_const_mul, ← integralZ_const_mul,
    ← integralZ_sub, ← integralZ_add, ← integralZ_const_mul]
  exact integralZ_congr' fun _ _ => by ring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Flux
