module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIPlane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APISpin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIThroughBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeGradient
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd

/-!
# Angular interfaces of the plane formulas

* Rank for broad probes via adapted spinor coordinates.
* Through fields of complex packets: regularity and duality.

Providers for `PlaneSpinTheory` and `FieldTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

noncomputable section
section
open ZoomCalc
open scoped ComplexConjugate FastAdd

/-! ## Rank -/

section
variable [Zoom] {p : ℝ}

-- IP and determinant give coordinates adapted to a fixed spinor.

private theorem spin_fill {z : Sp} (hz : Low p z) :
    Fills p (fun w => (spIP z w, spdet z w)) where
  linear :=
    { map_add := fun _ _ => Prod.ext (spIP_add_right ..) (spdet_add_right ..)
      map_smul := fun _ _ => Prod.ext (free_spIP.smul_right ..) (free_spdet.smul_right ..) }
  cover y hy := by
    obtain ⟨r, hr⟩ := exists_exact hz.ne_zero
    have he : Low (r+r) (spIP z z) := by
      rw [spIP_self]
      apply Low.ofK
      rw [← spIP_re, ← pairZ_spIP]
      exact low_pairZ_self.mpr hr.low
    have ha : Price r (antip z) := price_erg.mp (by rw [erg_antip]; exact price_erg.mpr hr.price)
    let k := spIP z z
    refine ⟨spC (y.1/k) z + spC (-y.2/k) (antip z), ?_, Prod.ext ?_ ?_⟩
    · refine ((free_spC.price (hy.fst.div he) hr.price).add
        (free_spC.price (hy.snd.neg.div he) ha)).mono ?_
      linarith only [hr.price.le hz]
    · dsimp only
      rw [spIP_add_right, spIP_spC_right, spIP_spC_right,
        ← conj_spIP (antip z) z, spIP_antip_self, map_zero, mul_zero, add_zero]
      exact div_mul_cancel₀ _ he.ne_zero
    · dsimp only
      rw [spdet_add_right, spdet_spC_right, spdet_self, mul_zero, zero_add,
        spdet_spC_right, spdet_eq, spIP_antip, mul_neg, div_mul_cancel₀ _ he.ne_zero, neg_neg]

private theorem det_fill {z : Sp} (hz : Low p z) :
    Fills p (spdet z) where
  linear :=
    { map_add := spdet_add_right z
      map_smul := fun _ _ => free_spdet.smul_right .. }
  cover y hy :=
    let ⟨_, hw, he⟩ := (spin_fill hz).cover (0, y) (.pair .zero hy)
    ⟨_, hw, congrArg Prod.snd he⟩

private theorem low_half {t : K} (h : Low p (K.sin t)) :
    Low p (K.sin (t/2)) ∧ Low p (K.cos (t/2)) := by
  rw [← add_halves t, K.sin_add, mul_comm (K.cos _)] at h
  constructor
  · intro hn
    have ha := hn.mul_price (Price.cos (t/2))
    rw [add_zero] at ha
    exact h (ha.add ha)
  · intro hn
    have ha := (Price.sin (t/2)).mul_high hn
    rw [zero_add] at ha
    exact h (ha.add ha)

private theorem diag_fill {c d : KC} (hc : Low p c) (hd : Low p d) :
    Fills p (fun x : KC × KC => (c*x.1, d*x.2)) where
  linear :=
    { map_add := fun _ _ => Prod.ext (mul_add ..) (mul_add ..)
      map_smul := fun _ _ => Prod.ext (mul_smul_comm ..) (mul_smul_comm ..) }
  cover y hy :=
    ⟨(y.1/c, y.2/d), by rw [← zero_sub p]; exact (hy.fst.div hc).pair (hy.snd.div hd),
      Prod.ext (mul_div_cancel₀ _ hc.ne_zero) (mul_div_cancel₀ _ hd.ne_zero)⟩

private theorem broad_fill [SpinTheory] {q q' : K} {z : Sp}
    (hac : Across p q q') (hz : Low p z) :
    Fills (2*p) (fun w =>
      (twX (twBroad q z) (twBroad q' w), twY (twBroad q z) (twBroad q' w))) := by
  let t := (q-q')/2
  let c : KC := -↑(K.sin t) / 2
  let d : KC := (KC.I * ↑(K.cos t)) / 2
  obtain ⟨hs, hc⟩ := low_half hac
  have h₁ : Low p c := (sub_zero p) ▸ hs.ofK.neg.div (.ofNat 2) two_ne_zero
  have h₂ : Low p d := by
    simpa only [sub_zero, zero_add] using
      (ExactPrice.I.low.mul hc.ofK).div (.ofNat 2) two_ne_zero
  rw [two_mul]
  convert! (diag_fill h₁ h₂).comp (spin_fill hz) using 1
  funext w
  rw [show twBroad q z = twLoc q 0 (z, 0) by simp only [twBroad, twLoc, zero_smul],
    twX_twLoc_broad, twY_twLoc_broad]
  simp only [smul_zero, add_zero, sub_zero, spIP_smul_left, spdet_smul_left,
    Function.comp_apply, c, d, t, div_mul_eq_mul_div, neg_mul, mul_assoc]

end

public theorem makePlaneSpinTheory [SpinTheory] : PlaneSpinTheory where
  fills_broad := broad_fill
  fills_spdet := det_fill

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.makePlaneSpinTheory

section
namespace Angular

open ZoomCalc Wave Wave.Through
open scoped ComplexConjugate FastAdd

/-! ## Through fields -/

variable [Zoom] [Through] [ThroughTheory] [MomentTheory] {p : ℝ} {x x' y y' : Rad}

-- Proving a single contract; its inputs are available throughout.

set_option linter.unusedSectionVars false

/-- Moment regularity at a common nonnegative width and star exchange. -/
structure Inputs (p : ℝ) (y y' : Rad) : Prop where
  nonneg : 0 ≤ p
  dens : RegularZ p (mρ y y') Set.univ
  time : RegularZ p (mTime y y') Set.univ
  dip : RegularZ p (mImpact y y') Set.univ
  sd : mρ y' y = star (mρ y y')
  st : mTime y' y = star (mTime y y')
  sj : mImpact y' y = star (mImpact y y')

theorem inputs (hp : 0 < p) (hy : RadBand p y) (hy' : RadBand p y') :
    Inputs (2*p) y y' :=
  ⟨by positivity, dens_laws.regular hp.le hy hy', time_laws.regular hp.le hy hy',
    impact_laws.regular hp.le hy hy',
    (dens_laws.star_eq ⟨_, hy⟩ ⟨_, hy'⟩).symm, (time_laws.star_eq ⟨_, hy⟩ ⟨_, hy'⟩).symm,
    (impact_laws.star_eq ⟨_, hy⟩ ⟨_, hy'⟩).symm⟩

theorem of_nice (hy : RadNice y) (hy' : RadNice y') : ∃ p, Inputs p y y' :=
  let ⟨r, h⟩ := hy
  let ⟨r', h'⟩ := hy'
  let s := max (max r r') 1
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  ⟨_, inputs hs (h.mono ((le_max_left ..).trans (le_max_left ..)))
    (h'.mono ((le_max_right ..).trans (le_max_left ..)))⟩

theorem Inputs.jr (h : Inputs p y y') :
    RegularZ p (fun n i => (mImpact y y' n i).re) Set.univ :=
  .pi fun i => (h.dip.apply i).re

theorem Inputs.ji (h : Inputs p y y') :
    RegularZ p (fun n i => (mImpact y y' n i).im) Set.univ :=
  .pi fun i => (h.dip.apply i).im

section

variable {A R : Type} [Arcs A] [Reps A R] [Star A]

def Law (P : (KS2 → A) → Prop) (F : K → Rad → Rad → KS2 → A) : Prop :=
  ∀ ⦃p y y'⦄, Inputs p y y' → ∀ τ,
    RegularZ p (F τ y y') Set.univ ∧ P (F τ y y') ∧ star (F τ y y') = F τ y' y

variable {P : (KS2 → A) → Prop} {F : K → Rad → Rad → KS2 → A}

theorem Law.fields (h : Law P F) : FieldLaws F where
  regular hp _ _ hy hy' τ := (h (inputs hp hy hy') τ).1
  star_eq hy hy' τ := let ⟨_, hi⟩ := of_nice hy hy'; (h hi τ).2.2

theorem Law.parity (h : Law P F) (hy : RadNice y) (hy' : RadNice y') (τ : K) :
    P (F τ y y') :=
  let ⟨_, hi⟩ := of_nice hy hy'; (h hi τ).2.1

end

theorem good_neg {L} (h : Good L) {f : KS2 → K} (hf : RegularZ p f Set.univ) :
    L (-f) = -(L f) := by
  simpa only [neg_one_smul] using h.smul hf.smoothZ (-1)

theorem scalar_law {L : K → (KS2 → K) → KS2 → K} (h : ∀ τ, Good (L τ)) :
    Law Function.Even (fun τ y y' n =>
      KC.mk (L τ (fun x => (mρ y y' x).re) n)
        (L τ (fun x => (mρ y y' x).im) n)) := by
  intro p y y' hi τ
  have hr := (h τ).evenZ hi.nonneg hi.dens.re
  have hi' := (h τ).evenZ hi.nonneg hi.dens.im
  refine ⟨hr.reg.mkKC hi'.reg, fun n => congrArg₂ _ (hr.even n) (hi'.even n), ?_⟩
  dsimp only
  rw [hi.sd]
  funext n
  refine KC.ext ?_ ?_
  · simp only [Pi.star_apply, ← starRingEnd_apply, KC.conj_re, KC.mk_re]
  · simp only [Pi.star_apply, ← starRingEnd_apply, KC.conj_im, KC.mk_im]
    exact congrFun (good_neg (h τ) hi.dens.im).symm n

theorem val_law : Law Function.Even crossVal :=
  scalar_law good_total

theorem time_law : Law Function.Even crossTime :=
  scalar_law good_totalTime

-- kRderiv respects negation. This holds even before imposing
-- angular regularity: in the nondifferentiable case difZ returns
-- the value.

private theorem d_neg {m : ℕ} (f : (Fin m → K) → K) (x v : Fin m → K) :
    difZ (fun y => -f y) x v = -difZ f x v := by
  by_cases h : ∃ b, HasDifZ f x v b
  · obtain ⟨b, hb⟩ := h
    rw [hb.difZ, hb.neg.difZ]
  have h' : ¬∃ b, HasDifZ (fun y => -f y) x v b := by
    rintro ⟨b, hb⟩
    exact h ⟨-b, by simpa only [neg_neg] using hb.neg⟩
  rw [difZ, difZ, dite_eq_right h, dite_eq_right h']

private theorem k_neg (f : KS2 → K) (i : Fin 3) (x : KS2) :
    kRderiv i (fun y => -f y) x = -kRderiv i f x :=
  d_neg _ _ _

private theorem grad_neg (f : KS2 → K) (x : KS2) :
    KS2.grad (-f) x = -KS2.grad f x := by
  unfold KS2.grad
  rw [← neg_kcross3]
  exact congrArg (cross3 · x.1) (funext fun i => k_neg f i x)

private theorem gradAdj_neg (J : KS2 → Fin 3 → K) :
    gradAdj (-J) = -gradAdj J := by
  funext x
  simp only [Pi.neg_apply, gradAdj, kcross3_neg, k_neg, Finset.sum_neg_distrib]

private theorem dip_neg (hp : 0 ≤ p) (τ : K)
    {T : KS2 → K} (hT : RegularZ p T Set.univ)
    {J : KS2 → Fin 3 → K} (hJ : RegularZ p J Set.univ) :
    dipAdj τ (-T) (-J) = -dipAdj τ T J := by
  rw [dipAdj, dipAdj, good_neg (good_totalTime τ) hT, gradAdj_neg,
    good_neg (good_impact τ) (gradAdj_reg hp hJ), neg_add]

theorem adj_law : Law Function.Even crossAdj := by
  intro p y y' h τ
  have hr := dipAdj_evenZ h.nonneg (-τ) h.time.re h.jr
  have hi := dipAdj_evenZ h.nonneg (-τ) h.time.im h.ji
  refine ⟨hr.reg.mkKC hi.reg, fun n => congrArg₂ KC.mk (hr.even n) (hi.even n), ?_⟩
  funext n
  refine KC.ext ?_ ?_
  · simp only [Pi.star_apply, ← starRingEnd_apply, KC.conj_re, crossAdj, KC.mk_re, h.st, h.sj]
  · simp only [Pi.star_apply, ← starRingEnd_apply, KC.conj_im, crossAdj, KC.mk_im, h.st, h.sj]
    exact congrFun (dip_neg h.nonneg (-τ) h.time.im h.ji).symm n

theorem impact_law [KmanTheory] : Law Function.Odd crossImpact := by
  have gr {r} (hr : 0 ≤ r) {f} (hf : EvenZ r f) :
      RegularZ r (KS2.grad f) Set.univ ∧ Function.Odd (KS2.grad f) :=
    ⟨KS2.grad_reg hr hf.reg, KS2.grad_odd hf.reg.smoothZ hf.even⟩
  intro p y y' h τ
  obtain ⟨rr, ro⟩ := gr h.nonneg ((good_impact τ).evenZ h.nonneg h.dens.re)
  obtain ⟨ir, io⟩ := gr h.nonneg ((good_impact τ).evenZ h.nonneg h.dens.im)
  refine ⟨.pi (fun i => (rr.apply i).mkKC (ir.apply i)), ?_, ?_⟩
  · intro n
    funext i
    apply KC.ext
    · simp only [Pi.neg_apply, KC.neg_re, crossImpact, KC.mk_re]
      exact congrFun (ro n) i
    · simp only [Pi.neg_apply, KC.neg_im, crossImpact, KC.mk_im]
      exact congrFun (io n) i
  · funext n i
    apply KC.ext
    · simp only [Pi.star_apply, ← starRingEnd_apply, KC.conj_re, crossImpact, KC.mk_re, h.sd]
    · simp only [Pi.star_apply, ← starRingEnd_apply, KC.conj_im, crossImpact, KC.mk_im, h.sd]
      have e := good_neg (good_impact τ) h.dens.im
      exact (congrArg (fun f => KS2.grad f n i) e |>.trans (congrFun (grad_neg _ n) i)).symm

/-! ## Duality -/

private theorem total_pair (τ : K) {a b : KS2 → K}
    {r s : ℝ} (ha : RegularZ r a Set.univ) (hb : RegularZ s b Set.univ) :
    (∫ᶻ n, a n * total τ b n ∂kProb2) =
      ∫ᶻ n, b n * total (-τ) a n ∂kProb2 := by
  rw [← (good_total τ).pair ha.smoothZ hb.smoothZ]
  refine integralZ_congr fun _ _ => ?_
  rw [mul_comm, total, total, val_neg τ ha.smoothZ, scalar, scalar, K.sin_neg,
    mul_neg, K.log_neg]

theorem val_dual (hx : RadNice x) (hx' : RadNice x')
    (hy : RadNice y) (hy' : RadNice y') (τ : K) :
    (∫ᶻ n, mρ x x' n * crossVal τ y y' n ∂kProb2) =
      ∫ᶻ n, mρ y y' n * crossVal (-τ) x x' n ∂kProb2 := by
  obtain ⟨_, a⟩ := of_nice hx hx'
  obtain ⟨_, b⟩ := of_nice hy hy'
  apply KC.ext
  · simp only [re_integralZ, KC.mul_re, crossVal, KC.mk_re, KC.mk_im, integralZ_sub]
    exact congrArg₂ _ (total_pair τ a.dens.re b.dens.re) (total_pair τ a.dens.im b.dens.im)
  · simp only [im_integralZ, KC.mul_im, crossVal, KC.mk_re, KC.mk_im, integralZ_add]
    nth_rw 1 [add_comm]
    exact congrArg₂ _ (total_pair τ a.dens.im b.dens.re) (total_pair τ a.dens.re b.dens.im)

theorem adj_dual (hx : RadNice x) (hx' : RadNice x')
    (hy : RadNice y) (hy' : RadNice y') (τ : K) :
    (∫ᶻ n, mρ x x' n * crossAdj τ y y' n ∂kProb2) =
      ∫ᶻ n, mTime y y' n * crossTime (-τ) x x' n +
        mImpact y y' n ⬝ᵥ crossImpact (-τ) x x' n ∂kProb2 := by
  obtain ⟨_, a⟩ := of_nice hx hx'
  obtain ⟨_, b⟩ := of_nice hy hy'
  apply KC.ext
  · rw [re_integralZ, re_integralZ]
    simp only [KC.mul_re, crossAdj, KC.mk_re, KC.mk_im]
    rw [integralZ_sub,
      dipAdj_pair (-τ) a.dens.re.smoothZ b.time.re.smoothZ b.jr.smoothZ,
      dipAdj_pair (-τ) a.dens.im.smoothZ b.time.im.smoothZ b.ji.smoothZ,
      ← integralZ_sub]
    refine integralZ_congr fun n _ => ?_
    simp only [KC.add_re, dotProduct, KC.re_sum, KC.mul_re, crossTime, crossImpact,
      KC.mk_re, KC.mk_im, Finset.sum_sub_distrib]
    rw [add_sub_add_comm]
  · rw [im_integralZ, im_integralZ]
    simp only [KC.mul_im, crossAdj, KC.mk_re, KC.mk_im]
    rw [integralZ_add,
      dipAdj_pair (-τ) a.dens.re.smoothZ b.time.im.smoothZ b.ji.smoothZ,
      dipAdj_pair (-τ) a.dens.im.smoothZ b.time.re.smoothZ b.jr.smoothZ,
      add_comm, ← integralZ_add]
    refine integralZ_congr fun n _ => ?_
    simp only [KC.add_im, dotProduct, KC.im_sum, KC.mul_im, crossTime, crossImpact,
      KC.mk_re, KC.mk_im, Finset.sum_add_distrib]
    rw [add_add_add_comm]

end Angular
end

section

open ZoomCalc Wave Angular

public theorem makeFieldTheory [Through] [ThroughTheory] [MomentTheory]
    [KmanTheory] : FieldTheory where
  crossVal_laws := val_law.fields
  crossTime_laws := time_law.fields
  crossImpact_laws := impact_law.fields
  crossAdj_laws := adj_law.fields
  crossVal_even := val_law.parity
  crossTime_even := time_law.parity
  crossImpact_odd := impact_law.parity
  crossAdj_even := adj_law.parity
  crossVal_dual := val_dual
  crossAdj_dual := adj_dual

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.makeFieldTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
