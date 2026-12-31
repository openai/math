module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIPlane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APISpin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIThroughBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBeamAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APILogMeasure
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd

/-!
# Central value of the separated optical kernel

We average against an annular angular density and identify the result
exactly with the through kernel on its energy-weighted angular marginal.
We do not assume the marginal even: its boosted derivatives matter too.

The Green kernel singularities at alignment/anti-alignment are harmless
in these averages. We compare two regularizations:

* plane cutoff: it is stationary in the pairings.
* angular clipping: sphere integrals converge to the through value.

Alignment and anti-alignment amount to the zero sets of two transverse
projections in spinor space. Comparing regularizations against an
angular density, we get arbitrary price gain for the integrated error
by choosing the cutoffs severe enough.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Clash

set_option autoImplicit false

noncomputable section
open scoped RealArith
open ZoomCalc Wave Plane
open scoped FastAdd

section Slices
variable [Zoom] [GenericTheory] [IntegrationTheory]

variable {p q : ℝ}

theorem log_span {f : K → KC} (hf : Lifts f)
    (hp : ∀ t, Price p (t • f t)) (a b : K) :
    Price p (∫ᶻ t in a..b, f t) := by
  have half (c : K) : Price p (∫ᶻ t in 0..c, f t) := by
    rcases le_total 0 c with hc|hc
    · exact price_logMeasure le_rfl hc (hf.restrict _) (fun t _ => hp t)
    · have h := boxZ_scale (a := (0 : K)) (b := -c) (c := -1) (hf.restrict _)
      have dim : Nat.card (Cart.Index K) = 1 := Nat.card_unique (α := Unit)
      simp only [dim, pow_one, neg_smul, one_smul, neg_neg, neg_zero] at h
      rw [← h]
      exact (price_logMeasure le_rfl (neg_nonneg.mpr hc) (LiftsOn.id.neg.post hf)
        (fun t _ => by simpa only [neg_smul, neg_neg] using (hp (-t)).neg)).neg
  rw [← boxZ_add_k (b := 0) (hf.restrict _), boxZ_symm_k (hf.restrict _)]
  exact (half a).neg.add (half b)

theorem log_shift {f : K → KC} (hf : Lifts f) (c : K)
    (hp : ∀ t, Price p ((c+t) • f t)) :
    Price p (∫ᶻ t in (0 : K)..1, f t) := by
  have h := boxZ_translate (a := c) (b := 1+c) (t := -c) (hf.restrict _)
  rw [add_neg_cancel, add_neg_cancel_right] at h
  rw [← h]
  exact log_span ((LiftsOn.id.add (.const _)).post hf)
    (fun t => by simpa only [add_left_comm c, add_neg_cancel, add_zero] using hp (t + -c)) _ _

structure Tight (p : ℝ) (f : Sp → KC) : Prop where
  lifts : Lifts f
  supp : ∀ w, f w ≠ 0 → Price p w

def smear (f : Sp → KC) (v : Sp) (w : Sp) : KC :=
  ∫ᶻ t in (0 : K)..1, f (w + t • v)

theorem Tight.smear_eq {f : Sp → KC} (hf : Tight p f) {v : Sp} (hv : Price p v) :
    Tight p (smear f v) ∧ integralZ volumeZ (smear f v) = integralZ volumeZ f := by
  let μ := boxZ (0 : K) 1
  have lifts : LiftsOn (Function.uncurry fun w t => f (w + t • v)) (Set.univ ×ˢ μ.set) :=
    (LiftsOn.id.fst.add (LiftsOn.id.snd.smul (.const _))).post hf.lifts
  have supp (w t) (ht : t ∈ μ.set) (h : f (w + t • v) ≠ 0) : Price p w := by
    rw [boxZ_set_k, Set.uIcc_of_le zero_le_one] at ht
    simpa only [add_sub_cancel_right] using (hf.supp _ h).sub
      (zero_add p ▸ (Price.one.of_le ht.1 ht.2).smul hv : Price p (t • v))
  refine ⟨⟨lifts.integralZ_finite, ?_⟩, ?_⟩
  · intro w h
    contrapose! h
    exact (integralZ_congr (g := fun _ => 0) (fun t ht => by
      exact not_ne_iff.mp ((supp w t ht).mt h))).trans (integralZ_zero _)
  change (∫ᶻ w, ∫ᶻ t, _ ∂μ) = _
  rw [integralZ_swap]
  · have i := integrableZ_volumeZ.mpr ⟨hf.lifts, p, hf.supp⟩
    simp only [volumeZ_translate _ i]
    rw [integralZ_const, boxZ_mass_k, sub_zero, one_smul]
  · rwa [volumeZ_set]
  · obtain ⟨s, hs, hm⟩ := exists_compactZ_of_price (A := Sp) p
    rw [volumeZ_set]
    exact ⟨_, hs.prod μ.compact_set, Set.prod_mono (Set.subset_univ _) Set.Subset.rfl,
      fun x hx h => ⟨hm _ (supp _ _ hx.2 h), hx.2⟩⟩

theorem logs {f : Sp → KC} (hf : Tight (-p) f)
    {x y : Sp → KC} (h : Fills p (fun w => (x w, y w)))
    (hp : ∀ w, Price q (((x w).re * (y w).re) • f w)) :
    Price (q + Nat.card (Cart.Index Sp) * -p) (integralZ volumeZ f) := by
  obtain ⟨v, hv, mv⟩ := h.cover (1, 0) ⟨.one, .zero⟩
  obtain ⟨u, hu, mu⟩ := h.cover (0, 1) ⟨.zero, .one⟩
  obtain ⟨g, m⟩ := hf.smear_eq hv
  obtain ⟨k, n⟩ := g.smear_eq hu
  have hp' (w) : Price q ((y w).re • smear f v w) := by
    rw [smear, ← integralZ_smul]
    refine log_shift ((LiftsOn.const _).smul
      (((LiftsOn.const _).add (.smul .id (.const _))).post hf.lifts)) (x w).re ?_
    intro t
    have E := h.linear.map_add w (t • v)
    rw [h.linear.map_smul, mv] at E
    have E' : x (w+t • v) = x w + t • (1 : KC) ∧ y (w+t • v) = y w + t • (0 : KC) :=
      Prod.mk.inj E
    simpa [E'.1, E'.2, mul_smul] using hp (w+t • v)
  rw [← m, ← n]
  refine price_volumeZ k.lifts (fun w => log_shift
    (((LiftsOn.const _).add (.smul .id (.const _))).post g.lifts) (y w).re ?_) k.supp
  intro t
  have E := h.linear.map_add w (t • u)
  rw [h.linear.map_smul, mu] at E
  have E' : y (w+t • u) = y w + t • (1 : KC) := congrArg Prod.snd E
  simpa [E'] using hp' (w+t • u)

end Slices

section Scalar
variable [Zoom]
variable {r s a c e : K} {p : ℝ}

open Wave.Through

-- r²=(1-c)(1+a)e, etc. Away from poles.

theorem green_eq
    (he : 0 ≤ e)
    (hr : r^2 = (1-c)*(1+a)*e) (hs : s^2 = (1+c)*(1-a)*e)
    (nr : r ≠ 0) (ns : s ≠ 0) :
    f r s / 2 = e * green c a := by
  rw [sq] at hr hs
  obtain ⟨C, E⟩ := mul_ne_zero_iff.mp (hr ▸ mul_ne_zero nr nr)
  obtain ⟨C₁, C₂⟩ := mul_ne_zero_iff.mp C
  obtain ⟨D, _⟩ := mul_ne_zero_iff.mp (hs ▸ mul_ne_zero ns ns)
  obtain ⟨D₁, D₂⟩ := mul_ne_zero_iff.mp D
  have h : K.log r - K.log s = atanh a - atanh c := by
    have R := congrArg K.log hr
    have S := congrArg K.log hs
    rw [K.log_mul nr nr, K.log_mul C E, K.log_mul C₁ C₂] at R
    rw [K.log_mul ns ns, K.log_mul D E, K.log_mul D₁ D₂] at S
    rw [atanh, atanh, K.log_div C₂ D₂, K.log_div D₁ C₁]
    linear_combination (R-S)/2
  rw [f, h, abs_sub_comm, sq, sq, hr, hs, green]
  rw [abs_sub_comm ((1-c)*(1+a)*e), show (1+c)*(1-a)*e - (1-c)*(1+a)*e = 2*e*(c-a) by ring,
      abs_mul, abs_of_nonneg (show 0 ≤ 2*e by positivity)]
  ring

theorem half (h : Price p r) : Price p (r/2) := by
  have t : Low 0 (2 : K) := ExactPrice.one.low.of_abs_le (by norm_num)
  exact sub_zero p ▸ h.div t

theorem price_green (hc : Price 0 c) (ha : Price 0 a) : Price 0 (green c a) := by
  have t (x) : Price 0 (atanh x) := half (.log _)
  have u {x y : K} (hx : Price 0 x) (hy : Price 0 y) : Price 0 (x*y) := add_zero (0 : ℝ) ▸ hx.mul hy
  exact (u (Price.one.sub (u hc ha)) ((t _).sub (t _)).abs).sub (hc.sub ha).abs

theorem price_greenc (hc : Price 0 c) (ha : Price 0 a) {ε : K} (h : Price 0 ε) :
    Price 0 (greenc ε c a) := by
  apply price_green hc
  rcases max_choice (-1+ε) _ with m|m <;> rw [m]
  · exact Price.one.neg.add h
  rcases min_choice (1-ε) a with m|m <;> rw [m]
  · exact Price.one.sub h
  · exact ha

variable [PlaneTheory] {T : K} {g : ℝ}

theorem interior_price (R : Price p r) (S : Price p s)
    (r0 : 0 < r) (s0 : 0 < s) (hT : 0 < T)
    (lr : Low (p+g) r) (ls : Low (p+g) s)
    (hg : 0 < g) (lT : Low (-p-3*g) T) :
    Price (2*p+g) (fCut T r s - f r s) := by
  refine Price.of_abs_le ?_ ((fCut_error hT r0 s0).trans (le_abs_self _))
  rw [sq, sq, sq]
  have u {x : K} (hx : 0 < x) (lx : Low (p+g) x) :
      Price g (20 / (T*x).sqrt) :=
    ((Price.ofNat 20).div ((lT.mul lx).sqrt (mul_pos hT hx).le)).mono (by rarith)
  rw [two_mul]
  exact (((S.mul S).mul (u r0 lr)).add ((R.mul R).mul (u s0 ls))).add
    (((Price.ofNat 16).div (lT.mul lT)).mono (by rarith [hg]))

omit [PlaneTheory] in
theorem radius_price {g : ℝ}
    (r0 : 0 ≤ r) (hc : Price 0 c) (ha : Price (2*g) a) (he : Price (2*p) e)
    (hr : r^2 = c*a*e) : Price (p+g) r := by
  rw [← K.sqrt_sq r0, hr]
  exact ((hc.mul ha).mul he).sqrt.mono (by rarith)

omit [PlaneTheory] in
theorem radius_price0
    (r0 : 0 ≤ r) (hc : Price 0 c) (ha : Price 0 a) (he : Price (2*p) e)
    (hr : r^2 = c*a*e) : Price p r := by
  rw [← K.sqrt_sq r0, hr]
  exact ((hc.mul ha).mul he).sqrt.mono (by rarith)

/-- Compare regularizations with gain after weighting by projections. -/
theorem compare_price
    (r0 : 0 ≤ r) (s0 : 0 ≤ s) (he : Price (2*p) e) (e0 : 0 ≤ e)
    (hc : Price 0 c) (a0 : |a| ≤ 1)
    (hr : r^2 = (1-c)*(1+a)*e) (hs : s^2 = (1+c)*(1-a)*e)
    (hg : 0 < g) (hT : 0 < T) (lT : Low (-p-3*g) T)
    {ε : K} (hε : Price (2*g) ε) {x y : K} (hx : |x| ≤ r) (hy : |y| ≤ s) :
    Price (4*p+g) (x*y*(fCut T r s/2 - e * greenc ε c a)) := by
  have ha := Price.one.of_abs_le (a0.trans (le_abs_self (1 : K)))
  have R := radius_price0 r0 (Price.one.sub hc) (Price.one.add ha) he hr
  have S := radius_price0 s0 (Price.one.add hc) (Price.one.sub ha) he hs
  have X {u} (h : Price u r) : Price u x := h.of_abs_le (hx.trans (le_abs_self _))
  have Y {u} (h : Price u s) : Price u y := h.of_abs_le (hy.trans (le_abs_self _))
  have coarse := (half (price_fCut hT R S)).sub
    ((he.mul (price_greenc hc ha (hε.mono (by rarith [hg])))).mono (by rarith))
  by_cases nr : Price (p+g) r
  · exact (((X nr).mul (Y S)).mul coarse).mono (by rarith)
  by_cases ns : Price (p+g) s
  · exact (((X R).mul (Y ns)).mul coarse).mono (by rarith)
  have lr : Low (p+g) r := fun h => nr h.price
  have ls : Low (p+g) s := fun h => ns h.price
  obtain ⟨l, r'⟩ := abs_le.mp a0
  have i : a ≤ 1-ε := by
    by_contra! h
    exact ns (radius_price s0 (Price.one.add hc)
      (hε.of_le (sub_nonneg.mpr r') (sub_le_comm.mp h.le)) he hs)
  have j : -1+ε ≤ a := by
    by_contra! h
    exact nr (radius_price r0 (Price.one.sub hc)
      (hε.of_le (neg_le_iff_add_nonneg'.mp l) (by linarith only [h])) he hr)
  rw [greenc, min_eq_right i, max_eq_right j,
      ← green_eq e0 hr hs lr.ne_zero ls.ne_zero, ← sub_div]
  have fine := interior_price R S (lt_of_le_of_ne r0 lr.ne_zero.symm)
    (lt_of_le_of_ne s0 ls.ne_zero.symm) hT lr ls hg lT
  exact (((X R).mul (Y S)).mul (half fine)).mono (by rarith)
end Scalar

/-! ## Integrability -/

variable [Zoom]
open Wave.Through
variable {p : ℝ} {f : Sp → KC}

public theorem dir_weight {u : KS2 → KC} (hu : Lifts u) (hf : AngBand p f) :
    Lifts (fun w => u (dir w) * f w) := by
  refine LiftsOn.glue₂ (.ne .id (.const 0)) (.high .id p) ?_
    (((liftsOn_dir.mono (fun _ h => h.2)).post hu).mul (hf.band.lifts.restrict _))
    ((LiftsOn.const 0).congr ?_)
  · intro w _
    by_cases h : w = 0
    · subst w; exact Or.inr High.zero
    · exact Or.inl h
  · intro w hw
    dsimp only
    rw [show f w = 0 from not_ne_iff.mp (fun h => hf.annular w h hw.2), mul_zero]

def clipped (ε c : K) (n : KS2) (y : KS2) : K :=
  greenc ε c (n.val ⬝ᵥ y.val)

theorem clipped_lifts {ε : K} (he : 0 < ε) (he' : ε ≤ 1) (c : K) (n : KS2) :
    Lifts (clipped ε c n) := by
  let t (y : KS2) := max (-1+ε) (min (1-ε) (n.val ⬝ᵥ y.val))
  have ht : Lifts t := (LiftsOn.const _).max ((LiftsOn.const _).min (.sum (fun i _ =>
    (LiftsOn.const (n.val i)).mul (LiftsOn.id.ksph_val.apply i))))
  have l (y) : -1 < t y := lt_max_of_lt_left (lt_add_of_pos_right _ he)
  have u (y) : t y < 1 := max_lt (by linarith only [he'])
    (lt_of_le_of_lt (min_le_left ..) (sub_lt_self _ he))
  have den (y) : 1 - t y ≠ 0 := (sub_pos.mpr (u y)).ne'
  have num (y) : 1 + t y ≠ 0 := by linarith only [l y]
  have ha : Lifts (fun y => atanh (t y)) :=
    ((((LiftsOn.const _).add ht).div ((LiftsOn.const _).sub ht)
      (fun y _ => den y)).log (fun y _ => div_ne_zero (num y) (den y))).div
        (.const 2) (fun _ _ => two_ne_zero)
  exact (((LiftsOn.const _).sub ((LiftsOn.const c).mul ht)).mul
    ((LiftsOn.const _).sub ha).abs).sub ((LiftsOn.const _).sub ht).abs

theorem dot_le (x y : KS2) : |x.val ⬝ᵥ y.val| ≤ 1 := by
  have nn (v : Fin 3 → K) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h := nn (x.val+y.val)
  have g := nn (x.val-y.val)
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, x.property, y.property,
    dotProduct_comm y.val x.val] at h g
  exact abs_le.mpr ⟨by linarith only [h], by linarith only [g]⟩

theorem sym_lifts [PlaneTheory] {x y : Sp → KC}
    (h : IsLinearMap K (fun w => (x w, y w))) (T : K) :
    Lifts (fun w => fCut T (x w).abs (y w).abs/2) := by
  have both : Lifts (fun w => (x w, y w)) := LiftsOn.id.linear (h.mk' _)
  have h := ((LiftsOn.const T).pair (both.fst.norm.pair both.snd.norm)).post lifts_fCut
  exact h.div (.const 2) (fun _ _ => two_ne_zero)

/-! ## Comparison -/

@[expose] public def focus (T q q' : K) (z : Sp) (f : Sp → KC) : KC :=
  ∫ᶻ w, symbolCut T (twBroad q z) (twBroad q' w) • f w

def shell (ε c : K) (n : KS2) (ρ : KS2 → KC) : KC :=
  ∫ᶻ y, clipped ε c n y • ρ y ∂kProb2

def chrome (ε c : K) (n : KS2) (f : Sp → KC) (w : Sp) : KC :=
  clipped ε c n (dir w) • f w

theorem shell_eq [MomentTheory] {ε : K} (he : 0 < ε) (he' : ε ≤ 1) (c : K) (n : KS2)
    (hf : AngBand p f) :
    shell ε c n (angVal f) = integralZ volumeZ (chrome ε c n f) ∧ Lifts (chrome ε c n f) := by
  have w := (clipped_lifts he he' c n).ofK
  constructor
  · unfold shell chrome
    simp only [KC.smul_def]
    exact (angVal_int hf w).symm
  · unfold chrome
    simp only [KC.smul_def]
    exact dir_weight w hf

variable {r d : ℝ} {q q' T : K} {z : Sp}

theorem gap [PlaneTheory] [SpinTheory] [MomentTheory] [PlaneSpinTheory]
    [IntegrationTheory] [GenericTheory]
    (hp : 0 < p) (hf : AngBand p f) (df : Price d f)
    (hq : Across p q q') (hz : Low p z) (rz : Price r z)
    {g : ℝ} (hg : 0 < g) (hT : 0 < T) (lT : Low (-(r-p)-3*g) T)
    {ε : K} (he : 0 < ε) (he' : ε ≤ 1) (pe : Price (2*g) ε) :
    Price (4*(r-p)+g+d + Nat.card (Cart.Index Sp) * -(2*p))
      (focus T q q' z f - erg z • shell ε (q-q').cos (dir z) (angVal (energyWt f))) := by
  obtain ⟨eq, h⟩ := shell_eq he he' (q-q').cos (dir z) (energyWt_angBand hf)
  rw [focus, eq, ← integralZ_smul, ← integralZ_sub]
  have fill := fills_broad hq hz
  refine logs ⟨?_, ?_⟩ fill ?_
  · exact ((sym_lifts fill.linear T).smul hf.band.lifts).sub ((LiftsOn.const _).smul h)
  · intro w hw
    exact (hf.band.support w (fun e => hw (by simp [chrome, energyWt, e]))).mono (by rarith [hp])
  · intro w
    rw [chrome, energyWt, smul_comm _ (erg w), ← mul_smul, ← mul_smul, ← sub_smul, ← mul_smul]
    by_cases ew : f w = 0
    · rw [ew, smul_zero]; exact Price.zero
    have e : Price (2*(r-p)) (erg z*erg w) :=
      ((price_erg.mpr rz).mul (price_erg.mpr (hf.band.support w ew))).mono (by rarith)
    apply Price.smul _ (df.apply _)
    refine compare_price (KC.abs_nonneg _) (KC.abs_nonneg _) e
      (mul_nonneg (erg_nonneg _) (erg_nonneg _)) (.cos _) (dot_le _ _)
      ?_ ?_ hg hT lT pe (KC.abs_re_le_abs _) (KC.abs_re_le_abs _)
    · rw [KC.sq_abs, normSq_twX_broad, mul_assoc _ (erg z)]
    · rw [KC.sq_abs, normSq_twY_broad, mul_assoc _ (erg z)]

theorem stable [PlaneTheory] [PlaneSpinTheory]
    (hp : 0 < p) (hf : AngBand p f)
    (hq : Across p q q') (hz : Low p z)
    (hT : 0 < T) (lT : Low (-100*p) T)
    {U : K} (hU : 0 < U) (lU : Low (-100*p) U) :
    focus T q q' z f = focus U q q' z f := by
  have np {x : K} (h : Low (-100*p) x) : ¬Price (-p-2*p) x :=
    fun y => by rarith [hp, y.le h]
  unfold focus symbolCut
  have e (x : K) (y : KC) : (x/2) • y = (2 : K)⁻¹ • x • y := by
    rw [← mul_smul, div_eq_inv_mul]
  simp only [e, integralZ_smul]
  rw [fCut_stable hf.band (fills_broad hq hz) hT hU (np lT) (np lU)]

/-! ## Central value -/

@[expose] public def whole (τ : K) (ρ : KS2 → KC) (n : KS2) : KC :=
  KC.mk (full τ (fun y => (ρ y).re) n) (full τ (fun y => (ρ y).im) n)

variable [Through] [ThroughTheory]
theorem approx {ρ : KS2 → KC} (h : Lifts ρ) (hp : Price p ρ)
    {τ : K} (hτ : τ.sin ≠ 0) {ε : K} (he : 0 < ε) (hr : 0 < r) (hε : Price r ε) (n : KS2) :
    Price (p+r) (whole τ ρ n - shell ε τ.cos n ρ) := by
  rw [shell, price_kc_iff, KC.sub_re, KC.sub_im, re_integralZ, im_integralZ]
  simp only [whole, KC.mk_re, KC.mk_im, KC.smul_re, KC.smul_im]
  exact ⟨full_error hτ h.re (fun y => (hp.apply y).re) hr he hε n,
    full_error hτ h.im (fun y => (hp.apply y).im) hr he hε n⟩

variable [IntegrationTheory] [GenericTheory] [SpinTheory] [PlaneSpinTheory]
  [PlaneTheory] [MomentTheory]

/-- Value on central rays, no parity condition. -/
public theorem central (hp : 0 < p) (hf : AngBand p f)
    (hq : Across p q q') (hz : Low p z)
    (hT : 0 < T) (lT : Low (-100*p) T) :
    focus T q q' z f = erg z • whole (q-q') (angVal (energyWt f)) (dir z) := by
  apply eq_of_price
  intro j
  have h := (angVal_regular hp.le (energyWt_angBand hf)).liftsOn
  obtain ⟨e, he⟩ := (compactZ_ksph _).exists_price_image h
  obtain ⟨d, df⟩ := hf.band.exists_price
  obtain ⟨r, rz⟩ := exists_price z
  obtain ⟨g, hg⟩ := exists_gt (max 0 (max (j-2*r-e)
    (j-4*(r-p)-d+Nat.card (Cart.Index Sp)*(2*p))))
  simp only [max_lt_iff] at hg
  obtain ⟨hg0, a, b⟩ := hg
  let ε := mon (2*g)
  have ε1 : ε ≤ 1 := by
    by_contra! hi
    have hε := ((Price.mon (2*g)).of_le zero_le_one hi.le).le ExactPrice.one.low
    rarith [hε, hg0]
  let u := min (-100*p) (-(r-p)-3*g)
  have l := (ExactPrice.mon u).low
  have v := gap hp hf df hq hz rz hg0 (mon_pos u) (l.mono (min_le_right ..))
    (mon_pos (2*g)) ε1 (.mon _)
  have w := (price_erg.mpr rz).smul (approx h (fun y => he y trivial) (Low.ne_zero hq)
    (mon_pos (2*g)) (by rarith [hg0]) (.mon _) (dir z))
  rw [smul_sub] at w
  rw [stable hp hf hq hz hT lT (mon_pos u) (l.mono (min_le_left ..))]
  simpa only [sub_sub_sub_cancel_right] using
    (v.mono (show j ≤ _ by rw [mul_neg]; rarith [b])).sub (w.mono (by rarith [hg0, a]))

public theorem ray (hp : 0 < p) (hq : Across p q q')
    {y y' : Rad} (hy : RadBand p y) (hy' : RadBand p y') (ey : Function.Even (mρ y y'))
    (hT : 0 < T) (lT : Low (-100*p) T) (hz : Low p z) :
    focus T q q' z (fun w => kip (y' w) (y w)) = erg z • crossVal (q-q') y y' (dir z) := by
  have hr := dens_laws.regular hp.le hy hy'
  have hs := Low.ne_zero hq
  rw [central hp (kip_angBand hy hy') hq hz hT lT]
  change erg z • whole _ (mρ y y') _ = _
  rw [whole, full_eq hs ⟨fun n => congrArg KC.re (ey n), hr.re⟩,
    full_eq hs ⟨fun n => congrArg KC.im (ey n), hr.im⟩]
  rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Clash
