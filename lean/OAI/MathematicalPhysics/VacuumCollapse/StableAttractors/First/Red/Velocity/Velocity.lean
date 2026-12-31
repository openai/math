module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Velocity.VelocityDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusTrace -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsFields -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Velocity.Cell -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.GeoAtlasAppendEquiv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusEmb -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns

-- internal

/-!
# Velocity averaging with quantitative gain

See `Cell` for the heart of the argument. We first do the remaining
assembly on the torus: sum the tail bound by layer cake in `gain_base`,
then commute derivatives in `gain` for higher orders. To transfer
to the DSS geometry, localize at each octave to a fixed region
(length of x between 1/4 and 1, shell condition on velocity)
and extend periodically in (x,w) for application of `gain`.
The localization error is paid by the input control on f; we obtain
ℓ² control across octaves of the resulting torus bounds on the
localized average, and reconstruct the moment by a square-partition
identity in x.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Velocity

set_option autoImplicit false
open scoped Accelerate FastAdditive

-- begin internal

open MeasureTheory Filter Set Torus
open scoped ContDiff Real Topology

def avg (f : F) (x : A) := ∫ w : W, f (X.append x w) ∂μ 3

/-! ### Torus gain -/

variable {K r : ℝ} {V : Flow} {f : F} {n j : ℕ}

lemma fcr_avg (hf : Continuous f) : fcr (avg f) = flat f := by
  funext k
  simp only [fcr, avg, flat, liftK]
  rw [fc_append (g := fun x => ↑(f x)) (integrable_μ (Complex.continuous_ofReal.comp hf))]
  simp_rw [fc_apply_zero, integral_complex_ofReal]

lemma mass_le (hf : Bd 0 f r) : mass f ≤ r^2 := by
  have a := hf.fcr.norm_le
  rw [norm_fcr (memLp_μ hf.has.cont 2)] at a
  exact (Real.sqrt_le_iff.mp a).2

/-- Sum an inverse-square tail, layer-cake style. -/
lemma layer {ι : Type} {w e : ι → ℝ} (he : ∀ i, 0 ≤ e i) {B : ℝ}
    (tail : ∀ (S : Finset ι) t, 1 ≤ t → (∀ i ∈ S, t ≤ w i) → t^2 * ∑ i ∈ S, e i ≤ B)
    (S : Finset ι) (t : ℝ) (ht : 1 ≤ t) :
    t * ((∑ i ∈ S, w i * e i) - t * ∑ i ∈ S, e i) ≤ B := by
  classical
  induction S using Finset.strongInductionOn generalizing t with | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using tail ∅ t ht (by simp)
  obtain ⟨i, hi, low⟩ := S.exists_min_image w hne
  have tp := zero_lt_one.trans_le ht
  -- Start high enough that the lowest term may be dropped.
  have high (r : ℝ) (hr : t ≤ r) (h : w i ≤ r) :
      r * ((∑ i ∈ S, w i * e i) - r * ∑ i ∈ S, e i) ≤ B := by
    rw [← S.add_sum_erase _ hi, ← S.add_sum_erase e hi, mul_add r]
    apply le_trans _ (ih _ (Finset.erase_ssubset hi) r (ht.trans hr))
    rw [add_sub_add_comm]
    exact mul_le_mul_of_nonneg_left (add_le_of_nonpos_left (sub_nonpos.mpr
      (mul_le_mul_of_nonneg_right h (he i)))) (tp.le.trans hr)
  rcases le_total (w i) t with h | h
  · exact high t le_rfl h
  -- Between t and w i use the same tail bound.
  apply le_of_mul_le_mul_left _ (tp.trans_le h)
  have a : w i * t * ∑ i ∈ S, e i ≤ B := by
    refine le_trans ?_ (tail S (w i) (ht.trans h) low)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (tp.le.trans h))
      (Finset.sum_nonneg fun i _ => he i)
  have := sub_nonneg.mpr h
  linear_combination t * high (w i) h le_rfl + (w i - t) * a

lemma wt_low (k : Lat) {t : ℝ} (ht : 1 ≤ t) (hk : ‖k‖ < t^12) :
    (wt k ^ (0.03 : ℝ))^2 / 2 < t := by
  have ht' : 1 ≤ t * 2 := one_le_mul_of_one_le_of_one_le ht (by norm_num)
  rw [← Real.rpow_mul_natCast (wt_nonneg _), div_lt_iff₀ (by norm_num)]
  calc
    _ < ((t*2)^12) ^ ((0.03 : ℝ) * ↑(2 : ℕ)) := by
      apply Real.rpow_lt_rpow (wt_nonneg k) _ (by norm_num)
      refine (wt_le_norm k).trans_lt ?_
      rw [mul_pow]
      push_cast
      linarith only [hk, one_le_pow₀ (n := 12) ht]
    _ ≤ (t*2)^(1 : ℝ) := by
      rw [← Real.rpow_natCast_mul (zero_le_one.trans ht')]
      exact Real.rpow_le_rpow_of_exponent_le ht' (by norm_num)
    _ = _ := Real.rpow_one _

lemma gain_base (kp : 0 < K) :
    ∃ C > 0, ∀ {V : Flow}, Model V K →
    ∀ {f : F} {r : ℝ}, ContDiff ℝ 1 f →
      (∀ y ∈ cube (4+3), f y ≠ 0 → y ∈ region) →
      Bd 0 f r → Bd 0 (adv V f) r →
      Bd 0.03 (avg f) (C*r) := by
  obtain ⟨B, bp, tail⟩ := tail_est K kp
  refine ⟨√(2+4*B), by positivity, ?_⟩
  intro V hv f r hf hs bf ba
  have av : Bd 0 (avg f) r := bf.avg_snd
  have rp := bf.nonneg
  apply HScale.Bd.torus_real _ av.has.per av.has.cont
  rw [fcr_avg hf.continuous, bd_tor_iff]
  refine ⟨by positivity, ?_⟩
  have b := av.fcr
  rw [fcr_avg hf.continuous, bd_tor_iff] at b
  intro P
  let e (k) := ‖flat f k‖ ^ 2
  let w (k : Lat) := (wt k ^ (0.03 : ℝ))^2 / 2
  have a := layer (w := w) (e := e) (B := B*(r^2+r^2)) (fun _ => sq_nonneg _) (by
    intro S t ht hi
    refine le_trans (tail hv hf bf.has.per hs t ht S (fun k hk => ?_))
      (mul_le_mul_of_nonneg_left (add_le_add (mass_le bf) (mass_le ba)) bp.le)
    exact le_of_not_gt fun low => (wt_low k ht low).not_ge (hi k hk)) P 1 le_rfl
  have lo : ∑ k ∈ P, e k ≤ r^2 := by simpa using b.sums P
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ = 2 * ∑ k ∈ P, w k * e k := by
      simp [w, e, Finset.mul_sum, mul_pow, ← mul_assoc,
        mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    _ ≤ _ := by linear_combination 2*a + 2*lo

lemma fcr_pd_avg (hf : ContDiff ℝ 1 f) (hp : Per f) (i : Fin 4) :
    fcr (avg (pd (Fin.castAdd 3 i) f)) = dp i (fcr (avg f)) := by
  rw [fcr_avg (cpd hf _), fcr_avg hf.continuous]
  funext k
  simp [dp, flat, liftK, fcr_pd_real hp hf]

lemma pd_adv (hv : ContDiff ℝ 1 V) (hf : ContDiff ℝ 2 f) (i : I) :
    adv V (pd i f) = pd i (adv V f) - adv (pd i V) f := by
  funext x
  have dv := hv.differentiable one_ne_zero x
  have ha : CAt 2 f x := hf.contDiffAt
  have df (j : I) : DifferentiableAt ℝ (pd j f) x :=
    (ha.pd j (by norm_num)).diff1
  have dvj (j : I) : DifferentiableAt ℝ (fun y => V y j) x := (differentiableAt_pi.mp dv) j
  rw [Pi.sub_apply]
  unfold adv
  rw [pd_sum i (f := fun j y => V y j * pd j f y)
      (fun j _ => (dvj j).mul (df j)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pd_mul i (dvj j) (df j), pd_apply i dv, pd_comm i j ha, add_sub_cancel_left]

lemma adv_c (hv : ContDiff ℝ 1 V) (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (adv V f) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  rw [show adv V f = _ from funext (adv_eq V f)]
  exact hd.clm_apply hv

lemma product (a b K : ℝ) (ha : 7/2 < a) (hb : 0 ≤ b) (hle : b ≤ a) (kp : 0 < K) :
    ∃ C ≥ 0, ∀ {V : Flow} {r : ℝ} {F' : I → F}, Bd a V K → (∀ i, Bd b (F' i) r) →
      Bd b (fun x => ∑ i, V x i * F' i x) (C*r) := by
  obtain ⟨C, cp, bil⟩ := bd_bilin (E := Y) (F := ℝ) (G := ℝ) (4+3) a b b
    hle le_rfl (add_nonneg (hb.trans hle) hb) (by push_cast; linarith only [ha])
  let L (i : I) : Y →L[ℝ] ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).comp (ContinuousLinearMap.proj i)
  refine ⟨∑ i, C * ‖L i‖ * K, Finset.sum_nonneg fun _ _ => by positivity, ?_⟩
  intro V r F' hv hf
  rw [← Finset.sum_fn, Finset.sum_mul]
  exact bd_sum fun i _ => bil (L i) hv (hf i)

/-- Torus gain: from `gain_base` at order 0, induct on the order j.
Commuting a partial through advection costs a product of derivatives of
velocity and f, bounded through order j−1 since n−1 is still high.
After averaging we gain control of the corresponding spatial derivative. -/
lemma gain (kp : 0 < K) (hn : 20 ≤ n) (hj : j ≤ n) :
    ∃ C > 0, ∀ {V : Flow}, Model V K → Bd n V K →
    ∀ {f : F} {r : ℝ}, (∀ y, CAt (j+1) f y) →
      (∀ y ∈ cube (4+3), y ∈ tsupport f → y ∈ region) →
      Bd j f r → Bd j (adv V f) r →
      Bd (j + 0.03) (avg f) (C*r) := by
  induction j with
  | zero =>
    obtain ⟨C, cp, h⟩ := gain_base kp
    simp only [Nat.cast_zero, zero_add]
    exact ⟨C, cp, fun hv _ _ _ hf hs => h hv
      (contDiff_iff_contDiffAt.mpr hf)
      (fun _ hy hp => hs _ hy (subset_closure hp))⟩
  | succ j ih =>
    obtain ⟨C, cp, ih⟩ := ih (by omega)
    have hi : (20 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨B, bp, p⟩ := product (n-1) j K (by linarith only [hi]) (by positivity)
      (by rw [le_sub_iff_add_le]; exact_mod_cast hj) kp
    refine ⟨√(4+1)*C*(1+B), by positivity, ?_⟩
    push_cast
    intro V hv bv f r hf hs bf ba
    have rp := bf.nonneg
    have rr : r ≤ (1+B)*r := le_mul_of_one_le_left rp (le_add_of_nonneg_right bp)
    have av := ih hv bv (fun y => (hf y).lower (by simp)) hs
      ((bf.lower (by simp)).mono rr) ((ba.lower (by simp)).mono rr)
    have c₂ : ContDiff ℝ 2 f := contDiff_iff_contDiffAt.mpr fun y =>
      (hf y).lower (by rw [add_assoc]; exact le_add_self)
    have c := c₂.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
    have fd i : Bd j (pd i f) r := by simpa using bf.pd_of_c1 c i
    have d (i : I) : Bd (j + 0.03) (avg (pd i f)) (C*((1+B)*r)) := by
      refine ih hv bv (fun y => (hf y).pd _ le_rfl)
        (fun y hy h => hs y hy (tsupport_pds_subset [i] f h)) ((fd i).mono rr) ?_
      rw [pd_adv hv.smooth c₂, add_mul, one_mul]
      refine Bd.sub ?_ (p (bv.pd_of_c1 hv.smooth i) fd)
      simpa using ba.pd_of_c1 (adv_c hv.smooth c₂) i
    rw [add_right_comm (j : ℝ)]
    have dpb := bd_of_dp_uniform av.fcr fun i => by
      rw [← fcr_pd_avg c bf.has.per i]
      exact (d _).fcr
    simpa only [Nat.cast_ofNat, mul_assoc] using dpb.torus_real av.has.per av.has.cont

/-! ### Localization

Octave fields live on the torus via `loc` (dilate, cut off and periodize);
we choose the following windows:

* `mask`, for f. In the shell over supp lamp the large cutoff χBig = 1,
  so this depends there on x alone. Averaging and reconstructing with
  window `back` thus gives exactly the original moment, by a square partition.
* `weightV`, for the advecting velocity. This ensures compatibility
  with the geometric velocity in the base directions (see `horiz`).
* `weightF`, for the advection of f: by Leibniz and the choice of
  localization, the only error is a derivative landing on mask (`advLoc`).

Only fixed region and windows occur, independent of the number k of octaves.
-/
open DSS hiding Per Has Bd hnorm

def lamp (x : A) := χ ((2 : ℝ) • x)
def mask (y : Y) := χBig y * lamp y.fst
def weightV (y : Y) := len y * χBig y
def weightF (y : Y) := weightV y * (mask y / len y)
def back (x : A) := lamp x * ((cvol 3)⁻¹ * (len x)⁻¹ ^ 3)

lemma closed_ring : IsClosed ringSet := isClosed_Icc.preimage continuous_len

lemma lamp_ring : tsupport lamp ⊆ ringSet := by
  refine closure_minimal (fun x hx => ?_) closed_ring
  obtain ⟨a, b⟩ := tsupport_χ (a := (2 : ℝ) • x) (subset_closure hx)
  rw [len_smul] at a b
  norm_num at a b
  constructor <;> linarith

lemma ring_ne {x : A} (h : x ∈ ringSet) : x ≠ 0 :=
  len_pos.mp (lt_of_lt_of_le (by norm_num) h.1)

lemma wLamp : Window lamp :=
  ⟨window_χ.smooth.comp (show ContDiff ℝ ∞ (fun x : X 4 => (2 : ℝ) • x) by fun_prop), fun x hx =>
    ⟨((norm_le_len x).trans (lamp_ring hx).2).trans_lt (by linarith [Real.two_le_pi]),
      ring_ne (lamp_ring hx)⟩⟩

lemma wMask : Window mask :=
  window_χBig.mul_right fun _ _ => (wLamp.smooth.comp X.contDiff_fst).contDiffAt

lemma wV : Window weightV := window_χBig.len_mul

lemma wF : Window weightF :=
  wV.mul_right fun _ _ => wMask.div_len.smooth.contDiffAt

lemma wBack : Window back :=
  wLamp.mul_right fun _ h =>
    contDiffAt_const.mul (((contDiffAt_len h).inv (len_ne_zero.mpr h)).pow 3)

lemma closed_region : IsClosed region := by
  have a : Continuous (fun y : Y => len y.fst) := continuous_len.comp X.continuous_fst
  have b : Continuous (fun y : Y => len y.snd) := continuous_len.comp X.continuous_snd
  exact ((isClosed_le a b).inter (isClosed_le b (continuous_const.mul a))).inter
    (closed_ring.preimage X.continuous_fst)

lemma region_big {y : Y} (h : y ∈ region) : χBig y = 1 := by
  apply (χBig_one _).self_of_nhds
  obtain ⟨⟨a, b⟩, c, d⟩ := h
  have hsq : len y ^2 = len y.fst ^2 + len y.snd ^2 := by
    simp only [len_sq_dot]
    exact Fin.sum_univ_add _
  have nn := len_nonneg y.fst
  constructor
  · apply le_of_sq_le_sq _ (len_nonneg y)
    linarith only [hsq, pow_le_pow_left₀ nn a 2, pow_le_pow_left₀ (by positivity) c 2]
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [hsq, pow_le_pow_left₀ (len_nonneg _) b 2, pow_le_pow_left₀ nn d 2]

lemma region_cube {y : Y} (h : y ∈ region) : y ∈ cube (4+3) :=
  window_χBig.in_cube (subset_closure (show χBig y ≠ 0 from by rw [region_big h]; norm_num))

lemma shell_scale {a : ℝ} (ha : 0 < a) (y : Y) : a • y ∈ shell ↔ y ∈ shell := by
  simp only [shell, mem_ofPred, mem_Icc, X.fst_smul, X.snd_smul, len_smul, abs_of_pos ha,
    mul_left_comm (2 : ℝ) a, mul_le_mul_iff_right₀ ha]

lemma suppMask (hs : Function.support f ⊆ shell) (i : ℤ) (y : Y) (hy : y ∈ cube (4+3))
    (hm : y ∈ tsupport (loc mask i f)) : y ∈ region := by
  have sub : region ⊆ cube (4+3) := fun _ => region_cube
  have hc := (isBounded_cube _).isCompact_closure.of_isClosed_subset closed_region
    (sub.trans subset_closure)
  rw [← orbit_inter_cube sub]
  refine ⟨closure_minimal ?_ (isClosed_orbit hc) hm, hy⟩
  refine (support_roll _).trans (orbit_mono ?_)
  intro z hz
  change mask z * f _ ≠ 0 at hz
  exact ⟨(shell_scale (by positivity : 0 < (2 : ℝ)^i) z).mp (hs (right_ne_zero_of_mul hz)),
    lamp_ring (subset_closure (right_ne_zero_of_mul (left_ne_zero_of_mul hz)))⟩

lemma rayScale (x : A) (g : Mat (3+1)) (w : W) {a : ℝ} (ha : 0 < a) :
    ray (a • x) g (a • w) = a • ray x g w := by
  rw [ray_smul _ ha]
  unfold ray
  rw [len_smul, abs_of_pos ha, mul_div_assoc, mul_smul]

lemma horiz {g : Met} (hv : Horizontal g V) (x : A) (w : W) (h : X.append x w ∈ region)
    (i : ℤ) :
    (loc weightV i V (X.append x w)).fst = ray x (g ((2 : ℝ)^i • x)) w := by
  set y := X.append x w
  have hx : y.fst = x := X.fst_append ..
  have hw : y.snd = w := X.snd_append ..
  have hy : y ≠ 0 := fun e => ring_ne h.2 (by rw [e, X.fst_zero])
  rw [wV.loc_apply _ _ (region_cube h), weightV, region_big h, mul_one, patch, X.fst_smul]
  set a := (2 : ℝ)^i
  have ap : 0 < a := by positivity
  apply smul_right_injective _ ap.ne'
  dsimp only
  rw [← rayScale _ _ _ ap, smul_smul]
  have b : len (a • y) • (V (a • y)).fst =
      ray (a • y).fst (g (a • y).fst) (a • y).snd :=
    hv _ ((shell_scale ap y).mpr h.1) (smul_ne_zero ap.ne' hy)
  rwa [len_smul, abs_of_pos ap, X.fst_smul, hx, X.snd_smul, hw] at b

lemma advLoc (hf : COn 1 f {0}ᶜ) (i : ℤ) (V : Flow) :
    adv (loc weightV i V) (loc mask i f) =
      loc weightF i (transport V f) +
      fun y => ∑ m, loc weightV i V y m * loc (pd m mask) i f y := by
  funext y₀
  unfold adv
  rw [Pi.add_apply]
  revert y₀
  apply Per.of_cube
  · intro y k
    simp_rw [per_loc _ _ _ y k, (per_loc mask i f).pd _ y k]
  intro y hy
  rw [wV.loc_apply i V hy, wF.loc_apply i _ hy]
  simp only [patch, weightF, transport, Pi.smul_apply, smul_eq_mul]
  rw [← adv_eq]
  simp only [adv, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [wMask.pd_loc hf, Pi.add_apply, wMask.div_len.loc_apply i _ hy]
  simp only [patch, rpd, smul_eq_mul]
  ring

lemma term_back (hs : Function.support f ⊆ shell) (i : ℤ) (x : A) :
    back x * avg (loc mask i f) x = (lamp x)^2 * patch i (moment f) x := by
  unfold back avg
  by_cases h : lamp x = 0
  · simp [h]
  have hx := lamp_ring (subset_closure h)
  have hc := wLamp.in_cube (subset_closure h)
  set a := (2 : ℝ)^i
  have ap : 0 < a := by positivity
  let p (w : W) := f (X.append (a • x) w)
  have he w : patch i f (X.append x w) = p (a • w) := by rw [patch, ← X.append_smul]
  have hr w (hn : p (a • w) ≠ 0) : X.append x w ∈ region := by
    rw [← he] at hn
    exact ⟨(shell_scale ap _).mp (hs hn), by rwa [X.fst_append]⟩
  have eq : EqOn (fun w => loc mask i f (X.append x w)) (fun w => lamp x * p (a • w)) (cube 3) := by
    intro w hw
    dsimp only
    rw [wMask.loc_apply _ _ ((append_cube ..).mpr ⟨hc, hw⟩), smul_eq_mul, he]
    by_cases hn : p (a • w) = 0
    · simp [hn]
    rw [mask, region_big (hr w hn), X.fst_append, one_mul]
  have van w (hw : w ∉ cube 3) : lamp x * p (a • w) = 0 :=
    mul_eq_zero_of_right _ (not_ne_iff.mp fun hn =>
      hw ((append_cube ..).mp (region_cube (hr w hn))).2)
  rw [integral_scale (q := fun w => lamp x * p w) ap eq van, integral_const_mul]
  change _ = lamp x ^2 * ((len (a • x))⁻¹^3 * ∫ w, p w)
  rw [len_smul, abs_of_pos ap]
  have := cvol_pos 3
  field_simp

lemma zero_moment (f : F) : moment f 0 = 0 := by simp [moment]

lemma recover (hs : Function.support f ⊆ shell) :
    moment f = glue back (fun i => avg (loc mask i f)) := by
  funext x
  simp only [glue, patch, smul_eq_mul]
  have e (i : ℤ) : patch i (moment f) ((2 : ℝ)^(-i) • x) = moment f x := by
    rw [patch, smul_smul, zpow_neg, mul_inv_cancel₀ (by positivity), one_smul]
  have p (i : ℤ) : lamp ((2 : ℝ)^(-i) • x) = patch (Equiv.neg ℤ i) χ ((2 : ℝ) • x) := by
    rw [lamp, smul_comm]
    rfl
  simp_rw [term_back hs, e, p]
  rw [tsum_mul_right]
  by_cases hx : x = 0
  · simp [hx, zero_moment]
  rw [(Equiv.neg ℤ).tsum_eq (fun i => patch i χ ((2 : ℝ) • x)^2),
    sum_patch_χ_sq (smul_ne_zero (by norm_num) hx), one_mul]

/-! ### Assembly

Bound octavewise by the torus gain. Then sum in ℓ² across octaves
to obtain the DSS gain `period_gain`; errors are paid by `error_bound`,
a sum of products of octave fields for f and V. Throughout, the geometry
and V have ℓ∞ control. Finally apply hyper-wise.
-/

lemma deriv_bound (hv : CBd 1 V r) (y) : ‖fderiv ℝ V y‖ ≤ 7*r := by
  refine (norm_fderiv_le_of_pd (r := r) (fun i => hv.bound [i] le_rfl y)).trans ?_
  norm_num

lemma model_bound (G : ℝ) (hn : 20 ≤ n) (K : ℝ) :
    ∃ L > 0, ∀ {k : ℕ} {g : Met}, Base k (n+1) g G →
      ∀ {V : Flow}, Horizontal g V → Ub n V K →
      ∀ i : ℤ, Model (loc weightV i V) L ∧ Bd n (loc weightV i V) L := by
  obtain ⟨B, bp, bv⟩ := wV.loc_ub Y n
  let D := embedCost (4+3) 1 n * (B*K)
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop G, eventually_ge_atTop (B*K),
    eventually_ge_atTop D, eventually_ge_atTop (7*D)] with L oL gL bL dL dL'
  refine ⟨zero_lt_one.trans_le oL, ?_⟩
  intro k g hg V hv bv' i
  have b := bv bv' i
  have hi : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have c := b.embed (k := 1) (by push_cast; linarith only [hi])
  refine ⟨⟨oL, b.has.per, by simpa using c.reg, fun y => (c.bound [] (by simp) y).trans dL,
    fun y => (deriv_bound c y).trans dL', ?_⟩, b.mono bL⟩
  intro x hx
  have ne : (2 : ℝ)^i • x ≠ 0 := smul_ne_zero (by positivity) (ring_ne hx)
  exact ⟨_, hg.temp _ ne, (hg.bound _ ne).trans gL, fun w hw => horiz hv x w hw i⟩

lemma error_bound (hn : 20 ≤ n) (hj : j ≤ n) (kp : 0 < K) :
    ∃ E ≥ 0, ∀ {k : ℕ} {V : Flow}, (∀ i, Bd n (loc weightV i V) K) →
      ∀ {f : F} {r : ℝ}, DSS.Bd k j f r →
      ∃ e : ℤ → ℝ, periodNorm k e ≤ E*r ∧
        ∀ i, Bd j (fun y => ∑ m, loc weightV i V y m * loc (pd m mask) i f y) (e i) := by
  have hi : (20 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨P, pp, p⟩ := product n j K (by linarith only [hi])
    (by positivity) (by exact_mod_cast hj) kp
  choose D dp bd using fun m => (wMask.pd_field m).stripNorm_bound ℝ j
  refine ⟨P*(∑ m, D m), mul_nonneg pp (Finset.sum_nonneg fun m _ => (dp m).le), ?_⟩
  intro k V hv f r hf
  let s m i := stripNorm (pd m mask) i j f
  refine ⟨fun i => P * ∑ m, s m i, ?_, fun i => p (hv i) fun m =>
    (hf.has.loc (wMask.pd_field m) i).bd.mono (Finset.single_le_sum (f := (s · i))
      (fun _ _ => stripNorm_nonneg ..) (Finset.mem_univ m))⟩
  rw [periodNorm_mul, abs_of_nonneg pp, mul_assoc, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left ((periodNorm_sum_le ..).trans
    (Finset.sum_le_sum fun m _ => bd m hf)) pp

lemma period_gain (G : ℝ) (hn : 20 ≤ n) (hj : j ≤ n) (K : ℝ) :
    ∃ C > 0, ∀ {k : ℕ} {g : Met}, Base k (n+1) g G →
      ∀ {V : Flow}, Horizontal g V → Ub n V K →
      ∀ {f : F} {r : ℝ}, COn (j+1) f {0}ᶜ → Function.support f ⊆ shell →
        DSS.Bd k j f r → DSS.Bd k j (transport V f) r →
        DSS.Bd k (j+0.03) (moment f) (C*r) := by
  obtain ⟨L, lp, model⟩ := model_bound G hn K
  obtain ⟨E, ep, err⟩ := error_bound hn hj lp
  obtain ⟨C, cp, gain⟩ := gain lp hn hj
  obtain ⟨D, dp, gl⟩ := wBack.bd_glue ℝ (j+0.03)
  obtain ⟨B, bp, b⟩ := wMask.stripNorm_bound ℝ j
  obtain ⟨T, tp, t⟩ := wF.stripNorm_bound ℝ j
  refine ⟨D*(C*(B+(T+E))), by positivity, ?_⟩
  intro k g hg V hv bv f r hf hs bf bt
  obtain ⟨e, be, herr⟩ := err (fun i => (model hg hv bv i).2) bf
  let x i := stripNorm mask i j f
  let y i := stripNorm weightF i j (transport V f)
  have bd i : Bd (j+0.03) (avg (loc mask i f)) (C*(x i + (y i + e i))) := by
    obtain ⟨m₁, m₂⟩ := model hg hv bv i
    have ba : Bd j (adv (loc weightV i V) (loc mask i f)) (y i + e i) := by
      rw [advLoc (hf.lower (by simp)) i V]
      exact (bt.has.loc wF i).bd.add (herr i)
    exact gain m₁ m₂ (fun _ => (wMask.contDiff_loc hf i).contDiffAt) (suppMask hs i)
      ((bf.has.loc wMask i).bd.mono (le_add_of_nonneg_right ba.nonneg))
      (ba.mono (le_add_of_nonneg_left (stripNorm_nonneg ..)))
  rw [recover hs]
  apply (gl (fun i => congrArg avg (bf.has.per.loc_periodic mask i))
    (fun i => (bd i).has)).mono
  rw [mul_assoc D]
  apply mul_le_mul_of_nonneg_left _ dp.le
  refine (periodNorm_mono k (fun _ => Torus.hnorm_nonneg ..) (fun i => (bd i).le)).trans ?_
  rw [periodNorm_mul, abs_of_pos cp, mul_assoc C, add_mul, add_mul]
  exact mul_le_mul_of_nonneg_left ((periodNorm_add_le ..).trans (add_le_add (b bf)
    ((periodNorm_add_le ..).trans (add_le_add (t bt) be)))) cp.le

-- end internal

/-- V C1 averaging in direction, with a nonsharp exponent. -/
public theorem estimate {n : ℕ} (hn : 20 ≤ n)
    {k : ℋ ℕ} {g : ℋ Met} (hg : Based k (n+1) g)
    {v : ℋ (X 7 → X 7)} (hv : Gear.Bounded k n v)
    (hv' : Ev (Horizontal g v))
    {j : ℕ} (hj : j ≤ n)
    {f : ℋ (X 7 → ℝ)} (hf : Ev (Gear.C (j+1) f)) (hs : Ev (Function.support f ⊆ shell))
    {d : ℋ ℝ} (hfd : Gear.O k j f d) (ht : Gear.O k j (transport v f) d) :
    Gear.O k (j + 0.03) (moment f) d := /-impl-/ by
  obtain ⟨G, hg⟩ := hg
  obtain ⟨K, _, bv⟩ := hv
  obtain ⟨B, bp, bf⟩ := hfd
  obtain ⟨T, tp, bt⟩ := ht
  obtain ⟨C, cp, gain⟩ := period_gain G hn hj K
  refine ⟨C*(B+T), by positivity, ?_⟩
  evt [hg, bv, hv', hf, hs, bf, bt]
  have fbd : DSS.Bd k j f (B*d) := ⟨bf.1.2, bf.2⟩
  have tbd : DSS.Bd k j (transport v f) (T*d) := ⟨bt.1.2, bt.2⟩
  have vbd : Ub n v K := by simpa using (show Ub n v (K*1) from bv.2.2)
  obtain ⟨u, h⟩ := gain hg hv' vbd hf.2 hs
    (fbd.mono (le_add_of_nonneg_right tbd.nonneg))
    (tbd.mono (le_add_of_nonneg_left fbd.nonneg))
  rw [mul_assoc, add_mul]
  exact ⟨⟨zero_moment _, u⟩, h⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Velocity
