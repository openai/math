module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Plane.Scalar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd

/-!
# Cutoff stationarity for wave packet integrals

Plane waves above a threshold pair to zero exactly. Use directional
Fourier support to handle products: we can test regularity only
along directions on which the second factor stays fixed.

This completes `PlaneTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

noncomputable section
section
namespace Plane.Scalar

open ZoomCalc
open scoped ComplexConjugate FastAdd

variable [Zoom] [ElemTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]
  [RenderIntegrationTheory] [Bessel.Theory] [FourierTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {p q d : ℝ}

-- Proving a single contract; its inputs are available throughout.

set_option linter.unusedSectionVars false

private theorem swap_zero {μ : MeasureZ K} [μ.Finite] {g : A → B}
    (hg : BoundSupportZ g) {w : A → K → B}
    (hl : LiftsOn (fun z => w z.1 z.2) (volumeZ.set ×ˢ μ.set))
    (hs : ∀ a b, g a = 0 → w a b = 0)
    (h : ∀ b ∈ μ.set, (∫ᶻ a, w a b) = 0) :
    (∫ᶻ a, ∫ᶻ b, w a b ∂μ) = 0 := by
  rw [integralZ_swap hl]
  · exact (integralZ_congr h).trans (integralZ_zero _)
  obtain ⟨s, hc, _, hn⟩ := hg.hasCompactSupport
  rw [volumeZ_set]
  exact ⟨s ×ˢ μ.set, hc.prod μ.compact_set, fun _ hx => ⟨trivial, hx.2⟩,
    fun _ hx he => ⟨hn _ trivial (fun hz => he (hs _ _ hz)), hx.2⟩⟩

/-! ## The directional criterion -/

private theorem dual (l : A →ₗ[K] K) : ∃ ξ, ∀ a : A, pairZ ξ a = l a := by
  let := Fintype.ofFinite (Cart.Index A)
  refine ⟨Cart.coord.symm (fun i => l (Cart.unit i)), fun a => ?_⟩
  rw [pairZ_eq, LinearEquiv.apply_symm_apply]
  refine Eq.trans ?_ (congrArg l (Cart.sum_coord a))
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

private theorem phase_zero {g : A → KC} (hg : BoundSupportZ g) (hl : Lifts g)
    (l : A →ₗ[K] K) (v : A) (hv : ¬ Price 0 (l v))
    (ha : ∀ a, Arc (fun u => g (a + u • v))) :
    (∫ᶻ a, KC.phase (l a) * g a) = 0 := by
  obtain ⟨ξ, he⟩ := dual l
  have h : fourierZ g (-ξ) = 0 := by
    by_contra hn
    have h := (arc_line_iff_fourierZ hl hg).mp ha (-ξ) hn
    rw [pairZ_neg_left, he] at h
    exact hv (by simpa only [neg_neg] using h.neg)
  rw [fourierZ_apply, smul_eq_zero] at h
  simpa only [pairZ_neg_left, neg_neg, he, smul_eq_mul] using
    h.resolve_left (fourierScale_pos A).ne'

variable {t : K}

/-- There are regular directions covering a disk. -/
private def Regular (c : K) (x : A →ₗ[K] KC) (g : A → B) : Prop :=
  ∀ z : KC, Price 0 z → ∃ v, x v = c • z ∧ ∀ a, Arc (fun u => g (a + u • v))

private theorem J_zero_KC {g : A → KC} (hg : BoundSupportZ g) (hl : Lifts g)
    {c : K} (x : A →ₗ[K] KC) (hr : Regular c x g) (ht : ¬ Price 0 (t*c)) :
    (∫ᶻ a, J (t * (x a).abs) • g a) = 0 := by
  let w (a) (φ) := KC.phase (t * (conj (KC.phase φ) * x a).re) * g a
  have e (a) : J (t * (x a).abs) • g a = integralZ circleZ (w a) := by
    rw [KC.smul_def, J_eq_exp]
    exact map_integralZ _ _ (LinearMap.mulRight K (g a))
  simp_rw [e]
  refine swap_zero hg ?_ (fun a b h => by rw [h, mul_zero]) ?_
  · exact .mul (.phase (.mul (.const _) (.re (.mul (.conj (.phase (.snd .id)))
        (.linear (.fst .id) x)))))
      (.post (.fst .id) hl)
  intro φ _
  let l : A →ₗ[K] K :=
    { toFun a := t * (conj (KC.phase φ) * x a).re
      map_add' := fun a b => by rw [map_add, mul_add, KC.add_re, mul_add]
      map_smul' := fun r a => by rw [map_smul, mul_smul_comm, KC.smul_re, mul_left_comm]; rfl }
  obtain ⟨v, hv, ha⟩ := hr _ (.phase φ)
  refine phase_zero hg hl l v ?_ ha
  change ¬ Price 0 (t * (conj (KC.phase φ) * x v).re)
  rw [hv, mul_smul_comm, KC.smul_re, KC.conj_phase, ← KC.phase_add, neg_add_cancel,
    KC.phase_zero, KC.one_re, mul_one]
  exact ht

variable {g : A → B}

/-- Vanishing of the paired J wave by regularity only in some directions. -/
private theorem J_vanish (hg : BoundSupportZ g) (hl : Lifts g)
    {c : K} (x : A →ₗ[K] KC) (hr : Regular c x g) (ht : ¬ Price 0 (t*c)) :
    (∫ᶻ a, J (t * (x a).abs) • g a) = 0 := by
  suffices h : ∀ l : B →ₗ[K] KC, l (∫ᶻ a, J (t * (x a).abs) • g a) = 0 by
    apply Cart.coord.injective
    rw [map_zero]
    funext i
    exact (algebraMap K KC).injective ((h ((Algebra.linearMap K KC).comp
      ((LinearMap.proj i).comp Cart.coord.toLinearMap))).trans (map_zero _).symm)
  intro l
  rw [map_integralZ]
  simp only [map_smul]
  refine J_zero_KC ?_ (hl.linear l) x ?_ ht
  · obtain ⟨_, hp⟩ := hg
    exact ⟨_, fun a ha => hp a (fun h => ha (by dsimp only; rw [h, map_zero]))⟩
  · intro z hz
    obtain ⟨v, hv, ha⟩ := hr z hz
    exact ⟨v, hv, fun a => (ha a).linear l⟩

/-! ## Cutoff stationarity -/

variable {T U : K} {x y : A → KC}

-- A large frequency is detected at the threshold.

private theorem large_freq (ht : ¬ Price (-q-d) t) :
    ¬ Price 0 (t * mon (q+d)) := by
  intro h; apply ht
  have hb := h.div (ExactPrice.mon (q+d)).low
  simpa only [mul_div_cancel_right₀ _ (mon_pos _).ne', zero_add, neg_add, sub_eq_add_neg]
    using hb

private theorem disk_price {z : KC} (hz : Price 0 z) (r : ℝ) :
    Price r (mon r • z) := by
  simpa only [add_zero] using (Price.mon r).smul hz

private theorem one_wave (hg : PhaseBand p q g) (hx : Fills d x)
    (ht : ¬ Price (-q-d) t) (c : K) :
    (∫ᶻ a, (J (t * (x a).abs) / c) • g a) = 0 := by
  have hr : Regular (mon (q+d)) (hx.linear.mk' x) g := by
    intro z hz
    obtain ⟨v, hv, he⟩ := hx.exists_preimage (disk_price hz (q+d))
    rw [add_sub_cancel_right] at hv
    exact ⟨v, he, fun a => (hg.hol a).line hv⟩
  have h : (∫ᶻ a, J (t * (x a).abs) • g a) = 0 :=
    J_vanish hg.boundSupportZ hg.lifts (hx.linear.mk' x) hr (large_freq ht)
  simp only [div_eq_inv_mul, mul_smul, integralZ_smul, h, smul_zero]

/-- Vanishing with a factor depending only on the other variable. -/
private theorem two_wave (hg : PhaseBand p q g) (x y : A →ₗ[K] KC)
    (hx : ∀ z, Price (q+d) z → ∃ v, Price q v ∧ x v = z ∧ y v = 0)
    (ht : ¬ Price (-q-d) t) {b : KC → K} (hb : Lifts b) :
    (∫ᶻ a, J (t * (x a).abs) • b (y a) • g a) = 0 := by
  let f a := b (y a) • g a
  have hl : Lifts f := ((LiftsOn.id.linear y).post hb).smul hg.lifts
  have hs : BoundSupportZ f :=
    ⟨_, fun a ha => hg.support a (fun h => ha (by unfold f; rw [h, smul_zero]))⟩
  refine J_vanish hs hl x ?_ (large_freq ht)
  intro z hz
  obtain ⟨v, hv, he, hy⟩ := hx _ (disk_price hz (q+d))
  refine ⟨v, he, fun a => ?_⟩
  simp only [f, map_add, map_smul, hy, smul_zero, add_zero]
  exact (Arc.const _).smul ((hg.hol a).line hv)

private theorem f_wave (hg : PhaseBand p q g)
    (x y : A →ₗ[K] KC) (hx : Fills d (fun a => (x a, y a)))
    (ht : ¬ Price (-q-d) t) :
    (∫ᶻ a, fWave (x a).abs (y a).abs t • g a) = 0 := by
  have hb : Lifts (fun z : KC => hWave z.abs t) :=
    ((LiftsOn.id.norm).pair (.const t)).post lifts_hWave
  simp only [fWave_eq, add_smul, mul_smul, integralZ_add, integralZ_smul]
  have lift (z w : KC) (hz : Price (q+d) z) (hw : Price (q+d) w) :
      ∃ v, Price q v ∧ x v = z ∧ y v = w := by
    obtain ⟨v, hv, he⟩ := hx.exists_preimage (hz.pair hw)
    rw [add_sub_cancel_right] at hv
    exact ⟨v, hv, congrArg Prod.fst he, congrArg Prod.snd he⟩
  rw [two_wave hg x y (fun z hz => lift z _ hz .zero) ht hb,
    two_wave hg y x ?_ ht hb, smul_zero, add_zero]
  exact fun z hz => let ⟨v, hv, hx', hy⟩ := lift _ z .zero hz; ⟨v, hv, hy, hx'⟩

private theorem stable (hg : PhaseBand p q g)
    (hT : 0 < T) (hU : 0 < U) (hn : ¬ Price (-q-d) T) (hm : ¬ Price (-q-d) U)
    {m n : A → K} {w : A → K → K}
    (hd : ∀ a, m a - n a = integralZ (boxZ T U) (w a))
    (hl : LiftsOn (fun z => w z.1 z.2) (volumeZ.set ×ˢ (boxZ T U).set))
    (hz : ∀ s, ¬ Price (-q-d) s → (∫ᶻ a, w a s • g a) = 0) :
    (∫ᶻ a, m a • g a) = ∫ᶻ a, n a • g a := by
  rw [← sub_eq_zero, ← integralZ_sub]
  simp only [← sub_smul, hd, ← integralZ_smul_const]
  refine swap_zero hg.boundSupportZ (hl.smul ((LiftsOn.fst .id).post hg.lifts))
    (fun _ _ he => by rw [he, smul_zero]) ?_
  rw [boxZ_set_k]
  intro s hs
  refine hz s (fun he => ?_)
  rcases Set.mem_uIcc.mp hs with h|h
  · exact hn (he.of_le hT.le h.1)
  · exact hm (he.of_le hU.le h.1)

private theorem freq_ne (hT : 0 < T) (hU : 0 < U) (ht : t ∈ (boxZ T U).set) :
    t ≠ 0 := by
  rw [boxZ_set_k] at ht
  exact ((lt_min hT hU).trans_le ht.1).ne'

theorem log_stable (hg : PhaseBand p q g) (hx : Fills d x)
    (hT : 0 < T) (hU : 0 < U) (hn : ¬ Price (-q-d) T) (hm : ¬ Price (-q-d) U) :
    (∫ᶻ a, logCut T (x a).abs • g a) = ∫ᶻ a, logCut U (x a).abs • g a :=
  stable hg hT hU hn hm (w := fun a t => J (t * (x a).abs) / t)
    (fun _ => logCut_diff hT hU _)
    (.div (.post (.mul (.snd .id) (.norm (.linear (.fst .id) (hx.linear.mk' x)))) lifts_J)
      (.snd .id) (fun _ h => freq_ne hT hU h.2))
    (fun _ ht => one_wave hg hx ht _)

private theorem sharp_stable (hg : PhaseBand p q g) (hx : Fills d x)
    (hT : 0 < T) (hU : 0 < U) (hn : ¬ Price (-q-d) T) (hm : ¬ Price (-q-d) U) :
    (∫ᶻ a, hSharp U (x a).abs • g a) = ∫ᶻ a, hSharp T (x a).abs • g a :=
  stable hg hT hU hn hm (w := fun a t => J (t * (x a).abs) / t^3)
    (fun _ => hSharp_diff hT hU _)
    (.div (.post (.mul (.snd .id) (.norm (.linear (.fst .id) (hx.linear.mk' x)))) lifts_J)
      (.pow (.snd .id) 3) (fun _ h => pow_ne_zero _ (freq_ne hT hU h.2)))
    (fun _ ht => one_wave hg hx ht _)

private theorem lifts_triple {k : K → K → K → K}
    (hk : Lifts (fun z : K × K × K => k z.1 z.2.1 z.2.2))
    {s : Set (A × K)} {a b c : A × K → K}
    (ha : LiftsOn a s) (hb : LiftsOn b s) (hc : LiftsOn c s) :
    LiftsOn (fun z => k (a z) (b z) (c z)) s :=
  (ha.pair (hb.pair hc)).post hk

theorem f_stable (hg : PhaseBand p q g) (hx : Fills d (fun a => (x a, y a)))
    (hT : 0 < T) (hU : 0 < U) (hn : ¬ Price (-q-d) T) (hm : ¬ Price (-q-d) U) :
    (∫ᶻ a, fCut T (x a).abs (y a).abs • g a) = ∫ᶻ a, fCut U (x a).abs (y a).abs • g a :=
  let X := (LinearMap.fst ..).comp (hx.linear.mk' _)
  let Y := (LinearMap.snd ..).comp (hx.linear.mk' _)
  stable hg hU hT hm hn (w := fun a => fWave (x a).abs (y a).abs)
    (fun a => wave_diff (lifts_fWave' (x a).abs (y a).abs) U T)
    (lifts_triple (k := fWave) lifts_fWave
      (.norm (.linear (.fst .id) X))
      (.norm (.linear (.fst .id) Y)) (.snd .id))
    (fun _ ht => f_wave hg X Y hx ht)

/-- To identify the stationary pairing for hSharp, raise the cutoff
until the pointwise error has arbitrarily high price. -/
theorem sharp (hg : PhaseBand p q g) (hx : Fills d x)
    (hT : 0 < T) (hn : ¬ Price (-q-d) T) :
    (∫ᶻ a, hSharp T (x a).abs • g a) = ∫ᶻ a, h (x a).abs • g a := by
  obtain ⟨s, hs, _, hsupp⟩ := hg.boundSupportZ.hasCompactSupport
  obtain ⟨b, hb⟩ := hs.exists_price_image (hg.lifts.restrict s)
  have bg (a) : Price b (g a) := by
    rcases eq_or_ne (g a) 0 with h|h
    · rw [h]; exact .zero
    · exact hb a (hsupp a trivial h)
  apply eq_of_price
  intro r
  let m := (Nat.card (Cart.Index A) : ℝ) * -p
  obtain ⟨j, hj⟩ := exists_lt (min (-q-d) ((m+b-r)/2))
  let U := mon j
  have hU : 0 < U := mon_pos _
  have he : ExactPrice j U := .mon _
  have err (t : K) : Price (-2*j) (hSharp U t - h t) := by
    rw [hSharp, sub_right_comm]
    refine (price_hCut_error hU he.low t).sub ?_
    have h2 : Low 0 (2 : K) := ExactPrice.one.low.of_abs_le (by norm_num)
    have hu : Low (2*j) (U^2) := by rw [two_mul, sq]; exact he.low.mul he.low
    simpa only [zero_add, zero_sub, neg_mul] using Price.one.div (h2.mul hu)
  have hm : ¬ Price (-q-d) U :=
    mt he.price_iff.mp (lt_min_iff.mp hj).1.not_ge
  have lx : Lifts (fun a => (x a).abs) := (LiftsOn.id.linear (hx.linear.mk' x)).norm
  have lu := liftsOn_hCut.comp ((LiftsOn.const U).pair lx) (fun _ _ => hU)
  have ls : Lifts (fun a => hSharp U (x a).abs) := lu.sub (.const _)
  rw [← sharp_stable hg hx hT hU hn hm, ← integralZ_sub]
  simp only [← sub_smul]
  refine (price_volumeZ ((ls.sub (lx.post lifts_h)).smul hg.lifts)
    (fun a => (err _).smul (bg a))
    (fun a ha => hg.support a (fun h => ha (by rw [h, smul_zero])))).mono ?_
  change r ≤ -2*j + b + m
  linarith only [(lt_min_iff.mp hj).2]

end Plane.Scalar
end

section
open ZoomCalc Plane

public theorem makePlaneTheory [ElemTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]
    [RenderIntegrationTheory] [Bessel.Theory] [FourierTheory] :
    PlaneTheory where
  J_zero := Scalar.J_zero
  abs_J := Scalar.abs_J
  taylor_J := Scalar.taylor_J
  J_eq_exp := Scalar.J_eq_exp
  iterZ_two_J := Scalar.iterZ_two_J
  lifts_J := Scalar.lifts_J
  lifts_lWave := Scalar.lifts_lWave
  lifts_hWave := Scalar.lifts_hWave
  lifts_fWave := Scalar.lifts_fWave
  lifts_h := Scalar.lifts_h
  liftsOn_lCut := Scalar.liftsOn_lCut
  liftsOn_hCut := Scalar.liftsOn_hCut
  lifts_fCut := Scalar.lifts_fCut
  reads_fCut := Scalar.reads_fCut
  lCut_mul := Scalar.lCut_mul
  hCut_mul := Scalar.hCut_mul
  fCut_mul := Scalar.fCut_mul
  arc_J hx hp _ hT := Scalar.arc_J hx hp hT
  arc_lCut hx hp _ hT := Scalar.arc_lCut hx hp hT
  arc_hCut hx hp _ hT := Scalar.arc_hCut hx hp hT
  arc_fCut hx hy hp hq _ hT := Scalar.arc_fCut hx hy hp hq hT
  price_lCut := Scalar.price_lCut
  price_hCut := Scalar.price_hCut
  price_hCut_sub := Scalar.price_hCut_sub
  price_fCut := Scalar.price_fCut
  price_fCut_axial := Scalar.price_fCut_axial
  price_lCut_hCut := Scalar.price_lCut_hCut
  lCut_error := Scalar.lCut_error
  hCut_error := Scalar.hCut_error
  fCut_error := Scalar.fCut_error
  logCut_diff := Scalar.logCut_diff
  logCut_stable hg hx := Scalar.log_stable hg hx
  hSharp_stable hg hx := Scalar.sharp hg hx
  fCut_stable hg hx := Scalar.f_stable hg hx

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.makePlaneTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
