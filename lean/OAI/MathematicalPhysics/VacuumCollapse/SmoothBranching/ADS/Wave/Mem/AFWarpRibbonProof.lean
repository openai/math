module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFRibbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveAngle

/-!
# Envelope calculus: proofs

For ADS, `hmem`. We prove the basic analytic properties of the
longitudinal and longitudinal-transverse envelopes of the memory
construction. This file provides `RibbonTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option linter.unusedSectionVars false -- uniform private lemma parameters

noncomputable section

open ZoomCalc Set Filter
namespace RibbonProof

section
variable [Zoom] [GenericTheory] [ArcTheory] [IntegrationTheory] [ElemTheory]

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {p q s r : ℝ}

/-! ## Closure and boundedness -/

theorem compact_price (p : ℝ) : ∃ s : Set A, CompactZ s ∧ ∀ x, Price p x → x ∈ s := by
  classical
  have : BoundSupportZ (fun x : A => if Price p x then 1 else 0) :=
    ⟨p, fun x hx => by_contra fun h => hx (ite_eq_right h)⟩
  obtain ⟨s, hs, -, hs'⟩ := this.hasCompactSupport
  exact ⟨s, hs, fun x hx => hs' x trivial (by beta_reduce; rw [ite_eq_left hx]; decide)⟩

variable {f : K → A} {u : Pattern A}

theorem ribbon_price (h : Ribbon p f) : ∃ r, Price r f := by
  obtain ⟨_, hs, h0⟩ := compact_price (A := K) 0
  obtain ⟨r, hr⟩ := hs.exists_price_image (h.lifts.mono (subset_univ _))
  refine ⟨r, fun x => ?_⟩
  rw [← h.periodic.wrapAngle_eq x]
  exact hr _ (h0 _ (price_wrapAngle _))

theorem web_price (h : Web p q s u) : ∃ r, Price r u := by
  obtain ⟨_, hs, h0⟩ := compact_price (A := K) 0
  obtain ⟨_, ht, h1⟩ := compact_price (A := Y) (-s)
  obtain ⟨r, hr⟩ := (hs.prod ht).exists_price_image (h.lifts.mono (subset_univ _))
  refine ⟨r, fun x y => ?_⟩
  by_cases hy : Price (-s) y
  · rw [← h.periodic.wrapAngle_eq x]
    exact hr (wrapAngle x, y) ⟨h0 _ (price_wrapAngle _), h1 y hy⟩
  · rw [h.eq_zero x hy]
    exact .zero

theorem ribbon_limit (h : ∀ r, ∃ g, Ribbon p g ∧ Price r (g - f)) : Ribbon p f := by
  choose g hg e using h
  refine ⟨?_, LiftsOn.limit (fun r => ⟨_, (hg r).lifts, fun x _ => e r x⟩), ?_⟩
  · intro x k hk
    apply sub_eq_zero.mp
    refine zero_of_price fun r => ?_
    let y := x + 2*K.pi*k
    have ey : Price r (g r y - f y) := e r y
    rw [(hg r).periodic x hk] at ey
    simpa only [Pi.sub_apply, sub_sub_sub_cancel_left] using ((e r).apply x).sub ey
  · intro x a ha hm
    exact arc_of_limZ (l := atTop) (.of_forall (fun r => (hg r).hol x ha hm))
      (fun t _ q => (eventually_ge_atTop q).mono (fun r hr => ((e r).mono hr) (a t)))

theorem web_limit (h : ∀ r, ∃ v, Web p q s v ∧ Price r (v - u)) : Web p q s u := by
  choose v hv e using h
  refine ⟨?_, LiftsOn.limit (fun r => ⟨_, (hv r).lifts, fun z _ => e r z.1 z.2⟩), ?_, ?_⟩
  · apply PeriodicAngle.pi
    intro y
    exact (ribbon_limit fun r => ⟨_, (hv r).ribbon y, fun x => e r x y⟩).periodic
  · intro x y a ha hm
    exact arc_of_limZ (l := atTop) (.of_forall (fun r => (hv r).hol x y ha hm))
      (fun t _ p => (eventually_ge_atTop p).mono
        (fun r hr => ((e r).mono hr) (a t).1 (a t).2))
  · intro x y hn
    by_contra hy
    exact hn <| zero_of_price fun r => by
      have d : Price r (v r x y - u x y) := e r x y
      rw [(hv r).eq_zero x hy] at d
      simpa only [neg_sub, sub_zero] using d.neg

/-! ## Coefficients of analytic families

The arc assumption is pointwise in the spatial variables; the
slice-wise price bound, though not assumed uniform in the parameter,
lets us interpolate a Taylor coefficient by finite combinations of
slices. Thus closure under limits yields closure under differentiation.
-/

theorem ribbon_coeff {F : K → K → A} (h : ∀ t ∈ delta, Ribbon p (F t))
    (ha : Arc F) (d : ℕ) :
    Ribbon p (fun x => coeffZ (fun t => F t x) d) := by
  refine ribbon_limit fun r => ?_
  obtain ⟨n, t, c, ht, -, e⟩ := arc_interp_coeffZ ha.apply
    (fun _ ht => ribbon_price (h _ ht)) one_pos r d
  refine ⟨_, Ribbon.sum (t := Finset.univ) (fun j _ => Ribbon.smul (.const (c j))
    (h _ ((ht j).high one_pos))), fun x => ?_⟩
  simpa only [neg_sub, Pi.sub_apply] using (e x).neg

theorem web_coeff {U : K → Pattern A} (h : ∀ t ∈ delta, Web p q s (U t))
    (ha : Arc U) (d : ℕ) :
    Web p q s (fun x y => coeffZ (fun t => U t x y) d) := by
  refine web_limit fun r => ?_
  obtain ⟨n, t, c, ht, -, e⟩ := arc_interp_coeffZ (fun z : K × Y => (ha.apply z.1).apply z.2)
    (fun _ ht => (web_price (h _ ht)).imp fun _ hp z => hp z.1 z.2) one_pos r d
  refine ⟨_, Web.sum (t := Finset.univ) (fun j _ =>
    (h _ ((ht j).high one_pos)).const_smul (c j)), fun x y => ?_⟩
  simpa only [neg_sub, Pi.sub_apply] using (e (x, y)).neg

theorem line_mem {t a : K} (ht : t ∈ delta) (ha : a ∈ delta) : t + a • (1:K) ∈ delta := by
  rw [smul_eq_mul, mul_one]
  exact High.add ht ha

theorem ribbon_param {F : K → K → A} {t} (h : ∀ i ∈ delta, Ribbon p (F i))
    (ha : Arc F) (ht : t ∈ delta) :
    Ribbon p (fun x => difZ (fun i => F i x) t 1) := by
  have H := ribbon_coeff (fun _ hi => h _ (line_mem ht hi)) (fun x =>
    (ha.apply x).comp (.line t 1) (fun _ hi => line_mem ht hi)) 1
  simp only [← difZ_line (x := t) (v := (1:K))]
  simpa only [coeffZ_one] using H

theorem web_param {U : K → Pattern A} {t} (h : ∀ i ∈ delta, Web p q s (U i))
    (ha : Arc U) (ht : t ∈ delta) :
    Web p q s (fun x y => difZ (fun i => U i x y) t 1) := by
  have H := web_coeff (fun _ hi => h _ (line_mem ht hi)) (fun x y =>
    ((ha.apply x).apply y).comp (.line t 1) (fun _ hi => line_mem ht hi)) 1
  simp only [← difZ_line (x := t) (v := (1:K))]
  simpa only [coeffZ_one] using H

/-! ## Spatial derivatives

Cut out small translation lines and take their first coefficient.
For transverse translations we ensure that the support condition
is also preserved.
-/

theorem coeff_unscale {X : Type} [AddCommGroup X] [Module K X] [Prices X]
    [Arcs X] [Cart X] {g : X → A} {x : X} (h : HolAt g x) (v : X) (p : ℝ) :
    (mon p)⁻¹ • coeffZ (fun t => g (x + t • mon p • v)) 1 = difZ g x v := by
  rw [coeffZ_one, difZ_line, h.difZ_dir_smul, inv_smul_smul₀ (mon_pos _).ne']

theorem speed (p) : Price p (mon p • (1:K)) := by
  rw [smul_eq_mul, mul_one]
  exact .mon _

theorem ribbon_der (h : Ribbon p f) : Ribbon p (fun x => difZ f x 1) := by
  have H := ribbon_coeff (fun t _ => h.translate (t • mon p • (1:K)))
    (fun x => (h.hol x).line (speed p)) 1
  have H' := (Ribbon.const (mon p)⁻¹).smul H
  simpa only [coeff_unscale (h.holAt _)] using H'

theorem web_der (h : Web p q s u) :
    Web p q s (fun x y => difZ (fun a => u a y) x 1) := by
  have H := web_coeff (fun t _ => h.translate (t • mon p • (1:K)))
    (fun x y => ((h.ribbon y).hol x).line (speed p)) 1
  simp only [← coeff_unscale ((h.ribbon _).holAt _) 1 p]
  exact H.const_smul _

theorem web_translate (h : Web p q s u) {v : Y} (hv : Price (-s) v) :
    Web p q s (fun x y => u x (y + v)) where
  periodic := h.periodic.post (fun z y => z (y + v))
  lifts := (LiftsOn.id.fst.pair (LiftsOn.id.snd.add (.const v))).post h.lifts
  hol x y := (h.hol x (y + v)).comp
    (Hol.id.fst.pair (Hol.id.snd.add (.const v)))
    (fun _ hz => ⟨hz.1, by simpa only [mem_disc, add_sub_add_right_eq_sub] using hz.2⟩)
  support x y hn := by
    have d := (h.support x (y + v) hn).sub hv
    rwa [add_sub_cancel_right] at d

theorem slice_at (h : Web p q s u) (x y) : HolAt (u x) y :=
  ⟨q, (h.band x).hol y⟩

theorem web_dy (h : Web p q s u) (v : Y) : Web p q s (fun x y => difZ (u x) y v) := by
  obtain ⟨r, hv⟩ := exists_price v
  let b := max q (-s) - r
  have d := (Price.mon b).smul hv
  rw [show b + r = _ from sub_add_cancel _ _] at d
  have c : ∀ t ∈ delta, Price (-s) (t • mon b • v) := by
    intro t ht
    simpa only [zero_add] using (High.price ht).smul (d.mono (le_max_right ..))
  have H := web_coeff (fun _ ht => web_translate h (c _ ht))
    (fun x y => ((h.band x).hol y).line (d.mono (le_max_left ..))) 1
  simp only [← coeff_unscale (slice_at h ..) v b]
  exact H.const_smul _

theorem ribbon_der_price (h : Ribbon p f) (hf : Price r f) :
    Price (r-p) (fun x => difZ f x 1) := fun x => by
  simpa only [add_zero] using
    (h.hol x).price_difZ_disc (fun y _ => hf y) mem_disc_self Price.one

theorem web_der_price (h : Web p q s u) (hu : Price r u) :
    Price (r-p) (fun x y => difZ (fun a => u a y) x 1) :=
  fun x y => ribbon_der_price (h.ribbon y) (fun a => hu a y) x

theorem web_dy_price {v : Y} (h : Web p q s u) (hu : Price r u) (hv : Price 0 v) :
    Price (r-q) (fun x y => difZ (u x) y v) := fun x y => by
  simpa only [add_zero] using
    ((h.band x).hol y).price_difZ_disc (fun z _ => hu x z) mem_disc_self hv

section
variable {F : K → K → A} {U : K → Pattern A} {x : K → K} {y : K → Y}

theorem ribbon_eval (h : ∀ t ∈ delta, Ribbon p (F t)) (ha : Arc F)
    (hx : Arc x) (d : ∀ t ∈ delta, High p (x t - x 0)) :
    Arc (fun t => F t (x t)) :=
  arc_diag (fun t i => F t (x i))
    (fun t ht => (h t ht).hol (x 0) hx (fun _ hi => d _ hi))
    (fun _ _ => ha.apply _)

theorem web_eval (h : ∀ t ∈ delta, Web p q s (U t)) (ha : Arc U)
    (hx : Arc x) (dx : ∀ t ∈ delta, High p (x t - x 0))
    (hy : Arc y) (dy : ∀ t ∈ delta, High q (y t - y 0)) :
    Arc (fun t => U t (x t) (y t)) :=
  arc_diag (fun t i => U t (x i) (y i))
    (fun t ht => (h t ht).hol (x 0) (y 0) (hx.pair hy)
      (fun _ hi => ⟨dx _ hi, dy _ hi⟩))
    (fun _ _ => (ha.apply _).apply _)

theorem arc_der (h : ∀ t ∈ delta, Ribbon p (F t)) (ha : Arc F) :
    Arc (fun t a => difZ (F t) a 1) := fun a =>
  arc_of_hasDifZ (fun t ht => ((h t ht).holAt a).hasDifZ 1)
    (.of_forall fun _ => ha.apply _)

theorem arc_web_der (h : ∀ t ∈ delta, Web p q s (U t)) (ha : Arc U) :
    Arc (fun t a z => difZ (fun i => U t i z) a 1) := fun a z =>
  (arc_der (fun t ht => (h t ht).ribbon z) (fun i => (ha.apply i).apply z)).apply a

theorem arc_web_dy (h : ∀ t ∈ delta, Web p q s (U t)) (ha : Arc U) (v : Y) :
    Arc (fun t a z => difZ (U t a) z v) := fun a z =>
  arc_of_hasDifZ (fun t ht => (slice_at (h t ht) a z).hasDifZ v)
    (.of_forall fun _ => (ha.apply a).apply _)

end

/-! ## Envelope integrals -/

theorem slice_int (h : Web p q s u) (x) : IntegrableZ (u x) volumeZ :=
  (h.band x).lifts.integrable_volumeZ ⟨_, h.support x⟩

theorem web_mass (h : Web p q s u) : Ribbon p (fun x => integralZ volumeZ (u x)) where
  periodic := h.periodic.post _
  hol x := hol_integralZ (fun y _ => (h.ribbon y).hol x) (fun z _ => slice_int h z)
  lifts := by
    apply LiftsOn.integralZ (h.lifts.mono (subset_univ _))
    obtain ⟨_, hc, hs⟩ := compact_price (A := Y) (-s)
    exact ⟨_, hc, subset_univ _, fun x _ y _ hn => hs y (h.support x y hn)⟩

theorem web_mass_price (h : Web p q s u) (hu : Price r u) :
    Price (r-2*s) (fun x => integralZ volumeZ (u x)) := by
  have hc : Nat.card (Cart.Index Y) = 2 := by
    change Nat.card ((_:Fin 2) × Unit) = 2
    simp [Nat.card_eq_fintype_card]
  intro x
  simpa only [hc, Nat.cast_ofNat, mul_neg, sub_eq_add_neg] using
    price_volumeZ (h.band x).lifts (hu x) (h.support x)

section
variable {B S : Type} [Reps B S] {μ : MeasureZ B} [μ.Finite]

theorem ribbon_int {F : B → K → A}
    (hl : LiftsOn (Function.uncurry F) (μ.set ×ˢ univ))
    (h : ∀ b ∈ μ.set, Ribbon p (F b)) :
    Ribbon p (fun x => ∫ᶻ b, F b x ∂μ) where
  periodic x _ hk := integralZ_congr (fun b hb => (h b hb).periodic x hk)
  hol x := hol_integralZ (fun b hb => (h b hb).hol x) (fun z _ =>
    LiftsOn.integrableZ (hl.comp (.pair .id (.const z)) (fun _ hb => ⟨hb, trivial⟩)))
  lifts := LiftsOn.integralZ_finite
    (hl.comp (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ ht => ⟨ht.2, ht.1⟩))

theorem web_int {U : B → Pattern A}
    (hl : LiftsOn (fun t : B × K × Y => U t.1 t.2.1 t.2.2) (μ.set ×ˢ univ))
    (h : ∀ b ∈ μ.set, Web p q s (U b)) :
    Web p q s (fun x y => ∫ᶻ b, U b x y ∂μ) where
  periodic x _ hk := funext fun y => integralZ_congr
    (fun b hb => congrFun ((h b hb).periodic x hk) y)
  hol x y := hol_integralZ (fun b hb => (h b hb).hol x y) (fun z _ =>
    LiftsOn.integrableZ (hl.comp (.pair .id (.const z)) (fun _ hb => ⟨hb, trivial⟩)))
  lifts := LiftsOn.integralZ_finite
    (hl.comp (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ ht => ⟨ht.2, ht.1⟩))
  support x y hn := by
    by_contra hy
    exact hn ((integralZ_congr (g := fun _ => 0)
      (fun b hb => (h b hb).eq_zero x hy)).trans (integralZ_zero _))

end

/-! ## The saw primitive

Convolution with a mean-zero sawtooth. Use Fubini to see that
the normalization is correct. Then differentiate under the
integral and integrate by parts.
-/

theorem kernel_price {t} (ht : t ∈ circleZ.set) : Price 0 (t - K.pi) := by
  rw [circleZ_set] at ht
  apply Price.pi_const.of_abs_le
  rw [abs_of_pos K.pi_pos, abs_le]
  constructor <;> linarith only [ht.1, ht.2]

theorem kernel_dif (t) : HasDifZ (fun x => x - K.pi) t 1 1 := by
  simpa only [sub_zero] using
    (HasDifZ.id (x := t) (v := 1)).sub (.const K.pi)

theorem kernel_mean : ∫ᶻ t, t - K.pi ∂circleZ = 0 := by
  have d (t) : HasDifZ (fun x => (2:K)⁻¹ • ((x-K.pi)*(x-K.pi))) t 1 (t-K.pi) := by
    have h := ((kernel_dif t).mul (kernel_dif t)).const_smul 2⁻¹
    rwa [one_mul, mul_one, ← two_mul, smul_eq_mul, inv_mul_cancel_left₀ (by norm_num : (2:K) ≠ 0)]
      at h
  have l : Lifts (fun t => t - K.pi) := .sub .id (.const _)
  rw [circleZ_eq_boxZ, integralZ_eq_sub _ _ (fun x _ => d x)]
  · simp only [smul_eq_mul]
    ring
  · exact .smul (.const _) ((l.mul l).mono (subset_univ _))
  · exact l.mono (subset_univ _)

theorem kernel_lifts (h : Lifts f) :
    Lifts (fun z : K × K => (z.2 - K.pi) • f (z.1 + z.2)) :=
  (LiftsOn.id.snd.sub (.const _)).smul
    ((LiftsOn.id.fst.add LiftsOn.id.snd).post h)

theorem ribbon_saw (h : Ribbon p f) : Ribbon p (saw f) :=
  ribbon_int
    ((LiftsOn.id.snd.pair LiftsOn.id.fst).post (kernel_lifts h.lifts))
    (fun _ _ => Ribbon.smul (.const _) (h.translate _))

theorem saw_zero_mean (h : Ribbon p f) : integralZ circleZ (saw f) = 0 := by
  unfold saw
  rw [integralZ_swap_finite]
  · simp only [integralZ_smul, circleZ_translate _ h.periodic h.lifts,
      integralZ_smul_const, kernel_mean, zero_smul]
  · exact (kernel_lifts h.lifts).mono (subset_univ _)

theorem saw_price (h : Ribbon p f) (hf : Price r f) : Price r (saw f) :=
  fun x => price_circleZ ((LiftsOn.pair (.const x) .id).post (kernel_lifts h.lifts))
    (fun _ ht => by simpa only [zero_add] using (kernel_price ht).smul (hf.apply _))

theorem kernel_ibp (h : Ribbon p f) (x) :
    saw (fun y => difZ f y 1) x = f x - integralZ circleZ f := by
  have d (t) : HasDifZ (fun z => (z-K.pi) • f (x+z)) t 1
      (f (x+t) + (t-K.pi) • difZ f (x+t) 1) := by
    have e : HasDifZ (fun z => x+z) t 1 1 := by
      simpa only [zero_add] using ((HasDifZ.const x).add (HasDifZ.id (x := t) (v := 1)))
    simpa only [one_smul] using (kernel_dif t).smul (e.comp (h.holAt _))
  rw [eq_sub_iff_add_eq', ← circleZ_translate' x h.periodic h.lifts, saw,
    ← integralZ_add, circleZ_eq_boxZ, integralZ_eq_sub _ _ (fun t _ => d t)]
  · rw [h.periodic.step, add_zero, ← sub_smul, sub_sub_sub_cancel_right, sub_zero]
    exact inv_smul_smul₀ (mul_ne_zero (by norm_num) K.pi_pos.ne') _
  · exact (LiftsOn.pair (.const x) .id).post (kernel_lifts h.lifts)
  · exact ((LiftsOn.add (.const x) .id).post h.lifts).add
      ((LiftsOn.pair (.const x) .id).post (kernel_lifts (ribbon_der h).lifts))

theorem saw_dif (h : Ribbon p f) (x) :
    HasDifZ (saw f) x 1 (f x - integralZ circleZ f) := by
  rw [← kernel_ibp h]
  apply hasDifZ_integralZ (μ := circleZ) (f := fun y t => (t-K.pi) • f (y+t))
    (g := fun y t => (t-K.pi) • difZ f (y+t) 1)
    NearZ.univ ((kernel_lifts h.lifts).mono (subset_univ _))
    ((kernel_lifts (ribbon_der h).lifts).mono (subset_univ _))
  intro y _ t _
  have d : HasDifZ (fun z => z+t) y 1 1 := by
    simpa only [add_zero] using ((HasDifZ.id (x := y) (v := 1)).add (.const t))
  exact (d.comp (h.holAt _)).const_smul _

theorem saw_adjoint {f g : K → K} (hf : Ribbon p f) (hg : Ribbon q g) :
    ∫ᶻ x, saw f x * g x ∂circleZ = -∫ᶻ x, f x * saw g x ∂circleZ := by
  have a := ribbon_saw hf
  have b := ribbon_saw hg
  have e := circleZ_dif (a.periodic.mul b.periodic) (a.lifts.mul b.lifts)
    (((hf.lifts.sub (.const _)).mul b.lifts).add (a.lifts.mul (hg.lifts.sub (.const _))))
    (fun x => (saw_dif hf x).mul (saw_dif hg x))
  simp only [sub_mul, mul_sub, integralZ_add, integralZ_sub,
    integralZ_mul_const, integralZ_const_mul, saw_zero_mean hf, saw_zero_mean hg,
    zero_mul, mul_zero, sub_zero] at e
  exact eq_neg_of_add_eq_zero_right e

theorem primitive_dif (h : Ribbon p f) (x) : HasDifZ (primitive f) x 1 (f x) := by
  unfold primitive
  simpa only [one_smul, smul_zero, add_zero, sub_add_cancel] using
    (saw_dif h x).add (HasDifZ.id.smul (.const (integralZ circleZ f)))

theorem prim_sub (h : Ribbon p f) (b a) :
    primitive f b - primitive f a = integralZ (boxZ a b) f :=
  (integralZ_eq_sub (((ribbon_saw h).lifts.mono (subset_univ _)).add
    (.smul .id (.const (integralZ circleZ f)))) (h.lifts.mono (subset_univ _))
    (fun x _ => primitive_dif h x)).symm

theorem saw_lift {B S : Type} [Reps B S] {D : Set B} {F : B → K → A}
    (h : LiftsOn (Function.uncurry F) (D ×ˢ univ)) :
    LiftsOn (Function.uncurry fun b => saw (F b)) (D ×ˢ univ) := by
  unfold Function.uncurry saw
  refine LiftsOn.integralZ_finite ((LiftsOn.id.snd.sub (.const _)).smul ?_)
  exact h.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.add LiftsOn.id.snd))
    (fun _ hz => ⟨hz.1.1, trivial⟩)

theorem prim_lift {B S : Type} [Reps B S] {D : Set B} {F : B → K → A}
    (h : LiftsOn (Function.uncurry F) (D ×ˢ univ)) :
    LiftsOn (Function.uncurry fun b => primitive (F b)) (D ×ˢ univ) :=
  (saw_lift h).add (LiftsOn.id.snd.smul (LiftsOn.integralZ_finite
    (h.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ hz => ⟨hz.1.1, trivial⟩))))

theorem saw_arc {F : K → K → A} (h : ∀ i ∈ delta, Ribbon p (F i)) (ha : Arc F) :
    Arc (fun i => saw (F i)) := fun x =>
  arc_integralZ_finite (fun t _ => Arc.smul (.const (t-K.pi)) (ha.apply _))
    (fun _ hi => (LiftsOn.pair (.const x) .id).post (kernel_lifts (h _ hi).lifts))

theorem prim_arc {F : K → K → A} (h : ∀ i ∈ delta, Ribbon p (F i)) (ha : Arc F) :
    Arc (fun i => primitive (F i)) := fun x =>
  ((saw_arc h ha).apply x).add (Arc.smul (.const x) (arc_integralZ_finite
    (fun t _ => ha.apply t) (fun _ hi => (h _ hi).lifts.mono (subset_univ _))))

/-! ## Stamp

Reduce the carrier phase calculations to a rescaled primitive.
Winding lets us wrap the angle without affecting the phase, thus
obviating estimates uniform in the longitudinal coordinate on the
whole line for the parameter increments of `primitive`.
-/

section
variable {g : K → K} {ℓ : K}

theorem lifts_phase (h : Lifts g) (ℓ) : Lifts (stamp ℓ g) := by
  have h' : Lifts (primitive g) := by
    unfold primitive saw
    exact (LiftsOn.integralZ_finite ((kernel_lifts h).mono (subset_univ _))).add
      (.smul .id (.const _))
  unfold stamp
  simp only [div_eq_mul_inv]
  exact (h'.mul (.const _)).phase

theorem lifts_family {B S : Type} [Reps B S] {D : Set B} {G : B → K → K} {l : B → K}
    (h : LiftsOn (Function.uncurry G) (D ×ˢ univ)) (hl : LiftsOn l D)
    (hn : ∀ t ∈ D, l t ≠ 0) :
    LiftsOn (Function.uncurry fun t => stamp (l t) (G t)) (D ×ˢ univ) :=
  ((prim_lift h).div ((hl.comp LiftsOn.id.fst (fun _ hz => hz.1)).pow 2)
    (fun _ hz => pow_ne_zero _ (hn _ hz.1))).phase

theorem stamp_shift (h : Ribbon p g) (ℓ x t : K) :
    stamp ℓ g (x+t) =
      KC.phase (t * (integralZ circleZ g / ℓ^2)) * stamp ℓ (fun a => g (a+t)) x := by
  have e : saw g (x+t) = saw (fun a => g (a+t)) x := integralZ_congr (fun z _ => by
    change _ • g (x+t+z) = _ • g (x+z+t)
    rw [add_right_comm])
  unfold stamp primitive
  rw [← KC.phase_add, e, circleZ_translate t h.periodic h.lifts]
  congr 1
  simp only [smul_eq_mul]
  ring

def scale (ℓ : K) (g : K → K) := fun x => g x / ℓ^2

theorem scaled (h : Ribbon p g) (ℓ) : Ribbon p (scale ℓ g) := by
  unfold scale
  simp only [div_eq_mul_inv]
  exact h.mul (.const _)

theorem as_phase (ℓ : K) (g : K → K) :
    stamp ℓ g = fun x => KC.phase (primitive (scale ℓ g) x) := by
  funext x
  have : scale ℓ g = (ℓ^2)⁻¹ • g := funext fun _ => div_eq_inv_mul ..
  rw [stamp, this, primitive_smul, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

theorem stamp_dif (h : Ribbon p g) (ℓ x) :
    HasDifZ (stamp ℓ g) x 1 ((g x / ℓ^2) • (KC.I * stamp ℓ g x)) := by
  rw [KC.smul_def, mul_comm, mul_comm KC.I, as_phase]
  exact (primitive_dif (scaled h ℓ) x).phase

theorem phase_hol (h : Ribbon p g) (hg : Price (-p) g) (x) :
    Hol (fun z => KC.phase (primitive g z)) (disc p x) := by
  intro a ha hm
  apply Arc.phase
  · exact ((ribbon_saw h).hol x ha hm).add (ha.smul (.const _))
  intro t ht
  have hm' : Price p (boxZ (a 0) (a t)).mass := by
    rw [boxZ_mass_k]
    simpa only [sub_sub_sub_cancel_right] using
      (High.sub (hm ht) (hm zero_mem_delta)).price
  rw [prim_sub h]
  simpa only [add_neg_cancel] using price_integralZ_finite hm'
    (h.lifts.mono (subset_univ _)) (fun y _ => hg y)

theorem ribbon_stamp (h : Ribbon p g) (hw : Wind ℓ g)
    (hp : ∀ x, Price (-p) (g x / ℓ^2)) : Ribbon p (stamp ℓ g) where
  periodic := hw.periodic h.periodic
  lifts := lifts_phase h.lifts _
  hol x := by rw [as_phase]; exact phase_hol (scaled h ℓ) hp x

theorem prim_price (h : Ribbon p g) (hg : Price 0 g) {x} (hx : Price 0 x) :
    Price 0 (primitive g x) := by
  apply ((saw_price h hg).apply x).add
  simpa only [add_zero] using hx.smul
    (price_circleZ (h.lifts.mono (subset_univ _)) (fun y _ => hg y))

theorem stamp_arc {g : K → K → K}
    (h : ∀ t ∈ delta, Ribbon p (g t)) (ha : Arc g)
    (hw : ∀ t ∈ delta, Wind ℓ (g t))
    (hp : ∀ t ∈ delta, Price 0 (fun x => (g t x - g 0 x) / ℓ^2)) :
    Arc (fun t => stamp ℓ (g t)) := by
  intro x
  suffices a : Arc (fun t => stamp ℓ (g t) (wrapAngle x)) from a.congr
    fun t ht => ((hw t ht).periodic (h t ht).periodic).wrapAngle_eq x
  simp only [as_phase]
  have h' := fun t ht => scaled (h t ht) ℓ
  have ha' : Arc (fun t => scale ℓ (g t)) := by
    unfold scale
    simp only [div_eq_mul_inv]
    exact fun y => (ha.apply y).mul (.const _)
  refine ((prim_arc h' ha').apply _).phase (fun t ht => ?_)
  change Price 0 ((primitiveLinear (scale ℓ (g t)) - primitiveLinear (scale ℓ (g 0))) (wrapAngle x))
  rw [← map_sub]
  exact prim_price ((h' t ht).sub (h' 0 zero_mem_delta)) (fun y => by
    change Price 0 (_ / _ - _ / _)
    rw [← sub_div]
    exact hp t ht y) (price_wrapAngle _)

end
end
end RibbonProof

open RibbonProof in
public theorem makeRibbonTheory [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory] :
    RibbonTheory where
  exists_price := ribbon_price
  exists_web_price := web_price
  ribbon_of_approx := ribbon_limit
  web_of_approx := web_limit
  deriv := ribbon_der
  deriv_ψ := web_der
  deriv_y := web_dy
  price_deriv := ribbon_der_price
  price_deriv_ψ := web_der_price
  price_deriv_y := web_dy_price
  integrable_slice := slice_int
  integral_y := web_mass
  price_integral_y := web_mass_price
  ribbon_integral := ribbon_int
  web_integral := web_int
  arc_eval_ribbon := ribbon_eval
  arc_eval_web := web_eval
  ribbon_deriv_arc := ribbon_param
  web_deriv_arc := web_param
  arc_ribbon_deriv := arc_der
  arc_web_deriv_ψ := arc_web_der
  arc_web_deriv_y := arc_web_dy
  saw_ribbon := ribbon_saw
  price_saw := saw_price
  mean_saw := saw_zero_mean
  hasDifZ_saw := saw_dif
  saw_difZ := kernel_ibp
  saw_antisymm := saw_adjoint
  hasDifZ_primitive := primitive_dif
  primitive_sub := prim_sub
  arc_saw := saw_arc
  arc_primitive := prim_arc
  liftsOn_saw := saw_lift
  hasDifZ_stamp := stamp_dif
  stamp_ribbon := ribbon_stamp
  stamp_translate := stamp_shift
  arc_stamp := stamp_arc
  lifts_stamp := lifts_phase
  liftsOn_stamp := lifts_family

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.makeRibbonTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
