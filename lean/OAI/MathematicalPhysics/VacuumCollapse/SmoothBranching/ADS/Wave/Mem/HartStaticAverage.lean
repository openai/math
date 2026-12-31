module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartUtil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapTrap

/-!
# Traps from a uniform source

Reflecting proof (ADS hmem). We commonly have active states
independent of longitude. Here we give some consequences of the trap
estimates in this setting, for the longitude-average `avgTrap`.

* Wide test / point-trap approximation: error called `shade`.
* Narrow test: subtract the potential at the origin (`shade0`).

These decompositions don't rely on spectral gaps. For example, the
lemmas will be used for source states whose widths are comparable
to the O(1) scale, to each other, or can be at very different scales.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped OClear
open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom]

/-! ## The longitude average -/

section
variable (s t : K) (w v u : Orbital)

theorem avgTrap_eq_oint :
    avgTrap s t w v u =
    oint circleZ (fun x => (1 - K.cos x) • logTrap s t (x / 2) w v u) := rfl

private def weight (x : K) : KC := (1 - K.cos x) • (1 : KC)

private theorem weight_action (x : K) (c : KC) : weight x * c = (1 - K.cos x) • c := by
  rw [weight, smul_mul_assoc, one_mul]

private theorem weight_ok [TrapTheory] : QMeanWeight weight := by
  unfold weight
  simpa only [Int.cast_zero, zero_mul, KC.phase_zero] using qMeanWeight_cos 0

private theorem avg_eq :
    avgTrap s t w v u = qMeanTrap [] weight 1 s t w v u := by
  funext y
  simp only [avgTrap, qMeanTrap, logTrapβ_nil, one_mul, weight_action]

end

section
variable [TrapTheory] {s t : K} {w v u : Orbital}

theorem soft_avgTrap (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (hs : s ≠ 0) (ht : t ≠ 0) : SoftZ (avgTrap s t w v u) := by
  rw [avg_eq]
  exact soft_qMeanTrap hw hv hu hs ht weight_ok.lifts [] 1

theorem kip2_avgTrap (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (hs : s ≠ 0) (ht : t ≠ 0) {z} (hz : SoftZ z) :
    kip2 z (avgTrap s t w v u) =
      ∫ᶻ x, (1 - K.cos x) • kip2 z (logTrap s t (x / 2) w v u) ∂circleZ := by
  rw [avg_eq, kip2_qMeanTrap hw hv hu hs ht hz weight_ok.lifts]
  simp only [weight_action, one_mul, logTrapβ_nil]

variable [QuadTheory]

theorem kip2_avgTrap_swap (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (hs : s ≠ 0) (ht : t ≠ 0) {z} (hz : SoftZ z) :
    kip2 z (avgTrap s t w v u) = kip2 v (avgTrap t s u z w) := by
  rw [kip2_avgTrap hw hv hu hs ht hz, kip2_avgTrap hu hz hw ht hs hv]
  exact integralZ_congr fun _ _ =>
    congrArg (_ • ·) (kip2_logTrapβ_swap hw hv hu hs ht hz [] _)

theorem kip2_avgTrap_adj (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (hs : s ≠ 0) (ht : t ≠ 0) {z} (hz : SoftZ z) :
    kip2 z (avgTrap s t w v u) = kip2 (avgTrap s t v w z) u := by
  rw [kip2_avgTrap hw hv hu hs ht hz, ← kip2_conj_symm (avgTrap s t v w z) u,
    kip2_avgTrap hv hw hz hs ht hu, conj_integralZ]
  refine integralZ_congr fun x _ => ?_
  simp only [KC.smul_def, map_mul, KC.conj_ofK, kip2_conj_symm]
  exact congrArg (_ * ·) (kip2_logTrapβ_adj hw hv hu hs ht hz [] _)

end

@[oclear]
theorem ClearOn.avg_trap [QuadTheory] [IntegrationTheory] [GenericTheory]
    {A X : Type} [Reps A X] {p : ℝ} {S : Set A} {s t : A → K} {w v u : A → Orbital}
    (hw : ClearOn p w S) (hv : ClearOn p v S) (hu : ClearOn p u S)
    (ls : LiftsOn s S) (lt : LiftsOn t S)
    (hs : ∀ x ∈ S, s x ≠ 0) (ht : ∀ x ∈ S, t x ≠ 0)
    (hp : 0 ≤ p) (h : ∀ x ∈ S, Price 0 (s x / t x)) :
    ClearOn p (fun x => avgTrap (s x) (t x) (w x) (v x) (u x)) S := by
  simp_rw [avgTrap_eq_oint]
  oclear [two_ne_zero (α := K)]

theorem avgTrap_pull [QuadTheory] {s t : K} {w v u : Orbital}
    (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (hs : s ≠ 0) (ht : t ≠ 0) {a} (ha : KOrth a) :
    avgTrap s t (oPull a w) (oPull a v) (oPull a u) = oPull a (avgTrap s t w v u) := by
  funext y
  exact integralZ_congr fun x _ =>
    congrArg (_ • ·) (congrFun (logTrapβ_orth hw hv hu hs ht ha [] _) y)

section
variable (s t : K)

private theorem avg_eq_lin (w v u : Orbital) :
    avgTrap s t w v u =
    oint circleZ (fun x =>
      (1 - K.cos x) • (logTrapβLinear [] s t (x / 2)) w v u) := rfl

theorem avgTrap_sub_w (w w' v u : Orbital) :
    avgTrap s t (w - w') v u = avgTrap s t w v u - avgTrap s t w' v u := by
  simp only [avg_eq_lin, map_sub, LinearMap.sub_apply, smul_sub, oint_sub]

theorem avgTrap_sub_v (w v v' u : Orbital) :
    avgTrap s t w (v - v') u = avgTrap s t w v u - avgTrap s t w v' u := by
  simp only [avg_eq_lin, map_sub, LinearMap.sub_apply, smul_sub, oint_sub]

theorem avgTrap_sub_u (w v u u' : Orbital) :
    avgTrap s t w v (u - u') = avgTrap s t w v u - avgTrap s t w v u' := by
  simp only [avg_eq_lin, map_sub, smul_sub, oint_sub]

end

section
variable [QuadTheory] [IntegrationTheory] {p : ℝ} {s t : K} {w v u : Orbital}

theorem avgTrap_reverse (hw : Band p w) (hv : Band p v) (hu : Band p u)
    (hp : 0 ≤ p) (hs : s ≠ 0) (ht : t ≠ 0) (h : Price 0 (s / t)) (y : Y) :
    avgTrap s t w v u y =
    ∫ᶻ x, (1 - K.cos x) • logTrap s t (-x / 2) w v u y ∂circleZ := by
  let f := fun x => (1 - K.cos x) • logTrap s t (x / 2) w v u y
  have lp : PeriodicAngle f := by
    intro x k hk
    dsimp only [f]
    rw [PeriodicAngle.cos x hk, show (x + 2*K.pi*k) / 2 = x / 2 + K.pi*k by ring]
    rw [← logTrapβ_nil,
      periodic_logTrapβ hw.softZ hv.softZ hu.softZ hs ht _ _ hk]
  have ll : Lifts f := by
    unfold f
    oclear (width := p) [two_ne_zero (α := K)]
  change integralZ circleZ f = _
  rw [← circleZ_neg lp ll]
  simp only [f, K.cos_neg]

theorem avgTrap_star (hw : Band p w) (hv : Band p v) (hu : Band p u)
    (hp : 0 ≤ p) (hs : s ≠ 0) (ht : t ≠ 0) (h : Price 0 (s / t)) :
    avgTrap s t (star w) (star v) (star u) = star (avgTrap s t w v u) := by
  funext y
  change _ = conj (avgTrap _ _ _ _ _ _)
  rw [avgTrap_reverse hw hv hu hp hs ht h, conj_integralZ, avgTrap]
  refine integralZ_congr fun x _ => ?_
  have e := logTrapβ_conj hw.softZ hv.softZ hu.softZ hs ht [] (x / 2)
  simp only [logTrapβ_nil, List.count_nil, pow_zero, one_smul] at e
  simp only [neg_div, KC.smul_def, map_mul, KC.conj_ofK]
  exact congrArg (_ * ·) (congrFun e y)

end

/-! ## Matching with the point trap

The average above uses a half-angle whereas the point-trap kernel
is written using the angle itself. We record some conversion and
linearity lemmas. -/

theorem half_circle_integral [IntegrationTheory] {f : K → KC}
    (p : ∀ x, f (x + K.pi) = f x) (l : Lifts f) :
    integralZ circleZ f = ∫ᶻ x, f (x / 2) ∂circleZ := by
  rw [circleZ_eq_boxZ, circleZ_eq_boxZ]
  congr 1
  have e := boxZ_translate (a := 0) (b := K.pi) (t := K.pi) (l.restrict _)
  simp only [zero_add, p, ← two_mul] at e
  rw [← boxZ_add_k (b := K.pi) (l.restrict _), ← e]
  have m := boxZ_scale (a := 0) (b := K.pi) (c := 2) (f := fun x => f (x / 2))
    (by oclear [two_ne_zero (α := K)])
  have card : Nat.card (Cart.Index K) = 1 := by
    change Nat.card Unit = 1
    simp
  have eq (x : K) : 2 * x / 2 = x := by field_simp
  simpa only [card, pow_one, smul_eq_mul, mul_zero, eq, two_smul] using m

section
variable [ForceTheory] {u z : Orbital}

theorem qAt_pull (hu : SoftZ u) (hz : SoftZ z) {a : Y → Y} (ha : KOrth a)
    {t : K} (ht : t ≠ 0) (θ : K) :
    qAt [] t θ (oPull a u) (oPull a z) = qAt [] t θ u z := by
  have soft {w : Orbital} (hw : SoftZ w) : SoftZ (oPull a w) :=
    hw.precomp ha.equiv.toLinearMap ha.equiv.injective
  rw [← qPot_zero (soft hu) (soft hz) one_ne_zero ht, ← qPot_zero hu hz one_ne_zero ht]
  have e : a 0 = 0 := map_zero ha.equiv
  simpa only [Function.comp_apply, e, oPull] using
    congrFun (qPot_orth hu hz one_ne_zero ht ha θ) 0

theorem ClearOn.lifts_qTest {A X : Type} [Reps A X] {p : ℝ} {S : Set A}
    {w v : A → Orbital} {θ : A → K} (hw : ClearOn p w S) (hv : ClearOn p v S)
    (hθ : LiftsOn θ S) : LiftsOn (fun x => qTest (θ x) (w x) (v x)) S :=
  liftsOn_qTest hw.lifts hv.lifts hw.band hv.band hθ

namespace Hart.Point

theorem lifts_rotB (hz : SoftZ z) (hu : SoftZ u) : Lifts (fun θ => rotB θ z u) := by
  obtain ⟨p, hz⟩ := hz
  obtain ⟨q, hu⟩ := hu
  exact ClearOn.lifts_qTest (.const (hu.mono (le_max_right p q) (le_max_right ..)))
    (.const (hz.mono (le_max_left ..) (le_max_left ..))) .id

variable [QuadTheory]

theorem rotB_pi (hz : SoftZ z) (hu : SoftZ u) (θ : K) :
    rotB (θ + K.pi) z u = rotB θ z u := by
  let a : Y → Y := fun y => -y
  have ha : KOrth a := fun x y => by simp [a, pairZ_neg_left, pairZ_neg_right]
  have rot {w} (hw : SoftZ w) :
      qRot (-θ) w = qRot (-(θ + K.pi)) (oPull a w) := by
    rw [show -θ = -(θ + K.pi) + K.pi by abel, qRot_add hw, qRot_pi hw]
    rfl
  symm
  rw [rotB, rot hz, rot hu]
  change qTest (θ + K.pi) (oPull a u) (oPull a z) = qTest _ u z
  simpa [qAt] using qAt_pull hu hz ha one_ne_zero (θ + K.pi)

theorem kip_H_half [Kernel] [IntegrationTheory] (hz : SoftZ z) (hu : SoftZ u) :
    kip2 z (H u) = ∫ᶻ x, (1 - K.cos x) • rotB (x / 2) z u ∂circleZ := by
  have p (x : K) : wt (x + K.pi) • rotB (x + K.pi) z u = wt x • rotB x z u := by
    rw [rotB_pi hz hu, wt, mul_add, PeriodicAngle.cos.step]
    rfl
  rw [Kernel.kip_H hz hu, half_circle_integral p]
  · refine integralZ_congr fun x _ => ?_
    rw [wt, mul_div_cancel₀ _ two_ne_zero]
  · unfold wt
    oclear [lifts_rotB hz hu]

end Hart.Point
end

namespace Hart.Point

variable [Kernel] [KIPTheory] {u v : Orbital}

theorem H_sub (hu : SoftZ u) (hv : SoftZ v) :
    H (u - v) = H u - H v := by
  have hs : SoftZ (u - v) := hu.sub hv
  refine SoftZ.kip2_ext (Kernel.soft_H hs)
    ((Kernel.soft_H hu).sub (Kernel.soft_H hv)) (fun z hz => ?_)
  rw [← Kernel.adj_H hz hs, kip2_sub_right, kip2_sub_right,
    Kernel.adj_H hz hu, Kernel.adj_H hz hv]

theorem H_smul (hu : SoftZ u) (c : KC) : H (c • u) = c • H u := by
  have hs : SoftZ (c • u) := hu.const_smul c
  refine SoftZ.kip2_ext (Kernel.soft_H hs) ((Kernel.soft_H hu).const_smul c) (fun z hz => ?_)
  rw [← Kernel.adj_H hz hs, kip2_smul_right, kip2_smul_right, Kernel.adj_H hz hu]

end Hart.Point

namespace Hart.Static

theorem integral_weight [IntegrationTheory] : (∫ᶻ x, 1 - K.cos x ∂circleZ) = 1 := by
  have e := circleZ_translate K.pi PeriodicAngle.cos (by oclear)
  simp only [K.cos_add, K.cos_pi, K.sin_pi, mul_zero, sub_zero, mul_neg_one, integralZ_neg] at e
  rw [integralZ_sub, circleZ_const]
  linarith only [e]

/-- Value at the quadrature origin, averaged. -/
def centerOne (t : K) (w v : Orbital) : KC :=
  ∫ᶻ x, (1 - K.cos x) • qAt [] t (x / 2) w v ∂circleZ

section
variable [ForceTheory] {w v : Orbital}

theorem centerOne_pull (hw : SoftZ w) (hv : SoftZ v) {a} (ha : KOrth a)
    {t : K} (ht : t ≠ 0) :
    centerOne t (oPull a w) (oPull a v) = centerOne t w v := by
  simp only [centerOne, qAt_pull hw hv ha ht]

theorem centerOne_eq [QuadTheory] [Point.Kernel] [IntegrationTheory]
    (hw : SoftZ w) (hv : SoftZ v) (t : K) :
    centerOne t w v = kip2 v (Point.H w + K.log t • w) := by
  rw [kip2_add_right, Point.kip_H_half hv hw, kip2_real_right]
  simp only [centerOne, qAt, ↓reduceIte, smul_add, integralZ_add]
  rw [integralZ_smul_const, integral_weight, one_smul]
  rfl
end

/-! ## Error for wide receivers -/

/-- Error replacing the source by a point charge. -/
def shade (s t : K) (w v u : Orbital) : Orbital :=
  avgTrap s t w v u - kip2 v w • (Point.H u + K.log s • u)

section
variable (s t : K)

theorem shade_sub_w (w w' v u : Orbital) :
    shade s t (w - w') v u = shade s t w v u - shade s t w' v u := by
  simp only [shade, avgTrap_sub_w, kip2_sub_right, sub_smul]
  abel

theorem shade_sub_v (w v v' u : Orbital) :
    shade s t w (v - v') u = shade s t w v u - shade s t w v' u := by
  simp only [shade, avgTrap_sub_v, kip2_sub_left, sub_smul]
  abel

end

section
variable [TrapTheory] [Point.Kernel] {s t : K} {w v u : Orbital}

theorem soft_shade (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (hs : s ≠ 0) (ht : t ≠ 0) : SoftZ (shade s t w v u) :=
  (soft_avgTrap hw hv hu hs ht).sub
    (((Point.Kernel.soft_H hu).add (hu.const_smul s.log)).const_smul (kip2 v w))

variable [ForceTheory] [QuadTheory] [IntegrationTheory]

theorem kip2_shade (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (hs : s ≠ 0) (ht : t ≠ 0) {z} (hz : SoftZ z) :
    kip2 z (shade s t w v u) =
    ∫ᶻ x, (1 - K.cos x) • qError [] s t (x / 2) w v u z ∂circleZ := by
  rw [shade, kip2_sub_right, kip2_smul_right, kip2_avgTrap hw hv hu hs ht hz,
    ← centerOne_eq hu hz, centerOne, ← integralZ_const_mul_c, ← integralZ_sub]
  refine integralZ_congr fun x _ => ?_
  simp only [qError, qAt, ↓reduceIte, logTrapβ_nil, smul_sub, mul_smul_comm]

/-- No loss of Sobolev order on the target, for even orders. -/
theorem sob_shade (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (hs : s ≠ 0) (ht : t ≠ 0) {j : ℕ} (hj : Even j) :
    sob j (shade s t w v u) ≲ₖ
      qFee (t / s) * sob (max j 4) w * sob (max j 4) v * sob j u := by
  refine sob_qMeanError hw hv hu hs ht weight_ok (show (1:K) ^ 2 = 1 by rw [one_pow])
    (soft_shade hw hv hu hs ht) (fun z hz => ?_) _ _ _ hj
      (le_max_left ..) (le_max_left ..) (by omega)
  simp only [kip2_shade hw hv hu hs ht hz, weight_action, one_mul]

end

/-! ## Centered traps -/

/-- Trap centered by averaging the field at zero. -/
def shade0 (s t : K) (w v u : Orbital) : Orbital :=
  avgTrap s t w v u - centerOne t w v • u

theorem shade0_eq (s t : K) (w v u : Orbital) :
    shade0 s t w v u =
    oint circleZ (fun x => (1 - K.cos x) • qCenterβ [] s t (x / 2) w v u) := by
  funext y
  simp only [shade0, Pi.sub_apply, Pi.smul_apply, centerOne, avgTrap,
    ← integralZ_csmul_const, ← integralZ_sub, oint_apply, qCenterβ, logTrapβ_nil, smul_sub,
    smul_assoc]

theorem shade0_sub_w (s t : K) (w w' v u : Orbital) :
    shade0 s t (w - w') v u = shade0 s t w v u - shade0 s t w' v u := by
  simp only [shade0_eq, ← qCenterβLinear_apply, map_sub, LinearMap.sub_apply, smul_sub, oint_sub]

theorem shade0_sub_v (s t : K) (w v v' u : Orbital) :
    shade0 s t w (v - v') u = shade0 s t w v u - shade0 s t w v' u := by
  simp only [shade0_eq, ← qCenterβLinear_apply, map_sub, LinearMap.sub_apply, smul_sub, oint_sub]

theorem shade0_sub_u (s t : K) (w v u u' : Orbital) :
    shade0 s t w v (u - u') = shade0 s t w v u - shade0 s t w v u' := by
  simp only [shade0_eq, ← qCenterβLinear_apply, map_sub, smul_sub, oint_sub]

theorem soft_shade0 [TrapTheory] {s t : K} {w v u} (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (hs : s ≠ 0) (ht : t ≠ 0) : SoftZ (shade0 s t w v u) :=
  (soft_avgTrap hw hv hu hs ht).sub (hu.const_smul (centerOne t w v))

theorem sob_oint_sample [IntegrationTheory] [GenericTheory] [SobTheory]
    {u : K → Orbital} {p : ℝ} (h : ClearOn p u circleZ.set) (j : ℕ) :
    ∃ x ∈ circleZ.set, sob j (oint circleZ u) ≤ sob j (u x) := by
  have ne : circleZ.set.Nonempty :=
    circleZ_set ▸ Set.nonempty_Icc.mpr (mul_nonneg (by norm_num) K.pi_pos.le)
  obtain ⟨x, hx, hm⟩ := circleZ.compact_set.exists_isMaxOn ne (h.lifts_sob j)
  refine ⟨x, hx, (sob_integral_le h.lifts h.band j).trans ?_⟩
  conv_rhs => rw [← circleZ_const (sob j (u x))]
  exact integralZ_mono_finite (by rw [circleZ_mass]; exact zero_le_one)
    (h.lifts_sob j) (.const _) (fun _ hy => hm hy)

attribute [local oclear] ClearOn.lifts_qTest

/-- Benefit of centering, when the source cross-density has positive parity. -/
theorem sob_shade0 [IntegrationTheory] [GenericTheory] [SobTheory]
    [QuadTheory] [ForceTheory] {s t : K} {w v u}
    (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u) (hs : s ≠ 0) (ht : t ≠ 0)
    (twin : QTwin w v) (h : |s / t| ≤ 1) (j : ℕ) :
    sob j (shade0 s t w v u) ≲ₖ
      (s / t)^2 * sob (max j 4) w * sob (max j 4) v * sob (j + 2) u := by
  rw [shade0_eq]
  obtain ⟨a, wa⟩ := hw
  obtain ⟨b, vb⟩ := hv
  obtain ⟨c, uc⟩ := hu
  let p := max (max a b) (max c 0)
  have hp : 0 ≤ p := le_max_of_le_right (le_max_right ..)
  have ha : a ≤ p := le_max_of_le_left (le_max_left ..)
  have hb : b ≤ p := le_max_of_le_left (le_max_right ..)
  have hc : c ≤ p := le_max_of_le_right (le_max_left ..)
  have hp' : Price 0 (s / t) := .of_mon (by rwa [mon_zero])
  have clear : ClearOn p
      (fun x => (1 - K.cos x) • qCenterβ [] s t (x / 2) w v u) circleZ.set := by
    simp only [qCenterβ, qAt, ↓reduceIte]
    oclear [wa.mono ha ha, vb.mono hb hb, uc.mono hc hc, two_ne_zero (α := K)]
  obtain ⟨x, -, e⟩ := sob_oint_sample clear j
  refine (KBound.of_le (sob_nonneg ..) e).trans ?_
  rw [sob_smulK]
  have co : K.cos x ≲ₖ 1 := .of_abs_le (by rw [abs_one]; exact K.abs_cos_le_one _)
  refine KBound.mul_left ((KBound.refl _).sub co).abs ?_
  simpa only [List.length_nil, mul_zero, add_zero] using
    sob_qCenterβ wa.softZ vb.softZ uc.softZ hs ht twin h (d := []) (by simp) (x / 2) j

end Hart.Static

theorem avgTrap_rescale [IntegrationTheory] [QuadTheory] {w v u : Orbital} {s t c : K}
    (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (hs : s ≠ 0) (ht : t ≠ 0) (hc : c ≠ 0) :
    avgTrap (c * s) (c * t) w v u =
    avgTrap s t w v u + K.log c • kip2 v w • u := by
  funext y
  simp only [avgTrap, logTrap_mul hw hv hu hs ht hc, Pi.add_apply, smul_add, integralZ_add]
  rw [integralZ_smul_const, Hart.Static.integral_weight, one_smul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
