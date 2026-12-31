module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static.OTame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Pair

/-!
# Individual barriers and ellipticity

Reflecting proof (ADS hmem). Parts:
- Narrow: Narrow receiver: coercivity mechanism at one angle
- Near: Narrow test and quadratic barrier
- Far: Wide receiver: the point-trap comparison
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped OTame OClear ZoomCalc.KGrow
open ZoomCalc Pack
open scoped ComplexConjugate

/-!
## Narrow — Narrow receiver: coercivity mechanism at one angle

ADS hmem, reflecting branch. For the small-width tester, the broad
ground-state source gives the model centered potential. Coercivity
comes from two features:
* a pinning lower bound persisting even far beyond the quadratic
  regime;
* convergence to the quadratic well at oscillator scale.

Here we analyze this at one angle and track errors from changes of
mass or states and also the outer sources. We also control the
commutator with the lowering ladder, for elliptic regularity.

`Tail` packages estimates, both for the model itself and for these
tails/errors which are small compared with that model.

-/

section Narrow

open scoped Backing
variable [Zoom]

theorem act_add (θ : K) (F G v : Orbital) :
    qAct θ (F + G) v = qAct θ F v + qAct θ G v :=
  map_add ((qActLinear θ).flip v) F G

theorem act_sub (θ : K) (F G v : Orbital) :
    qAct θ (F - G) v = qAct θ F v - qAct θ G v :=
  map_sub ((qActLinear θ).flip v) F G

theorem act_real (θ c : K) (F v : Orbital) :
    qAct θ (c • F) v = c • qAct θ F v :=
  ((qActLinear θ).flip v).map_smul_of_tower c F

/-! ### Bounds on tails -/

/-- The field and its gradient controlled with factor `δ`. We also
control the field against the pinning weight. Here `r` is the
receiver width divided by the broad width. -/
structure Tail (J : ℕ) (θ r δ : K) (F : Orbital) : Prop where
  field : QField 10 F
  point (y) : (F y).abs ≲ₖ δ * qPin r y
  act {j : ℕ} {v : Orbital} : j ≤ J → SoftZ v → sob j (qAct θ F v) ≲ₖ δ * r^2 * sob (j+2) v
  grad {j : ℕ} {v : Orbital} : j < J → SoftZ v → ∀ i,
    sob j (qAct θ (qGrad i F) v) ≲ₖ δ * r^2 * sob (j+1) v

variable [Backing] {J j : ℕ} {s t r θ δ : K} {F G w u v : Orbital}

namespace Tail

-- `otame` always synthesizes `Backing`, even where its result might not need it.

set_option linter.unusedSectionVars false in
theorem relax (h : Tail J θ r δ F) {a} (ha : δ ≲ₖ a) : Tail J θ r a F where
  field := h.field
  point y := by otame [h.point y, ha]
  act j v := by otame [h.act j v, ha]
  grad j v i := by otame [h.grad j v i, ha]

theorem add (h : Tail J θ r δ F) (g : Tail J θ r δ G) :
    Tail J θ r δ (F + G) where
  field := h.field.add g.field
  point y := by rw [Pi.add_apply]; otame [h.point y, g.point y]
  act hj hv := by
    rw [act_add]
    otame [h.act hj hv, g.act hj hv,
      soft_qAct h.field hv θ, soft_qAct g.field hv θ]
  grad hj hv i := by
    have e : qGrad i (F + G) = qGrad i F + qGrad i G :=
      funext fun _ => HolAt.difZ_add ⟨_, h.field.hol _⟩ ⟨_, g.field.hol _⟩ _
    rw [e, act_add]
    otame [h.grad hj hv i, g.grad hj hv i,
      soft_qAct (field_qGrad h.field i) hv θ, soft_qAct (field_qGrad g.field i) hv θ]

theorem smul (h : Tail J θ r δ F) (a : K) : Tail J θ r (a*δ) (a • F) where
  field := h.field.smul _
  point y := by rw [Pi.smul_apply]; otame [h.point y]
  act hj hv := by rw [act_real, sob_smulK]; otame [h.act hj hv]
  grad hj hv i := by
    have e : qGrad i (a • F) = a • qGrad i F :=
      funext fun _ => HolAt.difZ_const_smul ⟨_, h.field.hol _⟩ a _
    rw [e, act_real, sob_smulK]
    otame [h.grad hj hv i]

theorem comm (h : Tail J θ r δ F) (hj : j < J) (hv : SoftZ v) (i) :
    sob j (kAnnih 1 i (qAct θ F v) - qAct θ F (kAnnih 1 i v)) ≲ₖ
      δ * r^2 * sob (j+1) v := by
  rw [kAnnih_qAct h.field hv, add_sub_cancel_left, sob_smul, KC.abs_div]
  otame [h.grad hj hv i]

end Tail

/-! ### A contribution from a source -/

omit [Backing] in
theorem pin_mono {a b : K} (h : |a| ≤ |b|) (y) : qPin a y ≤ qPin b y := by
  simp only [qPin, regLog, ← knorm_sq, knorm_smulK, one_pow]
  refine div_le_div_of_nonneg_right (K.log_le_log (by positivity) ?_) (by norm_num)
  have := knorm_nonneg y
  gcongr

omit [Backing] in
theorem axis_norm (i) : knorm (yAxis i) = 1 := by
  rw [knorm, pairZ_pi]
  simp [yAxis, Pi.single_apply]

/-- The commutator field has at most linear growth; at higher
derivatives the width powers alone give the required rate. -/
private theorem grad_bound (hw : SoftZ w) (hu : SoftZ u)
    (hs : s ≠ 0) (ht : t ≠ 0) (hr : |s/t| ≤ 1)
    (f : QField 10 (qPot s t θ w u)) (twin : QTwin w u)
    (hj : j < J) (hJ : 4 ≤ J) (i) :
    QFieldBound j 1 ((s/t)^2 * sob J w * sob J u) (qGrad i (qCPot s t θ w u)) := by
  intro l hl x z
  rw [pow_one]
  by_cases h : l = 0
  · subst l
    simp only [iterZ_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one, qGrad]
    otame [dif_qCPot_upper hw hu hs ht twin θ x (yAxis i), axis_norm i,
      qPin_nonneg (s/t) x, qPin_le (s/t) x, knorm_nonneg x,
      sob_weaker hw hJ, sob_weaker hu hJ]
  let z' : Fin (l+1) → Y := Fin.snoc z (yAxis i)
  have b := iter_qPot hw hu hs ht θ (l+1) (by omega) x z'
  rw [iterZ_succ', Fin.prod_univ_castSucc] at b
  simp only [z', Fin.snoc_last, Fin.snoc_castSucc, axis_norm, mul_one] at b
  have eq : qGrad i (qCPot s t θ w u) = fun y => difZ (qPot s t θ w u) y (yAxis i) := by
    funext y
    unfold qGrad qCPot
    rw [HolAt.difZ_sub ⟨_, f.hol y⟩ (.const _), difZ_const, sub_zero]
  rw [eq]
  have a : |s/t|^(l+1) ≲ₖ |s/t|^2 :=
    .of_le (by positivity) (pow_le_pow_of_le_one (abs_nonneg _) hr (by omega))
  have lo : max (l+1) 4 ≤ J := by omega
  otame [b, a, knorm_nonneg x, sob_weaker hw lo, sob_weaker hu lo]

theorem pot_field (hw : Ceil w) (hu : Ceil u) (ht : t ≠ 0) (hr : |s/t| ≤ 1) :
    QField 10 (qPot s t θ w u) :=
  field_qPot (band_ceiling hw) (band_ceiling hu) (by norm_num) ht
    (.of_mon (by rwa [sub_self, mon_zero])) _

theorem pot_tail (hw : Ceil w) (hu : Ceil u) (hs : s ≠ 0) (ht : t ≠ 0)
    (h : |s/t| ≤ r) (hr : r ≤ 1) (twin : QTwin w u) (hJ : 4 ≤ J) (θ) :
    Tail J θ r (sob J w * sob J u) (qCPot s t θ w u) := by
  have hr' := h.trans hr
  have f := pot_field (θ := θ) hw hu ht hr'
  have fc : QField 10 (qCPot s t θ w u) := f.sub (.const _)
  refine ⟨fc, fun y => ?_, fun {j _} hj hv => ?_, fun hj hv i => ?_⟩
  · otame [qCPot_upper hw.soft hu.soft hs ht twin θ y,
      qPin_nonneg (s/t) y, pin_mono (h.trans (le_abs_self _)) y,
      sob_weaker hw.soft hJ, sob_weaker hu.soft hJ]
  · have lo : max j 4 ≤ J := max_le hj hJ
    have b := sob_qAct fc hv
      (fieldBound_qCPot hw.soft hu.soft hs ht twin hr' θ j) θ
    otame [b, h, sob_weaker hw.soft lo, sob_weaker hu.soft lo]
  · otame [sob_qAct (field_qGrad fc i) hv
      (grad_bound hw.soft hu.soft hs ht hr' f twin hj hJ i) θ, h]

/-! ### Model (broad ground-state source) -/

omit [Backing] in
/-- An orthogonal map between points of the same radius. -/
theorem orth_exists {x y : Y} (h : pairZ x x = pairZ y y) :
    ∃ R, KOrth R ∧ R x = y := by
  by_cases eq : x = y
  · exact ⟨_, KOrth.id, eq⟩
  let d := x - y
  have hd : pairZ d d ≠ 0 :=
    knorm_sq d ▸ pow_ne_zero 2 (knorm_eq_zero.not.mpr (sub_ne_zero.mpr eq))
  let c (z) := 2 * pairZ d z / pairZ d d
  have e : c x = 1 := by
    unfold c
    rw [div_eq_one_iff_eq hd]
    simp only [d, pairZ_sub_left, pairZ_sub_right, h, pairZ_comm y x]
    ring
  refine ⟨fun z => z - c z • d, fun a b => ?_, by simp [e, d]⟩
  simp only [pairZ_sub_left, pairZ_sub_right, pairZ_smul_left, pairZ_smul_right,
    pairZ_comm a d, c]
  field_simp
  ring

open Point

theorem ground_ceil : Ceil ground := Species.broad.template_good.gal

theorem ground_soft : SoftZ ground := ground_ceil.soft

theorem ground_sob (j) : sob j ground ≲ₖ 1 := Species.broad.template_sob j

theorem ground_orth {e : Y → Y} (he : KOrth e) (y) : ground (e y) = ground y :=
  Spectral.radial (he y y)

theorem ground_even (y) : ground (-y) = ground y :=
  Spectral.radial (by simp [pairZ_neg_left, pairZ_neg_right])

theorem ground_rot_radial (θ) {x y : Y} (e : knorm x = knorm y) :
    qRot θ ground x = qRot θ ground y := by
  obtain ⟨R, h, rfl⟩ := orth_exists (x := x) (y := y) (by rw [← knorm_sq, ← knorm_sq, e])
  have g : ground ∘ R = ground := funext (ground_orth h)
  exact congrFun (by simpa only [g] using qRot_orth ground_soft h θ :
    qRot θ ground = qRot θ ground ∘ R) x

/-- Model field. -/
def core (s t θ : K) : Orbital := qCPot s t θ ground ground

theorem core_lower (hs : s ≠ 0) (ht : t ≠ 0) (θ y) :
    0 ≤ (core s t θ y).re ∧ qPin (s/t) y ≲ₖ (core s t θ y).re :=
  qCPot_lower ground_soft hs ht
    (fun _ _ e => by rw [qCross, qCross, ground_rot_radial _ e])
    (ground_sob _) (Apex.peak.origin _).2 y

theorem core_tail (hs : 0 < s) (ht : 0 < t) (hr : s/t ≤ 1) (hJ : 4 ≤ J) (θ) :
    Tail J θ (s/t) 1 (core s t θ) :=
  have a : ∀ y, ground (-y) = (1 : K) • ground y := by simp [ground_even]
  (pot_tail ground_ceil ground_ceil hs.ne' ht.ne'
    (abs_of_pos (div_pos hs ht)).le hr ⟨1, one_pow _, a, a⟩ hJ θ).relax
    (by otame [ground_sob J])

omit [Backing] in
private theorem one_width : |(1:K) / 1| ≤ 1 := by simp

theorem core_ref (θ) : Tail 4 θ 1 1 (core 1 1 θ) := by
  simpa only [div_one] using core_tail zero_lt_one zero_lt_one (by simp) le_rfl θ

theorem quad_field (θ) : QField 10 (quad θ) := by
  let V := qPot 1 1 θ ground ground
  have f : QField 10 V := pot_field ground_ceil ground_ceil one_ne_zero one_width
  have e : quad θ = qTaylor 4 V - (fun _ => V 0) := by
    funext y
    simp only [Pi.sub_apply, V, Apex.peak.taylor one_ne_zero one_ne_zero,
      div_one, one_pow, one_smul, add_sub_cancel_left]
  rw [e]
  exact (field_qTaylor f 10 4).sub (.const _)

theorem quad_lifts : Lifts (Function.uncurry quad) := by
  change Lifts (fun x : K × Y =>
    (K.pi * (qRot (-x.1) ground 0).abs ^ 2 * pairZ x.2 x.2 / 2) • (1 : KC))
  oclear (width := 10) [band_ceiling ground_ceil, show (0:ℝ) ≤ 10 by norm_num,
    two_ne_zero (α := K)]

theorem core_taylor (hs : s ≠ 0) (ht : t ≠ 0) (hr : |s/t| ≤ 1)
    (hv : SoftZ v) (θ j) :
    sob j (qAct θ (core s t θ) v - (s/t)^2 • qAct θ (quad θ) v) ≲ₖ
      (s/t)^4 * sob (j+4) v := by
  let V := qPot s t θ ground ground
  have f : QField 10 V := pot_field ground_ceil ground_ceil ht hr
  have b := sob_qAct (f.sub (field_qTaylor f 10 4)) hv
    (fieldBound_qPot_tail ground_soft ground_soft hs ht hr 4 (by decide) θ j) θ
  have e : V - qTaylor 4 V = core s t θ - (s/t)^2 • quad θ := by
    funext y
    simp only [Pi.sub_apply, V, Apex.peak.taylor hs ht, Pi.smul_apply, core, qCPot, sub_sub]
  rw [e, act_sub, act_real] at b
  otame [b, ground_sob (max (max j 4) 4)]

/-! ### Focal estimates -/

/-- Estimates on a field after centering and dividing by the
squared width ratio. For `lower`, `core 1 1` is just a convenient
reference field matched to the point-trap energy at high levels. -/
structure Focused (J : ℕ) (θ δ : K) (F : Orbital) : Prop where
  tiny : δ ≺ₖ 1
  field : QField 10 F
  lower (y) : 0 ≤ (F y).re ∧ (core 1 1 θ y).re ≲ₖ (F y).re
  bound {j : ℕ} {v : Orbital} : j ≤ J → SoftZ v →
    sob j (qAct θ F v) ≲ₖ sob (j+2) v
  comm {j : ℕ} {v : Orbital} : j < J → SoftZ v → ∀ i,
    sob j (kAnnih 1 i (qAct θ F v) - qAct θ F (kAnnih 1 i v)) ≲ₖ sob (j+1) v
  model {j : ℕ} {v : Orbital} : j ≤ J → SoftZ v →
    sob j (qAct θ F v - qAct θ (quad θ) v) ≲ₖ δ * sob (j+4) v

omit [Backing] in
private theorem lower_pert {a b : K}
    (h : 0 ≤ b) (e : a - b ≺ₖ₀ b) : 0 ≤ a ∧ b ≲ₖ a := by
  rcases klittle_iff.mp e with eq | tiny
  · obtain rfl := sub_eq_zero.mp eq
    exact ⟨h, .rfl⟩
  · have lt := tiny.lt
    rw [abs_of_nonneg h] at lt
    exact ⟨by linarith only [(abs_lt.mp lt).1], by kgrow [tiny]⟩

private theorem pert_pin (hs : 0 < s) (ht : 0 < t) (hr : |s/t| ≤ 1)
    (hd : δ ≺ₖ 1) (y)
    (point : (((s/t)^2 • F - core s t θ) y).abs ≲ₖ δ * qPin (s/t) y) :
    0 ≤ (F y).re ∧ (core 1 1 θ y).re ≲ₖ (F y).re := by
  obtain ⟨lo, b⟩ := core_lower hs.ne' ht.ne' θ y
  have p : 0 < (s/t)^2 := by positivity
  have e : (s/t)^2 * (F y).re - (core s t θ y).re ≺ₖ₀ (core s t θ y).re := by
    simp only [Pi.sub_apply, Pi.smul_apply] at point
    rw [← KC.smul_re, ← KC.sub_re]
    otame [point, b, hd]
  obtain ⟨l, h⟩ := lower_pert lo e
  refine ⟨nonneg_of_mul_nonneg_right l p, ?_⟩
  otame [(core_ref θ).point y, qPin_nonneg 1 y, qPin_lower hr y, b, p, h]

/-- For `F` close after scaling back to the core field. -/
theorem focused (hs : 0 < s) (ht : 0 < t) (hJ : 4 ≤ J)
    (hd : δ ≺ₖ 1) (rate : (s/t)^2 ≲ₖ δ)
    (err : Tail J θ (s/t) δ ((s/t)^2 • F - core s t θ)) :
    Focused J θ δ F := by
  have p : 0 < (s/t)^2 := by positivity
  have hr : |s/t| ≤ 1 := by kgrow [rate, hd]
  have c := core_tail hs ht (le_trans (le_abs_self _) hr) hJ θ
  have f := ((err.relax hd.bound).add c).smul (((s/t)^2)⁻¹)
  rw [mul_one, sub_add_cancel, inv_smul_smul₀ p.ne'] at f
  refine ⟨hd, f.field, fun y => pert_pin hs ht hr hd y (err.point y),
    fun hj hv => ?_, fun hj hv i => ?_, fun {j v} hj hv => ?_⟩
  · otame [f.act hj hv]
  · otame [f.comm hj hv i]
  · let X := qAct θ ((s/t)^2 • F - core s t θ) v
    let Y := qAct θ (core s t θ) v - (s/t)^2 • qAct θ (quad θ) v
    have e : qAct θ F v - qAct θ (quad θ) v = ((s/t)^2)⁻¹ • (X + Y) := by
      rw [eq_inv_smul_iff₀ p.ne', smul_sub]
      dsimp only [X, Y]
      rw [act_sub, act_real, sub_add_sub_cancel]
    have xs : SoftZ X := soft_qAct err.field hv _
    have ys : SoftZ Y :=
      soft_sub (soft_qAct c.field hv _) (soft_real (soft_qAct (quad_field θ) hv _) _)
    rw [e]
    otame [err.act hj hv, core_taylor hs.ne' ht.ne' hr hv θ j,
      sob_weaker hv (by omega : j+2 ≤ j+4), rate]

/-! ### Integration in growth inequalities -/

section
variable {α R : Type} [Reps α R] {μ : MeasureZ α} [μ.Pos] {f g : α → K} {b : Ultra.Budget}

/-- Pass a growth bound to integrals. `a` witnesses nontriviality
(needed here just when the integral of `g` vanishes). -/
theorem int_bound {a : K} (ha : 1 ≺ₖ[b] a)
    (hf : IntegrableZ f μ) (hg : IntegrableZ g μ)
    (h : ∀ x ∈ μ.set, 0 ≤ g x ∧ f x ≲ₖ[b] g x) :
    integralZ μ f ≲ₖ[b] integralZ μ g := by
  have le (c : K) (hc : 1 ≺ₖ[b] c) :
      |integralZ μ f| ≤ |c| * integralZ μ g := by
    refine (abs_integralZ_le_integralZ_abs hf).trans ?_
    rw [← integralZ_const_mul]
    refine integralZ_mono (hf.comp (g := abs) (.abs .id) abs_zero)
      (hg.mul_left (.const _)) ?_
    intro x hx
    by_contra! lt
    otame [hc, lt, (h x hx).1, (h x hx).2]
  by_contra no
  have sm : integralZ μ g ≺ₖ[b] integralZ μ f := no
  have pos := abs_pos.mpr sm.nz
  have gp := pos_of_mul_pos_right (pos.trans_le (le a ha)) (abs_nonneg _)
  have half := le (integralZ μ f / 2 / integralZ μ g) (by otame [sm, gp])
  rw [abs_div, abs_of_pos gp, div_mul_cancel₀ _ gp.ne', abs_div,
    abs_of_pos (show (0:K) < 2 by norm_num)] at half
  linarith only [pos, half]

theorem int_pos_bound (hf : IntegrableZ f μ) (hg : IntegrableZ g μ)
    (h : ∀ x ∈ μ.set, 0 ≤ g x ∧ f x ≲ₖ g x) :
    0 ≤ integralZ μ g ∧ integralZ μ f ≲ₖ integralZ μ g :=
  ⟨integralZ_nonneg hg (fun x hx => (h x hx).1),
    int_bound (a := halo) (by otame [halo_mist]) hf hg h⟩
end

/-! ### Scores -/

theorem phase_score (f : QField 10 F) (hv : SoftZ v) (θ) :
    score (qAct θ F) v = ∫ᶻ y, (qCross θ v v y).re * (F y).re := by
  rw [score, kip2_qAct f hv hv, re_integralZ]
  refine integralZ_congr fun y _ => ?_
  simp [qCross]
  left
  ring

private theorem phase_integrable (f : QField 10 F) (hv : SoftZ v) (θ) :
    IntegrableZ (fun y => (qCross θ v v y).re * (F y).re) volumeZ :=
  let hc := (soft_qCross hv hv θ).integrableZ
  (hc.comp (g := KC.re) (.re .id) (by simp)).mul_right ((f.lifts.re).restrict _)

theorem Focused.score_lower (h : Focused J θ δ F) (hv : SoftZ v) :
    0 ≤ score (qAct θ F) v ∧
    score (qAct θ (core 1 1 θ)) v ≲ₖ score (qAct θ F) v := by
  have c := (core_ref θ).field
  rw [phase_score h.field hv, phase_score c hv]
  refine int_pos_bound (phase_integrable c hv θ) (phase_integrable h.field hv θ)
    (fun y _ => ⟨mul_nonneg ?_ (h.lower y).1, (KBound.refl _).mul (h.lower y).2⟩)
  simp [qCross, ← pow_two]
  positivity

/-! ### Integration in angle

Take an angle-dependent field. Integrate the conclusions above.
A rate too may depend on angle; we may then bound an average by
sampling at some angle.
-/

def wtX (x : K) : K := 1 - K.cos x

/-- Trap given by an angular family of fields. -/
def trap (V : K → Orbital) (v : Orbital) : Orbital :=
  oint circleZ fun x => wtX x • qAct (x/2) (V x) v

structure Scene (V : K → Orbital) : Prop where
  field (x) : QField 10 (V x)
  lifts : Lifts (Function.uncurry V)

def unitCore (x : K) : Orbital := core 1 1 (x/2)

omit [Backing] in
theorem wtX_nonneg (x : K) : 0 ≤ wtX x :=
  sub_nonneg.mpr ((abs_le.mp (K.abs_cos_le_one x)).2)

omit [Backing] in
theorem wtX_bound (x : K) : wtX x ≲ₖ 1 := by
  have c : K.cos x ≲ₖ 1 := .of_abs_le (by rw [abs_one]; exact K.abs_cos_le_one _)
  exact (.refl _ : (1:K) ≲ₖ 1).sub c

/-- Joint lifting in the circle and space variables. -/
theorem lifts_cpot {b θ : K → K} {w : K → Orbital}
    (cw : Clear 10 w) (lb : Lifts b) (lt : Lifts θ) (hb : ∀ x, b x ≠ 0) (s : K) :
    Lifts (Function.uncurry fun x => qCPot s (b x) (θ x) (w x) (w x)) := by
  have l := liftsOn_qPot cw.lifts cw.lifts cw.band cw.band (.const s) lb lt (fun x _ => hb x)
  rw [Set.univ_prod_univ] at l
  exact l.sub (l.comp (.pair LiftsOn.id.fst (.const 0)) (fun _ _ => trivial))

theorem scene_core : Scene unitCore where
  field _ := (core_ref _).field
  lifts := lifts_cpot (.const (band_ceiling ground_ceil)) (.const 1)
    (.div .id (.const _) (fun _ _ => two_ne_zero)) (fun _ => one_ne_zero) 1

omit [Backing] in
private theorem reparam {v : K → Orbital} (l : Lifts (Function.uncurry v))
    {r : K → K} (lr : Lifts r) : Lifts (Function.uncurry fun x => v (r x)) :=
  l.comp (show Lifts (fun x : K × Y => (r x.1, x.2)) by oclear) (fun _ _ => trivial)

theorem scene_quad : Scene (fun x => quad (x/2)) where
  field _ := quad_field _
  lifts := reparam quad_lifts (by oclear [two_ne_zero (α := K)])

omit [Backing] in
theorem band10_up (hv : SoftZ v) : ∃ p : ℝ, 10 ≤ p ∧ Band p v :=
  let ⟨q, h⟩ := hv
  ⟨_, le_max_left 10 q, h.mono (le_max_right ..) (le_max_right ..)⟩

variable {V : K → Orbital} {p : ℝ}

namespace Scene

theorem clear (h : Scene V) (hp : 10 ≤ p) (hv : Band p v) :
    ClearOn p (fun x => wtX x • qAct (x/2) (V x) v) circleZ.set := by
  refine .smul (by unfold wtX; oclear) ?_
  refine ⟨?_, fun x _ => band_qAct ((h.field x).mono hp) hv (by linarith only [hp]) _⟩
  have c : ClearOn p (fun _ => v) circleZ.set := .const hv
  exact liftsOn_qAct (h.lifts.restrict _) c.lifts (fun x _ => h.field x) c.band
    (.div .id (.const 2) (fun _ _ => two_ne_zero))

theorem soft (h : Scene V) (hv : SoftZ v) : SoftZ (trap V v) :=
  let ⟨_, hp, b⟩ := band10_up hv
  (h.clear hp b).band_oint.softZ

theorem score_eq (h : Scene V) (hv : SoftZ v) :
    score (trap V) v = ∫ᶻ x, (kip2 v (wtX x • qAct (x/2) (V x) v)).re ∂circleZ := by
  obtain ⟨_, hp, b⟩ := band10_up hv
  rw [score, trap, (h.clear hp b).kip2_oint hv.lifts, re_integralZ]

theorem int_score (h : Scene V) (hv : SoftZ v) :
    IntegrableZ (fun x => (kip2 v (wtX x • qAct (x/2) (V x) v)).re) circleZ := by
  obtain ⟨p, hp, b⟩ := band10_up hv
  refine LiftsOn.integrableZ ?_
  oclear (width := p) [h.clear hp b]

end Scene

theorem soft_Q (hv : SoftZ v) : SoftZ (Q v) := scene_quad.soft hv

/-! ### Comparison at unit scale -/

private theorem unit_trap (hv : SoftZ v) :
    trap unitCore v = shade0 1 1 ground ground v := by
  simp only [shade0_eq,
    qCenterβ_nil ground_soft ground_soft hv one_ne_zero one_ne_zero]
  rfl

theorem tight_unit : Tight (trap unitCore) := by
  intro v hv b
  let Y := shade 1 1 ground ground v
  have ym : SoftZ Y := soft_shade ground_soft ground_soft hv one_ne_zero one_ne_zero
  have y : knorm2 Y ≲ₖ knorm2 v := by
    have fee : qFee (1/1) ≲ₖ 1 := by otame [qFee_sqrt (1/1)]
    otame [sob_shade ground_soft ground_soft hv one_ne_zero one_ne_zero .zero,
      ground_sob (max 0 4), fee]
  have e : H v = trap unitCore v - Y + (energy ground) • v := by
    simp only [unit_trap hv, Y, shade0, shade, centerOne_eq ground_soft ground_soft,
      Spectral.eigen, K.log_one, zero_smul, add_zero,
      kip2_real_right, Spectral.unit, one_smul]
    rw [smul_assoc, one_smul]
    abel
  rw [energy, e, kip2_add_right, kip2_sub_right, kip2_real_right,
    KC.add_re, KC.sub_re, KC.smul_re, ip_sq hv]
  unfold score at b
  otame [b, y, Spectral.bound]

structure Lens (J : ℕ) (D : K → K) (V : K → Orbital) : Prop where
  lifts : Lifts (Function.uncurry V)
  focus (x) : Focused J (x/2) (D x) (V x)

namespace Lens
variable {D : K → K} (h : Lens J D V)
include h

omit [Backing] in
theorem scene : Scene V :=
  ⟨fun x => (h.focus x).field, h.lifts⟩

/-- Comparison with the unit-scale problem. -/
theorem lower (hv : SoftZ v) :
    0 ≤ score (trap V) v ∧ score (trap unitCore) v ≲ₖ score (trap V) v := by
  rw [h.scene.score_eq hv, scene_core.score_eq hv]
  refine int_pos_bound (scene_core.int_score hv) (h.scene.int_score hv) ?_
  intro x _
  simp only [kip2_real_right, KC.smul_re]
  obtain ⟨lo, b⟩ := (h.focus x).score_lower hv
  exact ⟨mul_nonneg (wtX_nonneg _) lo, (KBound.refl _).mul b⟩

theorem tight : Tight (trap V) :=
  fun v hv b => tight_unit v hv ((h.lower hv).2.trans b)

theorem bound (hv : SoftZ v) (hj : j ≤ J) :
    sob j (trap V v) ≲ₖ sob (j+2) v := by
  obtain ⟨_, hp, b⟩ := band10_up hv
  obtain ⟨x, -, le⟩ := sob_oint_sample (h.scene.clear hp b) j
  rw [sob_smulK] at le
  unfold trap
  otame [le, wtX_bound x, (h.focus x).bound hj hv]

theorem model (hv : SoftZ v) (hj : j ≤ J) :
    ∃ x, sob j (trap V v - Q v) ≲ₖ D x * sob (j+4) v := by
  obtain ⟨_, hp, b⟩ := band10_up hv
  obtain ⟨x, -, le⟩ := sob_oint_sample
    ((h.scene.clear hp b).sub (scene_quad.clear hp b)) j
  rw [oint_sub, ← smul_sub, sob_smulK] at le
  refine ⟨x, (KBound.of_le (sob_nonneg ..) le).trans ?_⟩
  otame [(h.focus x).model hj hv, wtX_bound x]

theorem ladder (hj : j < J) : Ladder j (trap V) := by
  intro v hv i
  obtain ⟨_, hp, b⟩ := band10_up hv
  have c := h.scene.clear hp b
  have a := c.clearAnnih 1 i
  have eq : kAnnih 1 i (trap V v) = oint circleZ
      (fun x => kAnnih 1 i (wtX x • qAct (x/2) (V x) v)) :=
    (packetOp_kAnnih 1 i).integralZ c.band c.lifts
      (.of_compact MeasureZ.Finite.compact_set _ _) a.band a.lifts
  have d := h.scene.clear hp (phaseBand_kAnnih 1 i b)
  obtain ⟨x, -, le⟩ := sob_oint_sample (a.sub d) j
  rw [eq]
  rw [oint_sub, (packetOp_kAnnih 1 i).map_real (soft_qAct (h.scene.field x) hv _),
    ← smul_sub, sob_smulK] at le
  refine (KBound.of_le (sob_nonneg ..) le).trans ?_
  otame [(h.focus x).comm hj hv i, wtX_bound x]

end Lens

end Narrow

/-!
## Near — Narrow test and quadratic barrier

ADS hmem, reflecting. The estimate for a narrow receiver, used
on the narrow main and satellite species and also for tester widths.
We apply the focused-field estimates, giving an elliptic estimate
for the centered trap divided by the squared width ratio. We
establish a barrier close to the limiting gap on the squeezed
state's complement, using a rank-one adjustment for the squeezed direction.

The Galerkin sphere principle lets us make this last estimate
even though the quadratic approximation doesn't hold in operator
norm on high modes. A minimizer will be low by ellipticity.

`Stage` below records control to *some* finite number of orders;
this will also be used when constructing exact stationary states.
-/

section Near

open scoped Backing
variable [Zoom]

/-- Species on the side opposite `b`. -/
def opp (P b : Bool) := (active P).filter (·.side ≠ b)

/-- Stage data (without stationarity): hypotheses on active carriers
in a chamber `P, p`, up to some Sobolev index `J`. -/
structure Stage (P : Bool) (p : Pairing) (u : States) (J : ℕ) : Prop where
  S : p.Sound P
  level : 12 ≤ J
  gal {i} : i ∈ active P → ∀ ψ, Ceil (u i ψ)
  unit {i} : i ∈ active P → ∀ ψ, kip2 (u i ψ) (u i ψ) = 1
  center {i} : i ∈ active P → ∀ ψ, Centered i (u i ψ)
  near {i} : i ∈ active P → ∀ ψ, sob J (u i ψ - i.template) ≺ₖ 1
  lifts {i} : i ∈ active P → Lifts (Function.uncurry (u i))

section
omit [Zoom]
variable {P b : Bool} {i : Species}

theorem opp_active (h : i ∈ opp P b) : i ∈ active P := (Finset.mem_filter.mp h).1

theorem opp_side (h : i ∈ opp P b) : i.side = !b := by
  rw [opp, filter_opposite] at h
  exact eq_of_beq (Finset.mem_filter.mp h).2

theorem opp_cases (h : i ∈ opp P b) :
    i = .main (!b) ∨ (P = false ∧ ∃ o : Bool, i = .outer (!b, o)) := by
  rw [opp, filter_opposite] at h
  cases P
  · rw [filter_active_false] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h.imp_right (fun e => ⟨rfl, e.elim (fun r => ⟨_, r⟩) (fun r => ⟨_, r⟩)⟩)
  · rw [filter_active_true] at h
    exact .inl (Finset.mem_singleton.mp h)

theorem sum_opp_true {M : Type*} [AddCommMonoid M] (b) (f : Species → M) :
    ∑ i ∈ opp true b, f i = f (.main (!b)) := by
  rw [opp, filter_opposite, sum_filter_active_true]

theorem sum_opp_false {M : Type*} [AddCommMonoid M] (b) (f : Species → M) :
    ∑ i ∈ opp false b, f i =
      f (.main (!b)) + (f (.outer (!b, false)) + f (.outer (!b, true))) := by
  rw [opp, filter_opposite, sum_filter_active_false]

end

variable [Backing] {P : Bool} {p : Pairing} {u : States} {i : Species} {J j : ℕ}
  {ψ s : K} {v w : Orbital}

theorem template_ceil (i : Species) : Ceil i.template := i.template_good.gal

/- Total parity (same as vertical parity on centered states). -/

def Match (i : Species) (v : Orbital) : Prop :=
  ∀ y, v (-y) = i.parity • v y

omit [Backing] in
theorem center_match (hv : Centered i v) : Match i v := by
  intro y
  rw [show -y = axis 0 (axis 1 y) by
    funext j; fin_cases j <;> simp [axis, axisSign]]
  change mirror 0 v (axis 1 y) = _
  rw [hv.mirror0]
  exact congrFun hv.mirror1 y

omit [Backing] in
theorem Match.sub (hv : Match i v) (hw : Match i w) : Match i (v-w) :=
  fun y => by rw [Pi.sub_apply, hv, hw, ← smul_sub]; rfl

omit [Backing] in
theorem Match.twin (hv : Match i v) (hw : Match i w) : QTwin v w :=
  ⟨_, by unfold Species.parity; split <;> norm_num, hv, hw⟩

theorem template_match (i : Species) : Match i i.template :=
  center_match i.template_centered

theorem stage_of_shapes (hp : p.Sound P) (hu : ActiveShape P u) (hj : 12 ≤ J) :
    Stage P p u J where
  S := hp
  level := hj
  gal hi ψ := (hu.good hi ψ).gal
  unit hi ψ := (hu.good hi ψ).unit
  center hi ψ := (hu.good hi ψ).centered
  near hi ψ := (hu.good hi ψ).approx _
  lifts := hu.lifts

namespace Stage
variable (h : Stage P p u J)
include h

omit [Backing] in
theorem high : 4 ≤ J := le_trans (by decide) h.level

omit [Backing] in
theorem soft (hi : i ∈ active P) (ψ) : SoftZ (u i ψ) :=
  (h.gal hi ψ).soft

theorem clear (hi : i ∈ active P) : Clear 10 (u i) :=
  ⟨(h.lifts hi).restrict _, fun ψ _ => band_ceiling (h.gal hi ψ)⟩

theorem covered : Covered P 10 u := fun _ hi => h.clear hi

omit [Backing] in
theorem match_species (hi : i ∈ active P) (ψ) : Match i (u i ψ) :=
  center_match (h.center hi ψ)

theorem approx (hi : i ∈ active P) (ψ) (hj : j ≤ J) :
    sob j (u i ψ - i.template) ≺ₖ 1 :=
  (sob_weaker (soft_sub (h.soft hi ψ) i.template_soft) hj).trans_strict (h.near hi ψ)

theorem close (hi : i ∈ active P) (ψ) : knorm2 (u i ψ - i.template) ≺ₖ 1 :=
  (norm_weaker (soft_sub (h.soft hi ψ) i.template_soft) J).trans_strict (h.near hi ψ)

theorem bound (hi : i ∈ active P) (ψ) (hj : j ≤ J) : sob j (u i ψ) ≲ₖ 1 := by
  rw [← sub_add_cancel (u i ψ) i.template]
  otame [h.soft hi ψ, i.template_soft, h.approx hi ψ hj, i.template_sob j]

theorem lower (hj : 12 ≤ j) (hle : j ≤ J) : Stage P p u j :=
  { h with level := hj, near := fun hi ψ => h.approx hi ψ hle }

omit [Backing] in
theorem width_pos (hi : i ∈ active P) (ψ) : 0 < p.width i ψ :=
  h.S.width_pos (present_of_active hi) ψ

theorem form (hs : 0 < s) (hc : Price 0 s) (b ψ) :
    Form (p.potential P u u b s ψ) where
  adj hv hw := h.S.adj_potential h.covered h.covered hw hv hs.ne' b ψ
  clear hp hv := h.S.clear_potential (by norm_num) (le_trans (by norm_num) hp)
    h.covered h.covered hv (.const s) (.const ψ) (fun _ _ => hs.ne')
    (fun _ _ => hc.mono (sub_nonpos.mpr hp)) b

end Stage

/-! ### Applying the focal estimates -/

open Point

private def screenField (P : Bool) (p : Pairing) (u : States) (s ψ x : K) : Orbital :=
  ((s/p.screen)^2)⁻¹ • ∑ i ∈ opp P false,
    p.m i (ψ-x) • qCPot s (p.width i (ψ-x)) (x/2) (u i (ψ-x)) (u i (ψ-x))

/-- Rate in the small-width test. -/
def nearRate (p : Pairing) (u : States) (J : ℕ) (s α : K) : K :=
  (s/p.screen)^2 + mu + sob J (u .broad α - ground)

omit [Backing] in
theorem opp_broad_σ (hi : i ∈ opp P false) : -i.σ = 1 := by
  simp [Species.σ, opp_side hi]

omit [Backing] in
theorem eq_re_one_of_conj {z : KC} (h : conj z = z) : z = z.re • (1:KC) := by
  have e := congrArg KC.im h
  rw [KC.conj_im] at e
  apply KC.ext
  · simp
  · simp; linarith

/-- Subtracting the field at zero is scalar centering. -/
theorem centered_act {t} (hw : SoftZ w) (hv : SoftZ v)
    (hs : s ≠ 0) (ht : t ≠ 0) (θ) :
    qAct θ (qCPot s t θ w w) v =
      logTrap s t θ w w v - (qPot 1 t θ w w 0).re • v := by
  have e := conj_qPot hw hw one_ne_zero ht θ 0
  rw [← qCenterβ_nil hw hw hv hs ht, qCenterβ, logTrapβ_nil,
    ← qPot_zero hw hw one_ne_zero ht]
  conv_lhs => rw [eq_re_one_of_conj e, smul_assoc, one_smul]

omit [Backing] in
private theorem act_screen (P p u s ψ x v) :
    wtX x • qAct (x/2) (screenField P p u s ψ x) v =
      ((s/p.screen)^2)⁻¹ • ∑ i ∈ opp P false,
        (wtX x * p.m i (ψ-x)) •
        qAct (x/2) (qCPot s (p.width i (ψ-x)) (x/2) (u i (ψ-x)) (u i (ψ-x))) v := by
  rw [screenField, act_real, smul_comm (wtX x)]
  have e (l) (f : Species → Orbital) :
      qAct (x/2) (∑ i ∈ l, f i) v = ∑ i ∈ l, qAct (x/2) (f i) v :=
    map_sum ((qActLinear _).flip v) _ _
  rw [e, Finset.smul_sum]
  simp only [act_real, mul_smul]

namespace Stage

variable (h : Stage P p u J) (hs : 0 < s)
include h

include hs in
private theorem trap_eq (hv : SoftZ v) :
    trap (screenField P p u s ψ) v = p.smallTarget P u s ψ v := by
  simp only [trap, act_screen]
  rw [oint_smul, oint_sum, Pairing.smallTarget, Pairing.potential, Pairing.center,
    Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun i hi => ?_)
  funext y
  rw [oint_apply, Pi.sub_apply, Pi.smul_apply, Pairing.fromOne,
    ← integralZ_smul_const, ← integralZ_sub]
  have a := opp_active hi
  refine integralZ_congr fun x _ => ?_
  rw [centered_act (h.soft a _) hv hs.ne' (h.width_pos a _).ne', opp_broad_σ hi, one_mul,
    smul_sub, smul_smul]
  rfl

private theorem lifts_screen : Lifts (Function.uncurry (screenField P p u s ψ)) := by
  have term (i) (a : i ∈ active P) :
      Lifts (Function.uncurry fun x =>
        qCPot s (p.width i (ψ-x)) (x/2) (u i (ψ-x)) (u i (ψ-x))) := by
    exact lifts_cpot
      (w := fun x => u i (ψ-x)) (by oclear [h.clear a])
      (b := fun x => p.width i (ψ-x)) (by oclear [h.S.width_lifts (present_of_active a)])
      (.div .id (.const 2) (fun _ _ => two_ne_zero))
      (fun _ => (h.width_pos a _).ne') _
  change Lifts (fun x : K × Y => screenField P p u s ψ x.1 x.2)
  simp only [screenField, Pi.smul_apply, Finset.sum_apply]
  refine LiftsOn.smul (.const _) (LiftsOn.sum (fun i hi => ?_))
  have a := opp_active hi
  exact .smul (by oclear [(h.S.mass a).lifts]) (term i a)

end Stage

private theorem broad_tail {t c d : K} (hs : 0 < s) (ht : 0 < t) (hr : s/t ≤ 1)
    (hJ : 4 ≤ J) (hv : Ceil v) (tv : Match .broad v) (bv : sob J v ≲ₖ 1)
    (ev : sob J (v - ground) ≲ₖ d) (hc : c - 1 ≲ₖ d) (θ) :
    Tail J θ (s/t) d (c • qCPot s t θ v v - core s t θ) := by
  have tg : Match .broad ground := template_match .broad
  have b {a w} (ha : Ceil a) (hw : Ceil w) (tw : QTwin a w) :=
    pot_tail ha hw hs.ne' ht.ne' (abs_of_pos (div_pos hs ht)).le hr tw hJ θ
  have td := tv.sub tg
  have vd := hv.sub ground_ceil
  have e : c • qCPot s t θ v v - core s t θ =
      (c - 1) • qCPot s t θ v v + qCPot s t θ (v-ground) v +
      qCPot s t θ ground (v-ground) := by
    simp only [core, ← qCPotLinear_apply, map_sub, LinearMap.sub_apply, sub_smul, one_smul]
    abel
  rw [e]
  refine .add (.add (((b hv hv (tv.twin tv)).smul (c-1)).relax ?_)
    ((b vd hv (td.twin tv)).relax ?_)) ((b ground_ceil vd (tg.twin td)).relax ?_)
  · otame [hc, bv]
  · otame [ev, bv]
  · otame [ground_sob J, ev]

namespace Stage
variable (h : Stage P p u J) (hs : 0 < s) (hn : s ≺ₖ p.screen)
include h

omit [Backing] in
private theorem weight_adj (α) :
    let a := (p.screen / p.width .broad α)^2
    a ≲ₖ 1 ∧ a * p.m .broad α - 1 ≲ₖ mu := by
  let t := p.width .broad α
  let y := p.screen
  have ht : t ≐ₖ y := h.S.width_broad α
  have et : t - y ≲ₖ tol * y := h.S.width_near (broad_active _) α
  have hp : 0 < t := h.width_pos (broad_active _) α
  let a := (y/t)^2
  have ae : a-1 ≲ₖ mu := by
    unfold a
    rw [show (y/t)^2 - 1 = -(t - y)*(t+y)/t^2 by field_simp; ring]
    kgrow [et, ht, tol_mu]
  have al : a ≲ₖ 1 := by kgrow [ae, mu_tiny]
  change a ≲ₖ 1 ∧ a * p.m .broad α - 1 ≲ₖ mu
  refine ⟨al, ?_⟩
  have m : p.m .broad α - 1 ≲ₖ mu := h.S.mass_main true α
  rw [show a * p.m .broad α - 1 = a * (p.m .broad α - 1) + (a-1) by ring]
  exact (al.mul_left m).add ae

include hn
omit [Backing] in
theorem tiny_rate (α) : nearRate p u J s α ≺ₖ 1 := by
  unfold nearRate
  have b : sob J (u .broad α - ground) ≺ₖ 1 := h.near (broad_active _) α
  kgrow [hn, b, mu_tiny]

include hs
private theorem lens (ψ) :
    Lens J (fun x => nearRate p u J s (ψ-x)) (screenField P p u s ψ) := by
  refine ⟨h.lifts_screen, fun x => ?_⟩
  let α := ψ-x
  let θ := x/2
  let t := p.width .broad α
  let a := (p.screen/t)^2
  let d := nearRate p u J s α
  have ht : 0 < t := h.width_pos (broad_active _) α
  have ht' : t ≐ₖ p.screen := h.S.width_broad α
  have hr : s/t ≤ 1 := by kgrow [ht', hn]
  obtain ⟨al, ae⟩ : a ≲ₖ 1 ∧ a * p.m .broad α - 1 ≲ₖ mu := h.weight_adj α
  have mur : mu ≲ₖ d := by unfold d nearRate; otame [mu_pos]
  have r : (s/t)^2 ≲ₖ d := by unfold d nearRate; otame [mu_pos, ht']
  let term (i) :=
    (a * p.m i α) • qCPot s (p.width i α) θ (u i α) (u i α)
  have main : Tail J θ (s/t) d (term .broad - core s t θ) :=
    let b := broad_active P
    broad_tail hs ht hr h.high (h.gal b α) (h.match_species b α) (h.bound b α le_rfl)
      (by unfold d nearRate; otame [mu_pos]) (ae.trans mur) _
  have outer (hp : P = false) (o) : Tail J θ (s/t) d (term (.outer o)) := by
    have b : Species.outer o ∈ active P := hp.symm ▸ outer_active o
    have wt := h.width_pos b α
    have w : t ≤ p.width (.outer o) α := by
      kgrow [wt, ht', h.S.width_outer o α hp, halo_mist]
    have r' : |s / p.width (.outer o) α| ≤ s/t := by
      rw [abs_of_pos (div_pos hs wt)]
      gcongr
    have m := h.match_species b α
    have tail := pot_tail (h.gal b α) (h.gal b α) hs.ne' wt.ne' r' hr (m.twin m) h.high θ
    exact (tail.smul _).relax (by otame [h.S.mass_outer o α hp, al, mur, h.bound b α le_rfl])
  refine focused hs ht h.high (h.tiny_rate hn α) r ?_
  have e : (s/t)^2 • screenField P p u s ψ x = ∑ i ∈ opp P false, term i := by
    have b : (s/t)^2 * ((s/p.screen)^2)⁻¹ = a := by
      unfold a
      have := h.S.screen_pos
      field_simp
    rw [screenField, smul_smul, b, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_smul ..
  rw [e]
  cases P
  · rw [sum_opp_false, add_sub_right_comm]
    exact main.add ((outer rfl _).add (outer rfl _))
  · rw [sum_opp_true]
    exact main

omit hs [Backing] in
theorem small_price : Price 0 s := by
  kgrow [h.S.screen, hn, mist_le_haze]

theorem small_form (ψ) : Form (p.smallTarget P u s ψ) :=
  ((h.form hs (h.small_price hn) false ψ).shift _).scale _

theorem small_score (hv : SoftZ v) : 0 ≤ score (p.smallTarget P u s ψ) v := by
  rw [score, ← h.trap_eq hs hv]
  exact ((h.lens hs hn ψ).lower hv).1

theorem small_elliptic (ψ) (hj : j ≤ J) : Elliptic j (p.smallTarget P u s ψ) := by
  have l := h.lens hs hn ψ
  refine fun {_ _} he hv => ladder_ellipse (h.small_form hs hn ψ) ?_ ?_ he hv
  · intro v hv b
    rw [score, ← h.trap_eq hs hv] at b
    exact l.tight _ hv b
  · intro k hk v hv i
    rw [← h.trap_eq hs hv, ← h.trap_eq hs (softZ_kAnnih _ _ hv)]
    exact l.ladder (hk.trans_le hj) v hv i

theorem small_bound (ψ) (hv : SoftZ v) (hj : j ≤ J) :
    sob j (p.smallTarget P u s ψ v) ≲ₖ sob (j+2) v := by
  rw [← h.trap_eq hs hv]
  exact (h.lens hs hn ψ).bound hv hj

theorem small_model (ψ) (hv : SoftZ v) (hj : j ≤ J) :
    sob j (p.smallTarget P u s ψ v - Q v) ≺ₖ₀ sob (j+4) v := by
  rw [← h.trap_eq hs hv]
  obtain ⟨x, b⟩ := (h.lens hs hn ψ).model hv hj
  otame [b, h.tiny_rate hn (ψ-x)]

end Stage

theorem squeeze_ceil : Ceil squeezed := template_ceil .narrow

theorem squeeze_soft : SoftZ squeezed := squeeze_ceil.soft

theorem squeeze_sob (j) : sob j squeezed ≲ₖ 1 := Species.narrow.template_sob j

theorem squeeze_norm : knorm2 squeezed = 1 := (ip_unit squeeze_soft).mp Apex.peak.squeeze_unit

theorem Stage.small_trial (h : Stage P p u J)
    (hs : 0 < s) (hn : s ≺ₖ p.screen) (ψ) (hj : j ≤ J) :
    ∃ α, sob j (p.smallTarget P u s ψ squeezed - gap • squeezed) ≲ₖ nearRate p u J s α := by
  rw [← h.trap_eq hs squeeze_soft, ← Apex.peak.squeeze_eigen]
  obtain ⟨x, b⟩ := (h.lens hs hn ψ).model squeeze_soft hj
  exact ⟨ψ-x, by otame [b, squeeze_sob (j+4)]⟩

/-! ### Quadratic barrier -/

private theorem small_barrier_aux {T : Op} (f : Form T) (el : Elliptic 4 T)
    (nn : ∀ v, SoftZ v → 0 ≤ score T v)
    (model : ∀ v, SoftZ v → sob 0 (T v - Q v) ≺ₖ₀ sob 4 v)
    (hv : Ceil v) :
    1.996 * gap * knorm2 v ^ 2 ≤ score T v + gap * (kip2 squeezed v).abs ^ 2 := by
  -- Minimize after rank-one lift of the squeezed direction.
  let R : Op := fun w => gap • kip2 squeezed w • squeezed
  let U : Op := fun w => T w + R w
  have g : Form U := f.plus ((Form.rank squeeze_ceil).scale _)
  have e (w) : score U w = score T w + gap * (kip2 squeezed w).abs ^ 2 := by
    unfold score U R
    rw [kip2_add_right, KC.add_re, kip2_real_right, KC.smul_re,
      kip2_smul_right, ← kip2_conj_symm w squeezed, KC.mul_conj, KC.ofK_re, KC.sq_abs]
  obtain ⟨w, m⟩ := g.minimize .all squeeze_ceil trivial ((sob_zero squeeze_soft).trans squeeze_norm)
  rw [← e, ← sob_zero hv.soft]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (m.bound g .all hv trivial)
  by_contra! lo
  have hg := Apex.peak.gap_bound
  have gp := Apex.peak.gap_pos
  have l : 0 ≤ score U w :=
    e w ▸ add_nonneg (nn w m.span.soft) (mul_nonneg gp.le (sq_nonneg _))
  have b : score U w ≲ₖ 1 := by kgrow [lo, l, hg]
  have hw := m.span.soft
  have unit := m.unit
  -- Min must be at low levels.
  have bw : sob 4 w ≲ₖ 1 := by
    have k : cut (T w - score U w • w) = -cut (R w) := by
      have a : cut w = w := m.span.proj
      rw [cut_sub, cut_real, a, ← m.eigen g .all trivial, show U w = _ + _ from rfl, cut_add]
      abel
    refine (el b m.span).trans ?_
    rw [k]
    unfold R
    otame [squeeze_sob 4, squeeze_norm, squeeze_soft, unit, hg]
  -- Thus T compared with Q at the minimizing state.
  have d : score T w - score Q w ≺ₖ 1 := by
    rw [score, score, ← KC.sub_re, ← kip2_sub_right]
    otame [model w hw, bw, unit, f.soft hw, soft_Q hw]
  have q : 2*gap*knorm2 w ^ 2 ≤ score Q w + gap * (kip2 squeezed w).abs ^ 2 :=
    Apex.peak.gap_Q hw
  rw [unit] at q
  rw [e] at lo
  have s : score T w - score Q w ≺ₖ gap / 250 := by kgrow [d, hg]
  have lt := s.lt
  rw [abs_of_pos (show 0 < gap/250 by positivity)] at lt
  linarith only [q, lo, (abs_lt.mp lt).1]

theorem Stage.small_barrier (h : Stage P p u J)
    (hs : 0 < s) (hn : s ≺ₖ p.screen) (ψ) (hv : Ceil v) :
    1.996 * gap * knorm2 v ^ 2 ≤
      score (p.smallTarget P u s ψ) v + gap * (kip2 squeezed v).abs ^ 2 :=
  small_barrier_aux (h.small_form hs hn ψ) (h.small_elliptic hs hn ψ h.high)
    (fun _ w => h.small_score hs hn w)
    (fun _ w => h.small_model hs hn ψ w (Nat.zero_le _))
    hv

end Near

/-!
## Far — Wide receiver: the point-trap comparison

Reflecting, ADS hmem. For longitude-independent source species.
We choose a rate by the cost of the point-source approximation
times the relevant mass fractions. This estimate applies at even
oscillator Sobolev orders. This gives barriers (nearly the limiting
gaps), and elliptic estimates through high levels. As in the
small-width regime, the estimates can be applied with control through
finitely many Sobolev orders.

We also collect the mesh (including other tester widths).
-/

section Far

open scoped Backing
variable [Zoom]

/-- Stage data independent of longitude. -/
structure Pool (P : Bool) (p : Pairing) (u : States) (J : ℕ) : Prop
    extends Stage P p u J where
  unif : p.Uniform P
  const {i} : i ∈ active P → ∀ ψ, u i ψ = u i 0

/-- Width at longitude zero. -/
def rad (p : Pairing) (i : Species) := p.width i 0

/-- Mass at longitude zero. -/
def mass (p : Pairing) (i : Species) := p.m i 0

variable {P b : Bool} {p : Pairing} {u : States} {i : Species} {J j : ℕ}
  {ψ s a : K} {v : Orbital}

namespace Stage
variable (h : Stage P p u J)
include h

theorem rad_pos (hi : i ∈ active P) : 0 < rad p i := h.width_pos hi 0

theorem rad_exact (hi : i ∈ active P) : ExactPrice 0 (rad p i) :=
  h.S.width_exact hi 0

theorem rad_size (hi : i ∈ active P) : rad p i ≐ₖ[haze] 1 := h.S.width hi 0
theorem mass_pos (hi : i ∈ active P) : 0 < mass p i := h.S.mass_pos hi 0
theorem mass_bound (hi : i ∈ active P) : mass p i ≲ₖ 1 := h.S.m_bound hi 0
end Stage

/-! ### Formulas for a pool -/

namespace Pool
variable (h : Pool P p u J)
include h

theorem width_eq (hi : i ∈ active P) (ψ) : p.width i ψ = rad p i :=
  h.unif.width (present_of_active hi) _

theorem mass_eq (hi : i ∈ active P) (ψ) : p.m i ψ = mass p i :=
  h.unif.mass i hi ψ

theorem total (b) : ∑ i ∈ opp P b, mass p i = 1 := by
  rw [opp, filter_opposite, ← h.S.total (!b)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show p.m i = fun _ => mass p i from funext (h.mass_eq (Finset.mem_filter.mp hi).1),
    circleZ_const]

variable [Backing]

theorem fromOne (hs : 0 < s) (hc : Price 0 s) (hi : i ∈ active P) (hv : SoftZ v) :
    p.fromOne i (u i) (u i) s ψ v = mass p i • avgTrap s (rad p i) (u i 0) (u i 0) v := by
  obtain ⟨q, hq, vb⟩ := band10_up hv
  have ub := (band_ceiling (h.gal hi 0)).mono hq hq
  have rel : Price 0 (s / rad p i) := by kgrow [hc, h.rad_exact hi]
  funext y
  rw [Pairing.fromOne, Pi.smul_apply]
  have mass_swap (x : K) : (1-K.cos x) * p.m i (ψ-x) = mass p i * (1-K.cos x) := by
    rw [h.mass_eq hi, mul_comm]
  simp only [mass_swap, mul_smul, h.width_eq hi, h.const hi, integralZ_smul]
  by_cases e : i.side
  · simp [Species.σ, e, avgTrap]
  · rw [avgTrap_reverse ub ub vb (by linarith only [hq]) hs.ne' (h.rad_pos hi).ne' rel]
    simp [Species.σ, e]

/-- Uniform potential. -/
theorem potential (hs : 0 < s) (hc : Price 0 s) (hv : SoftZ v) :
    p.potential P u u b s ψ v =
      ∑ i ∈ opp P b, mass p i • avgTrap s (rad p i) (u i 0) (u i 0) v :=
  Finset.sum_congr (show _ = opp P b from rfl)
    (fun _ hi => h.fromOne hs hc (opp_active hi) hv)

theorem center_cost (ψ) :
    p.center P u ψ =
      ∑ i ∈ opp P false, mass p i * (centerOne (rad p i) (u i 0) (u i 0)).re := by
  rw [Pairing.center]
  refine Finset.sum_congr rfl fun i hi => ?_
  have a := opp_active hi
  rw [centerOne, re_integralZ, ← integralZ_const_mul]
  refine integralZ_congr fun x _ => ?_
  rw [h.width_eq a, h.mass_eq a, h.const a, opp_broad_σ hi, one_mul, KC.smul_re,
    qPot_zero (h.soft a _) (h.soft a _) one_ne_zero (h.rad_pos a).ne']
  ring

end Pool

namespace Pool
variable (h : Pool P p u J)
include h

theorem potential_const (b s ψ) :
    p.potential P u u b s ψ = p.potential P u u b s 0 := by
  funext v
  rw [Pairing.potential, Pairing.potential]
  refine Finset.sum_congr rfl fun i hi => ?_
  have a := opp_active hi
  funext y
  simp only [Pairing.fromOne, h.mass_eq a, h.width_eq a, h.const a]

theorem op_const (hi : i ∈ active P) (ψ) :
    p.op P u i ψ = p.op P u i 0 := by
  rw [Pairing.op, Pairing.op, h.width_eq hi ψ, h.potential_const]
  rfl

theorem cost_const (hi : i ∈ active P) (ψ) :
    p.cost P u i ψ = p.cost P u i 0 := by
  rw [Pairing.cost, h.op_const hi, h.const hi]
  rfl

theorem diagonal_const (hi : i ∈ active P) (ψ) :
    p.diagonal P u i ψ = p.diagonal P u i 0 := by
  funext v
  rw [Pairing.diagonal, h.op_const hi, h.cost_const hi]
  rfl

end Pool

variable [Backing]

theorem centerOne_smul (hv : SoftZ v) (t) (w : Orbital) :
    centerOne t v v • w = (centerOne t v v).re • w := by
  have a := Point.Kernel.adj_H hv hv
  have c : conj (centerOne t v v) = centerOne t v v := by
    rw [centerOne_eq hv hv, kip2_conj_symm, kip2_add_left, kip2_add_right,
      kip2_real_left, kip2_real_right, a]
  conv_lhs => rw [eq_re_one_of_conj c, smul_assoc, one_smul]

namespace Pool
variable (h : Pool P p u J)
include h

theorem small_eq (hs : 0 < s) (hc : Price 0 s) (hv : SoftZ v) :
    p.smallTarget P u s ψ v = ((s/p.screen)^2)⁻¹ •
      ∑ i ∈ opp P false, mass p i • shade0 s (rad p i) (u i 0) (u i 0) v := by
  rw [Pairing.smallTarget, h.potential hs hc hv, h.center_cost, Finset.sum_smul,
    ← Finset.sum_sub_distrib]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun i hi => ?_)
  rw [shade0, centerOne_smul (h.soft (opp_active hi) _), smul_sub, mul_smul]

theorem far_eq (hs : 0 < s) (hc : Price 0 s) (hv : SoftZ v) :
    p.farTarget P u b s ψ v - Point.H v =
      ∑ i ∈ opp P b, mass p i • shade s (rad p i) (u i 0) (u i 0) v := by
  rw [Pairing.farTarget, sub_right_comm, sub_sub, h.potential hs hc hv]
  let z := Point.H v + K.log s • v
  have e : z = ∑ i ∈ opp P b, mass p i • z := by
    rw [← Finset.sum_smul, h.total, one_smul]
  change _ - z = _
  rw [e, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [shade, h.unit (opp_active hi), one_smul, smul_sub]

end Pool

/-! ### Rate for wide testers -/

/-- Width and rate: the leading error is controlled by the product
of the mass and the point-approximation fee of each source. -/
structure Far (P : Bool) (p : Pairing) (b : Bool) (s a : K) : Prop where
  pos : 0 < s
  price : Price 0 s
  tiny : a ≺ₖ 1
  rate {i : Species} : i ∈ opp P b → mass p i * qFee (rad p i/s) ≲ₖ a

omit [Backing] in
theorem mu_mist : mu ≺ₖ[mist] 1 := by kgrow [mu_sq, halo_mist]

omit [Backing] in
theorem log_halo : K.log halo ≐ₖ[mist] 1 := by
  have a : (K.log halo)⁻¹ ≐ₖ[mist] 1 := slip_mist
  kgrow [a]

omit [Backing] in
theorem log_bound {x : K} (pos : 0 < x) (l : 1 ≲ₖ[mist] x)
    (u : x ≲ₖ[mist] halo) : K.log x ≲ₖ[mist] 1 := by
  have lo : (halo^2)⁻¹ ≤ x := by kgrow [halo_mist, l, pos]
  have hi : x ≤ halo^2 := by kgrow [halo_mist, u]
  have a := K.log_le_log (inv_pos.mpr (pow_pos halo_pos _)) lo
  rw [K.log_inv] at a
  have b := abs_le.mpr ⟨a, K.log_le_log pos hi⟩
  rw [K.log_pow] at b
  kgrow [b, log_halo]

theorem fee_mist {x y : K} (px : 0 < x) (py : 0 < y)
    (hx : x.log ≲ₖ[mist] 1) (hy : y.log ≲ₖ[mist] 1) :
    qFee (x/y) ≲ₖ[mist] 1 := by
  have l := qFee_log (x/y)
  rw [K.log_div px.ne' py.ne'] at l
  otame [l, hx, hy]

theorem fee_short (z : K) : qFee z ≲ₖ K.sqrt (K.sqrt (|z| ^ 3)) := by
  refine .of_le (qFee_nonneg _) ?_
  unfold qFee
  let r := K.sqrt (K.sqrt (|z| ^ 3))
  have h := K.add_one_le_exp (.log (1 + r))
  rw [K.exp_log (add_pos_of_pos_of_nonneg zero_lt_one (K.sqrt_nonneg _))] at h
  exact (add_le_add_iff_right _).mp (h.trans (add_comm _ _).le)

theorem main_outer_fee {x y : K} (hx : x ≲ₖ[mist] 1) (hy : y ≐ₖ halo) :
    qFee (x/y) ≺ₖ[mist] mu := by
  otame [fee_short (x/y), hx, hy, mu_sq, halo_mist]

namespace Stage
variable (h : Stage P p u J)
include h

section
omit [Backing]

theorem rad_main (b) : rad p (.main b) ≐ₖ[mist] 1 := h.S.width_main b 0

theorem rad_outer (hp : P = false) (o) : rad p (.outer o) ≐ₖ halo :=
  h.S.width_outer_abs o 0 hp

theorem mass_main (b) : mass p (.main b) ≐ₖ 1 := h.S.m_main b 0

theorem mass_outer (hp : P = false) (o) : mass p (.outer o) ≐ₖ mu :=
  h.S.mass_outer o 0 hp

theorem log_main (b) : (rad p (.main b)).log ≲ₖ[mist] 1 :=
  log_bound (h.rad_pos (main_active P b)) (h.rad_main b).2
    ((h.rad_main b).1.trans halo_mist.bound)

theorem log_rad (hi : i ∈ active P) : (rad p i).log ≲ₖ[mist] 1 := by
  rcases active_cases hi with rfl | rfl | ⟨hp, o, rfl⟩
  · exact h.log_main false
  · exact h.log_main true
  · exact log_bound (h.rad_pos hi) (by kgrow [h.rad_outer hp o, halo_mist])
      (h.rad_outer hp o).1.up

end

theorem fee (hi : i ∈ active P) {k} (hk : k ∈ active P) :
    qFee (rad p i / rad p k) ≲ₖ[mist] 1 :=
  fee_mist (h.rad_pos hi) (h.rad_pos hk) (h.log_rad hi) (h.log_rad hk)

theorem broad_far (pos : 0 < s) (hs : s ≐ₖ p.screen) :
    Far P p true s (slipRoot^3) where
  pos := pos
  price := by kgrow [hs, h.S.screen, mist_le_haze]
  tiny := by otame [slipRoot_tiny]
  rate hi := by
    have b := opp_active hi
    rcases opp_cases hi with rfl | ⟨hp, o, rfl⟩
    · have w : rad p .narrow / s ≐ₖ p.ratio := by
        rw [rad, h.S.narrow_eq]
        otame [hs, pos]
      change mass p .narrow * qFee (rad p .narrow / s) ≲ₖ _
      otame [w, h.mass_bound (narrow_active P), qFee_sqrt (rad p .narrow / s), h.S.ratio_hi,
        slipRoot_pow, slipRoot_tiny]
    · have sm : s ≐ₖ[mist] 1 := by otame [hs, h.S.screen]
      have f := fee_mist (h.rad_pos b) pos (h.log_rad b)
        (log_bound pos sm.2 (sm.1.trans halo_mist.bound))
      otame [f, h.mass_outer hp (!true, o), mu_mist, slipRoot_mist]

theorem outer_far (hp : P = false) (b : Bool) (pos : 0 < s) (hs : s ≐ₖ halo) :
    Far P p b s mu where
  pos := pos
  price := by kgrow [hs, haze_halo]
  tiny := mu_tiny
  rate hi := by
    rcases opp_cases hi with rfl | ⟨-, o, rfl⟩
    · otame [main_outer_fee (h.rad_main (!b)).1 hs, h.mass_main (!b)]
    · otame [qFee_sqrt (rad p (.outer (!b, o)) / s),
        h.rad_outer hp (!b, o), h.mass_outer hp (!b, o), hs, pos]

end Stage

/-! ### A finite sum estimate -/

theorem sum_sob_bound {ι : Type*} {s : Finset ι} {F : ι → Orbital} {b : Ultra.Budget} {L : K}
    (h : ∀ i ∈ s, SoftZ (F i) ∧ sob j (F i) ≲ₖ[b] L) :
    SoftZ (∑ i ∈ s, F i) ∧ sob j (∑ i ∈ s, F i) ≲ₖ[b] L := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, (sob_eq_zero (u := 0) SoftZ.zero _).mpr rfl]
    exact ⟨.zero, .zero⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    obtain ⟨l, b⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨l', b'⟩ := ih fun a ha => h a (Finset.mem_insert_of_mem ha)
    exact ⟨soft_add l l', by otame [b, b']⟩

/-! ### Approximation by the limiting trap -/

open Point

namespace Pool
variable (h : Pool P p u J) (f : Far P p b s a)
include h f

theorem far_form (ψ) : Form (p.farTarget P u b s ψ) :=
  (h.form f.pos f.price b ψ).shift _

theorem far_bound (ψ) (hv : SoftZ v) (hj : j ≤ J) (he : Even j) :
    sob j (p.farTarget P u b s ψ v - H v) ≲ₖ a * sob j v := by
  rw [h.far_eq f.pos f.price hv]
  refine (sum_sob_bound ?_).2
  intro i hi
  have ii := opp_active hi
  have iu := h.soft ii 0
  have ip := (h.rad_pos ii).ne'
  refine ⟨soft_real (soft_shade iu iu hv f.pos.ne' ip) _, ?_⟩
  rw [sob_smulK]
  otame [sob_shade iu iu hv f.pos.ne' ip he, h.bound ii 0 (max_le hj h.high), f.rate hi]

theorem far_norm (ψ) (hv : SoftZ v) :
    knorm2 (p.farTarget P u b s ψ v - H v) ≲ₖ a * knorm2 v := by
  rw [← sob_zero (soft_sub ((h.far_form f ψ).soft hv) (Kernel.soft_H hv)), ← sob_zero hv]
  exact h.far_bound f ψ hv (Nat.zero_le _) .zero

theorem far_score (ψ) (hv : SoftZ v) :
    score (p.farTarget P u b s ψ) v - energy v ≺ₖ₀ knorm2 v ^ 2 := by
  rw [score, energy, ← KC.sub_re, ← kip2_sub_right]
  otame [h.far_norm f ψ hv, f.tiny, (h.far_form f ψ).soft hv, Kernel.soft_H hv]

theorem far_tight (ψ) : Tight (p.farTarget P u b s ψ) := by
  intro v hv lo
  have sm := h.far_score f ψ hv
  simpa only [sub_sub_cancel] using lo.sub sm.bound

theorem far_elliptic_even (ψ) (hj : j ≤ J) (he : Even j) :
    Elliptic j (p.farTarget P u b s ψ) := by
  intro e v lo hv
  let T := p.farTarget P u b s ψ
  have ev := Apex.peak.ellipse hv lo j
  change sob j v ≲ₖ knorm2 v + sob j (cut (H v - e • v)) at ev
  rw [show H v - e • v = (T v - e • v) - (T v - H v) by abel, cut_sub] at ev
  otame [ev, h.far_bound f ψ hv.soft hj he, f.tiny, (h.far_form f ψ).soft hv.soft,
    Kernel.soft_H hv.soft]

theorem far_elliptic_double (ψ) (hj : j+j ≤ J) :
    Elliptic j (p.farTarget P u b s ψ) :=
  interp_ellipse (h.far_form f ψ) (h.far_tight f ψ) (h.far_elliptic_even f ψ hj ⟨j, rfl⟩)

end Pool

/-! ### Applicable orders -/

/-- Sufficient regularity at the stage index for an order-`j` estimate. -/
def Enough (J j : ℕ) : Prop := j ≤ J ∧ (Even j ∨ j+j ≤ J)

omit [Zoom] [Backing] in
theorem enough_double (hj : j+j ≤ J) : Enough J j := ⟨by omega, .inr hj⟩

omit [Zoom] [Backing] in
theorem enough_even (hj : j ≤ J) (he : Even j) : Enough J j := ⟨hj, .inl he⟩

namespace Pool
variable (h : Pool P p u J) (f : Far P p b s a)
include h f

theorem far_elliptic (ψ) (hj : Enough J j) :
    Elliptic j (p.farTarget P u b s ψ) :=
  hj.2.elim (fun he => h.far_elliptic_even f ψ hj.1 he) (fun hd => h.far_elliptic_double f ψ hd)

theorem far_approx (ψ) (hv : SoftZ v) (hj : Enough J j) :
    sob j (p.farTarget P u b s ψ v - H v) ≲ₖ a * sob (j+j) v := by
  have jl : j ≤ j+j := by omega
  rcases hj.2 with he | hd
  · exact (h.far_bound f ψ hv hj.1 he).trans ((KBound.refl _).mul (sob_weaker hv jl))
  · exact (sob_weaker (soft_sub ((h.far_form f ψ).soft hv) (Kernel.soft_H hv)) jl).trans
      (h.far_bound f ψ hv hd ⟨j, rfl⟩)

end Pool

/-! ### Barriers for far species -/

section
variable {w z : Orbital}

omit [Backing] in
theorem ip_zero_symm (h : kip2 v w = 0) : kip2 w v = 0 := by
  rw [← kip2_conj_symm, h, map_zero]

omit [Backing] in
theorem ip_perp_right (h : kip2 z w = 0) (v : Orbital) : kip2 z (perp w v) = kip2 z v := by
  rw [perp, kip2_sub_right, kip2_smul_right, h, mul_zero, sub_zero]

omit [Backing] in
theorem ip_perp_left (h : kip2 w z = 0) (v : Orbital) : kip2 (perp w v) z = kip2 v z := by
  rw [perp, kip2_sub_left, kip2_smul_left, h, mul_zero, sub_zero]

theorem perp_sq (hw : SoftZ w) (unit : kip2 w w = 1) (hv : SoftZ v) :
    knorm2 (perp w v) ^ 2 = knorm2 v ^ 2 - (kip2 w v).abs ^ 2 := by
  rw [← ip_sq (soft_perp hw hv), ip_perp_left (kip_perp_zero unit v),
    perp, kip2_sub_right, kip2_smul_right, ← kip2_conj_symm v w, KC.mul_conj,
    KC.sub_re, KC.ofK_re, ip_sq hv, KC.sq_abs]

private theorem perp_energy (hw : SoftZ w) (unit : kip2 w w = 1)
    (e : H w = energy w • w) (hv : SoftZ v) :
    energy (perp w v) = energy v - energy w * (kip2 w v).abs ^ 2 := by
  have hp := soft_perp hw hv
  have z : kip2 w (H (perp w v)) = 0 := by
    rw [← Kernel.adj_H hw hp, e, kip2_real_left, kip_perp_zero unit, smul_zero]
  rw [energy, ip_perp_left z, ← Kernel.adj_H hv hp,
    perp, kip2_sub_right, kip2_smul_right, Kernel.adj_H hv hw, Kernel.adj_H hv hv, e,
    kip2_real_right, mul_smul_comm, ← kip2_conj_symm v w, KC.mul_conj,
    KC.sub_re, KC.smul_re, KC.ofK_re, KC.sq_abs]
  rfl

end

/-- Gap used for the limiting point trap; in the Cartesian case
only on the subspace odd in the vertical coordinate. -/
def pointGap (cart : Bool) : K := if cart then 0.1 else 0.495

omit [Backing] in
theorem pointGap_pos (c) : 0 < pointGap c := by cases c <;> norm_num [pointGap]

omit [Backing] in
theorem pointGap_size (c) : pointGap c ≐ₖ 1 := by
  cases c <;> simp only [pointGap, Bool.false_eq_true, ↓reduceIte] <;> kgrow []

theorem seed_soft (c) : SoftZ (seed c) := (Apex.peak.tame c).band.softZ

theorem seed_sob (c j) : sob j (seed c) ≲ₖ 1 :=
  (schwartzCap_iff_sob.mp (Apex.peak.tame c)).2 j

theorem point_barrier (c) (hv : SoftZ v) (odd : c = true → Vertical v) :
    (energy (seed c) + pointGap c) * knorm2 v ^ 2 ≤
      energy v + pointGap c * (kip2 (seed c) v).abs ^ 2 := by
  have sw := seed_soft c
  have unit := Apex.peak.unit c
  have e : (energy (seed c) + pointGap c) * knorm2 (perp (seed c) v) ^ 2 ≤
      energy (perp (seed c) v) := by
    cases c
    · exact Spectral.gap (soft_perp sw hv) (kip_perp_zero unit v)
    · refine Apex.peak.vertical (soft_perp sw hv) ?_ (kip_perp_zero unit v)
      intro y
      simp only [perp, Pi.sub_apply, Pi.smul_apply, odd rfl y, (Apex.peak.mirror true).vert y,
        ↓reduceIte, smul_neg]
      abel
  rw [perp_energy sw unit (Apex.peak.eigen c) hv, perp_sq sw unit hv] at e
  linarith only [e]

omit [Backing] in
theorem le_of_little {x y : K} (h : x ≺ₖ₀ y) (hy : 0 ≤ y) : |x| ≤ y := by
  rcases klittle_iff.mp h with eq | lt
  · rw [eq, abs_zero]
    exact hy
  · simpa only [abs_of_nonneg hy] using lt.lt.le

namespace Pool
variable (h : Pool P p u J) (f : Far P p b s a)
include h f

theorem far_trial (ψ c) (hj : Enough J j) :
    sob j (p.farTarget P u b s ψ (seed c) - energy (seed c) • seed c) ≲ₖ a := by
  rw [← Apex.peak.eigen]
  otame [h.far_approx f ψ (seed_soft c) hj, seed_sob c (j+j)]

theorem far_barrier (ψ c) (hv : SoftZ v) (odd : c = true → Vertical v) :
    (energy (seed c) + 0.996 * pointGap c) * knorm2 v ^ 2 ≤
      score (p.farTarget P u b s ψ) v + pointGap c * (kip2 (seed c) v).abs ^ 2 := by
  have pos := pointGap_pos c
  have d : |score (p.farTarget P u b s ψ) v - energy v| ≤
      pointGap c * knorm2 v ^ 2 / 250 :=
    le_of_little (by kgrow [h.far_score f ψ hv, pointGap_size c]) (by positivity)
  linarith only [(abs_le.mp d).1, point_barrier c hv odd]

end Pool

/-! ### Width mesh -/

theorem mesh (hp : p.Sound P) (hu : ActiveShape P u) : Mesh P p u where
  small ψ hs hn j := by
    intro e v he hv
    have h := stage_of_shapes hp hu (le_max_left 12 j)
    exact h.small_elliptic hs hn ψ (le_max_right ..) he hv
  far ψ hf hc hs r j := by
    intro e v he hv
    have h : Pool P p u (max 12 (j+j)) :=
      ⟨stage_of_shapes hp hu (le_max_left ..), hf, fun hi => hc _ hi⟩
    rcases r with ⟨rfl, r⟩ | ⟨pf, r⟩
    · exact h.far_elliptic_double (h.broad_far hs r) ψ (le_max_right ..) he hv
    · exact h.far_elliptic_double (h.outer_far pf _ hs r) ψ (le_max_right ..) he hv
  extract b {_} ψ e {_} hs hc hv nv :=
    ((stage_of_shapes hp hu le_rfl).form hs hc b ψ).extract hv nv e

end Far

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static
