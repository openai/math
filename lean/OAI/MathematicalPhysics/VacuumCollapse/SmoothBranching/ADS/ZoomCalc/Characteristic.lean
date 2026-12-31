module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Characteristic functions over K

If two spatial pushforwards have the same moments on phases then they have
the same integral on any liftable function. Instead of uniqueness of
measures we use injectivity of the spatial Fourier transform after convolving.

Consequently a push with soft moment function can be identified with a soft
density. This is convenient e.g. for integral expressions involving a clipped
logarithm, whose Fourier transform needn't have bounded support.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Characteristic

set_option autoImplicit false

noncomputable section

open Set

-- For speed (infer the additive monoid of a Cartesian shape).

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
variable {X' : Type} [AddCommGroup X'] [Module K X'] [Prices X'] [Arcs X'] [Cart X']

@[expose] public section

/-- The phase at frequency ξ (positive sign, no `2π`). -/
def ph (ξ a : A) : KC := KC.phase (pairZ ξ a)

/-- The integral of a test against a pushforward. -/
def push (w : X → KC) (y : X → A) (f : A → KC) : KC :=
  ∫ᶻ x, w x * f (y x)

/-- Characteristic function (of a density). -/
def cf (ρ : A → KC) (ξ : A) : KC := push ρ id (ph ξ)

/-- Recover a density from a characteristic function. -/
def density (M : A → KC) (a : A) : KC :=
  fourierScale A • fourierZ M a

end

/-! ## The test lemma -/

def convolve (w : X → KC) (y : X → A) (f : A → KC) (z : A) : KC :=
  push w y (fun a => f (z+a))

variable {w : X → KC} {y : X → A} {f : A → KC}

public theorem integral_cmul {α : Type} (μ : MeasureZ α) (c : KC) (g : α → KC) :
    ∫ᶻ x, c * g x ∂μ = c * integralZ μ g :=
  (map_integralZ μ g ((LinearMap.mul K KC) c)).symm

public theorem integral_mulc {α : Type} (μ : MeasureZ α) (g : α → KC) (c : KC) :
    ∫ᶻ x, g x * c ∂μ = integralZ μ g * c := by
  simp only [mul_comm _ c, integral_cmul]

section

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

variable [IntegrationTheory] [GenericTheory]

public theorem fourier_integral {α T : Type} [Reps α T]
    {μ : MeasureZ α} [μ.Local] {h : A → α → KC}
    (hl : LiftsOn (Function.uncurry h) (volumeZ.set ×ˢ μ.set))
    (hs : SupportZ (Function.uncurry h) (volumeZ.set ×ˢ μ.set)) (ξ : A) :
    fourierZ (fun a => integralZ μ (h a)) ξ =
    ∫ᶻ x, fourierZ (fun a => h a x) ξ ∂μ := by
  simp only [fourierZ_apply, integralZ_smul, smul_eq_mul, ← integral_cmul]
  congr 1
  refine integralZ_swap
    (((LiftsOn.const ξ).pairZ LiftsOn.id.fst).neg.phase.mul hl) ?_
  obtain ⟨t,hc,ht,hs⟩ := hs
  exact ⟨t,hc,ht,fun _ hz h => hs _ hz (right_ne_zero_of_mul h)⟩

variable {S : Type} [Reps X S] [AddCommGroup S] [Module ℝ S] [RepsCart X S]

theorem convolve_spec [FourierTheory]
    (wl : Lifts w) (ws : BoundSupportZ w) (yl : Lifts y)
    (fl : Lifts f) (fs : BoundSupportZ f) :
    Lifts (convolve w y f) ∧ BoundSupportZ (convolve w y f) ∧
    ∀ ξ, fourierZ (convolve w y f) ξ = push w y (ph ξ) * fourierZ f ξ := by
  let h a x := w x * f (a + y x)
  have hl : LiftsOn (Function.uncurry h) (volumeZ.set ×ˢ volumeZ.set) :=
    (LiftsOn.id.snd.post wl).mul ((LiftsOn.id.fst.add (LiftsOn.id.snd.post yl)).post fl)
  have hs : SupportZ (Function.uncurry h) (volumeZ.set ×ˢ volumeZ.set) := by
    rw [volumeZ_set, volumeZ_set, univ_prod_univ]
    obtain ⟨u,uc,_,uh⟩ := fs.hasCompactSupport
    obtain ⟨v,vc,_,vh⟩ := ws.hasCompactSupport
    refine ⟨_, (uc.prod vc).image
      ((LiftsOn.id.fst.sub (LiftsOn.id.snd.post yl)).pair LiftsOn.id.snd),
      subset_univ _, ?_⟩
    rintro ⟨a,x⟩ _ hn
    change w x * f (a+y x) ≠ 0 at hn
    exact ⟨(a+y x,x), ⟨uh _ trivial (right_ne_zero_of_mul hn),
      vh _ trivial (left_ne_zero_of_mul hn)⟩, Prod.ext (add_sub_cancel_right ..) rfl⟩
  obtain ⟨cl,cs⟩ := integrableZ_volumeZ.mp (integrableZ_integralZ hl hs)
  refine ⟨cl,cs,fun ξ => (fourier_integral hl hs ξ).trans ?_⟩
  rw [push, ← integral_mulc]
  refine integralZ_congr (fun x _ => ?_)
  change fourierZ (fun a => w x • f (a+y x)) ξ = _
  rw [fourierZ_smul, fourierZ_translate fl fs, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  rfl

theorem range (ws : BoundSupportZ w) (yl : Lifts y) :
    ∃ p, ∀ x, w x ≠ 0 → Price p (y x) := by
  obtain ⟨u,uc,_,uh⟩ := ws.hasCompactSupport
  obtain ⟨p,hp⟩ := (uc.image (yl.restrict _)).exists_price
  exact ⟨p,fun x hx => hp _ ⟨_,uh x trivial hx,rfl⟩⟩

omit [IntegrationTheory] in
theorem cutoff (fl : Lifts f) (p : ℝ) :
    ∃ g, Lifts g ∧ BoundSupportZ g ∧ ∀ a, Price p a → g a = f a := by
  obtain ⟨q,hq⟩ := exists_lt p
  let B := 1 + mon q
  refine ⟨_, ((LiftsOn.const 1).min ((LiftsOn.const 0).max
    ((LiftsOn.const B).sub Cart.lifts_size))).smul fl, ?_, ?_⟩
  · have hB : Price (min 0 q) B :=
      (Price.one.mono (min_le_left ..)).add ((Price.mon q).mono (min_le_right ..))
    refine ⟨_, fun a ha => Cart.price_size.mp (hB.of_le (Cart.size_nonneg _) ?_)⟩
    by_contra! gt
    apply ha
    dsimp only
    rw [max_eq_left (sub_nonpos.mpr gt.le), min_eq_right zero_le_one, zero_smul]
  · intro a ha
    have h := ((Cart.price_size.mpr ha).high hq).abs_lt (ExactPrice.mon q).low
    rw [abs_of_pos (mon_pos q)] at h
    have e : 1 ≤ B - Cart.size a :=
      le_sub_iff_add_le.mpr (add_le_add le_rfl (le_of_abs_le h.le))
    rw [min_eq_left (e.trans (le_max_right ..)), one_smul]

variable {S' : Type} [Reps X' S'] [AddCommGroup S'] [Module ℝ S'] [RepsCart X' S']

public theorem push_eq [FourierTheory]
    (wl : Lifts w) (ws : BoundSupportZ w) (yl : Lifts y)
    {w' : X' → KC} {y' : X' → A}
    (wl' : Lifts w') (ws' : BoundSupportZ w') (yl' : Lifts y')
    (h : ∀ ξ, push w y (ph ξ) = push w' y' (ph ξ))
    (fl : Lifts f) :
    push w y f = push w' y' f := by
  obtain ⟨p,hp⟩ := range ws yl
  obtain ⟨p',hp'⟩ := range ws' yl'
  obtain ⟨g,gl,gs,e⟩ := cutoff fl (min p p')
  obtain ⟨cl,cs,ce⟩ := convolve_spec wl ws yl gl gs
  obtain ⟨cl',cs',ce'⟩ := convolve_spec wl' ws' yl' gl gs
  have eq := fourierZ_inj cl cs cl' cs' (funext fun ξ => by rw [ce, ce', h])
  calc
    _ = convolve w y g 0 := by
      refine integralZ_congr (fun x _ => ?_)
      change w x * f (y x) = w x * g (0+y x)
      by_cases hx : w x = 0
      · rw [hx, zero_mul, zero_mul]
      · rw [zero_add, e _ ((hp x hx).mono (min_le_left ..))]
    _ = convolve w' y' g 0 := congrFun eq 0
    _ = _ := by
      refine integralZ_congr (fun x _ => ?_)
      change w' x * g (0+y' x) = w' x * f (y' x)
      by_cases hx : w' x = 0
      · rw [hx, zero_mul, zero_mul]
      · rw [zero_add, e _ ((hp' x hx).mono (min_le_right ..))]

end

/-! ## Density -/

public section

theorem cf_zero (ρ : A → KC) :
    cf ρ 0 = ∫ᶻ a, ρ a :=
  integralZ_congr (fun _ _ => by simp [ph])

theorem cf_sub (ρ ρ' : A → KC) : cf (ρ-ρ') = cf ρ - cf ρ' := by
  funext ξ
  simp only [cf, push, Pi.sub_apply, sub_mul, integralZ_sub]

theorem density_sub (M N : A → KC) : density (M-N) = density M - density N := by
  funext a
  simp only [density, Pi.sub_apply, ← smul_sub, ← fourierZ_sub]
  rfl

theorem density_add (M N : A → KC) : density (M+N) = density M + density N := by
  have h := density_sub (M+N) N
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

section

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

variable [FourierTheory] {M : A → KC} {p q : ℝ}

theorem band_density (h : PhaseBand p q M) : PhaseBand q p (density M) where
  lifts := (LiftsOn.const _).smul h.fourierZ.lifts
  support a hn := h.fourierZ.support _ (fun e => hn (by rw [density,e,smul_zero]))
  hol a _ hg hm := (Arc.const _).smul (h.fourierZ.hol a hg hm)

theorem soft_density (h : SoftZ M) : SoftZ (density M) :=
  let ⟨_,h⟩ := h
  (band_density h).softZ

theorem cf_density (h : SoftZ M) : cf (density M) = M := by
  have e := fourierInvZ_fourierZ h.lifts h.boundSupportZ h.fourierZ.boundSupportZ
  funext ξ
  refine Eq.trans ?_ (congrFun e ξ)
  rw [fourierInvZ_apply, ← integralZ_smul]
  refine integralZ_congr (fun a _ => ?_)
  change (fourierScale A • fourierZ M a) * ph ξ a = _
  rw [smul_mul_assoc, mul_comm, ph, smul_eq_mul]

theorem price_density
    (hl : Lifts M) (hs : ∀ ξ, M ξ ≠ 0 → Price q ξ) (hp : Price p M) :
    Price (p + Nat.card (Cart.Index A) * q) (density M) := by
  intro a
  have h := price_fourierZ hl hs hp a
  simpa only [density, zero_add] using (ExactPrice.fourierScale A).price.smul h

theorem arc_density {N : K → A → KC} (hl : ∀ t ∈ delta, Lifts (N t))
    (hs : ∀ t ∈ delta, BoundSupportZ (N t))
    (ha : Arc N) : Arc (fun t => density (N t)) :=
  fun a => (Arc.const _).smul ((arc_iff_fourierZ hl hs).mp ha a)

theorem liftsOn_density {B T : Type} [Reps B T] {U : Set B}
    {N : B → A → KC} {y : B → A}
    (hl : LiftsOn (Function.uncurry N) (U ×ˢ univ))
    (hs : ∃ q, ∀ x ∈ U, ∀ ξ, N x ξ ≠ 0 → Price q ξ) (hy : LiftsOn y U) :
    LiftsOn (fun x => density (N x) (y x)) U :=
  (LiftsOn.const _).smul (liftsOn_fourierZ hl hs hy)

theorem density_reflect (hl : Lifts M) (hs : BoundSupportZ M) (a : A) :
    density (fun ξ => M (-ξ)) a = density M (-a) := by
  rw [density, density, fourierZ_reflect hl hs]

variable {S : Type} [Reps X S] [AddCommGroup S] [Module ℝ S] [RepsCart X S]

variable [IntegrationTheory] [GenericTheory]

/-- If `M` is the characteristic function of the push and it is soft, then
the push is integration against its density. -/
theorem push_density (wl : Lifts w) (ws : BoundSupportZ w) (yl : Lifts y)
    (hm : SoftZ M) (e : ∀ ξ, push w y (ph ξ) = M ξ) (fl : Lifts f) :
    push w y f = ∫ᶻ a, density M a * f a := by
  change push w y f = push (density M) id f
  have hd := soft_density hm
  exact push_eq wl ws yl hd.lifts hd.boundSupportZ .id
    (fun ξ => (e ξ).trans (congrFun (cf_density hm) ξ).symm) fl

end

/-! ## Bandwidth from moment support -/

section

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {S : Type} [Reps X S] [AddCommGroup S] [Module ℝ S] [RepsCart X S]

variable [IntegrationTheory] {p q : ℝ}

theorem lifts_cf_push [GenericTheory]
    (wl : Lifts w) (ws : BoundSupportZ w) (yl : Lifts y) :
    Lifts (fun ξ => push w y (ph ξ)) := by
  unfold push
  refine LiftsOn.integralZ ((LiftsOn.id.snd.post wl).mul
    (LiftsOn.id.fst.pairZ (LiftsOn.id.snd.post yl)).phase) ?_
  obtain ⟨t,hc,ht,hs⟩ := ws.hasCompactSupport
  rw [volumeZ_set]
  exact ⟨t,hc,ht,fun _ _ x hx h => hs x hx (left_ne_zero_of_mul h)⟩

theorem hol_cf_push [ElemTheory]
    (wl : Lifts w) (ws : BoundSupportZ w) (yl : Lifts y)
    (hq : ∀ x, w x ≠ 0 → Price (-q) (y x)) (a : A) :
    Hol (fun ξ => push w y (ph ξ)) (disc q a) := by
  intro g hg hm
  apply arc_integralZ
  · intro x _
    by_cases hx : w x = 0
    · exact (Arc.const 0).congr (fun _ _ => by dsimp only; rw [hx, zero_mul])
    apply (Arc.const _).mul
    have i : Arc (fun t => pairZ (g t) (y x)) :=
      hg.bilinear (.const _) pairZLinear
    refine i.phase (fun t ht => ?_)
    rw [← pairZ_sub_left]
    have d := (mem_disc.mp (hm ht)).sub_trans (mem_disc.mp (hm zero_mem_delta)).sub_symm
    simpa only [add_neg_cancel] using d.price.pairZ (hq x hx)
  · intro t _
    refine integrableZ_volumeZ.mpr ⟨wl.mul ((LiftsOn.const (g t)).pairZ yl).phase,?_⟩
    obtain ⟨p,hp⟩ := ws
    exact ⟨p, fun x h => hp x (left_ne_zero_of_mul h)⟩

theorem band_cf_push [ElemTheory] [GenericTheory]
    (wl : Lifts w) (ws : BoundSupportZ w) (yl : Lifts y)
    (hp : ∀ ξ, push w y (ph ξ) ≠ 0 → Price (-p) ξ)
    (hq : ∀ x, w x ≠ 0 → Price (-q) (y x)) :
    PhaseBand p q (fun ξ => push w y (ph ξ)) :=
  ⟨lifts_cf_push wl ws yl, hp, hol_cf_push wl ws yl hq⟩

end

/-! ## First moments -/

theorem fourier_eq_cf (ρ : A → KC) (ξ : A) :
    fourierZ ρ ξ = fourierScale A • cf ρ (-ξ) := by
  rw [fourierZ_apply, cf, push]
  simp only [id_eq, ph, pairZ_neg_left, smul_eq_mul]
  congr 1
  exact integralZ_congr (fun _ _ => mul_comm ..)

section

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

variable [ArcTheory] [FourierTheory]

/-- Cauchy bound for first moments, with price loss given by the testing radius. -/
theorem price_first {ρ : A → KC} {p q r : ℝ}
    (hl : Lifts ρ) (hs : ∀ a, ρ a ≠ 0 → Price (-r) a)
    (hp : ∀ ξ, High r ξ → Price p (cf ρ ξ))
    {v : A} (hv : Price q v) :
    Price (p+q-r) (∫ᶻ a, pairZ a v • ρ a) := by
  have hc : BoundSupportZ ρ := ⟨_, hs⟩
  have hb ξ (h : ξ ∈ disc r 0) : Price p (fourierZ ρ ξ) := by
    rw [mem_disc, sub_zero] at h
    rw [fourier_eq_cf]
    simpa only [zero_add] using (ExactPrice.fourierScale A).price.smul (hp _ h.neg)
  have e := ((hol_fourierZ_iff hl hc).mpr hs 0).price_difZ_disc hb mem_disc_self hv
  rw [(hasDifZ_fourierZ hl hc 0 v).difZ, fourier_eq_cf, neg_zero, cf_zero, KC.smul_def] at e
  have d (x : K) (z : KC) :
      (-(KC.I * KC.ofK x)) • z = (-KC.I) * (x • z) := by
    rw [smul_eq_mul, KC.smul_def, ← neg_mul, mul_assoc]
  simp only [d, integral_cmul] at e
  rw [← mul_assoc] at e
  have hs' := ((ExactPrice.fourierScale A).ofK.mul ExactPrice.I.neg).low
  have g := e.div hs'
  rwa [mul_div_cancel_left₀ _ hs'.ne_zero, add_zero, sub_zero] at g

end

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Characteristic
