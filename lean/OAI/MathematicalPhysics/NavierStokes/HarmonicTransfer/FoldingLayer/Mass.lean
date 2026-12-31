module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Layer
public import OAI.Analysis.AsymptoticField.NearlyInternalMeasure.L2
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Mass

/-!
# Torus averages and mass
-/

open OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.NearlyInternalMeasure
open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Meridian average and torus mass in folding coordinates

Unlike `mass`, `av` leaves the angular variable free. It is often useful to
lift back to all coordinates (`bar`), in particular identifying this as a
plane translation average so differentiation is immediate.

Paper II A5.2–3.
-/

namespace HarmonicTransfer.FoldingLayer
open Analysis.AsymptoticField Meridian Long Set
variable [Scale]

open scoped FastCol

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {s : Set X}

section Square

@[simp] theorem unit_mass : unit.mass = 1 := by
  simp [unit, CIvl.len]

@[simp] theorem unit_base : unit.base = Icc 0 1 := rfl

theorem unit_int {f : 𝓡 → 𝓡} (hf : NearlyInternalOn f unit.base) :
    unit.intR f = intervalIntegral 0 1 f :=
  CIvl.intR_eq ⟨0, 1, zero_le_one⟩ hf

@[simp] theorem square_mass : square.mass = 1 := by simp [square]

@[simp] theorem square_base : square.base = Icc 0 1 ×ˢ Icc 0 1 := rfl

variable {f : Plane → 𝓡}

theorem square_int (hf : NearlyInternal f) :
    square.intR f = intervalIntegral 0 1 (fun x => intervalIntegral 0 1 (fun y => f (x, y))) := by
  rw [square, CMeasure.intR_prod, unit_int (NearlyInternalOn.intR hf.onSet)]
  exact intervalIntegral_congr fun _ _ => unit_int
    (hf.after ((NearlyInternalOn.const _).prod NearlyInternalOn.id))

theorem norm_square_int (hf : NearlyInternal f) {A : ℝ} (h : ∀ p, ‖f p‖ ≤ A) :
    ‖square.intR f‖ ≤ A := by
  simpa [CMeasure.intR_const] using square.norm_intR_le hf.onSet (.const 1)
    (fun _ _ => zero_le_one) ((norm_nonneg _).trans (h 0)) (fun x _ => by simpa using h x)

theorem unit_shift {g : 𝓡 → 𝓡} (hg : NearlyInternal g) (hp : Function.Periodic g 1) (x) :
    unit.intR (fun y => g (x + y)) = unit.intR g := by
  rw [unit_int (hg.after ((NearlyInternalOn.const x).add NearlyInternalOn.id)), unit_int hg.onSet]
  exact intervalIntegral_shift_period hg hp x

theorem unit_neg {g : 𝓡 → 𝓡} (hg : NearlyInternal g) (hp : Function.Periodic g 1) :
    unit.intR (fun y => g (-y)) = unit.intR g := by
  rw [unit_int (hg.after NearlyInternalOn.id.neg),
    unit_int hg.onSet, intervalIntegral_neg_period hg hp]

private def UnitSym (g : 𝓡 → 𝓡) : Prop :=
  ∀ {g' : 𝓡 → 𝓡}, NearlyInternal g' → Function.Periodic g' 1 →
    unit.intR (fun x => g' (g x)) = unit.intR g'

private theorem square_sym (hf : NearlyInternal f) (hp : ∀ p h, Deck h → f (p + h) = f p)
    {g k} (hg : UnitSym g) (hk : UnitSym k) :
    square.intR (fun p => f (g p.1, k p.2)) = square.intR f := by
  rw [square, CMeasure.intR_prod, CMeasure.intR_prod]
  refine Eq.trans ?_ (hg (NearlyInternalOn.intR hf.onSet) ?_)
  · apply unit.intR_congr
    exact fun x _ => hk (hf.after ((NearlyInternalOn.const _).prod NearlyInternalOn.id)) fun y => by
      simpa using hp (g x, y) (0, 1) (by simp [Deck])
  · intro x
    apply unit.intR_congr
    intro y _
    simpa using hp (x, y) (1, 0) (by simp [Deck])

theorem square_shift (hf : NearlyInternal f) (hp : ∀ p h, Deck h → f (p + h) = f p) (p) :
    square.intR (fun q => f (p + q)) = square.intR f :=
  square_sym hf hp (fun h k => unit_shift h k p.1) (fun h k => unit_shift h k p.2)

theorem square_neg (hf : NearlyInternal f) (hp : ∀ p h, Deck h → f (p + h) = f p) :
    square.intR (fun q => f (-q)) = square.intR f :=
  square_sym hf hp unit_neg unit_neg

end Square

section Average

variable {f g : Lab → 𝓡}

private theorem ni_loc (hf : NearlyInternal f) (θ : 𝓡) :
    NearlyInternal (fun p => f (loc p θ)) :=
  hf.after (niOn_loc .id (.const _))

theorem niOn_av {g : X → Lab → 𝓡} (hg : NearlyInternalOn (fun p => g p.1 p.2) (s ×ˢ univ))
    {θ : X → 𝓡} (ht : NearlyInternalOn θ s) :
    NearlyInternalOn (fun x => av (g x) (θ x)) s :=
  NearlyInternalOn.intR
    (hg.comp (NearlyInternalOn.id.fst.prod (niOn_loc NearlyInternalOn.id.snd ht.liftLeft))
    (fun _ h => ⟨h.1, trivial⟩))

theorem ni_av (hf : NearlyInternal f) : NearlyInternal (av f) :=
  niOn_av hf.liftRight NearlyInternalOn.id

theorem norm_av (hf : NearlyInternal f) {A : ℝ} (h : ∀ x, ‖f x‖ ≤ A) (θ) : ‖av f θ‖ ≤ A :=
  norm_square_int (ni_loc hf θ) fun _ => h _

theorem av_mono (hf : NearlyInternal f) (hg : NearlyInternal g)
    (h : ∀ x, f x ≤ g x) (θ) : av f θ ≤ av g θ :=
  square.mono (ni_loc hf θ).onSet (ni_loc hg θ).onSet fun _ _ => h _

theorem av_basic (g : 𝓡 → 𝓡) (θ) : av (fun x => g (x 1)) θ = g θ := by
  simp [av, CMeasure.intR_const]

@[simp] theorem av_const (c : 𝓡) (θ) : av (fun _ => c) θ = c :=
  av_basic (fun _ => c) θ

theorem av_nonneg (hf : NearlyInternal f) (h : ∀ x, 0 ≤ f x) (θ) : 0 ≤ av f θ := by
  simpa using av_mono (.const 0) hf h θ

theorem av_add (f g : Lab → 𝓡) (θ) :
    av (fun x => f x + g x) θ = av f θ + av g θ :=
  square.intR_add ..

theorem av_neg (f : Lab → 𝓡) (θ) :
    av (fun x => -f x) θ = -av f θ :=
  square.intR_neg ..

theorem av_sub (f g : Lab → 𝓡) (θ) :
    av (fun x => f x - g x) θ = av f θ - av g θ :=
  square.intR_sub ..

theorem av_const_mul (f : Lab → 𝓡) (c θ) :
    av (fun x => c * f x) θ = c * av f θ :=
  square.intR_const_mul ..

theorem Per.locDeck (hp : Per f) (θ) (p h) (hh : Deck h) :
    f (loc (p + h) θ) = f (loc p θ) := by
  simpa [← loc_add] using hp (loc p θ) _ (Period.loc hh (zero_mem _))

theorem Per.av_shift (hp : Per f) (θ) {t} (ht : t ∈ cInt) :
    av f (θ + t) = av f θ := by
  apply square.intR_congr
  intro p _
  simpa [← loc_add] using hp (loc p θ) _ (Period.loc (p := 0) (by simp [Deck]) ht)

theorem Per.av_periodic (hp : Per f) : Function.Periodic (av f) 1 :=
  fun θ => hp.av_shift θ (one_mem _)

theorem av_blink (hf : NearlyInternal f) (hp : Per f) (θ) :
    av (fun x => f (blink x)) θ = av f θ := by
  unfold av
  simp only [blink_loc]
  exact square_neg (ni_loc hf θ) (hp.locDeck θ)

theorem av_odd (hf : NearlyInternal f) (hp : Per f) (ho : ∀ x, f (blink x) = -f x) :
    av f = 0 := by
  funext θ
  have h := av_blink hf hp θ
  rw [funext ho, av_neg] at h
  exact neg_eq_self.mp h

theorem av_translate (hf : NearlyInternal f) (hp : Per f) (x θ) :
    av (fun y => f (x + y)) θ = av f (x 1 + θ) := by
  unfold av
  simpa only [loc_add, loc_foot] using
    square_shift (ni_loc hf (x 1 + θ)) (hp.locDeck _) (foot x)

/-- Covariance under any angular map. -/
theorem av_angle {F : Lab → Lab} {G : 𝓡 → 𝓡}
    (h : ∀ x, foot (F x) = foot x) (k : ∀ x, F x 1 = G (x 1)) (θ) :
    av (fun x => f (F x)) θ = av f (G θ) := by
  apply square.intR_congr
  intro p _
  exact congrArg f (lab_ext (by simp [h]) (k _))

/-- Lifted average. -/
def bar (f : Lab → 𝓡) (x : Lab) := av f (x 1)

theorem ni_bar (hf : NearlyInternal f) : NearlyInternal (bar f) :=
  (ni_av hf).after (NearlyInternalOn.id.apply 1)

theorem Per.bar (hp : Per f) : Per (bar f) :=
  fun _ _ ht => hp.av_shift _ ht.2

theorem norm_bar (hf : NearlyInternal f) {A : ℝ} (h : ∀ x, ‖f x‖ ≤ A) (x) : ‖bar f x‖ ≤ A :=
  norm_av hf h _

@[simp] theorem av_bar : av (bar f) = av f :=
  funext (av_basic _)

theorem bar_int (hf : NearlyInternal f) (hp : Per f) (x) :
    bar f x = square.intR (fun p => f (x + loc p 0)) := by
  have h := av_translate hf hp x 0
  rw [add_zero] at h
  exact h.symm

theorem Per.cds (hp : Per f) (vs) : Per (cds univ vs f) := by
  intro x h hh
  rw [← cds_comp_add_right, show (fun y => f (y + h)) = f from funext (fun y => hp y h hh)]

/-- Differentiating through a translation average. -/
private theorem regular_translate (hf : Regular f) (μ : CMeasure X)
    {d : X → Lab} (hn : NearlyInternalOn d μ.base) :
    Regular (fun x => μ.intR (fun p => f (x + d p))) ∧
      ∀ vs x, cds univ vs (fun y => μ.intR (fun p => f (y + d p))) x =
        μ.intR (fun p => cds univ vs f (x + d p)) := by
  have n (vs) : NearlyInternalOn
    (fun p => cds univ vs (fun y => f (y + d p.2)) p.1) (univ ×ˢ μ.base) := by
    simp only [cds_comp_add_right]
    exact (hf.cds uniqueDiffOn_univ vs).ni.after (NearlyInternalOn.id.fst.add hn.liftRight)
  obtain ⟨r, h⟩ := μ.functional.regOn (.of_isOpen isOpen_univ) uniqueDiffOn_univ
    (fun p _ => hf.after (RegularOn.id.add (.const (d p)))) n
  exact ⟨r, fun vs x => by simpa only [cds_comp_add_right] using h x trivial vs⟩

theorem regular_bar (hf : Regular f) (hp : Per f) : Regular (bar f) := by
  rw [funext (bar_int hf.ni hp)]
  exact (regular_translate hf square (niOn_loc NearlyInternalOn.id (.const 0))).1

theorem cds_bar (hf : Regular f) (hp : Per f) (vs) :
    cds univ vs (bar f) = bar (cds univ vs f) := by
  ext x
  rw [bar_int (hf.cds uniqueDiffOn_univ vs).ni (hp.cds vs), funext (bar_int hf.ni hp)]
  exact (regular_translate hf square (niOn_loc NearlyInternalOn.id (.const 0))).2 vs x

theorem cjet_bar (hf : Regular f) (hp : Per f) {P A} (hj : ∀ x, JetBound P f x A) (x) :
    JetBound P (bar f) x A := by
  refine ⟨(regular_bar hf hp).regAt Filter.univ_mem, fun vs hv => ?_⟩
  rw [cds_bar hf hp]
  exact norm_bar (hf.cds uniqueDiffOn_univ vs).ni (fun y => (hj y).bound vs hv) x

theorem cv_bar (hf : Regular f) (hp : Per f) (v) :
    cv (fun _ => v) (bar f) = bar (cv (fun _ => v) f) := by
  simpa only [cds_cv] using cds_bar hf hp [v]

theorem cv_bar_zero {l : Lab → Lab} (hl : ∀ x, l x 1 = 0) :
    cv l (bar f) = 0 := by
  funext x
  by_cases h : DifferentiableAt 𝓡 (bar f) x
  · rw [cv, ← h.lineDeriv_eq_fderiv]
    simp [lineDeriv, bar, hl]
  · rw [cv, fderiv_zero_of_not_differentiableAt h]
    rfl

theorem av_cv_zero (hf : Regular f) (hp : Per f) {v : Lab} (hv : v 1 = 0) :
    av (cv (fun _ => v) f) = 0 := by
  funext θ
  change bar (cv (fun _ => v) f) (loc 0 θ) = 0
  rw [← cv_bar hf hp, cv_bar_zero (fun _ => hv)]
  rfl

theorem av_vv (hf : Regular f) (hp : Per f) : av (vv f) = 0 :=
  av_cv_zero hf hp (by simp [asymptoticUnitVec])

theorem vv_bar : vv (bar f) = 0 := cv_bar_zero (by simp [asymptoticUnitVec])

end Average

/-!
### Torus L² on folding coordinates

Ultrametric L² estimates, Paper II A5.2–3. We keep the distinction between
the ordered-field square mass and the real-valued `mass` (square root of
ultrametric size) throughout. Scalar version; see also
`AsymptoticField.NearlyInternalMeasure.L2` for complex L².
-/

section Volume

/-- Torus volume. Use with periodic functions; more precisely, integrates
over a period cube. -/
def torus : CMeasure Lab :=
  (unit.prod square).map (niOn_loc NearlyInternalOn.id.snd NearlyInternalOn.id.fst) (mapsTo_univ ..)

@[simp] theorem torus_base : torus.base = univ := rfl

@[simp] theorem torus_mass : torus.mass = 1 := by
  change (unit.prod square).mass = 1
  simp

@[simp] theorem torus_const (c) : torus.intR (fun _ => c) = c := by
  simp [CMeasure.intR_const]

variable {f : Lab → 𝓡}

theorem torus_eq : torus.intR f = unit.intR (av f) := rfl

theorem torus_bar : torus.intR (bar f) = torus.intR f := by
  rw [torus_eq, av_bar, torus_eq]

theorem torus_translate (hf : NearlyInternal f) (hp : Per f) (x) :
    torus.intR (fun y => f (x + y)) = torus.intR f := by
  rw [torus_eq, funext (av_translate hf hp x), torus_eq]
  exact unit_shift (ni_av hf) hp.av_periodic _

theorem torus_cv (hf : Regular f) (hp : Per f) (v) :
    torus.intR (cv (fun _ => v) f) = 0 := by
  have h := (regular_translate hf torus NearlyInternalOn.id).2 [v] 0
  simp only [cds_cv, zero_add, torus_translate hf.ni hp] at h
  exact h.symm.trans (by simp [cv])

end Volume

section Algebra

variable {f g : Lab → 𝓡} {A : ℝ}

theorem mass_nonneg (f) : 0 ≤ mass f := Real.sqrt_nonneg _

theorem mass_eq (f) : mass f = √‖torus.intR (fun x => f x ^ 2)‖ := rfl

theorem mass_sq (f) : mass f ^ 2 = ‖torus.intR (fun x => f x ^ 2)‖ :=
  Real.sq_sqrt (norm_nonneg _)

@[simp] theorem mass_const (c) : mass (fun _ => c) = ‖c‖ := by
  rw [mass_eq, torus_const, norm_pow, Real.sqrt_sq (norm_nonneg _)]

theorem mass_translate (hf : NearlyInternal f) (hp : Per f)
    (x) : mass (fun y => f (x + y)) = mass f := by
  rw [mass_eq, mass_eq f,
      torus_translate (hf.pow 2) (hp.map (· ^ 2))]

theorem mass_l2 (f) : mass f = torus.l2 (fun x => (f x : 𝓒)) := (torus.l2_ofReal f).symm

theorem mass_le_mul (hf : NearlyInternal f) (hg : NearlyInternal g)
    (ha : 0 ≤ A) (h : ∀ x, ‖f x‖ ≤ A * ‖g x‖) :
    mass f ≤ A * mass g := by
  rw [mass_l2, mass_l2]
  exact torus.l2_le_mul hf.ofReal hg.ofReal ha (fun x _ => by simpa using h x)

theorem mass_mono (hf : NearlyInternal f) (hg : NearlyInternal g) (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    mass f ≤ mass g := by
  simpa using mass_le_mul hf hg zero_le_one (by simpa)

theorem mass_le (hf : NearlyInternal f) (h : ∀ x, ‖f x‖ ≤ A) : mass f ≤ A := by
  have ha := (norm_nonneg _).trans (h 0)
  simpa using mass_le_mul hf (.const 1) ha (by simpa)

theorem mass_mul (hf : NearlyInternal f) (hg : NearlyInternal g) (h : ∀ x, ‖f x‖ ≤ A) :
    mass (fun x => f x * g x) ≤ A * mass g :=
  mass_le_mul (hf.mul hg) hg ((norm_nonneg _).trans (h 0)) fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

theorem mass_mul' (hf : NearlyInternal f) (hg : NearlyInternal g) (h : ∀ x, ‖g x‖ ≤ A) :
    mass (fun x => f x * g x) ≤ A * mass f := by
  simpa only [mul_comm (g _)] using mass_mul hg hf h

theorem mass_const_mul (f : Lab → 𝓡) (c) : mass (fun x => c * f x) = ‖c‖ * mass f := by
  rw [mass_eq, mass_eq f]
  simp only [mul_pow, torus.intR_const_mul, norm_mul, norm_pow]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

@[simp] theorem mass_neg (f : Lab → 𝓡) : mass (fun x => -f x) = mass f := by
  simp [mass]

theorem torus_cauchy (hf : NearlyInternal f) (hg : NearlyInternal g) :
    ‖torus.intR (fun x => f x * g x)‖ ≤ mass f * mass g := by
  rw [mass_l2, mass_l2]
  simpa only [← map_mul, CMeasure.intC_ofReal, norm_algebraMap'] using
    torus.norm_intC_mul_le hf.ofReal hg.ofReal

theorem mass_add (hf : NearlyInternal f) (hg : NearlyInternal g) :
    mass (fun x => f x + g x) ≤ max (mass f) (mass g) := by
  rw [mass_l2, mass_l2, mass_l2]
  simpa only [map_add] using torus.l2_add hf.ofReal hg.ofReal

theorem mass_sub (hf : NearlyInternal f) (hg : NearlyInternal g) :
    mass (fun x => f x - g x) ≤ max (mass f) (mass g) := by
  simpa only [sub_eq_add_neg, mass_neg] using mass_add hf hg.neg

open Filter Topology in
theorem mass_limit {u : ℕ → Lab → 𝓡} (hu : ∀ n, NearlyInternal (u n)) (hf : NearlyInternal f)
    (ht : TendstoUniformlyOn u f atTop univ) (h : ∀ n, mass (u n) ≤ A) :
    mass f ≤ A := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε he
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp ht ε
    (((mass_nonneg _).trans (h 0)).trans_lt he)).exists
  have c := mass_add (hf.sub (hu n)) (hu n)
  simp only [sub_add_cancel] at c
  refine c.trans (max_le (mass_le (hf.sub (hu n)) ?_) ((h n).trans he.le))
  exact fun x => by rw [← dist_eq_norm]; exact (hn x trivial).le

theorem mass_int (μ : CMeasure X) (hm : μ.mass = 1) {g : Lab → X → 𝓡}
    (hg : NearlyInternalOn (fun p => g p.1 p.2) (univ ×ˢ μ.base)) (ha : 0 ≤ A)
    (h : ∀ y ∈ μ.base, mass (fun x => g x y) ≤ A) :
    mass (fun x => μ.intR (g x)) ≤ A := by
  rw [mass_l2]
  simp_rw [← μ.intC_ofReal]
  refine (torus.l2_intC μ hg.ofReal).trans ?_
  rw [torus.l2_swap μ hg.ofReal, hm, norm_one, Real.sqrt_one, one_mul]
  exact (μ.l2_prod_le torus hg.ofReal.swapPair ha
    (fun y hy => (mass_l2 _).symm.trans_le (h y hy))).trans (by simp [hm])

theorem mass_bar (hf : NearlyInternal f) (hp : Per f) : mass (bar f) ≤ mass f := by
  rw [funext (bar_int hf hp)]
  refine mass_int square square_mass
    (hf.after (NearlyInternalOn.id.fst.add (niOn_loc NearlyInternalOn.id.snd (.const 0))))
    (mass_nonneg _) fun p _ => ?_
  simp [add_comm _ (loc p 0), mass_translate hf hp]

theorem mass_intervalIntegral {g : Lab → 𝓡 → 𝓡}
    (hg : NearlyInternalOn (fun p => g p.1 p.2) (univ ×ˢ uIcc 0 1))
    (h : ∀ y ∈ uIcc 0 1, mass (fun x => g x y) ≤ A) :
    mass (fun x => intervalIntegral 0 1 (g x)) ≤ A := by
  have ha := (mass_nonneg _).trans (h 0 left_mem_uIcc)
  rw [uIcc_of_le zero_le_one] at hg h
  rw [← funext (fun x => unit_int (hg.holdLeft (mem_univ x)))]
  exact mass_int unit unit_mass hg ha h

end Algebra

/-!
## Paying physical soft estimates with torus mass

In the fold solve, physical compact fields are often bounded on their
nonzero set against a value at a label representing the point. Rather than
explicitly counting multiplicities and proving a Jacobian formula, use
`CMeasure.norm_spaceIntegral_le_intR`: via localization at a small scale,
the integral cost is bounded directly by the integral cost in label
variables. This is enough for our one-directional use.

-/

theorem unit_lower : CMeasure.LocalLower unit 1 1 :=
  CIvl.localLower ⟨0, 1, zero_le_one⟩ (by simp [CIvl.len])

theorem torus_integral_transfer
    {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {p : Lab → AsymptoticVector3} (hp : Regular p) (hpp : Per p) (hd : ∀ x, ‖fderiv 𝓡 p x‖ ≤ 1)
    {f : Lab → 𝓡} (hf : NearlyInternal f) (hfp : Per f) (hn : ∀ x, 0 ≤ f x)
    {g : AsymptoticVector3 → Y} (hg : Spaceable g) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ y, g y ≠ 0 → ∃ x, p x = y ∧ ‖g y‖ ≤ A * ‖f x‖) :
    ‖spaceIntegral g‖ ≤ A * ‖torus.intR f‖ := by
  let μ := unit.prod square
  let φ (q : 𝓡 × Plane) := loc q.2 q.1
  have hk : KSet μ.base := kSet_Icc.prod (kSet_Icc.prod kSet_Icc)
  have hl : CMeasure.LocalLower μ 3 1 :=
    unit_lower.prod (unit_lower.prod unit_lower)
  have hφ : NearlyInternalOn φ μ.base := niOn_loc NearlyInternalOn.id.snd NearlyInternalOn.id.fst
  change _ ≤ A * ‖μ.intR (fun q => f (φ q))‖
  refine CMeasure.norm_spaceIntegral_le_intR (μ := μ) hk zero_lt_one hl (hp.ni.after hφ) ?_
    (hf.after hφ) (fun _ _ => hn _) hg ha ?_

  · intro x _ y _
    rw [dist_eq_norm]
    refine hp.step_to_univ fun t _ => ?_
    rw [dirDerivWithin_univ]
    refine (ContinuousLinearMap.le_of_opNorm_le _ (hd _) _).trans ?_
    rw [one_mul, dist_eq_norm, Prod.norm_def]
    unfold φ
    rw [← loc_sub, norm_loc, max_comm]
    exact le_rfl
  · intro y hy
    obtain ⟨x, hx, hx'⟩ := h y hy
    obtain ⟨_, ⟨q, hq, rfl⟩, k⟩ := mod_period x
    refine ⟨q, hq, (hpp.sub k).symm.trans hx, ?_⟩
    rw [hfp.sub k] at hx'
    exact hx'

end HarmonicTransfer.FoldingLayer

end

end OAI.MathematicalPhysics.NavierStokes
