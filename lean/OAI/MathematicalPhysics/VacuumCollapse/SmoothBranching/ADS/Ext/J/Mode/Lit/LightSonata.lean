module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationSubstitution
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldPave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Lit.LightCoherent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Floquet analysis

After the Hermite ladder we give the radial inversion, then combine
it with angular Fourier analysis, following F E2.

* `test`: radial transform; `test_plunge` diagonalizes the oscillator.
  Finish `hermite_laws`. `Width.cut` and `Width.invert`.
* `freq`: Fourier coefficients in the Floquet clock.
  `coeff_bridge`: full coefficient equals radial test.
* `Rail.record`: spectral support of a window.
  `Rail.invert`: full inversion.
* `basis_mix`: key/level selection including angular multipliers.
* `chorus`: synthesis. `chord`: clock-weighted Hermitian pairing,
  Parseval in `chord_profile`.
* `sector_base`, `thin_iff`: window characterization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Lit

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ZoomCalc.KRing
open ZoomCalc Hermite
open scoped ComplexConjugate

section
variable [Zoom] {q h : K}

/-! ## Scaled Hermite system -/

def speed (q : K) := K.sqrt |q|
theorem speed_pos (n : q ≠ 0) : 0 < speed q := K.sqrt_pos.mpr (abs_pos.mpr n)
theorem speed_sq (q : K) : speed q ^ 2 = |q| := K.sq_sqrt (abs_nonneg _)

def test (q h : K) (f : K → KC) := ∫ᶻ x, scaled q h x • f x

def energy (q h : K) := |q| * (2*h+1)

def radD (f : K → KC) (x : K) := difZ f x 1

def plunge (q : K) (f : K → KC) (x : K) :=
  (q^2*x^2) • f x - radD (radD f) x

variable {f g : K → KC} {P R v : ℝ}

def solo (q h : K) (x : K) : KC := scaled q h x

theorem scaled_one (h : K) : scaled 1 h = H h := by
  funext; simp [scaled]

theorem test_sub (q h : K) (f g : K → KC) :
    test q h (fun x => f x - g x) = test q h f - test q h g := by
  simp only [test, smul_sub, integralZ_sub]

theorem test_add (q h : K) (f g : K → KC) :
    test q h (fun x => f x + g x) = test q h f + test q h g := by
  simp only [test, smul_add, integralZ_add]

theorem test_smul (q h c : K) (f : K → KC) :
    test q h (fun x => c • f x) = c • test q h f := by
  unfold test
  rw [← integralZ_smul]
  exact integralZ_congr fun _ _ => smul_comm _ _ _

theorem scaled_dead (q : K) (n : h < 0) (x : K) : scaled q h x = 0 := by
  unfold scaled
  rw [H_dead n]
  exact mul_zero _

theorem test_dead (q : K) (n : h < 0) (f : K → KC) : test q h f = 0 := by
  simp [test, scaled_dead q n]

theorem test_zero (q h : K) : test q h (fun _ => 0) = 0 := by simp [test]

def Width (P v : ℝ) (q : K) : Prop := 0 ≤ P ∧ ExactPrice (-P-2*v) q

theorem Width.price (w : Width P v q) : ExactPrice (-(P/2)-v) (speed q) := by
  have s := speed_sq q
  zprice [w.2, s]

theorem Width.half (w : Width P v q) : 0 ≤ P/2 := div_nonneg w.1 zero_le_two

theorem Width.ne (w : Width P v q) : q ≠ 0 := w.2.ne_zero

theorem exists_width (n : q ≠ 0) (hp : 0 ≤ P) : ∃ v, Width P v q := by
  obtain ⟨a, e⟩ := exists_exact n
  exact ⟨(-P-a)/2, hp, by rw [show -P-2*((-P-a)/2) = a by ring]; exact e⟩

section
variable [IntegrationTheory] [GenericTheory] [ElemTheory] [ArcTheory]

theorem Width.span (w : Width P v q) (hh : Price (-P) h) :
    PhaseBand (-v) (v+P) (scaled q h) := by
  have he := w.price
  have g := H_width w.half (h := h) (by zprice [hh])
  refine ⟨(LiftsOn.const _).mul (g.lifts.comp ((LiftsOn.const _).mul .id)
    (fun _ _ => trivial)), fun x n => ?_, fun x f a m => ?_⟩
  · have y := g.support (speed q * x) (right_ne_zero_of_mul n)
    zprice [he, y]
  · have s := ((Step.of_maps a m).scale he.price).mono
        (by linarith : P/2 ≤ -(P/2)-v+(v+P))
    exact (Arc.const _).mul (g.hol _ s.arc s.stays)

theorem Width.short (w : Width P v q) (hh : Price (-P) h) {x : K}
    (n : scaled q h x ≠ 0) : Price v x := by
  simpa only [neg_neg] using (w.span hh).support x n

theorem scaled_band (n : q ≠ 0) (h : K) : SoftZ (scaled q h) :=
  let ⟨_, pos, p⟩ := price_loss h
  let ⟨_, w⟩ := exists_width n pos
  (w.span p).softZ

theorem scaled_int (n : q ≠ 0) (h : K) : IntegrableZ (scaled q h) volumeZ :=
  (scaled_band n h).lifts.integrable_volumeZ (scaled_band n h).boundSupportZ

theorem scaled_reg (n : q ≠ 0) (h : K) : Reg (scaled q h) :=
  let ⟨_, g⟩ := scaled_band n h
  ⟨_, g.lifts, g.hol⟩

variable [FourierTheory]

theorem lifts_scaled {A R : Type} [Reps A R] {U : Set A}
    {q h x : A → K} (n : LiftsOn q U) (hh : LiftsOn h U) (hx : LiftsOn x U)
    (hi : ∀ z ∈ U, IntK (h z)) :
    LiftsOn (fun z => scaled (q z) (h z) (x z)) U :=
  n.abs.sqrt.sqrt.mul (lifts_H hh (n.abs.sqrt.mul hx) hi)

theorem Width.crude (w : Width P v q) (hi : IntK h) (hh : Price (-P) h) (x : K) :
    Price ((-P-2*v)/4 - P/2) (scaled q h x) := by
  have g := H_price w.half hi (by zprice [hh]) (K.sqrt |q| * x)
  unfold scaled
  zprice [w.2, g]

end

/-! ## Radial transform -/

def retime (q : K) (f : K → KC) (x : K) := f ((speed q)⁻¹ * x)

theorem retime_lifts (q : K) (hf : Lifts f) : Lifts (retime q f) :=
  hf.comp ((LiftsOn.const _).mul .id) fun _ _ => trivial

theorem Width.retime_band (w : Width P v q) (hf : PhaseBand (-v) (v+P) f) :
    PhaseBand (P/2) (P/2) (retime q f) where
  lifts := retime_lifts _ hf.lifts
  support x n := by zprice [w.price, hf.support ((speed q)⁻¹ * x) n]
  hol _ _ a m :=
    let s := ((Step.of_maps a m).scale w.price.inv.price).mono
      (by linarith : v+P ≤ -(-(P/2)-v)+(P/2))
    hf.hol _ s.arc s.stays

variable [IntegrationTheory]

theorem volume_scale_one
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {f : K → A} (i : IntegrableZ f volumeZ) {a : K} (ha : 0 < a) :
    (∫ᶻ x, f x) = ∫ᶻ x, a • f (a*x) := by
  rw [integralZ_smul]
  have e := volumeZ_scale i ha.ne'
  have card : Nat.card (Cart.Index K) = 1 := Nat.card_unique (α := Unit)
  rw [abs_of_pos ha, card, pow_one] at e
  exact e.symm

variable [GenericTheory] [ElemTheory] [ArcTheory]

theorem test_retime (n : q ≠ 0) (hf : Lifts f) (h : K) :
    (speed q).sqrt • test q h f = ∫ᶻ x, H h x • retime q f x := by
  have p := speed_pos n
  rw [test, volume_scale_one ((scaled_int n h).smul_right hf) (inv_pos.mpr p),
    ← integralZ_smul]
  apply integralZ_congr
  intro x _
  change _ • (_ • ( ((speed q).sqrt * H h (speed q*((speed q)⁻¹*x))) • retime q f x)) = _
  rw [mul_inv_cancel_left₀ p.ne']
  kring +merge [K.sq_sqrt p.le, p.ne']

variable [FourierTheory]

theorem test_complete (n : q ≠ 0) (hf : Lifts f)
    (d : ∀ h : K, IntK h → test q h f = 0) : f = 0 := by
  have e := H_complete (retime_lifts q hf) (fun h i => by
    rw [← test_retime n hf, d h i, smul_zero])
  funext x
  have z := congrFun e (speed q * x)
  rwa [retime, inv_mul_cancel_left₀ (speed_pos n).ne'] at z

theorem Width.cut (w : Width P v q) (hf : PhaseBand (-v) (v+P) f)
    (hi : IntK h) (t : test q h f ≠ 0) : Price (-P) h := by
  have e := H_cut w.half (w.retime_band hf) hi (by
    rw [← test_retime w.ne hf.lifts]
    exact smul_ne_zero (K.sqrt_pos.mpr (speed_pos w.ne)).ne' t)
  zprice [e]

omit [IntegrationTheory] [GenericTheory] [ElemTheory] [ArcTheory] [FourierTheory] in
theorem int_cast {A : Type} (μ : MeasureZ A) (f : A → K) :
    ((integralZ μ f : K) : KC) = ∫ᶻ x, (f x : KC) ∂μ :=
  map_integralZ μ f (Algebra.linearMap K KC)

theorem test_unit (n : q ≠ 0) (i : IntK h) (p : 0 ≤ h) :
    test q h (solo q h) = 1 := by
  have l : Lifts (solo q h) := (scaled_reg n h).ofK.lifts
  have s := speed_pos n
  apply smul_right_injective _ (K.sqrt_pos.mpr s).ne'
  dsimp only
  rw [test_retime n l]
  have a := congrArg (fun y : K => (y : KC)) (H_unit i p)
  rw [KC.ofK_one] at a
  rw [← a, int_cast, ← integralZ_smul]
  apply integralZ_congr
  intro x _
  change H h x • (( (speed q).sqrt * H h (speed q*((speed q)⁻¹*x)) : K) : KC) = _
  rw [mul_inv_cancel_left₀ s.ne']
  kring +merge

omit [IntegrationTheory] [GenericTheory] [ElemTheory] [ArcTheory] [FourierTheory] in
theorem speed_drift {f : K → K} {a x v}
    (h : HasDifZ f (a*x) 1 v) :
    HasDifZ (fun y => f (a*y)) x 1 (a*v) :=
  (h.dir_smul a).congr_line (.of_forall fun _ => congrArg f (by kring +merge))

theorem scaled_D (i : IntK h) (p : 0 ≤ h) (x : K) :
    HasDifZ (scaled q h) x 1
      ((speed q).sqrt * (speed q * difZ (H h) (speed q*x) 1)) :=
  have d := H_dx i p (speed q*x)
  (speed_drift (d.congr_value d.difZ.symm)).const_smul _

theorem scaled_DD (i : IntK h) (p : 0 ≤ h) (x : K) :
    HasDifZ (fun y => difZ (scaled q h) y 1) x 1
      ((q^2*x^2-energy q h)*scaled q h x) := by
  simp only [(scaled_D i p (q := q) _).difZ]
  have d := speed_drift (H_eigen i p (speed q*x))
  refine ((d.const_smul (speed q)).const_smul (speed q).sqrt).congr_value ?_
  unfold energy scaled
  rw [show K.sqrt |q| = speed q by rfl]
  kring +merge [speed_sq q, sq_abs q]

theorem plunge_solo (i : IntK h) (p : 0 ≤ h) (x : K) :
    plunge q (solo q h) x = energy q h • solo q h x := by
  have e : radD (solo q h) = fun y => ↑(difZ (scaled q h) y 1) := by
    funext y
    have d := scaled_D i p (q := q) y
    exact (wire_cast (d.congr_value d.difZ.symm)).difZ
  rw [plunge, e, radD, (wire_cast (scaled_DD i p x)).difZ]
  unfold solo; kring +merge

variable [TransferTheory] [FilterTheory]

theorem test_plunge (n : q ≠ 0) (i : IntK h) (hf : Reg f) :
    test q h (plunge q f) = energy q h • test q h f := by
  rcases lt_or_ge h 0 with m|p
  · rw [test_dead q m, test_dead q m, smul_zero]
  have g : Reg (radD f) := hf.difZ_dir 1
  have j : Lifts (plunge q f) :=
    ((((Reg.const _).mul (.pow .id _)).smul hf).sub (g.difZ_dir 1)).lifts
  let v := scaled q h
  let dv (x : K) := difZ v x 1
  have r : Reg v := scaled_reg n h
  have b : IntegrableZ v volumeZ := scaled_int n h
  have d x : HasDifZ v x 1 (dv x) := (r.holAt x).hasDifZ _
  have bd : IntegrableZ dv volumeZ :=
    integrableZ_volumeZ_dif b (r.difZ_dir 1).lifts d
  rw [← sub_eq_zero, test, test, ← integralZ_smul, ← integralZ_sub]
  apply volumeZ_dif (v := 1) ((bd.smul_right hf.lifts).sub (b.smul_right g.lifts))
    ((b.smul_right j).sub ((b.smul_right hf.lifts).smul_left (.const _)))
  intro x
  have dd : HasDifZ dv x 1 ((q^2*x^2-energy q h)*v x) := scaled_DD i p x
  have df : HasDifZ f x 1 (radD f x) := (hf.holAt x).hasDifZ _
  have dg : HasDifZ (radD f) x 1 (radD (radD f) x) := (g.holAt x).hasDifZ _
  exact ((dd.smul df).sub ((d x).smul dg)).congr_value (by unfold plunge; kring +merge)

theorem test_solo (n : q ≠ 0) (i : IntK h) {k} (j : IntK k) (p : 0 ≤ k) :
    test q h (solo q k) = if h = k then 1 else 0 := by
  split
  · subst k; exact test_unit n i p
  · next ne =>
      have e := test_plunge n i (f := solo q k) (scaled_reg n k).ofK
      rw [funext (plunge_solo j p), test_smul] at e
      unfold energy at e
      kring +merge [e, abs_ne_zero.mpr n, sub_ne_zero.mpr ne]

theorem scaled_ortho (n : q ≠ 0) (i : IntK h) {k} (j : IntK k) (p : 0 ≤ k) :
    (∫ᶻ x, scaled q h x * scaled q k x) = if h = k then 1 else 0 := by
  suffices ( ((∫ᶻ x, scaled q h x * scaled q k x) : K) : KC) =
      ((if h = k then 1 else 0 : K) : KC) by kring +merge [this]
  rw [int_cast, apply_ite ((↑) : K → KC), KC.ofK_one, KC.ofK_zero, ← test_solo n i j p,
    test]
  exact integralZ_congr fun _ _ => by unfold solo; kring +merge

theorem hermite_laws : Hermite.Laws where
  zero_pos := H_bright.1
  zero_unit := H_bright.2
  ground x := by rw [H_ground x, H_ground 0, bell_zero, mul_one]; rfl
  regular _ _ P n p :=
    let g := H_width (div_nonneg n zero_le_two) (by zprice [p])
    ⟨g.lifts, g.hol⟩
  short _ _ P n p _ t :=
    (H_width (div_nonneg n zero_le_two) (by zprice [p])).support _ t
  crude i _ P n p := H_price (div_nonneg n zero_le_two) i (by zprice [p])
  lifts := lifts_H (.fst .id) (.snd .id) (fun _ i => i)
  orthonormal i _ j p := by
    simpa only [scaled_one] using scaled_ortho one_ne_zero i j p
  reflection := H_flip
  down i p x := by rw [(H_dx i p x).difZ]; kring
  up i p x := by rw [(H_up i p x).difZ]; kring
  eigen i p x := (H_eigen i p x).difZ

/-- Radial inversion in a width box. -/
theorem Width.invert (w : Width P v q) (hf : PhaseBand (-v) (v+P) f) (x : K) :
    (∫ᶻ h, scaled q h x • test q h f ∂gridZ) = f x := by
  let c (h : K) := test q h f
  have lc : LiftsOn c gridZ.set := by
    unfold c test
    apply LiftsOn.integralZ
    · exact (lifts_scaled (.const _) (.fst .id) (.snd .id)
        (fun _ i => i.1 ())).smul (hf.lifts.comp (.snd .id) (fun _ _ => trivial))
    · exact support_vol fun _ _ _ n =>
        hf.support _ (fun e => n (by rw [e, smul_zero]))
  let g (x : K) := ∫ᶻ h, scaled q h x • c h ∂gridZ
  have lg : Lifts g := by
    unfold g
    apply LiftsOn.integralZ
    · exact (lifts_scaled (.const _) (.snd .id) (.fst .id) (fun _ i => i.2 ())).smul
        (lc.comp (.snd .id) (fun _ i => i.2))
    · refine support_grid fun _ _ k j n => w.cut hf (j ()) ?_
      change c k ≠ 0
      intro e
      exact n (by rw [e, smul_zero])
  have t (h : K) (i : IntK h) : test q h g = test q h f := by
    rcases lt_or_ge h 0 with n|p
    · rw [test_dead q n, test_dead q n]
    rw [test]
    simp only [g, ← integralZ_smul]
    rw [integralZ_swap]
    · have e (k : K) : (∫ᶻ x, scaled q h x • scaled q k x • c k) =
          test q k (solo q h) * c k := by
        rw [test, ← int_mul_right]
        exact integralZ_congr fun _ _ => by unfold solo; kring +merge
      simp only [e]
      rw [gridZ_eq_single (cartInt_k.mpr i), test_solo w.ne i i p,
        ite_eq_left rfl, one_mul]
      · intro k j ne
        rw [test_solo w.ne (cartInt_k.mp j) i p, ite_eq_right ne, zero_mul]
    · exact (lifts_scaled (.const _) (.const _) (.fst .id) (fun _ _ => i)).smul
        ((lifts_scaled (.const _) (.snd .id) (.fst .id) (fun _ i => i.2 ())).smul
          (lc.comp (.snd .id) (fun _ i => i.2)))
    · apply SupportFamilyZ.uncurry
      · refine support_grid fun _ _ k j n => w.cut hf (j ()) ?_
        change c k ≠ 0
        intro e
        exact n (by rw [e, smul_zero, smul_zero])
      · obtain ⟨_, band⟩ := scaled_band w.ne h
        exact support_vol fun _ _ _ n => band.support _ (fun e => n (by rw [e, zero_smul]))
  have z := test_complete w.ne (lg.sub hf.lifts) fun h i => by rw [test_sub, t h i, sub_self]
  exact sub_eq_zero.mp (congrFun z x)

end

/-! ## Angular transform in the clock -/

variable [Zoom]
local notation "tau" => 2 * K.pi

def dial (p : Plane) (t : K) := p.iθ (tau*t)
def clockAv (p : Plane) (g : K → KC) :=
  ∫ᶻ t, p.clockRate (tau*t) • g (tau*t) ∂unitZ
def freq (p : Plane) (g : K → KC) (k : K) :=
  fourierCoeffZ (fun t => g (dial p t)) k

variable {p : Plane} {w P R v : ℝ} {l : Label} {h k σ : K} {f : K4 → KC}

theorem radial_eq (p : Plane) (l : Label) (σ : K) (f : K4 → KC) (x : K) :
    p.radial l σ f x = clockAv p (envelope p l σ f x) := by
  simp only [clockAv, envelope, Plane.radial, amp, mul_smul, pad]

section
variable [PlaneTheory] (hp : p.Valid w)

section
include hp

theorem dial_lifts : Lifts (dial p) :=
  hp.calculus.iθ_uniform.lifts.comp ((LiftsOn.const _).mul .id) fun _ _ => trivial

theorem dial_per {g : K → KC} (hg : Plane.Wraps g) :
    PeriodicZ (fun t => g (dial p t)) := by
  intro t k i
  dsimp only [dial]
  rw [mul_add, mul_comm _ k, hp.calculus.iθ_quasi _ _ (cartInt_k.mp i)]
  exact hg _ _ (cartInt_k.mp i)

variable [ArcTheory]

theorem Step.dial_step {s : K → K} (hs : Step R s) (hw : w ≤ R) :
    Step R (fun t => dial p (s t)) :=
  (hs.scale0 (c := tau) (by zprice [])).iθ hp hw

variable [IntegrationTheory]

theorem clockAv_eq {g : K → KC} (lg : Lifts g) :
    clockAv p g = ∫ᶻ t, g (dial p t) ∂unitZ := by
  have pos := (mul_pos zero_lt_two K.pi_pos).ne'
  let u (t : K) := tau⁻¹ * p.θ (tau*t)
  have a : u 0 = 0 := by simp [u, hp.calculus.θ_odd.map_zero]
  have b : u 1 = 1 := by
    have e := hp.calculus.θ_quasi 0 1 .one
    rw [hp.calculus.θ_odd.map_zero, one_mul, zero_add] at e
    simp only [u, mul_one, e, inv_mul_cancel₀ pos]
  have d (t : K) : HasDifZ u t 1 (p.clockRate (tau*t)) := by
    have v := (Reg.of_uniform hp.calculus.θ_uniform).holAt (tau*t)
    have h := ((v.hasDifZ 1).comp_k ((HasDifZ.const tau).mul (HasDifZ.id (x := t)
      (v := 1)))).const_smul (tau⁻¹)
    rw [hp.calculus.θ_dif] at h
    exact h.congr_value (by rw [Plane.clockRate]; kring +merge [pos])
  have s := (LiftsOn.const tau).mul (LiftsOn.id (U := Set.uIcc (0:K) 1))
  have e := boxZ_subst (lg.comp (dial_lifts hp) (fun _ _ => trivial))
    ((LiftsOn.const (tau⁻¹)).mul (hp.calculus.θ_uniform.lifts.comp s (fun _ _ => trivial)))
    (hp.coefClock.unif.lifts.comp s (fun _ _ => trivial)) (fun t _ => d t)
  unfold u at a b
  rw [a, b] at e
  simp only [dial, mul_inv_cancel_left₀ pos, hp.calculus.iθ_θ] at e
  exact e

theorem clockAv_freq {g : K → KC} (lg : Lifts g) (k : K) :
    clockAv p (fun s => KC.phase (-(k*p.θ s)) * g s) = freq p g k := by
  rw [clockAv_eq hp
      ((((LiftsOn.const _).mul hp.calculus.θ_uniform.lifts).neg.phase).mul lg),
    freq, fourierCoeffZ_apply]
  apply integralZ_congr
  intro t _
  simp only [waveZ, pairZ_k, KC.wave, dial, hp.calculus.θ_iθ, smul_eq_mul]
  rw [show -(k*(tau*t)) = tau*(-k*t) by kring]

theorem radial_key (l : Label) (σ k : K) {f : K4 → KC} (x : K)
    (lg : Lifts (envelope p l σ f x)) :
    p.radial (l.1, k) σ f x = freq p (envelope p l σ f x) (k-l.ell) := by
  rw [radial_eq, ← clockAv_freq hp lg, funext (envelope_shift p l σ k f x)]

end

section
variable [ArcTheory]
include hp

theorem Angular.dial_flt (hw : w ≤ R) {g} (hg : Angular R g) :
    UniformZ R (fun t => g (dial p t)) :=
  ⟨hg.unif.lifts.comp (dial_lifts hp) (fun _ _ => trivial),
    fun _ _ a m => ((Step.of_maps a m).dial_step hp hw).test hg.unif le_rfl⟩

variable [FourierTheory] (hw : w ≤ R) {g : K → KC}
include hw

theorem Angular.freq_cut (hg : Angular R g) (i : IntK k) (n : freq p g k ≠ 0) : Price (-R) k :=
  let a := hg.dial_flt hp hw
  (hol_iff_fourierCoeffZ a.lifts (dial_per hp hg.per)).mp a.hol k (cartInt_k.mpr i) n

theorem Angular.invert (hg : Angular R g) (s : K) :
    (∫ᶻ k, KC.phase (k*p.θ s) * freq p g k ∂gridZ) = g s := by
  have a := hg.dial_flt hp hw
  have e := congrFun (synthZ_fourierCoeffZ_of_hol a.lifts (dial_per hp hg.per) a.hol)
    (p.θ s / tau)
  have pos := (mul_pos zero_lt_two K.pi_pos).ne'
  rw [synthZ_apply, dial, mul_div_cancel₀ _ pos, hp.calculus.iθ_θ] at e
  refine Eq.trans (integralZ_congr ?_) e
  intro k _
  simp only [waveZ, pairZ_k, KC.wave, smul_eq_mul]
  rw [show tau*(k*(p.θ s/tau)) = k*p.θ s by kring +merge [pos]]
  rfl

end

/-! ## Liftability of the geometry, also varying labels -/

variable {A T : Type} [Reps A T] {U : Set A}
variable {X : A → K4}

section
variable {l : A → Label} {σ : A → K} {x s : A → K}
  (hl : LiftsOn l U) (en : ∀ a ∈ U, (l a).q ≠ 0)
include hp hl en

theorem lifts_pad (hx : LiftsOn x U) (hs : LiftsOn s U) :
    LiftsOn (fun a => pad p (l a) (x a) (s a)) U :=
  ((hs.post hp.coefρ.unif.lifts).mul hx).add
    ((hl.fst.fst.div hl.fst.snd en).mul (hs.post hp.coefξ.unif.lifts))

theorem lifts_xi (hx : LiftsOn x U) (hs : LiftsOn s U) :
    LiftsOn (fun a => xi p (l a) (x a) (s a)) U :=
  (hx.sub ((hl.fst.fst.div hl.fst.snd en).mul (hs.post hp.coefξ.unif.lifts))).div
    (hs.post hp.coefρ.unif.lifts) fun _ _ => (hp.ρ_pos _).ne'

variable [TransferTheory] [ArcTheory] [FilterTheory]

theorem lifts_phase (hσ : LiftsOn σ U) (hx : LiftsOn X U) :
    LiftsOn (fun a => p.phase (l a) (σ a) (X a)) U := by
  have q := hl.fst.snd
  have b := hl.fst.fst
  have y := b.div q en
  have t := hx.apply 3
  have pitch := ((hl.snd.add (((LiftsOn.const p.c).mul (b.pow 2)).div q en)).add
    (hσ.mul (.const p.Ω)))
  have ξ := Reg.of_uniform hp.coefξ.unif
  have v := t.post (ξ.difZ_dir 1).lifts
  have c := t.post ξ.lifts
  have site := ((hx.apply 1).sub
    (y.neg.mul ((v.mul (hx.apply 2)).add (hx.apply 0)))).sub
      (((y.neg.pow 2).div (.const 2) (fun _ _ => two_ne_zero)).mul
        ((v.mul c).add (t.post hp.calculus.W_uniform.lifts)))
  have g := Reg.of_uniform hp.coefρ.unif
  have d := (q.mul (t.post (g.difZ_dir 1).lifts)).div
    ((LiftsOn.const 2).mul (t.post g.lifts))
    (fun _ _ => mul_ne_zero two_ne_zero (hp.ρ_pos _).ne')
  have z := ((q.mul site).add (hσ.mul (t.post hp.calculus.S_uniform.lifts))).add
    (d.mul (((hx.apply 2).sub (y.mul c)).pow 2))
  exact z.add (pitch.mul (t.post hp.calculus.θ_uniform.lifts))

variable [ElemTheory]

theorem lifts_envelope (hf : Lifts f) (hσ : LiftsOn σ U)
    (hx : LiftsOn x U) (hs : LiftsOn s U) :
    LiftsOn (fun a => envelope p (l a) (σ a) f (x a) (s a)) U :=
  let X := liftsOn_section (lifts_pad hp hl en hx hs) hs
  (hs.post hp.coefAmp.unif.lifts).smul
    ((lifts_phase hp hl en hσ X).neg.phase.mul (X.post hf))

variable [GenericTheory] [IntegrationTheory] [FourierTheory]

omit [FourierTheory] in
theorem lifts_radial (hf : Lifts f) (hσ : LiftsOn σ U)
    (hx : LiftsOn x U) :
    LiftsOn (fun a => p.radial (l a) (σ a) f (x a)) U := by
  simp only [radial_eq, clockAv]
  apply LiftsOn.integralZ_finite
  have i : LiftsOn id (U ×ˢ (unitZ : MeasureZ K).set) := .id
  have m : Set.MapsTo Prod.fst (U ×ˢ (unitZ : MeasureZ K).set) U := fun _ h => h.1
  have d := (LiftsOn.const tau).mul i.snd
  exact (d.post hp.coefClock.unif.lifts).smul
    (lifts_envelope hp (hl.comp i.fst m) (fun _ h => en _ h.1) hf
      (hσ.comp i.fst m) (hx.comp i.fst m) d)

end

variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]
         [IntegrationTheory] [GenericTheory] [FourierTheory]

include hp in
theorem lifts_basis {N : A → Note} (hn : LiftsOn N U)
    (q : ∀ a ∈ U, (N a).q ≠ 0) (i : ∀ a ∈ U, IntK (N a).level) (hx : LiftsOn X U) :
    LiftsOn (fun a => p.basis (N a) (X a)) U := by
  have l : LiftsOn (fun a => (N a).lab) U := hn.fst.pair hn.snd.snd.snd
  simp only [basis_play, play]
  exact ((hx.apply 3).post hp.coefIAmp.unif.lifts).smul
    ((lifts_phase hp l q hn.snd.fst hx).phase.mul
      (lifts_scaled hn.fst.snd hn.snd.snd.fst
        (lifts_xi hp l q (hx.apply 2) (hx.apply 3)) i).ofK)

section
include hp

omit [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]
    [GenericTheory] [FourierTheory] in
theorem xi_vol (l : Label) (s : K) {u : K → KC} (i : IntegrableZ u volumeZ) :
    (∫ᶻ x, (p.ρ s)⁻¹ • u (xi p l x s)) = ∫ᶻ x, u x := by
  simp only [xi, div_eq_mul_inv]
  refine volumeZ_subst i ?_ ?_ ((LiftsOn.id.sub (.const _)).mul (.const _)) (.const _) ?_
  · intro x y h
    exact mul_lt_mul_of_pos_right (by gcongr) (inv_pos.mpr (hp.ρ_pos s))
  · intro x
    exact ⟨pad p l x s, by simpa only [xi, div_eq_mul_inv] using xi_pad hp l x s⟩
  · intro x
    exact ((HasDifZ.id.sub (.const _)).mul (.const _)).congr_value (by kring)

omit [FourierTheory] in
theorem coeff_bridge (n : Note) (q : n.q ≠ 0) (hf : Lifts f) :
    p.coeff n f = test n.q n.level (p.radial n.lab n.spin f) := by
  let e (x t : K) :=
    scaled n.q n.level x •
    p.clockRate (tau*t) • envelope p n.lab n.spin f x (tau*t)
  have ly := scaled_int q n.level
  have la : Lifts (fun z : K × K => p.clockRate (tau*z.2) •
      envelope p n.lab n.spin f z.1 (tau*z.2)) := by
    have i : Lifts (id : K × K → _) := .id
    have t := (LiftsOn.const tau).mul i.snd
    exact (t.post hp.coefClock.unif.lifts).smul
      (lifts_envelope hp (.const _) (fun _ _ => q) hf (.const _) i.fst t)
  rw [test, funext (radial_eq p n.lab n.spin f)]
  simp only [clockAv, ← integralZ_smul]
  rw [integralZ_swap]
  · unfold Plane.coeff pave
    apply integralZ_congr
    intro t _
    let s := tau*t
    have i : IntegrableZ (fun x => e x t) volumeZ :=
      ly.smul_right ((LiftsOn.id.pair (.const t)).post la)
    refine Eq.trans (integralZ_congr ?_) (xi_vol hp n.lab s i)
    intro x _
    let X := section4 x s
    let a := xi p n.lab x s
    change (p.A s * p.clockRate s) • (conj (p.basis n X) * f X) =
      (p.ρ s)⁻¹ • scaled n.q n.level a • p.clockRate s •
        envelope p n.lab n.spin f (xi p n.lab x s) s
    rw [basis_play, play, show X 2 = x by rfl, show X 3 = s by rfl,
      envelope, pad_xi hp, ← KC.conj_phase]
    kring +merge [hp.amp_sq s, (hp.amp_pos s).ne', (hp.ρ_pos s).ne']
  · exact ((LiftsOn.id.fst).post ly.lifts).smul (la.mono (Set.subset_univ _))
  · obtain ⟨_, b⟩ := ly.boundSupport
    exact SupportFamilyZ.uncurry (.of_compact unitZ.compact_set _ _)
      (support_vol fun _ _ _ n => b _ (fun e => n (by rw [e, zero_smul])))

theorem lifts_coef {N : A → Note} (hn : LiftsOn N U)
    (q : ∀ a ∈ U, (N a).q ≠ 0) (i : ∀ a ∈ U, IntK (N a).level)
    (lf : Lifts f) (sf : Short f) :
    LiftsOn (fun a => p.coeff (N a) f) U := by
  unfold Plane.coeff pave
  apply LiftsOn.integralZ_finite
  change LiftsOn (fun z => integralZ volumeZ _) _
  apply LiftsOn.integralZ
  · have j : LiftsOn id ((U ×ˢ (unitZ : MeasureZ K).set) ×ˢ (volumeZ : MeasureZ K).set) :=
      .id
    have X := liftsOn_section j.snd ((LiftsOn.const tau).mul j.fst.snd)
    have b := lifts_basis hp (hn.comp j.fst.fst (fun _ g => g.1.1))
      (fun _ g => q _ g.1.1) (fun _ g => i _ g.1.1) X
    exact ((X.apply 3).post (hp.coefA.mul hp.coefClock).unif.lifts).smul
      (b.conj.mul (X.post lf))
  · obtain ⟨r, s⟩ := sf
    refine support_vol (p := r) fun a _ y n =>
      s (section4 y (tau*a.2)) (fun e => n ?_)
    simp only [e, mul_zero, smul_zero]

end

end

/-! ## Windowed analysis -/

theorem rail_of_fit (fit : FitsWindow w P R l) (ell : Price (-R) l.ell)
    (spin : Price (-R) σ) : ∃ v, Rail w P R v l σ :=
  let ⟨_, d⟩ := exists_width fit.charge fit.nonneg
  ⟨_, fit, d.2, ell, spin⟩

theorem large_rail (w : ℝ) (n : l.q ≠ 0) (σ : K) (s : ℝ) :
    ∃ P v, s ≤ P ∧ Rail w P P v l σ := by
  obtain ⟨a, aa⟩ := exists_price (l.b^2/l.q)
  obtain ⟨b, bb⟩ := exists_price l.ell
  obtain ⟨c, cc⟩ := exists_price σ
  obtain ⟨P, w', s', nn, ax, bx, cx⟩ : ∃ P, w ≤ P ∧ s ≤ P ∧ 0 ≤ P ∧
      -P ≤ a ∧ -P ≤ b ∧ -P ≤ c := by
    simp only [neg_le, ← max_le_iff]
    exact ⟨_, le_rfl⟩
  obtain ⟨v, h⟩ := rail_of_fit ⟨w', nn, le_rfl, n, aa.mono ax⟩
    (bb.mono bx) (cc.mono cx)
  exact ⟨P, v, s', h⟩

theorem rebase (fit : FitsWindow w P R l) (spin : Price (-R) σ) :
    ∃ x v, Label.Syn (l.1, x) l ∧ Rail w P R v (l.1, x) σ := by
  obtain ⟨k, i, d⟩ := IntK.exists_nearest l.ell
  let m : Label := (l.1, l.ell-k)
  have e : m.Syn l := ⟨rfl, by
    change IntK (l.ell-k - l.ell)
    rw [sub_right_comm, sub_self, zero_sub]
    exact i.neg⟩
  have u : Price (-R) m.ell :=
    have a : Price (-R) (1/2:K) := by zprice [fit.nonneg.trans fit.radial]
    a.of_abs_le (d.trans (le_abs_self _))
  obtain ⟨v, b⟩ := rail_of_fit (l := m)
    ⟨fit.geometry, fit.nonneg, fit.radial, fit.charge, fit.offset⟩ u spin
  exact ⟨_, _, e, b⟩

theorem fit_profile (w : ℝ) (n : l.q ≠ 0) (hf : Profile l f) (σ : K) :
    ∃ P v, Rail w P P v l σ ∧ Window P P l f := by
  obtain ⟨e, a⟩ := exists_exact n
  obtain ⟨r, u⟩ := hf.reg
  obtain ⟨s, d⟩ := hf.short
  obtain ⟨P, v, le, b⟩ := large_rail w n σ (max r (max (e+2*r) (-(e+2*s))))
  simp only [max_le_iff] at le
  refine ⟨_, _, b, Window.of_uniform (a.low.mono ?_) le.1 u hf.flo ?_⟩
  · linarith [le.2.1]
  · intro X ne
    zprice [a, le.2.2, d X ne]

theorem syn_key (l : Label) (k) (i : IntK (k-l.ell)) : Label.Syn (l.1, k) l :=
  ⟨rfl, i⟩

def shift (l : Label) (k : K) : Label := (l.1, l.ell+k)

def voice (l : Label) (σ h k : K) : Note := (l.1, σ, h, l.ell+k)

theorem syn_shift (l : Label) (i : IntK k) : (shift l k).Syn l :=
  syn_key _ _ (by simpa only [add_sub_cancel_left])

/-- Spectral data with width bounds. -/
structure Record (P R : ℝ) (c : K × K → KC) : Prop where
  lifts : LiftsOn c gridZ.set
  support {h k : K} : IntK h → IntK k → c (h, k) ≠ 0 →
    0 ≤ h ∧ Price (-P) h ∧ Price (-R) k

def score (p : Plane) (l : Label) (σ : K) (f : K4 → KC) (z : K × K) :=
  p.coeff (voice l σ z.1 z.2) f

def track (p : Plane) (l : Label) (σ : K) (z : K × K) :=
  p.basis (voice l σ z.1 z.2)

/-- Synthesis. -/
def chorus (p : Plane) (l : Label) (σ : K) (c : K × K → KC) (X : K4) :=
  ∫ᶻ z, c z * track p l σ z X ∂gridZ

theorem grid_mem {z : K × K} :
    z ∈ gridZ.set ↔ IntK z.1 ∧ IntK z.2 :=
  cartInt_prod.trans (and_congr cartInt_k cartInt_k)

theorem lifts_voice {A T : Type} [Reps A T] {U : Set A} {x y : A → K}
    (hx : LiftsOn x U) (hy : LiftsOn y U) (l : Label) (σ : K) :
    LiftsOn (fun a => voice l σ (x a) (y a)) U :=
  (LiftsOn.const _).pair ((LiftsOn.const _).pair (hx.pair ((LiftsOn.const _).add hy)))

theorem play_emit (k : K) (u : K → KC) (X : K4) :
    p.emit (shift l k) σ u X =
      play p l σ (fun x s => KC.phase (k*p.θ s) * u x) X := by
  rw [shift, Plane.emit, play, phase_pitch p l σ σ]
  simp only [sub_self, zero_mul, add_zero, add_sub_cancel_left, KC.phase_add, mul_assoc]
  rfl

namespace Rail

variable (b : Rail w P R v l σ)
include b

theorem width : Width P v l.q := ⟨b.nonneg, b.axial⟩

theorem change_key (p : Price (-R) k) : Rail w P R v (l.1, k) σ :=
  ⟨⟨b.geometry, b.nonneg, b.radial, b.charge, b.offset⟩, b.axial, p, b.spin⟩

theorem change_spin {t : K} (p : Price (-R) t) : Rail w P R v l t :=
  ⟨b.toFitsWindow, b.axial, b.key, p⟩

variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [PlaneTheory]
variable (hp : p.Valid w) (hf : Window P R l f)
include hp hf

theorem spectrum (x : K) : Angular R (envelope p l σ f x) :=
  ⟨⟨lifts_envelope hp (.const _) (fun _ _ => b.charge) hf.reg.lifts
      (.const _) (.const _) .id,
    (b.envelopeQuilt hp hf).hol_angle x⟩,
    hp.envelope_per b.charge hf.flo σ x⟩

variable [IntegrationTheory]

theorem radial_shift (k x) :
    p.radial (shift l k) σ f x = freq p (envelope p l σ f x) k := by
  rw [shift, radial_key hp l _ _ _ (b.spectrum hp hf x).unif.lifts, add_sub_cancel_left]

variable [GenericTheory]

theorem radial_span (k) : PhaseBand (-v) (v+P) (p.radial (shift l k) σ f) where
  lifts := lifts_radial hp (.const _) (fun _ _ => b.charge) hf.reg.lifts (.const _) .id
  support x n := by
    rw [neg_neg]
    by_contra bad
    have z s : envelope p l σ f x s = 0 :=
      not_ne_iff.mp fun e => bad ((b.envelopeQuilt hp hf).support x s e)
    apply n
    rw [b.radial_shift hp hf, freq]
    simp only [z, fourierCoeffZ_zero]
  hol x := by
    simp only [funext (b.radial_shift hp hf k), freq, fourierCoeffZ_apply, waveZ,
      pairZ_k, smul_eq_mul]
    intro y a m
    exact arc_integralZ_finite (fun _ _ =>
      (Arc.const _).mul ((b.envelopeQuilt hp hf).hol_radial x _ a m)) fun z _ =>
        ((LiftsOn.const _).mul .id).wave.mul
          (((dial_lifts hp).mono (Set.subset_univ _)).post (b.spectrum hp hf (y z)).unif.lifts)

theorem radial_region : PhaseBand (-v) (v+P) (p.radial l σ f) := by
  simpa only [shift, add_zero] using b.radial_span hp hf 0

variable [FourierTheory]

omit [GenericTheory] in
theorem radial_cut (i : IntK k) {x : K} (n : p.radial (shift l k) σ f x ≠ 0) :
    Price (-R) k :=
  (b.spectrum hp hf x).freq_cut hp b.geometry i
    (by rw [← b.radial_shift hp hf]; exact n)

theorem cut (hi : IntK h) (i : IntK k)
    (n : p.coeff (voice l σ h k) f ≠ 0) :
    0 ≤ h ∧ Price (-P) h ∧ Price (-R) k := by
  have t : test l.q h (p.radial (shift l k) σ f) ≠ 0 := by
    rw [coeff_bridge hp _ b.charge hf.reg.lifts] at n
    exact n
  refine ⟨le_of_not_gt (fun d => t (test_dead _ d _)),
    b.width.cut (b.radial_span hp hf k) hi t, ?_⟩
  by_contra bad
  have z : p.radial (shift l k) σ f = fun _ => 0 :=
    funext fun _ => not_ne_iff.mp fun ne => bad (b.radial_cut hp hf i ne)
  exact t (by rw [z, test_zero])

omit [GenericTheory] in
theorem angle_invert (X : K4) :
    (∫ᶻ k, p.emit (shift l k) σ (p.radial (shift l k) σ f) X ∂gridZ) = f X := by
  simp only [play_emit, play, b.radial_shift hp hf, integralZ_smul]
  refine Eq.trans ?_ (congrFun (hp.play_envelope b.charge hf.flo σ) X)
  rw [int_mul, (b.spectrum hp hf _).invert hp b.geometry]; rfl

theorem record : Record P R (score p l σ f) :=
  ⟨lifts_coef hp (lifts_voice (.fst .id) (.snd .id) l σ)
      (fun _ _ => b.charge) (fun _ z => (grid_mem.mp z).1) hf.reg.lifts hf.short,
    fun hi i => b.cut hp hf hi i⟩

theorem level_invert (k x : K) :
    (∫ᶻ h, scaled l.q h x • score p l σ f (h, k) ∂gridZ) = p.radial (shift l k) σ f x :=
  have e (h) : score p l σ f (h, k) = test l.q h (p.radial (shift l k) σ f) :=
    coeff_bridge hp (voice l σ h k) b.charge hf.reg.lifts
  by simp only [e]; exact b.width.invert (b.radial_span hp hf k) x

end Rail

theorem score_dead (p : Plane) (l : Label) (σ : K) (f : K4 → KC)
    (n : h < 0) (k : K) : score p l σ f (h, k) = 0 := by
  unfold score voice Plane.coeff Plane.basis
  simp [scaled_dead _ n, pave_zero]

theorem track_emit (p : Plane) (l : Label) (σ h k : K) :
    track p l σ (h, k) = p.emit (shift l k) σ (solo l.q h) := by
  unfold track
  rw [basis_play]
  rfl

variable {c : K × K → KC}
section

theorem Record.short (hc : Record P R c) : GridSupportZ c :=
  ⟨min (-P) (-R), fun _ i n =>
    let g := grid_mem.mp i
    let d := hc.support g.1 g.2 n
    (d.2.1.mono (min_le_left ..)).pair (d.2.2.mono (min_le_right ..))⟩

variable [IntegrationTheory]

theorem Record.integrable (hc : Record P R c) : IntegrableZ c gridZ :=
  hc.lifts.integrable_gridZ hc.short

theorem grid_fiber [GenericTheory] (ic : IntegrableZ c gridZ) :
    (∫ᶻ z, c z ∂gridZ) = ∫ᶻ k, (∫ᶻ h, c (h, k) ∂gridZ) ∂gridZ := by
  rw [gridZ_prod ic]
  apply integralZ_swap
  · rw [← gridZ_set_prod]; exact ic.lifts
  · rw [← gridZ_set_prod]; exact ic.support

variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [PlaneTheory]
  [GenericTheory] [FourierTheory]
  (hp : p.Valid w)
include hp

theorem track_lifts {A T : Type} [Reps A T] {U : Set A} {z : A → K × K} {X : A → K4}
    (q : l.q ≠ 0) (σ) (hz : LiftsOn z U) (gi : Set.MapsTo z U gridZ.set)
    (hx : LiftsOn X U) :
    LiftsOn (fun a => track p l σ (z a) (X a)) U :=
  lifts_basis hp (lifts_voice hz.fst hz.snd l σ) (fun _ _ => q)
    (fun _ ha => (grid_mem.mp (gi ha)).1) hx

theorem Rail.invert (b : Rail w P R v l σ) (hf : Window P R l f) :
    chorus p l σ (score p l σ f) = f := by
  funext X
  unfold chorus
  rw [grid_fiber ((b.record hp hf).integrable.mul_right
    (track_lifts hp b.charge σ .id (fun _ g => g) (.const X)))]
  refine Eq.trans (integralZ_congr ?_) (b.angle_invert hp hf X)
  intro k _
  simp only [track_emit, Plane.emit, ← b.level_invert hp hf, ← int_mul,
    ← integralZ_smul]
  exact integralZ_congr fun _ _ => by unfold solo; kring +merge

theorem expand (q : l.q ≠ 0) (hf : Profile l f) (σ) :
    chorus p l σ (score p l σ f) = f :=
  let ⟨_, _, b, a⟩ := fit_profile w q hf σ
  b.invert hp a

theorem radial_invert (q : l.q ≠ 0) (hf : Profile l f) (σ x : K) :
    (∫ᶻ h, scaled l.q h x • p.coeff (l.1, σ, h, l.ell) f ∂gridZ) =
      p.radial l σ f x := by
  obtain ⟨_, _, b, a⟩ := fit_profile w q hf σ
  simpa only [score, voice, shift, add_zero] using b.level_invert hp a 0 x

theorem separate (q : l.q ≠ 0) (hf : Profile l f) {g : K4 → KC}
    (hg : Profile l g)
    (e : ∀ h k, IntK h → IntK k →
      score p l σ f (h, k) = score p l σ g (h, k)) : f = g := by
  rw [← expand hp q hf σ, ← expand hp q hg σ]
  funext X
  exact integralZ_congr fun z i =>
    congrArg (· * _) (e _ _ (grid_mem.mp i).1 (grid_mem.mp i).2)

/-! ## Single notes -/

variable {n : Note}

theorem basis_window (b : Rail w P R v n.lab n.spin) (i : IntK n.level)
    (h : Price (-P) n.level) : Window P R n.lab (p.basis n) := by
  have l : Lifts (p.basis n) :=
    lifts_basis hp (.const _) (fun _ _ => b.charge) (fun _ _ => i) .id
  rw [basis_play] at l ⊢
  have c := hp.play_flo b.charge n.spin
    (u := fun x _ => solo n.q n.level x) (fun _ _ _ _ => rfl)
  have g : Quilt P R v (fun x _ => (scaled n.q n.level x : KC)) :=
    ⟨fun x _ ne => b.width.short h (fun z => ne (by
        change scaled n.q n.level x = 0 at z
        rw [z, KC.ofK_zero])),
      fun {x _} a _ => ((b.width.span h).hol (x 0) a.arc a.stays).ofK⟩
  have r := b.playQuilt hp g
  exact Window.build b.charge l c (b.withinQuilt c r) (b.widthQuilt r)

theorem basis_profile (q : n.q ≠ 0) (i : IntK n.level) : Profile n.lab (p.basis n) := by
  obtain ⟨e, h⟩ := exists_price n.level
  obtain ⟨_, _, le, b⟩ := large_rail w (l := n.lab) q n.spin (-e)
  exact (basis_window hp b i (h.mono (by linarith))).toProfile

theorem Rail.track (b : Rail w P R v l σ)
    (i : IntK h) (j : IntK k) (ph : Price (-P) h) (pk : Price (-R) k) :
    Window P R l (Lit.track p l σ (h, k)) :=
  (basis_window hp (n := voice l σ h k) (b.change_key (b.key.add pk)) i ph).syn
    (syn_shift l j)

theorem basis_mix (q : n.q ≠ 0) (i : IntK n.level) (nn : 0 ≤ n.level)
    (j : IntK h) (σ k : K) {u : K → KC} (lu : Lifts u) :
    p.coeff (n.1, σ, h, k) (fun X => u (X 3) * p.basis n X) =
      if h = n.level then
        freq p (fun s => u s * rotation p (n.spin-σ) s) (k-n.key)
      else 0 := by
  let a (s : K) := u s * rotation p (n.spin-σ) s
  have l : Lifts a :=
    lu.mul (((LiftsOn.const _).mul (hp.calculus.S_uniform.lifts.add
      ((LiftsOn.const _).mul hp.calculus.θ_uniform.lifts))).phase)
  let g (X : K4) := u (X 3) * p.basis n X
  have r (x) :
      p.radial (n.1, k) σ g x = freq p a (k-n.key) * solo n.q n.level x := by
    rw [radial_eq, ← clockAv_freq hp l]
    unfold clockAv
    rw [← int_mul_right]
    apply integralZ_congr
    intro t _
    have e := envelope_angle p n.lab n.spin σ k u (p.basis n) x (tau*t)
    change envelope p (n.1, k) σ g x (tau*t) =
      KC.phase (-((k-n.key)*p.θ (tau*t))) * a (tau*t) *
      envelope p n.lab n.spin (p.basis n) x (tau*t) at e
    dsimp only
    rw [e, basis_play, hp.envelope_play, solo]
    kring +merge
  have lf : Lifts g :=
    ((LiftsOn.id.apply 3).post lu).mul (basis_profile hp q i).reg.lifts
  change p.coeff _ g = if h = n.level then freq p a _ else 0
  rw [coeff_bridge hp (n.1, σ, h, k) q lf]
  change test n.q h (p.radial (n.1, k) σ g) = _
  calc
    _ = freq p a (k-n.key) * test n.q h (solo n.q n.level) := by
      rw [test, test, ← int_mul]
      apply integralZ_congr
      intro x _
      dsimp only
      rw [r]
      kring
    _ = _ := by rw [test_solo q j i nn]; split <;> simp

theorem basis_coeff (q : n.q ≠ 0) (i : IntK n.level) (nn : 0 ≤ n.level)
    (j : IntK h) (ik : IntK (k-n.key)) :
    p.coeff (n.1, n.spin, h, k) (p.basis n) =
      if h = n.level ∧ k = n.key then 1 else 0 := by
  simpa only [one_mul, rotation, sub_self, zero_mul, KC.phase_zero, freq,
    fourierCoeffZ_const (1:KC) (cartInt_k.mpr ik), sub_eq_zero, ite_and] using
      basis_mix hp q i nn j n.spin k (.const 1)

/-! ## Synthesis -/

theorem chorus_window (b : Rail w P R v l σ) (hc : Record P R c) :
    Window P R l (chorus p l σ c) := by
  let f (z : K × K) (X : K4) := c z * track p l σ z X
  have a (z) (g : z ∈ gridZ.set) : Window P R l (f z) := by
    by_cases n : c z = 0
    · unfold f; simp only [n, zero_mul]; exact Window.zero
    have d := grid_mem.mp g
    have e := hc.support d.1 d.2 n
    exact (b.track hp d.1 d.2 e.2.1 e.2.2).const_smul (c z)
  have i (X) : IntegrableZ (fun z => f z X) gridZ :=
    hc.integrable.mul_right (track_lifts hp b.charge σ .id (fun _ g => g) (.const _))
  change Window P R l (fun X => ∫ᶻ z, f z X ∂gridZ)
  refine Window.build b.charge ?_ (Flo.integral fun z g => (a z g).flo)
    (Within.integral fun z g => (a z g).within) ?_
  · apply LiftsOn.integralZ
    · exact (hc.lifts.comp (.snd .id) (fun _ h => h.2)).mul
        (track_lifts hp b.charge σ (.snd .id) (fun _ h => h.2) (.fst .id))
    · obtain ⟨_, s⟩ := hc.short
      exact support_grid fun _ _ _ j n => s _ j (left_ne_zero_of_mul n)
  · intro x s y g h
    exact arc_integralZ (fun z j => (a z j).hol x s g h) (fun _ _ => i _)

end

def weight (p : Plane) (X : K4) := p.A (X 3) * p.clockRate (X 3)

def chord (p : Plane) (f g : K4 → KC) :=
  pave fun X => weight p X • (conj (f X) * g X)

theorem chord_symm (p : Plane) (f g : K4 → KC) :
    chord p f g = conj (chord p g f) := by
  rw [chord, chord, ← pave_conj]
  exact congrArg pave (funext fun _ => by kring +merge)

theorem score_chord (p : Plane) (l : Label) (σ : K) (f) (z) :
    score p l σ f z = chord p (track p l σ z) f := rfl

variable [IntegrationTheory] [GenericTheory]

/-- Grid/pave Fubini for uniformly bounded support. -/
theorem pave_grid {f : K × K → K4 → KC}
    (lf : LiftsOn (Function.uncurry f) (gridZ.set ×ˢ Set.univ))
    {r t : ℝ} (s : ∀ z ∈ gridZ.set, ∀ X, f z X ≠ 0 → Price r z ∧ Price t (X 2)) :
    (pave fun X => ∫ᶻ z, f z X ∂gridZ) = ∫ᶻ z, pave (f z) ∂gridZ := by
  let g (y : K × (K × K)) (x : K) := f y.2 (section4 x (tau*y.1))
  have a (v : K) :
      (∫ᶻ x, (∫ᶻ z, g (v, z) x ∂gridZ)) = ∫ᶻ z, (∫ᶻ x, g (v, z) x) ∂gridZ := by
    apply integralZ_swap
    · exact lf.comp (.pair (.snd .id) (liftsOn_section (.fst .id) (.const (tau*v))))
        (fun _ h => ⟨h.2, trivial⟩)
    · exact SupportFamilyZ.uncurry (support_grid fun _ _ _ i n => (s _ i _ n).1)
        (support_vol fun _ i _ n => (s _ i _ n).2)
  change (∫ᶻ v, (∫ᶻ x, (∫ᶻ z, g (v, z) x ∂gridZ)) ∂unitZ) = _
  simp only [a]
  refine integralZ_swap ?_ ?_
  · exact LiftsOn.integralZ (f := g)
      (lf.comp (.pair (.snd (.fst .id))
          (liftsOn_section (.snd .id) (.mul (.const tau) (.fst (.fst .id)))))
        (fun _ h => ⟨h.1.2, trivial⟩))
      (support_vol fun _ i _ n => (s _ i.2 _ n).2)
  · refine SupportFamilyZ.uncurry_of_compact (support_grid (p := r) ?_)
      unitZ.compact_set
    intro v _ z i n
    by_contra bad
    have e : g (v, z) = fun _ => 0 :=
      funext fun _ => not_ne_iff.mp fun ne => bad (s _ i _ ne).1
    exact n (by rw [e, integralZ_zero])

variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [PlaneTheory]
  [FourierTheory] (hp : p.Valid w)
include hp

theorem chord_chorus (q : l.q ≠ 0) (σ) (hc : Record P R c)
    (lf : Lifts f) (sf : Short f) :
    chord p f (chorus p l σ c) =
      ∫ᶻ z, conj (score p l σ f z) * c z ∂gridZ := by
  obtain ⟨r, d⟩ := hc.short
  obtain ⟨t, s⟩ := sf
  simp only [chord, chorus, ← int_mul, ← integralZ_smul]
  rw [pave_grid (r := r) (t := t)]
  · apply integralZ_congr
    intro z _
    dsimp only
    rw [score_chord, ← chord_symm, chord, mul_comm _ (c z), ← pave_const_mul]
    exact congrArg pave (funext fun _ => by kring +merge)
  · have m : Set.MapsTo Prod.fst (gridZ.set ×ˢ (Set.univ : Set K4))
        (gridZ : MeasureZ (K × K)).set := fun _ h => h.1
    exact (((LiftsOn.id.snd).apply 3).post (hp.coefA.mul hp.coefClock).unif.lifts).smul
      (((LiftsOn.id.snd).post lf).conj.mul
        ((hc.lifts.comp (.fst .id) m).mul
          (track_lifts hp q σ (.fst .id) m (.snd .id))))
  · exact fun z i X n => ⟨d z i (fun e => n (by simp [e])), s X (fun e => n (by simp [e]))⟩

theorem chord_profile (q : l.q ≠ 0) (σ)
    {f g : K4 → KC} (hf : Profile l f) (hg : Profile l g) :
    chord p f g = ∫ᶻ z, conj (score p l σ f z) * score p l σ g z ∂gridZ := by
  obtain ⟨_, _, b, a⟩ := fit_profile w q hg σ
  rw [← chord_chorus hp q σ (b.record hp a) hf.reg.lifts hf.short, b.invert hp a]

theorem score_track (q : l.q ≠ 0) (σ)
    {a z : K × K} (ia : CartInt a) (pos : 0 ≤ a.1) (iz : CartInt z) :
    score p l σ (track p l σ a) z = if z = a then 1 else 0 := by
  have i := grid_mem.mp ia
  have j := grid_mem.mp iz
  have t := basis_coeff hp (n := voice l σ a.1 a.2) q i.1 pos j.1 (k := l.ell+z.2)
    (by
      change IntK (_ - (l.ell + a.2))
      rw [add_sub_add_left_eq_sub]
      exact j.2.sub i.2)
  refine t.trans ?_
  change (if z.1 = a.1 ∧ _ = l.ell+a.2 then _ else _) = _
  simp only [add_right_inj, Prod.ext_iff]

theorem chorus_score (q : l.q ≠ 0) (σ) (hc : Record P R c)
    {z : K × K} (i : CartInt z) :
    score p l σ (chorus p l σ c) z = c z := by
  have j := grid_mem.mp i
  rcases lt_or_ge z.1 0 with n|pos
  · calc
      _ = 0 := score_dead _ _ _ _ n _
      _ = c z := (not_ne_iff.mp fun e => n.not_ge (hc.support j.1 j.2 e).1).symm
  · have b : Profile (shift l z.2) (track p l σ z) :=
      basis_profile hp (n := voice l σ z.1 z.2) q j.1
    rw [score_chord, chord_chorus hp q σ hc b.reg.lifts b.short,
      gridZ_eq_single i, score_track hp q σ i pos i, ite_eq_left rfl, map_one, one_mul]
    intro y k n
    rw [score_track hp q σ i pos k, ite_eq_right n, map_zero, zero_mul]

/-! ## Window characterization -/

theorem Rail.window_iff_record (b : Rail w P R v l σ) (hf : Profile l f) :
    Window P R l f ↔ Record P R (score p l σ f) :=
  ⟨fun t => b.record hp t, fun h => expand hp b.charge hf σ ▸ chorus_window hp b h⟩

def Thin (p : Plane) (l : Label) (σ : K) (P R : ℝ) (f : K4 → KC) : Prop :=
  ∀ h k, IntK h → 0 ≤ h → IntK (k-l.ell) → p.coeff (l.1, σ, h, k) f ≠ 0 →
    Price (-P) h ∧ Price (-R) k

theorem thin_iff (fit : FitsWindow w P R l) (spin : Price (-R) σ) (hf : Profile l f) :
    Window P R l f ↔ Thin p l σ P R f := by
  obtain ⟨x, v, e, b⟩ := rebase fit spin
  let m : Label := (l.1, x)
  have u : Price (-R) m.ell := b.key
  change m.Syn l at e
  change Rail w P R v m σ at b
  refine (Iff.intro (fun h => h.syn e.symm) (fun h => h.syn e)).trans
    ((b.window_iff_record hp (hf.syn e.symm)).trans ?_)
  constructor
  · intro c h j ih _ ij n
    have ik : IntK (j-m.ell) :=
      (Label.Syn.trans (syn_key l j ij) e.symm).2
    have z := c.support ih ik (by
      simp only [score, voice, add_sub_cancel]
      exact n)
    exact ⟨z.2.1, sub_add_cancel j m.ell ▸ z.2.2.add u⟩
  · intro thin
    obtain ⟨_, _, b', a⟩ := fit_profile w b.charge (hf.syn e.symm) σ
    refine ⟨(b'.record hp a).lifts, ?_⟩
    intro h j ih ij n
    have p : 0 ≤ h := le_of_not_gt fun t => n (score_dead _ _ _ _ t _)
    have z := thin h (m.ell + j) ih p ((syn_shift m ij).trans e).2 n
    exact ⟨p, z.1, add_sub_cancel_left m.ell j ▸ z.2.sub u⟩

theorem sector_base (fit : FitsWindow w P R l) (hf : Profile l f) :
    Window P R l f ↔ p.Sector l 0 0 P R f := by
  rw [thin_iff hp fit (σ := 0) .zero hf]
  simp only [Thin, Plane.Sector, sub_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Lit
