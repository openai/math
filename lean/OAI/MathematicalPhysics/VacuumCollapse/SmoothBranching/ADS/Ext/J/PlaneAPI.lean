module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Time
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ModelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldProfile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Penrose planes: analysis and geometry

Interface for analysis results on the plane data in the zoom field
and geometry of the plane metric. See `J.Plane` for references
and conventions.

`PlaneTheory` provides, for `hp : p.Valid w`:

* `hp.calculus`: differential identities, quasi-periodicity
  (all integer translates), parity, inverse clock, regularity at
  width `w`.
* `hp.bounds`: baseline estimates, signs, nonvanishing longitudinal
  mean, pivot frequency witnessing nonconstancy of A.
* `hp.matches_model ...`: standard part correspondence with real
  oscillator quantities.
* `hp.geometry`: vacuum, connection, site isometry and action.

The longitudinal mean here uses the normalization of `Model.ground`.
It is at this interface that certain qualitative tests of the real
model are made available as appreciable lower bounds; other tests will
be used directly on shadows in arguments about critical points.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate

namespace Plane

variable [Zoom]

/-- Has nonzero real shadow. -/
def Appreciable (s : K) : Prop := ∃ r : ℝ, Shadows s r ∧ r ≠ 0

namespace Appreciable
variable {s : K}

theorem limited (h : Appreciable s) : Limited s :=
  let ⟨_, h, _⟩ := h
  h.limited

theorem inv (h : Appreciable s) : Appreciable s⁻¹ :=
  let ⟨_, h, g⟩ := h
  ⟨_, h.inv g, inv_ne_zero g⟩

theorem price (h : Appreciable s) : Price 0 s := h.limited.price

theorem exactPrice (h : Appreciable s) : ExactPrice 0 s :=
  let ⟨_, h, g⟩ := h
  h.exactPrice g

theorem ne (h : Appreciable s) : s ≠ 0 :=
  let ⟨_, h, g⟩ := h
  h.ne_zero g

end Appreciable

theorem Appreciable.mul {a b : K} (ha : Appreciable a) (hb : Appreciable b) :
    Appreciable (a * b) :=
  let ⟨_, ha, na⟩ := ha
  let ⟨_, hb, nb⟩ := hb
  ⟨_, ha.mul hb, mul_ne_zero na nb⟩

theorem Appreciable.pow {a : K} (ha : Appreciable a) (n : ℕ) :
    Appreciable (a ^ n) :=
  let ⟨_, ha, na⟩ := ha
  ⟨_, ha.pow n, pow_ne_zero n na⟩

section
variable {w : ℝ} {f : K → K} {F : ℝ → ℝ}

theorem ModelsSix.value (m : ModelsSix f F) {s : K} {t : ℝ} (hs : Shadows s t) :
    Shadows (f s) (F t) := by
  simpa only [iterZ_zero, iteratedDeriv_zero] using m 0 (by decide) _ _ hs

theorem ModelsSix.dif (m : ModelsSix f F) {s : K} {t : ℝ} (hs : Shadows s t) :
    Shadows (difZ f s 1) (deriv F t) := by
  simpa only [iterZ_succ, iterZ_zero, iteratedDeriv_one] using m 1 (by decide) _ _ hs

/-- Full 2π periodicity. -/
def Wraps {α : Type} (f : K → α) : Prop :=
  ∀ s i, IntK i → f (s + i * (2 * K.pi)) = f s

theorem Wraps.period {α : Type} {f : K → α} (h : Wraps f) :
    Function.Periodic f (2 * K.pi) := by
  intro s
  simpa only [one_mul] using h s 1 .one

theorem Wraps.iter (h : Wraps f) (j : ℕ) :
    Wraps (fun s => iterZ j f s (fun _ => 1)) := by
  intro s i hi
  dsimp only
  rw [← iterZ_add_const, show (fun t => f (t+_)) = f from funext fun t => h t i hi]

theorem Wraps.dif (h : Wraps f) :
    Wraps (fun s => difZ f s 1) := by
  simpa only [iterZ_succ, iterZ_zero] using h.iter 1

theorem two_kpi_pos : 0 < 2 * K.pi := mul_pos zero_lt_two K.pi_pos

theorem shadows_two_pi : Shadows (2 * K.pi) (2 * Real.pi) :=
  (Shadows.ofNat 2).mul .pi_const

theorem Wraps.ind_limited {α : Type} {f : K → α} (wrap : Wraps f)
    {P : α → Prop} (base : ∀ s, Limited s → P (f s)) (s : K) : P (f s) := by
  let t := 2 * K.pi
  obtain ⟨i, hi, lo, top⟩ := IntK.exists_floor (s / t)
  have pos : 0 < t := two_kpi_pos
  rw [le_div_iff₀ pos] at lo
  rw [div_lt_iff₀ pos, add_mul, one_mul, add_comm] at top
  have lm := shadows_two_pi.limited.of_le (sub_nonneg.mpr lo) (sub_lt_iff_lt_add.mpr top).le
  have e := wrap (s - i * t) i hi
  rw [sub_add_cancel] at e
  rw [e]
  exact base _ lm

theorem Reg.wraps (hf : Reg f w) : Wraps f := hf.periodic

theorem Reg.holAt (hf : Reg f w) (s : K) : HolAt f s := ⟨w, hf.hol s⟩

theorem Reg.dif_periodic (hf : Reg f w) (s i : K) (hi : IntK i) :
    difZ f (s + i * (2 * K.pi)) 1 = difZ f s 1 :=
  hf.wraps.dif s i hi

theorem Reg.dif_neg [ArcTheory] (hf : Reg f w) (s : K) :
    difZ f (-s) 1 = -difZ f s 1 := by
  have hn : HolAt (fun s => -s) s := HolAt.id.neg
  have e := (hf.holAt _).difZ_comp hn 1
  rw [show (fun y => f (-y)) = f from funext hf.even, HolAt.id.difZ_neg,
    difZ_id, (hf.holAt _).difZ_dir_neg] at e
  rw [e, neg_neg]

end

theorem Reg.uniform {f : K → K} {w : ℝ} (h : Reg f w) :
    UniformZ w f := ⟨h.lifts, h.hol⟩

/-! ## Analysis -/

variable (p : Plane)

/-- Inverse Floquet clock. -/
def iθ : K → K := Function.invFun p.θ

/-- See `Model.ground`. -/
def ground (s : K) : KC :=
  let u : K := p.κ / (-p.c)
  let L : K := p.ξ s / p.ρ s ^ 2 + 1 / p.A s
  let N : K := difZ p.ξ s 1 - p.ξ s * (difZ p.ρ s 1 / p.ρ s)
  let r : K := -(u * p.d s ^ 2 / 2)
  let j : K := -(u / 2 * (N * p.ξ s + p.W s)) - p.S s - p.ψ s / 2
  let g := ((K.exp r / K.sqrt (p.A s * p.ρ s) : K) : KC) * KC.phase j
  let real : K := 1 / p.ρ s ^ 2 + p.B s / p.A s
  let imag : K := difZ p.A s 1 / p.A s - difZ p.ρ s 1 / p.ρ s
  g * (real + imag * KC.I - u * (L + N * KC.I)^2)

structure Calculus (w : ℝ) : Prop where
  k : Reg p.k w
  f : Reg p.f w
  d : Reg p.d w
  E : Reg p.E w
  d_dif (s : K) : difZ p.d s 1 = p.D s / p.ρ s ^ 2
  D_dif (s : K) : difZ p.D s 1 = p.ρ s * p.f s - p.d s / p.ρ s ^ 2
  D_uniform : UniformZ w p.D
  D_odd : Function.Odd p.D
  D_periodic (s i : K) : IntK i → p.D (s + i * (2 * K.pi)) = p.D s

  ψ_uniform : UniformZ w p.ψ
  ψ_dif (s : K) : difZ p.ψ s 1 = 1 / p.ρ s ^ 2
  ψ_odd : Function.Odd p.ψ
  ψ_quasi (s i : K) : IntK i →
    p.ψ (s + i * (2 * K.pi)) = p.ψ s + i * (p.Φ * (2 * K.pi))

  W_uniform : UniformZ w p.W
  W_dif (s : K) : difZ p.W s 1 = 1 / p.A s ^ 2 - p.f s * p.ξ s
  W_odd : Function.Odd p.W
  W_quasi (s i : K) : IntK i →
    p.W (s + i * (2 * K.pi)) = p.W s + i * (p.c * (4 * K.pi))

  S_uniform : UniformZ w p.S
  S_dif (s : K) : difZ p.S s 1 = p.B s / p.A s
  S_odd : Function.Odd p.S
  S_quasi (s i : K) : IntK i →
    p.S (s + i * (2 * K.pi)) = p.S s + i * ((-p.Ω) * (2 * K.pi))

  θ_uniform : UniformZ w p.θ
  θ_dif (s : K) : difZ p.θ s 1 = 1 / p.ρ s ^ 2 / p.Φ
  θ_odd : Function.Odd p.θ
  θ_quasi (s i : K) : IntK i →
    p.θ (s + i * (2 * K.pi)) = p.θ s + i * (2 * K.pi)

  iθ_uniform : UniformZ w p.iθ
  iθ_dif (s : K) : difZ p.iθ s 1 = p.ρ (p.iθ s) ^ 2 * p.Φ
  iθ_odd : Function.Odd p.iθ
  iθ_quasi (s i : K) : IntK i →
    p.iθ (s + i * (2 * K.pi)) = p.iθ s + i * (2 * K.pi)

  θ_strictMono : StrictMono p.θ
  θ_bijective : Function.Bijective p.θ
  θ_iθ (s : K) : p.θ (p.iθ s) = s
  iθ_θ (s : K) : p.iθ (p.θ s) = s

  ground_uniform : UniformZ w p.ground
  ground_periodic (s i : K) : IntK i → p.ground (s + i * (2 * K.pi)) = p.ground s
  ground_rev (s : K) : p.ground (-s) = conj (p.ground s)

structure LimitedSix (f : K → K) : Prop where
  value (s : K) : Limited (f s)
  dif (s : K) : Limited (difZ f s 1)
  iter (n : ℕ) (hn : n ≤ 6) (s : K) : Limited (iterZ n f s (fun _ => 1))

structure Bounds : Prop where
  A : LimitedSix p.A
  B : LimitedSix p.B
  C : LimitedSix p.C
  ρ : LimitedSix p.ρ
  ξ : LimitedSix p.ξ
  k : LimitedSix p.k
  f : LimitedSix p.f
  d : LimitedSix p.d
  D : LimitedSix p.D
  E : LimitedSix p.E

  A_unit (s : K) : Appreciable (p.A s)
  ρ_unit (s : K) : Appreciable (p.ρ s)
  ξ_unit (s : K) : Appreciable (p.ξ s)

  ψ (s : K) : Limited (p.ψ s - p.Φ * s)
  W (s : K) : Limited (p.W s - 2 * p.c * s)
  S (s : K) : Limited (p.S s - (-p.Ω) * s)
  θ (s : K) : Limited (p.θ s - s)
  iθ (s : K) : Limited (p.iθ s - s)
  θ_secant (s t : K) : s ≠ t → Appreciable ((p.θ s - p.θ t) / (s - t))

  Φ : Appreciable p.Φ
  Ω : Limited p.Ω
  c : Appreciable p.c
  κ : Appreciable p.κ
  Φ_gt : 1.40 < p.Φ
  Φ_lt : p.Φ < 1.45
  Φ_pos : 0 < p.Φ
  c_neg : p.c < 0
  κ_pos : 0 < p.κ

  ground (s : K) : Limited (p.ground s)
  mean : Appreciable (integralZ (boxZ 0 (2 * K.pi)) (fun s => (p.ground s).re))

  pivot : ∃ k : ℕ, 0 < k ∧ Appreciable (integralZ (boxZ 0 (2 * K.pi))
    (fun s => difZ (fun t => p.A t ^ 2) s 1 * K.sin (k * s)))

structure Matches (q : Model) : Prop where
  k : ModelsSix p.k q.k
  f : ModelsSix p.f q.f
  d : ModelsSix p.d q.d
  D : ModelsSix p.D q.D
  E : ModelsSix p.E q.E
  ψ : ModelsSix p.ψ q.ψ
  W : ModelsSix p.W q.W
  S : ModelsSix p.S q.S
  θ : ModelsSix p.θ q.θ
  iθ : ModelsSix p.iθ q.iθ
  Φ : Shadows p.Φ q.Φ
  Ω : Shadows p.Ω q.Ω
  c : Shadows p.c q.c
  κ : Shadows p.κ q.κ
  ground {s : K} {t : ℝ} : Shadows s t → Shadows (p.ground s) (q.ground t)

/-! ## Geometry -/

/-- Contravariant metric components. -/
def cometric : Metric := fun X =>
  let x := X 2
  let s := X 3
  !![1 / p.A s ^ 2, -p.f s * x, 0, 0;
     -p.f s * x, p.k s * x ^ 2, 0, 1;
     0, 0, 1, 0;
     0, 1, 0, 0]

/-- Connection coefficients, upper index first. -/
def gamma (X : K4) : Fin 4 → Fin 4 → Fin 4 → K :=
  let x := X 2
  let s := X 3
  let a := p.A s
  let a' := difZ p.A s 1
  let b := p.B s
  let b' := difZ p.B s 1
  let c := p.C s
  let c' := difZ p.C s 1
  let f := p.f s
  let t := a' / a
  let u := -f * x * (a * a')
  let v := (c - f * b / 2) * x
  ![![![0, 0, 0, t], (fun _ => 0), ![0, 0, 0, f / 2], ![t, 0, f / 2, b' * x / a ^ 2]],
    ![![-a * a', 0, b / 2, u], (fun _ => 0), ![b / 2, 0, 0, v],
      ![u, 0, v, (c' / 2 - f * b') * x ^ 2]],
    ![![0, 0, 0, -b / 2], (fun _ => 0), (fun _ => 0), ![-b / 2, 0, 0, -c * x]],
    fun _ _ => 0]

theorem gamma_last (X : K4) (j k : Fin 4) : p.gamma X 3 j k = 0 := rfl

theorem gamma_one_left (X : K4) (i k : Fin 4) : p.gamma X i 1 k = 0 := by
  fin_cases i <;> rfl

theorem gamma_one_right (X : K4) (i j : Fin 4) : p.gamma X i j 1 = 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Jacobian matrix of the site translation. -/
def siteMatrix (h : K) (X : K4) : Matrix (Fin 4) (Fin 4) K :=
  let x := X 2
  let s := X 3
  let v := difZ p.ξ s 1
  let v' := p.f s - p.k s * p.ξ s
  let t := 1 / p.A s ^ 2 - p.f s * p.ξ s
  !![1, 0, 0, h * t;
     -h, 1, -h * v, -h * v' * x - h ^ 2 / 2 * (v' * p.ξ s + v ^ 2 + t);
     0, 0, 1, h * v;
     0, 0, 0, 1]

/-- First component of `shift4` conjugated by `site`. -/
def site_Y (h y k : K) : K :=
  y + h * k * (p.c * (4 * K.pi))

/-- Second component of `shift4` conjugated by `site`. -/
def site_U (h y u k : K) : K :=
  u - h * y - h ^ 2 / 2 * k * (p.c * (4 * K.pi))

structure Geometry (w : ℝ) : Prop where
  metric_uniform : UniformZ w p.metric
  metric_det (X : K4) : (p.metric X).det = -(p.A (X 3) ^ 2)
  metric_inv (X : K4) : (p.metric X)⁻¹ = p.cometric X
  vol (X : K4) : EE.Spot.vol p.metric X = p.A (X 3)
  christ (X : K4) : EE.Spot.christ p.metric X = p.gamma X
  ricci (X : K4) : EE.Spot.ricci p.metric X = 0

  valid : p.rest.Valid
  gaussian : p.rest.Gaussian
  reversible : p.rest.Reversible
  vacuum (X : K4) : p.rest.Vacuum X

  site_uniform (h : K) : UniformZ w (p.site h)
  site_rev (h : K) (X : K4) : p.site h (rev X) = rev (p.site h X)
  site_shift (h : K) (X : K4) (y u k : K) : IntK k →
    p.site h (X + shift4 y u k) =
      p.site h X + shift4 (p.site_Y h y k) (p.site_U h y u k) k

  site_jac (h : K) (X : K4) : Cal.Jac (p.site h) X = p.siteMatrix h X
  site_jac_still (h : K) : Still (Cal.Jac (p.site h))
  site_det (h : K) (X : K4) : (Cal.Jac (p.site h) X).det = 1
  site_isometry (h : K) (X : K4) :
    (Cal.Jac (p.site h) X)ᵀ * p.metric (p.site h X) * Cal.Jac (p.site h) X = p.metric X

  phase_uniform (l : Label) (σ : K) : UniformZ w (p.phase l σ)
  phase_rev (l : Label) (σ : K) (X : K4) : p.phase l σ (rev X) = -p.phase l σ X
  phase_shift {l : Label} (hq : l.q ≠ 0) (σ : K) (X : K4) (y u k : K) : IntK k →
    p.phase l σ (X + shift4 y u k) =
      p.phase l σ X + (l.b * y + l.q * u + 2 * K.pi * (l.ell * k))

/-! ## Algebraic identities -/

omit [Zoom] in
theorem byFour {P : Fin 4 → Prop} (h₀ : P 0) (h₁ : P 1) (h₂ : P 2) (h₃ : P 3) :
    ∀ i, P i := by
  intro i; fin_cases i <;> assumption

omit [Zoom] in
/-- Use e.g. `revert i j; apply byFour <;> apply byFour <;> simp only [gamma, getFour]`. -/
theorem getFour {α : Type} (a b c d : α) :
    ![a, b, c, d] 0 = a ∧ ![a, b, c, d] 1 = b ∧ ![a, b, c, d] 2 = c ∧ ![a, b, c, d] 3 = d :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem pen_rest {a : K} (ha : a ≠ 0) : p.rest.pen a = p.rest := by
  apply Rest.ext
  · exact mul_zero _
  funext X
  ext i j
  change dilWeight a i * dilWeight a j / a ^ 2 * p.metric (dil a X) i j = p.metric X i j
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 ha)]
  simp only [metric, Matrix.of_apply, dil, dilWeight, getFour, one_mul]
  revert i j
  apply byFour <;> apply byFour <;>
    simp only [getFour, mul_zero, zero_mul] <;> ring

theorem site_zero (X : K4) : p.site 0 X = X := by
  simp [site]
  apply funext
  apply byFour <;> rfl

theorem site_site (h k : K) (X : K4) : p.site h (p.site k X) = p.site (h + k) X := by
  simp only [site, getFour]
  apply funext
  apply byFour <;> simp only [getFour] <;> ring

theorem retune_zero (l : Label) : p.retune 0 l = l := by
  simp [retune, Label.b, Label.q, Label.ell]

theorem retune_retune (h k : K) (l : Label) : p.retune h (p.retune k l) = p.retune (h + k) l := by
  ext <;>
    simp only [retune, Label.b, Label.q, Label.ell] <;>
    ring

theorem retune_add (h : K) (l m : Label) : p.retune h (l + m) = p.retune h l + p.retune h m := by
  ext <;>
    simp only [retune, Label.b, Label.q, Label.ell, Prod.fst_add, Prod.snd_add] <;>
    ring

theorem retune_neg (h : K) (l : Label) : p.retune h (-l) = -p.retune h l := by
  ext <;>
    simp only [retune, Label.b, Label.q, Label.ell, Prod.fst_neg, Prod.snd_neg] <;>
    ring

theorem ph_site (h y u k : K) (l : Label) :
    ph l (p.site_Y h y k) (p.site_U h y u k) k = ph (p.retune h l) y u k := by
  apply congrArg KC.phase
  simp only [retune, Label.b, Label.q, Label.ell, site_Y, site_U]
  ring

theorem pitch_retune (h : K) {l : Label} (hq : l.q ≠ 0) :
    (p.retune h l).pitch = l.pitch - h := by
  change (l.b - h * l.q) / l.q = l.b / l.q - h
  rw [sub_div, mul_div_cancel_right₀ _ hq]

theorem tune_retune (h : K) {l : Label} (hq : l.q ≠ 0) (σ : K) :
    p.tune (p.retune h l) σ = p.tune l σ := by
  simp only [tune]
  change (l.ell + p.c * h * (2 * l.b - h * l.q)) + p.c * (l.b - h * l.q)^2 / l.q + _ = _
  field_simp
  ring

theorem phase_site (h : K) {l : Label} (hq : l.q ≠ 0) (σ : K) (X : K4) :
    p.phase l σ (p.site h X) = p.phase (p.retune h l) σ X := by
  simp only [phase, tune_retune p h hq, pitch_retune p h hq, site_site]
  rw [show -(l.pitch - h) = -l.pitch + h by ring]
  rw [show p.site h X 3 = X 3 from rfl, show (p.retune h l).q = l.q from rfl]
  rw [show p.site h X 2 - l.pitch * p.ξ (X 3) = X 2 - (l.pitch - h) * p.ξ (X 3) by
    change (X 2 + h * p.ξ (X 3)) - _ = _
    ring]

theorem phase_neg (l : Label) (σ : K) (X : K4) :
    p.phase (-l) (-σ) X = -p.phase l σ X := by
  have ht : p.tune (-l) (-σ) = -p.tune l σ := by
    simp only [tune, Label.b, Label.q, Label.ell, Prod.fst_neg, Prod.snd_neg]
    rw [div_neg]
    ring
  have hp : (-l).pitch = l.pitch := by
    change -l.b / -l.q = l.b / l.q
    rw [div_neg, neg_div, neg_neg]
  unfold phase
  rw [ht, hp, show (-l).q = -l.q from rfl]
  ring

theorem site_dil (a h : K) (X : K4) :
    p.site (a * h) (dil a X) = dil a (p.site h X) := by
  apply funext
  simp only [dil, dilWeight, site, getFour, one_mul]
  apply byFour <;> simp only [getFour] <;> ring

theorem phase_dil {a : K} (ha : a ≠ 0) (l : Label) (σ : K) (X : K4) :
    p.phase l σ (dil a X) = p.phase (Label.pen a l) σ X := by
  have ht : p.tune (Label.pen a l) σ = p.tune l σ := by
    simp only [tune, Label.pen, Label.b, Label.q, Label.ell]
    rw [mul_pow, mul_left_comm p.c, mul_div_mul_left _ _ (pow_ne_zero 2 ha)]
  let z := (Label.pen a l).pitch
  have hp : l.pitch = a * z := by
    change l.b / l.q = a * (a * l.b / (a ^ 2 * l.q))
    rw [← mul_div_assoc, ← mul_assoc, ← sq, mul_div_mul_left _ _ (pow_ne_zero 2 ha)]
  unfold phase
  rw [ht, hp, ← mul_neg, site_dil, show (Label.pen a l).q = a^2 * l.q from rfl]
  simp only [dil, dilWeight, getFour, one_mul]
  ring

end Plane

/-- Penrose plane theory. -/
class PlaneTheory : Prop where
  calculus [Zoom] {p : Plane} {w : ℝ} (hp : p.Valid w) : p.Calculus w
  bounds [Zoom] {p : Plane} {w : ℝ} (hp : p.Valid w) : p.Bounds
  matches_model [Zoom] {p : Plane} {w : ℝ} (hp : p.Valid w)
    {q : Model} (hq : q.JCond) (h : p.Models q) : p.Matches q
  geometry [Zoom] {p : Plane} {w : ℝ} (hp : p.Valid w) : p.Geometry w

namespace Plane.Valid
export PlaneTheory (calculus bounds matches_model geometry)
end Plane.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
