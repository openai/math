module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Radial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting.Volterra

/-!
# States, equations and constraints for spherical shots

Our self-similar metric and gas profiles are constructed by solving an
integro-differential system. This file introduces the basic equations
and quantities used throughout the shooting construction. See `Sphere.Shot`
for the radial interface.

* `Point`: a radial snapshot. Variables q, k, r = log R, l and f (root).
* `Point.Run`: dynamics at a radius, including root transport.
* Propagation of `Point.Lock`: two constraints. They recover the remaining
  field equations at any radius. Propagation uses angular integration by
  parts and holds across low-regularity horizons.

Compare the equations of CLK S1, and the calculations for the shooting
system in V C5 (SB Xb1); here we use a regular choice of evolution equations
in either chart. The constraints will also be needed in the estimates.

## Point dynamics

### Equations

Use moments D, C, J = U/4, and combinations N = J - q² D, W = C + 2q D.
Write p = 1 - q l, x = 1 - 2p, G = 2 l p (`A` in the radial interface).

```
q' = -k,  k' = -2 + 3(G+C),  r' = -l,  l' = l² - D
```

The constraints K = k - x - N and Z = W + (1 + 2k - 3x) l - 1 satisfy a
triangular propagation system: Z' = 4l Z, K' = -2l K + 2Z.

The second half (`State`) introduces energy band packets, state dynamics, and
their radial (`Point`) interpretation, also at horizons.

This file also includes compact integration tools.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped RealArith

open Set Filter Topology MeasureTheory
open scoped ContDiff unitInterval FastInstances FastInstances.Normed Normed

section

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}

/-! ## Continuous functions on a box -/

structure Box where
  lo : ℝ
  hi : ℝ
  lt : lo < hi

namespace Box

variable (b : Box)

abbrev S := Icc b.lo b.hi
abbrev F := C(b.S, ℝ)

def proj : ℝ → b.S := projIcc _ _ b.lt.le

lemma cp : Continuous b.proj := continuous_projIcc

lemma fix (s : b.S) : b.proj s = s := projIcc_of_mem _ s.property

def lift (f : b.F) (x : ℝ) := f (b.proj x)

lemma continuous_lift (f : b.F) : Continuous (b.lift f) :=
  f.continuous.comp b.cp

lemma lift_val (f : b.F) (s : b.S) : b.lift f s = f s :=
  congrArg f (b.fix s)

lemma integrable (f : b.F) : IntervalIntegrable (b.lift f) volume b.lo b.hi :=
  (b.continuous_lift f).intervalIntegrable ..

def int : b.F →L[ℝ] ℝ := by
  let L : b.F →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x in b.lo..b.hi, b.lift f x
      map_add' := fun f g => intervalIntegral.integral_add (b.integrable f) (b.integrable g)
      map_smul' := fun c f => intervalIntegral.integral_smul c (b.lift f) }
  refine L.mkContinuous |b.hi - b.lo| fun f => ?_
  rw [mul_comm]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => f.norm_coe_le_norm _)

lemma int_eq {f : b.F} {g : ℝ → ℝ} (h : ∀ s : b.S, f s = g s) :
    b.int f = ∫ x in b.lo..b.hi, g x := by
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le b.lt.le]
  intro x hx
  exact (b.lift_val f ⟨x,hx⟩).trans (h _)

lemma int_eq' {f : b.F} {g : ℝ → ℝ} (h : ∀ s : b.S, f s = g s) :
    b.int f = ∫ x in b.S, g x := by
  rw [b.int_eq h,intervalIntegral.integral_of_le b.lt.le,
    integral_Icc_eq_integral_Ioc (f := g)]

lemma int_mono {f g : b.F} (h : ∀ s, f s ≤ g s) :
    b.int f ≤ b.int g :=
  intervalIntegral.integral_mono_on b.lt.le (b.integrable f) (b.integrable g) (fun _ _ => h _)

lemma int_nn {f : b.F} (h : ∀ s, 0 ≤ f s) :
    0 ≤ b.int f :=
  (b.int.map_zero).symm.trans_le (b.int_mono h)

lemma int_pos {f : b.F} (h : ∀ s, 0 ≤ f s) {s : b.S} (hs : 0 < f s) :
    0 < b.int f :=
  intervalIntegral.integral_pos b.lt (b.continuous_lift f).continuousOn
    (fun _ _ => h _) ⟨s,s.property,(b.lift_val f s).symm ▸ hs⟩

lemma int_smul (c : ℝ) (f : b.F) : b.int (c • f) = c * b.int f :=
  b.int.map_smul c f

lemma int_div (f : b.F) (c : ℝ) : b.int (c⁻¹ • f) = b.int f / c :=
  by rw [int_smul,inv_mul_eq_div]

def arg : b.F := ⟨Subtype.val,continuous_subtype_val⟩

def pull (f : ℝ → ℝ) : b.F := nem f b.arg

lemma pull_eval {f : ℝ → ℝ} (h : ContinuousOn f b.S) (s : b.S) :
    b.pull f s = f s :=
  nem_apply (continuousOn_iff_continuous_domRestrict.mp h) s

lemma pull_cd {g : X × ℝ → ℝ} {x : X}
    (h : ∀ s : b.S, ContDiffAt ℝ n g (x,s)) :
    ContDiffAt ℝ n (fun y => b.pull (fun s => g (y,s))) x :=
  contDiffAt_mkD (γ := b.arg) h (by simp)

lemma eval_deriv {g : ℝ → b.F} {t : ℝ} {g' : b.F} (h : HasDerivAt g g' t) (s : b.S) :
    HasDerivAt (fun y => g y s) (g' s) t :=
  (ContinuousMap.evalCLM ℝ s : b.F →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ h

lemma int_deriv {g : ℝ → b.F} {t : ℝ} {g' : b.F} (h : HasDerivAt g g' t) :
    HasDerivAt (fun y => b.int (g y)) (b.int g') t :=
  b.int.hasFDerivAt.comp_hasDerivAt _ h

lemma int_deriv_eq {f : ℝ → ℝ} {g : b.F}
    (h : ∀ s : b.S, HasDerivAt f (g s) s) :
    b.int g = f b.hi - f b.lo := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (b.integrable g)
  rw [uIcc_of_le b.lt.le]
  exact fun x hx => show HasDerivAt f (b.lift g (⟨x,hx⟩ : b.S)) x by
    rw [lift_val]; exact h _

end Box

/-! ## Radial points -/

@[ext]
structure Point where
  q : ℝ
  k : ℝ
  r : ℝ
  l : ℝ
  f : ℝ → ℝ

namespace Point

variable (s : Point)

def R := Real.exp s.r
def p := 1 - s.q * s.l
def x := 1 - 2*s.p
def G := 2*s.l * s.p

def D := s.R^2 * Radial.moment (-2) s.f
def C := s.R^2 * Radial.moment 0 s.f
def U := s.R^2 * Radial.moment 2 s.f
def J := s.U / 4

def N := s.J - s.q^2 * s.D
def W := s.C + 2 * (s.q * s.D)
def K := s.k - s.x - s.N
def Z := s.W + (1 + 2*s.k - 3*s.x) * s.l - 1

def dk := -2 + 3*s.G + 3*s.C
def dl := s.l^2 - s.D
def dp := (1 - 2*s.G - s.C + s.Z) / 2

lemma R_pos : 0 < s.R := Real.exp_pos _

lemma x_eq : s.x = -1 + 2*s.q*s.l := by unfold x p; rarith

lemma G_eq : 2*s.q*s.G = 1 - s.x^2 := by unfold G x p; rarith

lemma dp_eq : s.dp = s.k * s.l - s.q * s.dl := by
  unfold dp G Z W dl x p
  rarith

lemma residual : s.q*s.dp + s.k*s.p + s.p^2 - s.J = s.K := by
  rw [dp_eq]
  unfold K x p dl N
  rarith

structure Lock : Prop where
  k : s.K = 0
  z : s.Z = 0

structure Positive : Prop where
  l : 0 < s.l
  p : 0 < s.p

variable {s}

lemma Lock.stride (h : s.Lock) : s.k = s.x + s.N := by
  have hk := h.k
  unfold K at hk
  rarith [hk]

lemma Lock.balance (h : s.Lock) : s.G + 2*s.l*s.N + s.W = 1 := by
  have hz := h.z
  rw [Z,h.stride,x] at hz
  unfold G
  rarith [hz]

lemma lock_iff : s.Lock ↔ s.k = s.x + s.N ∧ s.G + 2*s.l*s.N + s.W = 1 := by
  refine ⟨fun h => ⟨h.stride,h.balance⟩, ?_⟩
  rintro ⟨hk,hb⟩
  unfold G at hb
  exact ⟨by rw [K,hk]; rarith, by rw [Z,hk,x]; rarith [hb]⟩

lemma Lock.dp (h : s.Lock) : s.dp = (1 - 2*s.G - s.C) / 2 := by
  rw [Point.dp,h.z,add_zero]

variable (s)

/-! ### Angular currents -/

def box : Box := ⟨0, 10000, by rarith⟩

/-- Density for D. -/
def den (z : ℝ) := s.R^2 * s.f z ^ 2 / z^3

def flux := box.pull s.den

lemma den_form (z : ℝ) : s.den z = s.R^2 * z * (s.f z / z^2)^2 := by
  by_cases hz : z = 0
  · simp [den,hz]
  unfold den
  field_simp

lemma den_zero {z : ℝ} (h : s.f z = 0) : s.den z = 0 := by simp [den,h]

lemma den_nonneg {z : ℝ} (h : 0 ≤ z) : 0 ≤ s.den z := by
  unfold den; positivity

structure Gas : Prop where
  nonneg : ∀ z, 0 ≤ s.f z
  support : ∀ z, s.f z ≠ 0 → z ∈ Ioo 0 10000

structure Good : Prop extends s.Gas where
  cont : Continuous s.den

variable {s}

lemma Good.eval (h : s.Good) (z : box.S) : s.flux z = s.den z :=
  box.pull_eval h.cont.continuousOn z

lemma Gas.zero (h : s.Gas) {z} (hz : z ∉ Ioo (0:ℝ) 10000) : s.f z = 0 :=
  not_ne_iff.mp (fun hn => hz (h.support _ hn))

lemma Gas.nonpos (h : s.Gas) {z} (hz : z ≤ 0) : s.f z = 0 :=
  h.zero (fun hz' => hz.not_gt hz'.1)

/-- Weighted density integral. -/
def moment (s : Point) (w : ℝ → ℝ) := ∫ z in Ioi (0:ℝ), w z * s.den z

lemma moment_D (s : Point) : s.moment (fun _ => 1) = s.D := by
  rw [D, Radial.moment, ← integral_const_mul, moment]
  refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) => ?_
  simp only [one_mul, den, zpow_neg, zpow_ofNat]
  field_simp

lemma moment_C (s : Point) : s.moment (· ^ 2) = s.C := by
  rw [C, Radial.moment, ← integral_const_mul, moment]
  refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) => ?_
  simp only [den,zpow_zero]
  field_simp

lemma moment_U (s : Point) : s.moment (· ^ 4) = s.U := by
  rw [U, Radial.moment, ← integral_const_mul, moment]
  refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) => ?_
  simp only [den,zpow_ofNat]
  field_simp

lemma moment_nn (s : Point) {w : ℝ → ℝ} (h : ∀ z, 0 ≤ w z) :
    0 ≤ s.moment w :=
  setIntegral_nonneg measurableSet_Ioi fun z (hz : 0 < z) =>
    mul_nonneg (h z) (s.den_nonneg hz.le)

lemma D_nn (s : Point) : 0 ≤ s.D := s.moment_D ▸ s.moment_nn (fun _ => zero_le_one)
lemma C_nn (s : Point) : 0 ≤ s.C := s.moment_C ▸ s.moment_nn sq_nonneg
lemma U_nn (s : Point) : 0 ≤ s.U :=
  s.moment_U ▸ s.moment_nn (by intro z; exact (by decide : Even 4).pow_nonneg z)
lemma J_nn (s : Point) : 0 ≤ s.J := div_nonneg s.U_nn (by rarith)

lemma Good.integrable (h : s.Good) {w : ℝ → ℝ} (hw : Continuous w) :
    IntegrableOn (fun z => w z * s.den z) (Ioi 0) := by
  refine ((hw.mul h.cont).integrable_of_hasCompactSupport (.intro
    (show IsCompact box.S from isCompact_Icc) ?_)).integrableOn
  intro z hz
  have he := h.zero (fun h => hz (Ioo_subset_Icc_self h))
  exact mul_eq_zero_of_right _ (s.den_zero he)

lemma Gas.moment_eq (h : s.Gas) {w : ℝ → ℝ} {F : box.F}
    (he : ∀ z : box.S, F z = w z * s.den z) :
    s.moment w = box.int F := by
  rw [box.int_eq (g := fun z => w z * s.den z) he,
    intervalIntegral.integral_of_le box.lt.le]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun _ hz => hz.1) fun z hz => ?_
  have ez := h.zero (fun h => hz.2 ⟨h.1,h.2.le⟩)
  exact mul_eq_zero_of_right _ (s.den_zero ez)

lemma Good.D_eq (h : s.Good) : s.D = box.int s.flux := by
  rw [← moment_D]
  exact h.moment_eq (fun z => (h.eval z).trans (one_mul _).symm)

lemma Good.C_eq (h : s.Good) : s.C = box.int (box.arg^2 * s.flux) := by
  rw [← moment_C]
  exact h.moment_eq (fun z => by rw [← h.eval]; rfl)

lemma Good.U_eq (h : s.Good) : s.U = box.int (box.arg^4 * s.flux) := by
  rw [← moment_U]
  exact h.moment_eq (fun z => by rw [← h.eval]; rfl)

lemma Good.J_eq (h : s.Good) : s.J = box.int ((4:ℝ)⁻¹ • (box.arg^4 * s.flux)) := by
  rw [J,h.U_eq,box.int_div]

end Point

/-! ### Fiber calculus helpers -/

section

variable {P T : Type} [TopologicalSpace P] [TopologicalSpace T]
    {x : P} {A : Set T}

lemma ev_compact (hA : IsCompact A) {p : P → T → Prop}
    (h : ∀ s ∈ A, ∀ᶠ z in 𝓝 (x,s), p z.1 z.2) :
    ∀ᶠ y in 𝓝 x, ∀ s ∈ A, p y s := by
  refine ev_all_ultra fun u hu f => ?_
  by_cases hf : ∀ᶠ y in (u : Filter P), f y ∈ A
  · obtain ⟨s,hs,t⟩ := compact_lim hA hf
    exact (((tendsto_id.mono_left hu).prodMk_nhds t).eventually (h s hs)).mono
      fun _ hz _ => hz
  · have : ∀ᶠ y in (u : Filter P), f y ∉ A :=
      u.compl_mem_iff_notMem.mpr hf
    exact this.mono fun _ hz hy => (hz hy).elim

omit [NormedSpace ℝ X] in
lemma bd_compact (hA : IsCompact A) {g : P × T → X}
    (h : ∀ s ∈ A, ContinuousAt g (x,s)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in 𝓝 x, ∀ s ∈ A, ‖g (y,s)‖ ≤ B := by
  have c : ContinuousOn (fun s => g (x,s)) A := fun s hs =>
    ((h s hs).comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  obtain ⟨m,hm⟩ := hA.exists_bound_of_continuousOn c
  obtain ⟨B,hB⟩ := exists_gt (max 0 m)
  obtain ⟨hB₀,hB⟩ := max_lt_iff.mp hB
  exact ⟨B,hB₀,ev_compact hA fun s hs =>
    (h s hs).norm.eventually (ge_mem_nhds ((hm s hs).trans_lt hB))⟩

omit [NormedSpace ℝ X] in
lemma ev_of_support (hA : IsCompact A) {g : P × T → X}
    (hs : ∀ᶠ y in 𝓝 x, ∀ s ∉ A, g (y,s) = 0)
    {p : P × T → Prop}
    [T2Space T] (hz : ∀ z, g =ᶠ[𝓝 z] (fun _ => 0) → p z)
    (h : ∀ s ∈ A, ∀ᶠ z in 𝓝 (x,s), p z) :
    ∀ᶠ y in 𝓝 x, ∀ s, p (y,s) := by
  filter_upwards [ev_compact (p := fun y s => p (y,s)) hA h, eventually_eventually_nhds.mpr hs]
    with y hy hs
  intro s
  by_cases h : s ∈ A
  · exact hy s h
  refine hz _ ?_
  filter_upwards [continuousAt_fst.eventually hs,
    continuousAt_snd.eventually (hA.isClosed.isOpen_compl.mem_nhds h)] with z hz h
  exact hz _ h

end

lemma ev_cd_support {x : X} {g : X × ℝ → Y}
    {A : Set ℝ} (hA : IsCompact A)
    (hs : ∀ᶠ y in 𝓝 x, ∀ s ∉ A, g (y,s) = 0)
    (h : ∀ s ∈ A, ContDiffAt ℝ n g (x,s)) :
    ∀ᶠ y in 𝓝 x, ∀ s, ContDiffAt ℝ n g (y,s) :=
  ev_of_support hA hs (fun _ hz => contDiffAt_const.congr_of_eventuallyEq hz)
    (fun s hs => (h s hs).eventually (by simp))

/-- Compose a family while keeping the fiber coordinate. -/
lemma cd_fiber {x : X} {f : X → Y} {g : Y × ℝ → ℝ} {s : ℝ}
    (h : ContDiffAt ℝ n g (f x,s)) (cf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun r => g (f r.1,r.2)) (x,s) :=
  h.comp (f := fun r : X × ℝ => (f r.1,r.2)) _ ((cf.comp _ contDiffAt_fst).prodMk contDiffAt_snd)

lemma ecomp {P T B : Type} {l : Filter P} {g g' : P → T}
    (h : g' =ᶠ[l] g) (f : T → B) :
    (fun z => f (g' z)) =ᶠ[l] (fun z => f (g z)) :=
  h.mono fun _ h => congrArg f h

lemma efiber {P T B : Type} [TopologicalSpace P] {x : P} {g g' : P → T}
    (h : g' =ᶠ[𝓝 x] g) (f : T → ℝ → B) (s : ℝ) :
    (fun r => f (g' r.1) r.2) =ᶠ[𝓝 (x,s)] (fun r => f (g r.1) r.2) :=
  ((continuous_fst.tendsto (x,s)).eventually h).mono fun r he => congrArg (fun y => f y r.2) he

namespace Point

/-! ### Joint regularity -/

structure High (n : ℕ) (g : X → Point) (x : X) : Prop where
  gas : ∀ᶠ y in 𝓝 x, (g y).Gas
  q : ContDiffAt ℝ n (fun y => (g y).q) x
  k : ContDiffAt ℝ n (fun y => (g y).k) x
  r : ContDiffAt ℝ n (fun y => (g y).r) x
  l : ContDiffAt ℝ n (fun y => (g y).l) x
  rad : ∀ i ≤ n+1, ∀ u, ContDiffAt ℝ n
    (fun z => (g z.1).f (√z.2) / √z.2 ^ i) (x,u)

structure Low (n : ℕ) (g : X → Point) (x : X) : Prop where
  q : ContinuousAt (fun y => (g y).q) x
  k : ContinuousAt (fun y => (g y).k) x
  r : ContinuousAt (fun y => (g y).r) x
  l : ContinuousAt (fun y => (g y).l) x
  f : ∀ z, ContinuousAt (fun r => (g r.1).f r.2) (x,z)
  f_bound : ∃ B, ∀ᶠ y in 𝓝 x, ∀ z : ℝ, 0 < z → |(g y).f z| ≤ B*z
  C : ContinuousAt (fun y => (g y).C) x
  U : ContinuousAt (fun y => (g y).U) x
  D : ∃ B, ∀ᶠ y in 𝓝 x, |(g y).D| ≤ B
  high : (g x).q ≠ 0 → High n g x

section

variable {g g' : X → Point} {x : X} {y : Y} {f : Y → X}

lemma High.comp (h : High n g (f y)) (cf : ContDiffAt ℝ n f y) :
    High n (fun z => g (f z)) y :=
  ⟨cf.continuousAt.eventually h.gas, h.q.comp _ cf,h.k.comp _ cf,h.r.comp _ cf,h.l.comp _ cf,
    fun i hi u => cd_fiber (h.rad i hi u) cf⟩

lemma High.congr (h : High n g x) (he : g' =ᶠ[𝓝 x] g) :
    High n g' x :=
  ⟨(he.and h.gas).mono fun _ h => h.1.symm ▸ h.2,
    h.q.congr_of_eventuallyEq (ecomp he Point.q), h.k.congr_of_eventuallyEq (ecomp he Point.k),
    h.r.congr_of_eventuallyEq (ecomp he Point.r), h.l.congr_of_eventuallyEq (ecomp he Point.l),
    fun i hi u => (h.rad i hi u).congr_of_eventuallyEq
      (efiber he (fun s u => s.f (√u) / √u ^ i) u)⟩

lemma Low.comp (h : Low n g (f y)) (cf : ContDiffAt ℝ n f y) :
    Low n (fun z => g (f z)) y := by
  have c := cf.continuousAt
  refine ⟨h.q.comp c,h.k.comp c,h.r.comp c,h.l.comp c,
    fun z => (h.f z).comp (x := (y,z)) (f := fun r : Y × ℝ => (f r.1,r.2))
      ((c.comp continuousAt_fst).prodMk continuousAt_snd),?_,h.C.comp c,h.U.comp c,?_,
    fun hq => (h.high hq).comp cf⟩
  · exact h.f_bound.imp fun _ h => c.eventually h
  · exact h.D.imp fun _ h => c.eventually h

lemma Low.congr (h : Low n g x) (he : g' =ᶠ[𝓝 x] g) :
    Low n g' x :=
  ⟨h.q.congr_of_eventuallyEq (ecomp he Point.q), h.k.congr_of_eventuallyEq (ecomp he Point.k),
    h.r.congr_of_eventuallyEq (ecomp he Point.r), h.l.congr_of_eventuallyEq (ecomp he Point.l),
    fun z => (h.f z).congr_of_eventuallyEq (efiber he Point.f z),
    h.f_bound.imp fun _ h => (he.and h).mono fun _ h => h.1.symm ▸ h.2,
    h.C.congr_of_eventuallyEq (ecomp he Point.C), h.U.congr_of_eventuallyEq (ecomp he Point.U),
    h.D.imp fun _ h => (he.and h).mono fun _ h => h.1.symm ▸ h.2,
    fun hq => (h.high (he.self_of_nhds ▸ hq)).congr he⟩

end

section
variable {g : X → Point} {x : X}
namespace High

lemma R (h : High n g x) : ContDiffAt ℝ n (fun y => (g y).R) x := h.r.exp

lemma f (h : High n g x) (z : ℝ) :
    ContDiffAt ℝ n (fun r => (g r.1).f r.2) (x,z) :=
  angular_of_rad (h.gas.mono fun _ hy _ hz => hy.nonpos hz)
    (fun i hi => h.rad i (by omega)) z

lemma div (h : High n g x) {i : ℕ} (hi : i ≤ n) (z : ℝ) :
    ContDiffAt ℝ n (fun r => (g r.1).f r.2 / r.2^i) (x,z) := by
  refine angular_of_rad (h.gas.mono fun _ hy _ hz => by rw [hy.nonpos hz,zero_div])
    (fun j hj u => ?_) z
  simpa only [pow_add,div_div] using h.rad (i+j) (by omega) u

lemma den (h : High n g x) (hn : 2 ≤ n) (z : ℝ) :
    ContDiffAt ℝ n (fun r => (g r.1).den r.2) (x,z) := by
  simp_rw [den_form]
  exact (((h.R.comp (x,z) contDiffAt_fst).pow 2).mul contDiffAt_snd).mul
    ((h.div hn z).pow 2)

lemma flux (h : High n g x) (hn : 2 ≤ n) :
    ContDiffAt ℝ n (fun y => (g y).flux) x :=
  box.pull_cd (g := fun r => (g r.1).den r.2) fun z => h.den hn z

lemma ev_good (h : High n g x) (hn : 2 ≤ n) : ∀ᶠ y in 𝓝 x, (g y).Good := by
  have hev := ev_cd_support (show IsCompact box.S from isCompact_Icc)
    (g := fun r => (g r.1).den r.2)
    (h.gas.mono fun _ hy _ hz => Point.den_zero _ (hy.zero (fun h => hz (Ioo_subset_Icc_self h))))
    (fun z _ => h.den hn z)
  filter_upwards [h.gas,hev] with y hy hc
  refine ⟨hy, continuous_iff_continuousAt.mpr fun z => ?_⟩
  exact (hc z).continuousAt.comp (f := fun z => (y,z)) (continuousAt_const.prodMk continuousAt_id)

lemma D (h : High n g x) (hn : 2 ≤ n) :
    ContDiffAt ℝ n (fun y => (g y).D) x :=
  (box.int.contDiff.contDiffAt.comp x (h.flux hn)).congr_of_eventuallyEq
    ((h.ev_good hn).mono fun _ hy => hy.D_eq)

lemma C (h : High n g x) (hn : 2 ≤ n) :
    ContDiffAt ℝ n (fun y => (g y).C) x :=
  (box.int.contDiff.contDiffAt.comp x
    ((contDiffAt_const (c := box.arg^2)).mul (h.flux hn))).congr_of_eventuallyEq
    ((h.ev_good hn).mono fun _ hy => hy.C_eq)

lemma U (h : High n g x) (hn : 2 ≤ n) :
    ContDiffAt ℝ n (fun y => (g y).U) x :=
  (box.int.contDiff.contDiffAt.comp x
    ((contDiffAt_const (c := box.arg^4)).mul (h.flux hn))).congr_of_eventuallyEq
    ((h.ev_good hn).mono fun _ hy => hy.U_eq)

lemma low (h : High n g x) (hn : 2 ≤ n) : Low n g x := by
  refine ⟨h.q.continuousAt,h.k.continuousAt,h.r.continuousAt,h.l.continuousAt,
    fun z => (h.f z).continuousAt, ?_, (h.C hn).continuousAt,(h.U hn).continuousAt,
    ?_, fun _ => h⟩
  · obtain ⟨B,hB,hb⟩ := bd_compact (show IsCompact box.S from isCompact_Icc)
      (fun z _ => (h.div (i := 1) (by omega) z).continuousAt)
    refine ⟨B,?_⟩
    filter_upwards [h.gas,hb] with y hy hb
    intro z hz
    by_cases he : z ∈ box.S
    · have := hb z he
      rwa [pow_one, Real.norm_eq_abs, abs_div, abs_of_pos hz, div_le_iff₀ hz] at this
    · rw [hy.zero (fun h => he (Ioo_subset_Icc_self h)),abs_zero]
      positivity
  · obtain ⟨B,hB⟩ := exists_gt |(g x).D|
    exact ⟨B,(h.D hn).continuousAt.abs.eventually (ge_mem_nhds hB)⟩

end High

end

/-! ## Dynamics -/

/-- The l equation; may fail at a low-regularity horizon. -/
abbrev Focus (g : ℝ → Point) (y : ℝ) : Prop :=
  HasDerivAt (fun t => (g t).l) (g y).dl y

structure Rates (g : ℝ → Point) (y : ℝ) : Prop where
  dq : HasDerivAt (fun t => (g t).q) (-(g y).k) y
  dk : HasDerivAt (fun t => (g t).k) (g y).dk y
  dr : HasDerivAt (fun t => (g t).r) (-(g y).l) y
  cl : ContinuousAt (fun t => (g t).l) y
  dl_off : (g y).q ≠ 0 → Focus g y

structure Ray (g : ℝ → Point) (y : ℝ) : Prop where
  diff : ∀ z, 0 < z → DifferentiableAt ℝ (fun r => (g r.1).f r.2) (y,z)
  trans : ∀ z, 0 < z → fderiv ℝ (fun r => (g r.1).f r.2) (y,z)
    (z^2/2 + (g y).q, -(g y).k * z) = (g y).f z

structure Run (g : ℝ → Point) (y : ℝ) : Prop extends Rates g y where
  good : (g y).Good
  ray : Ray g y
  dZ : HasDerivAt (fun t => (g t).Z) (4*(g y).l * (g y).Z) y
  dK : HasDerivAt (fun t => (g t).K) (-(2*(g y).l)*(g y).K + 2*(g y).Z) y
  focus_cont : ContinuousAt (fun t => (g t).D) y → Focus g y

variable {g g' : ℝ → Point} {y : ℝ}

lemma Focus.congr (h : Focus g y) (he : g' =ᶠ[𝓝 y] g) : Focus g' y :=
  (h.congr_of_eventuallyEq (ecomp he Point.l)).congr_deriv (congrArg dl he.self_of_nhds.symm)

lemma Rates.congr (h : Rates g y) (he : g' =ᶠ[𝓝 y] g) : Rates g' y := by
  refine ⟨?_,?_,?_,h.cl.congr_of_eventuallyEq (ecomp he Point.l),
    fun hq => Focus.congr (h.dl_off (he.self_of_nhds ▸ hq)) he⟩
  all_goals rw [he.self_of_nhds]
  · exact h.dq.congr_of_eventuallyEq (ecomp he Point.q)
  · exact h.dk.congr_of_eventuallyEq (ecomp he Point.k)
  · exact h.dr.congr_of_eventuallyEq (ecomp he Point.r)

lemma Ray.congr (h : Ray g y) (he : g' =ᶠ[𝓝 y] g) : Ray g' y := by
  refine ⟨fun z hz => (h.diff z hz).congr_of_eventuallyEq (efiber he Point.f z), fun z hz => ?_⟩
  rw [(efiber he Point.f z).fderiv_eq, he.self_of_nhds]
  exact h.trans z hz

lemma Run.congr (h : Run g y) (he : g' =ᶠ[𝓝 y] g) : Run g' y := by
  refine ⟨h.toRates.congr he,he.self_of_nhds.symm ▸ h.good,h.ray.congr he,?_,?_,?_⟩
  · rw [he.self_of_nhds]
    exact h.dZ.congr_of_eventuallyEq (ecomp he Point.Z)
  · rw [he.self_of_nhds]
    exact h.dK.congr_of_eventuallyEq (ecomp he Point.K)
  · intro hD
    exact Focus.congr (h.focus_cont (hD.congr_of_eventuallyEq (ecomp he.symm Point.D))) he

lemma Rates.dp (h : Rates g y) : HasDerivAt (fun t => (g t).p) (g y).dp y := by
  rw [dp_eq]
  by_cases hq : (g y).q = 0
  · have dh : HasDerivAt (fun t => (g t).q * (g t).l) (-(g y).k * (g y).l) y := by
      rw [hasDerivAt_iff_tendsto_slope]
      refine ((hasDerivAt_iff_tendsto_slope.mp h.dq).mul
        (h.cl.mono_left nhdsWithin_le_nhds)).congr ?_
      intro t
      simp only [slope_def_field,hq]
      simp [div_eq_mul_inv,mul_right_comm]
    rw [hq,zero_mul,sub_zero]
    exact (dh.const_sub 1).congr_deriv (by rarith)
  exact ((h.dq.mul (h.dl_off hq)).const_sub 1).congr_deriv (by rarith)

lemma Rates.dx (h : Rates g y) : HasDerivAt (fun t => (g t).x) (-(2*(g y).dp)) y :=
  (h.dp.const_mul 2).const_sub 1

lemma Rates.dx_lock (h : Rates g y) (hl : (g y).Lock) :
    HasDerivAt (fun t => (g t).x) (2*(g y).G+(g y).C-1) y :=
  h.dx.congr_deriv (by rarith [hl.dp])

end Point

/-! ### Direction calculations -/

lemma line_at (x v : X) (t : ℝ) :
    ∃ f : ℝ → X, f t = x ∧ HasDerivAt f v t := by
  refine ⟨fun s => x + (s-t) • v, by simp, ?_⟩
  simpa using! ((((hasDerivAt_id' t).sub_const t).smul_const v).const_add x)

lemma dir {f : X → Y} {t : ℝ} {g : ℝ → X} {v : X}
    (hf : DifferentiableAt ℝ f (g t)) (hg : HasDerivAt g v t) :
    HasDerivAt (fun s => f (g s)) (fderiv ℝ f (g t) v) t :=
  hf.hasFDerivAt.comp_hasDerivAt t hg

lemma dir_pair {f : ℝ × ℝ → X} {t : ℝ} {g h : ℝ → ℝ} {a b : ℝ}
    (hf : DifferentiableAt ℝ f (g t,h t)) (hg : HasDerivAt g a t) (hh : HasDerivAt h b t) :
    HasDerivAt (fun s => f (g s,h s)) (fderiv ℝ f (g t,h t) (a,b)) t :=
  dir (g := fun s => (g s,h s)) hf (hg.prodMk hh)

lemma dir_split {L : ℝ × ℝ →L[ℝ] ℝ} {a b : ℝ} :
    L (a,b) = a * L (1,0) + b * L (0,1) := by
  rw [show (a,b) = a • ((1,0) : ℝ × ℝ) + b • (0,1) by ext <;> simp,
    map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

namespace Point

variable {g : ℝ → Point} {y : ℝ}

lemma Ray.along {t : ℝ} {Y Z : ℝ → ℝ}
    (h : Ray g (Y t)) (hz : 0 < Z t)
    (dy : HasDerivAt Y ((Z t)^2/2 + (g (Y t)).q) t)
    (dz : HasDerivAt Z (-(g (Y t)).k * Z t) t) :
    HasDerivAt (fun s => (g (Y s)).f (Z s)) ((g (Y t)).f (Z t)) t :=
  (dir_pair (h.diff _ hz) dy dz).congr_deriv (h.trans _ hz)

/-! ### Transport identities -/

private lemma den_ray (hr : Ray g y) (hd : Rates g y) {z : ℝ} (hz : 0 < z)
    (hf : DifferentiableAt ℝ (fun r => (g r.1).den r.2) (y,z)) :
    fderiv ℝ (fun r => (g r.1).den r.2) (y,z) (z^2/2 + (g y).q, -(g y).k * z) =
      (2 + 3*(g y).k - 2*(g y).l * (z^2/2 + (g y).q)) * (g y).den z := by
  obtain ⟨Y,rfl,dy⟩ := line_at y (z^2/2 + (g y).q) 0
  obtain ⟨Z,rfl,dz⟩ := line_at z (-(g (Y 0)).k * z) 0
  refine (dir_pair hf dy dz).unique ?_
  have dr := (hd.dr.comp 0 dy).exp
  have df := hr.along hz dy dz
  refine (((dr.pow 2).mul (df.pow 2)).div (dz.pow 3)
    (pow_ne_zero 3 hz.ne')).congr_deriv ?_
  rw [den,R]
  norm_num
  field_simp
  rarith

/-- Integral form of the angular identity, pointwise derivative for IBP. -/
private lemma den_ibp (hr : Ray g y) (hd : Rates g y)
    (z : box.S) (hf : DifferentiableAt ℝ (fun r => (g r.1).den r.2) (y,(z:ℝ)))
    (hg : ∀ᶠ u in 𝓝 y, (g u).Good)
    {v : box.F} (hv : HasDerivAt (fun u => (g u).flux) v y) :
    HasDerivAt (fun w => (g y).k * (w * (g y).den w))
      (((z:ℝ)^2/2 + (g y).q) * (v z + 2*(g y).l * (g y).flux z) -
        (2 + 2*(g y).k) * (g y).flux z) z := by
  let L := fderiv ℝ (fun r => (g r.1).den r.2) (y,(z:ℝ))
  have d : HasDerivAt (g y).den (L (0,1)) z :=
    dir_pair (g := fun _ => y) (h := fun w => w) hf (hasDerivAt_const ..) (hasDerivAt_id' _)
  have dy : HasDerivAt (fun u => (g u).den z) (v z) y :=
    (box.eval_deriv hv z).congr_of_eventuallyEq (hg.mono fun _ h => (h.eval z).symm)
  refine (((hasDerivAt_id' _).mul d).const_mul _).congr_deriv ?_
  rw [hg.self_of_nhds.eval]
  rcases (show 0 ≤ (z:ℝ) from z.property.1).lt_or_eq with hz|hz
  · have h := den_ray hr hd hz hf
    have e : v z = L (1,0) := dy.unique
      (dir_pair (g := fun w => w) (h := fun _ => z) hf (hasDerivAt_id' _) (hasDerivAt_const ..))
    change L _ = _ at h
    rw [e]
    rw [dir_split] at h
    rarith [h]
  · have e : v z = 0 := dy.unique ((hasDerivAt_const y 0).congr_of_eventuallyEq
      (.of_forall fun _ => by simp [← hz, den]))
    rw [e, ← hz,den]
    simp

private lemma ibp
    (s : Point) (hs : s.Good) {T : box.F}
    (ht : ∀ z : box.S, HasDerivAt (fun w => s.k * (w * s.den w))
      (((z:ℝ)^2/2 + s.q) * T z - (2+2*s.k)*s.flux z) z) :
    box.int (box.arg^2 * T) / 2 + s.q * box.int T = (2+2*s.k)*s.D ∧
    box.int (box.arg^4 * T) / 2 + s.q * box.int (box.arg^2 * T) = 2*s.C := by
  let f w := s.k * (w * s.den w)
  have hl : f box.lo = 0 := by simp [f,box]
  have hu : f box.hi = 0 := by
    have hz := s.den_zero (z := box.hi) (hs.zero (fun h => (lt_irrefl _) h.2))
    simp [f,hz]
  rw [hs.D_eq,hs.C_eq]
  constructor
  · rw [← box.int_div,← box.int_smul,← box.int_smul,← map_add,← sub_eq_zero,← map_sub]
    refine (box.int_deriv_eq (f := f) (fun z => ?_)).trans (by rw [hu,hl,sub_zero])
    refine (ht z).congr_deriv ?_
    change _ = (2:ℝ)⁻¹ * ((z:ℝ)^2 * T z) + s.q * T z - (2+2*s.k)*s.flux z
    rarith
  · rw [← box.int_div,← box.int_smul,← box.int_smul,← map_add,← sub_eq_zero,← map_sub]
    refine (box.int_deriv_eq (f := fun w => w^2 * f w) (fun z => ?_)).trans (by simp [hu,hl])
    refine ((hasDerivAt_pow 2 _).mul (ht z)).congr_deriv ?_
    change _ = (2:ℝ)⁻¹ * ((z:ℝ)^4 * T z) + s.q * ((z:ℝ)^2*T z) - 2*((z:ℝ)^2*s.flux z)
    rw [hs.eval]
    norm_num
    rarith

private lemma flux_change (hg : ∀ᶠ t in 𝓝 y, (g t).Good)
    {T v : box.F} (hv : HasDerivAt (fun t => (g t).flux) v y)
    (ht : T = v + (2*(g y).l) • (g y).flux) :
    HasDerivAt (fun t => (g t).D) (box.int T - 2*(g y).l * (g y).D) y ∧
    HasDerivAt (fun t => (g t).C) (box.int (box.arg^2*T) - 2*(g y).l * (g y).C) y ∧
    HasDerivAt (fun t => (g t).U) (box.int (box.arg^4*T) - 2*(g y).l * (g y).U) y := by
  have h := hg.self_of_nhds
  simp only [ht,h.D_eq,h.C_eq,h.U_eq,mul_add,mul_smul_comm,map_add,box.int_smul,add_sub_cancel_right]
  exact ⟨(box.int_deriv hv).congr_of_eventuallyEq (hg.mono fun _ h => h.D_eq),
    (box.int_deriv (hv.const_mul _)).congr_of_eventuallyEq (hg.mono fun _ h => h.C_eq),
    (box.int_deriv (hv.const_mul _)).congr_of_eventuallyEq (hg.mono fun _ h => h.U_eq)⟩

theorem moment_change (hn : 2 ≤ n) (h : High n g y) (hr : Ray g y) (hd : Rates g y) :
    HasDerivAt (fun t => (g t).N)
      (-(2*(g y).l)*(g y).N + (g y).C - 2*(g y).q*(g y).D) y ∧
    HasDerivAt (fun t => (g t).W)
      (-(2*(g y).l)*(g y).W + 2*(2+(g y).k)*(g y).D) y := by
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hg := h.ev_good hn
  let v := deriv (fun t => (g t).flux) y
  have hv : HasDerivAt (fun t => (g t).flux) v y :=
    ((h.flux hn).differentiableAt hn').hasDerivAt
  let T := v + (2*(g y).l) • (g y).flux
  obtain ⟨dD,dC,dU⟩ := flux_change hg hv (T := T) rfl
  obtain ⟨eD,eC⟩ := ibp _ hg.self_of_nhds (T := T) (fun z =>
    den_ibp hr hd z ((h.den hn _).differentiableAt hn') hg hv)
  constructor
  · refine ((dU.div_const 4).sub ((hd.dq.pow 2).mul dD)).congr_deriv ?_
    rw [N,J]
    norm_num
    rarith [eD * (g y).q, eC]
  · refine (dC.add ((hd.dq.mul dD).const_mul 2)).congr_deriv ?_
    rw [W]
    rarith [eD]

/-- Dynamics at high regularity, including through horizons. -/
theorem High.run (hn : 2 ≤ n) (h : High n g y)
    (hr : Ray g y) (hd : Rates g y) (hf : Focus g y) : Run g y := by
  obtain ⟨dN,dW⟩ := moment_change hn h hr hd
  refine ⟨hd,(h.ev_good hn).self_of_nhds,hr,?_,?_,fun _ => hf⟩
  · refine ((dW.add ((((hd.dk.const_mul 2).const_add 1).sub
      (hd.dx.const_mul 3)).mul hf)).sub_const 1).congr_deriv ?_
    simp only [Pi.sub_apply,dk,dl,dp_eq,Z,W,G,Point.x,p]
    rarith
  · refine ((hd.dk.sub hd.dx).sub dN).congr_deriv ?_
    simp only [dk,dp,K,Z,W,G,Point.x,p]
    rarith

/-- Dynamics at an isolated low-regularity horizon. -/
theorem run_punctured (hg : (g y).Good) (hr : Ray g y) (hd : Rates g y)
    (hn : ContinuousAt (fun t => (g t).N) y) (hw : ContinuousAt (fun t => (g t).W) y)
    (h : ∀ᶠ t in 𝓝[≠] y, Run g t)
    (hq : ∀ᶠ t in 𝓝[≠] y, (g t).q ≠ 0) : Run g y := by
  have cx := hd.dx.continuousAt
  have ck := hd.dk.continuousAt
  have cZ : ContinuousAt (fun t => (g t).Z) y :=
    (hw.add ((((ck.const_mul 2).const_add 1).sub (cx.const_mul 3)).mul hd.cl)).sub_const 1
  have cK : ContinuousAt (fun t => (g t).K) y := (ck.sub cx).sub hn
  exact ⟨hd,hg,hr,
    removable cZ ((hd.cl.const_mul 4).mul cZ) (h.mono fun _ h => h.dZ),
    removable cK (((hd.cl.const_mul 2).neg.mul cK).add (cZ.const_mul 2))
      (h.mono fun _ h => h.dK),
    fun hD => removable hd.cl ((hd.cl.pow 2).sub hD)
      ((h.and hq).mono fun _ h => h.1.dl_off h.2)⟩

end Point

lemma constant {S : Set ℝ} (hc : Convex ℝ S) {f : ℝ → X} {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S)
    (h : ∀ t ∈ S, HasDerivAt f 0 t) :
    f a = f b := by
  have := hc.norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun t ht => (h t ht).differentiableAt) (fun t ht => by rw [(h t ht).deriv,norm_zero]) hb ha
  simpa only [zero_mul,norm_le_zero_iff,sub_eq_zero] using this

namespace Point

variable {g : ℝ → Point}

/-- Constraint propagation. -/
theorem propagate {S : Set ℝ} (hc : Convex ℝ S) {a b : ℝ}
    (h : ∀ t ∈ S, Run g t) (ha : a ∈ S) (hL : (g a).Lock) (hb : b ∈ S) :
    (g b).Lock := by
  have hz (y : ℝ) (hy : y ∈ S) : (g y).Z = 0 := by
    have dz (t) (ht : t ∈ S) : HasDerivAt (fun t => Real.exp (4*(g t).r) * (g t).Z) 0 t :=
      ((((h t ht).dr.const_mul 4).exp).mul (h t ht).dZ).congr_deriv (by rarith)
    have := constant hc hy ha dz
    rwa [hL.z,mul_zero,mul_eq_zero,or_iff_right (Real.exp_ne_zero _)] at this
  refine ⟨?_,hz _ hb⟩
  have dk (t) (ht : t ∈ S) : HasDerivAt (fun t => Real.exp (-2*(g t).r) * (g t).K) 0 t :=
    ((((h t ht).dr.const_mul (-2)).exp).mul (h t ht).dK).congr_deriv (by rw [hz t ht]; rarith)
  have := constant hc hb ha dk
  rwa [hL.k,mul_zero,mul_eq_zero,or_iff_right (Real.exp_ne_zero _)] at this

/-! ## The radial interface -/

def radial (g : ℝ → Point) : Radial where
  q y := (g y).q
  k y := (g y).k
  R y := (g y).R
  l y := (g y).l
  f y := (g y).f

theorem Run.frozen {y : ℝ} (h : Run g y) (hl : (g y).Lock) (hp : (g y).Positive) :
    (radial g).FrozenAt y where
  l_pos := hp.l
  P_pos := hp.p
  R_pos := (g y).R_pos
  f_nonneg := h.good.nonneg
  support := h.good.support
  dq := h.dq
  dk := h.dk
  dR := h.dr.exp.congr_deriv (mul_comm ..)
  dP := h.dp.congr_deriv hl.dp
  dl_off := h.dl_off
  constraint := by
    have he := (g y).residual
    rw [hl.dp,hl.k] at he
    exact he
  df := h.ray.diff
  transport := h.ray.trans

section
variable {F : X → ℝ → Point} {x : X} {y : ℝ} {m : ℕ}

lemma High.regularAt (h : High n (Function.uncurry F) (x,y)) (hm : m ≤ n) :
    Radial.RegularAt m (fun z => radial (F z)) x y := by
  have le : (m : ℕ∞ω) ≤ n := by exact_mod_cast hm
  let k (r : X × ℝ × ℝ) := ((r.1,r.2.1),r.2.2)
  have c (r) : ContDiffAt ℝ m k r :=
    (contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd
  exact ⟨h.q.of_le le,h.k.of_le le,h.R.of_le le,h.l.of_le le,
    fun z => ((h.f z).of_le le).comp (f := k) (x,y,z) (c _),
    fun i hi u => ((h.rad i (by omega) u).of_le le).comp (f := k) (x,y,u) (c _)⟩

lemma Low.lowAt (h : Low n (Function.uncurry F) (x,y)) (hm : m ≤ n) :
    Radial.LowAt m (fun z => radial (F z)) x y :=
  ⟨h.q,h.k,h.r.rexp,h.l,fun z =>
    (h.f z).comp (x := (x,y,z)) (f := fun r : X × ℝ × ℝ => ((r.1,r.2.1),r.2.2))
      ((continuousAt_fst.prodMk continuousAt_snd.fst).prodMk continuousAt_snd.snd),
    h.f_bound,h.C,h.U,h.D,fun hq => (h.high hq).regularAt hm⟩

end

end Point

end

/-!
## Band states and their radial interpretation

In the part of the shot away from energy turns we use states with a pair of
packets on a compact positive energy band. This file defines the states and
the energy form of the transport equations. It gives the radial reconstruction,
regularity (through `z = 0`) and transport.

* `State` (fields q, k, r, l, a, b); `s.o` the corresponding `Point`.
  `a` is the transverse packet in this chart, `b` the tail which shrinks toward
  the radial direction at a horizon. They are the root f restricted to the
  two branches, with signed angular parameters z₊ and z₋ (`Radial.plus` and
  `Radial.minus`); the physical parameter is absolute, and physical energy on
  the minus branch is negative if q is positive.
* `State.High`: joint smoothness including in energy, with vanishing in the
  tail, implies `Point.High`.
* `State.Run`: the dynamics.
* Packets live in C(band, ℝ); `Fiber` tracks joint smoothness including
  the band variable. All actual gas satisfies `Supported`, with a margin
  at the boundaries.
-/

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}

/-! ### Band coordinates -/

def band : Box := ⟨8/5, 2100, by rarith⟩
abbrev Packet := band.F

def inside := Ioo band.lo band.hi
def shelf := Icc (17/10 : ℝ) 2000
def zone := Ioo (-11/10 : ℝ) 20

lemma shelf_in : shelf ⊆ inside := fun _ h =>
  ⟨lt_of_lt_of_le (show (8/5:ℝ) < 17/10 by rarith) h.1,
    lt_of_le_of_lt h.2 (show (2000:ℝ) < 2100 by rarith)⟩

lemma in_band : inside ⊆ band.S := Ioo_subset_Icc_self
lemma shelf_band : shelf ⊆ band.S := shelf_in.trans in_band

lemma inside_open : IsOpen inside := isOpen_Ioo
lemma zone_open : IsOpen zone := isOpen_Ioo
lemma shelf_compact : IsCompact shelf := isCompact_Icc

lemma band_lo {e : ℝ} (he : e ∈ band.S) : 8/5 ≤ e := he.1
lemma band_hi {e : ℝ} (he : e ∈ band.S) : e ≤ 2100 := he.2
lemma band_pos {e : ℝ} (he : e ∈ band.S) : 0 < e := by rarith [band_lo he]

open Radial
variable {q e : ℝ}

lemma gap (hq : q ∈ zone) (he : e ∈ band.S) : 0 < e^2 + 2*q := by
  rarith [hq.1, band_lo he * band_pos he, band_lo he]

lemma disc_b (hq : q ∈ zone) (he : e ∈ band.S) : 0 < disc q e :=
  disc_pos (gap hq he)

lemma plus_b (q : ℝ) (he : e ∈ band.S) : 0 < plus q e :=
  plus_pos q (band_pos he)

lemma plus_lt (hq : q ∈ zone) (he : e ∈ band.S) : plus q e < 10000 := by
  have hd : disc q e < 3000 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by rarith)
    rw [disc_sq (gap hq he).le]
    rarith [band_hi he * band_pos he, band_hi he, hq.2]
  unfold plus
  rarith [band_hi he,hd]

lemma z_upper (hq : q ∈ zone) {z : ℝ} (hz : 0 < z) (he : |energy q z| ∈ band.S) :
    z < 10000 := by
  have hp := plus_lt hq he
  rcases energy_classify q hz with h|h
  · exact h.trans_lt hp
  · exact h.trans_lt ((abs_minus_lt (band_pos he) (gap hq he)).trans hp)

lemma z_lower (hq : q ∈ zone) {z : ℝ} (hz : 0 < z) (he : |energy q z| ∈ band.S) :
    |q| ≤ 8000*z := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (band_hi he)
  rw [abs_le]
  constructor
  · rarith [energy_mul q hz.ne', h₂ * hz,hz * hz,hz]
  · rarith [energy_mul q hz.ne', h₁ * hz, z_upper hq hz he * hz,hz]

/-! ### Packets with support -/

def Supported (a : Packet) : Prop := ∀ e : band.S, (e:ℝ) ∉ shelf → a e = 0

structure Nice (a : Packet) : Prop where
  supp : Supported a
  nn : ∀ e, 0 ≤ a e

namespace Supported

variable {a b : Packet}

lemma zero : Supported 0 := fun _ _ => rfl
lemma smul (ha : Supported a) (c : ℝ) : Supported (c • a) :=
  fun e he => mul_eq_zero_of_right c (ha e he)
lemma mul (ha : Supported a) (b : Packet) : Supported (a*b) :=
  fun e he => mul_eq_zero_of_left (ha e he) _
lemma add (ha : Supported a) (hb : Supported b) : Supported (a+b) :=
  fun e he => by rw [ContinuousMap.add_apply,ha e he,hb e he,add_zero]

lemma lift (ha : Supported a) {e : ℝ} (he : e ∉ shelf) : band.lift a e = 0 := by
  apply ha
  intro h
  obtain ⟨l,r⟩ := shelf_in h
  unfold Box.proj at *
  by_cases hl : e ≤ band.lo
  · rw [projIcc_of_le_left _ hl] at l
    exact (lt_irrefl _) l
  by_cases hr : band.hi ≤ e
  · rw [projIcc_of_right_le _ hr] at r
    exact (lt_irrefl _) r
  rw [projIcc_of_mem _ ⟨(not_le.mp hl).le,(not_le.mp hr).le⟩] at h
  exact he h

end Supported

namespace Nice

variable {a b : Packet} {c : ℝ}

lemma zero : Nice 0 := ⟨Supported.zero,fun _ => le_rfl⟩

lemma lift (ha : Nice a) (e : ℝ) : 0 ≤ band.lift a e := ha.nn _

lemma smul (ha : Nice a) (hc : 0 ≤ c) : Nice (c • a) :=
  ⟨ha.supp.smul c,fun _ => mul_nonneg hc (ha.nn _)⟩
lemma mul (ha : Nice a) (hb : ∀ e, 0 ≤ b e) : Nice (a*b) :=
  ⟨ha.supp.mul _,fun _ => mul_nonneg (ha.nn _) (hb _)⟩
lemma add (ha : Nice a) (hb : Nice b) : Nice (a+b) :=
  ⟨ha.supp.add hb.supp,fun _ => add_nonneg (ha.nn _) (hb.nn _)⟩

end Nice

/-! ### Smooth packets -/

def tracePacket (g : X → Packet) (r : X × ℝ) := band.lift (g r.1) r.2

lemma trace_cont {X : Type} [TopologicalSpace X] {g : X → Packet} {x : X} (h : ContinuousAt g x) (e : ℝ) :
    ContinuousAt (tracePacket g) (x,e) := by
  have h₁ : ContinuousAt (fun r => g r.1) (x,e) := h.comp continuousAt_fst
  exact h₁.eval (band.cp.continuousAt.comp continuousAt_snd)

/-- Smooth in the interior band variable, jointly with all other variables.
At supported packets this will also recover smoothness as an element of
C(band, ℝ). -/
def Fiber (n : ℕ) (g : X → Packet) (x : X) : Prop :=
  ∀ e ∈ inside, ContDiffAt ℝ n (tracePacket g) (x,e)

namespace Fiber

variable {a b : X → Packet} {x : X}

lemma comp {f : Y → X} {y : Y} (ha : Fiber n a (f y)) (cf : ContDiffAt ℝ n f y) :
    Fiber n (fun z => a (f z)) y :=
  fun e he => cd_fiber (ha e he) cf

lemma congr (ha : Fiber n a x) (h : b =ᶠ[𝓝 x] a) : Fiber n b x :=
  fun e he => (ha e he).congr_of_eventuallyEq (efiber h band.lift e)

lemma zero : Fiber n (fun _ => 0) x := fun _ _ => contDiffAt_const (c := 0)

lemma mul (ha : Fiber n a x) (hb : Fiber n b x) : Fiber n (fun y => a y * b y) x :=
  fun e he => (ha e he).mul (hb e he)

lemma add (ha : Fiber n a x) (hb : Fiber n b x) : Fiber n (fun y => a y + b y) x :=
  fun e he => (ha e he).add (hb e he)

lemma smul {f : X → ℝ} (ha : Fiber n a x) (cf : ContDiffAt ℝ n f x) :
    Fiber n (fun y => f y • a y) x :=
  fun e he => (cf.comp (x,e) contDiffAt_fst).mul (ha e he)

lemma ev_all (ha : Fiber n a x) (hs : ∀ᶠ y in 𝓝 x, Supported (a y)) :
    ∀ᶠ y in 𝓝 x, ∀ e, ContDiffAt ℝ n (tracePacket a) (y,e) :=
  ev_cd_support shelf_compact (hs.mono fun _ hy _ he => hy.lift he)
    (fun e he => ha e (shelf_in he))

lemma all (ha : Fiber n a x) (hs : ∀ᶠ y in 𝓝 x, Supported (a y)) :
    ∀ e, ContDiffAt ℝ n (tracePacket a) (x,e) :=
  (ha.ev_all hs).self_of_nhds

lemma eventually (ha : Fiber n a x) (hs : ∀ᶠ y in 𝓝 x, Supported (a y)) :
    ∀ᶠ y in 𝓝 x, Fiber n a y :=
  (ha.ev_all hs).mono fun _ hy e _ => hy e

lemma cd (ha : Fiber n a x) (hs : ∀ᶠ y in 𝓝 x, Supported (a y)) :
    ContDiffAt ℝ n a x := by
  refine (band.pull_cd (g := tracePacket a) (fun e => ha.all hs e)).congr_of_eventuallyEq ?_
  exact .of_forall fun y => ContinuousMap.ext fun e => by
    dsimp only [tracePacket]
    rw [band.pull_eval (band.continuous_lift (a y)).continuousOn,band.lift_val]

lemma of_eval {g : X × ℝ → ℝ}
    (he : ∀ᶠ y in 𝓝 x, ∀ e : band.S, a y e = g (y,e))
    (h : ∀ e ∈ inside, ContDiffAt ℝ n g (x,e)) :
    Fiber n a x := by
  intro e hi
  refine (h e hi).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually he,
    continuousAt_snd.eventually (inside_open.mem_nhds hi)] with ⟨y,e⟩ hy hi
  exact (band.lift_val (a y) ⟨e,in_band hi⟩).trans (hy _)

end Fiber

/-! ### States -/

/-- `((q,k), (r,l)), (a,b)`. A Banach space for the band-regular problem. -/
abbrev State := ((ℝ × ℝ) × (ℝ × ℝ)) × (Packet × Packet)

namespace State

def mk (q k r l : ℝ) (a b : Packet) : State := (((q,k), (r,l)), (a,b))

def a (s : State) := s.2.1
def b (s : State) := s.2.2

def o (s : State) : Point where
  q := s.1.1.1
  k := s.1.1.2
  r := s.1.2.1
  l := s.1.2.2
  f z :=
    if 0 < z then
      let E := energy s.1.1.1 z
      if E < 0 then band.lift s.b (-E)
      else if E < z then band.lift s.a E else band.lift s.b E
    else 0

structure Ok (s : State) : Prop where
  zone : s.o.q ∈ zone
  a : Nice s.a
  b : Nice s.b
  zero : s.o.q = 0 → s.b = 0

section
variable (q k r l : ℝ) (a b : Packet)
@[simp] lemma mk_q : (mk q k r l a b).o.q = q := rfl
@[simp] lemma mk_k : (mk q k r l a b).o.k = k := rfl
@[simp] lemma mk_r : (mk q k r l a b).o.r = r := rfl
@[simp] lemma mk_l : (mk q k r l a b).o.l = l := rfl
@[simp] lemma mk_a : (mk q k r l a b).a = a := rfl
@[simp] lemma mk_b : (mk q k r l a b).b = b := rfl
end

lemma ext {s t : State} (q : s.o.q = t.o.q) (k : s.o.k = t.o.k)
    (r : s.o.r = t.o.r) (l : s.o.l = t.o.l) (a : s.a = t.a) (b : s.b = t.b) :
    s = t :=
  Prod.ext (Prod.ext (Prod.ext q k) (Prod.ext r l)) (Prod.ext a b)

section Coordinates

variable {g : X → State} {x : X} {n : ℕ∞ω}

lemma cdQ (h : ContDiffAt ℝ n g x) : ContDiffAt ℝ n (fun y => (g y).o.q) x :=
  h.fst.fst.fst
lemma cdK (h : ContDiffAt ℝ n g x) : ContDiffAt ℝ n (fun y => (g y).o.k) x :=
  h.fst.fst.snd
lemma cdR (h : ContDiffAt ℝ n g x) : ContDiffAt ℝ n (fun y => (g y).o.r) x :=
  h.fst.snd.fst
lemma cdL (h : ContDiffAt ℝ n g x) : ContDiffAt ℝ n (fun y => (g y).o.l) x :=
  h.fst.snd.snd
lemma cdA (h : ContDiffAt ℝ n g x) : ContDiffAt ℝ n (fun y => (g y).a) x :=
  h.snd.fst
lemma cdB (h : ContDiffAt ℝ n g x) : ContDiffAt ℝ n (fun y => (g y).b) x :=
  h.snd.snd

lemma cdMk {q k r l : X → ℝ} {a b : X → Packet}
    (hq : ContDiffAt ℝ n q x) (hk : ContDiffAt ℝ n k x)
    (hr : ContDiffAt ℝ n r x) (hl : ContDiffAt ℝ n l x)
    (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) :
    ContDiffAt ℝ n (fun y => mk (q y) (k y) (r y) (l y) (a y) (b y)) x :=
  ((hq.prodMk hk).prodMk (hr.prodMk hl)).prodMk (ha.prodMk hb)

end Coordinates

section Coordinates

variable {X : Type} [TopologicalSpace X] {g : X → State} {x : X}

lemma cQ (h : ContinuousAt g x) : ContinuousAt (fun y => (g y).o.q) x :=
  h.fst.fst.fst
lemma cK (h : ContinuousAt g x) : ContinuousAt (fun y => (g y).o.k) x :=
  h.fst.fst.snd
lemma cR (h : ContinuousAt g x) : ContinuousAt (fun y => (g y).o.r) x :=
  h.fst.snd.fst
lemma cL (h : ContinuousAt g x) : ContinuousAt (fun y => (g y).o.l) x :=
  h.fst.snd.snd
lemma cA (h : ContinuousAt g x) : ContinuousAt (fun y => (g y).a) x :=
  h.snd.fst
lemma cB (h : ContinuousAt g x) : ContinuousAt (fun y => (g y).b) x :=
  h.snd.snd

lemma cMk {q k r l : X → ℝ} {a b : X → Packet}
    (hq : ContinuousAt q x) (hk : ContinuousAt k x)
    (hr : ContinuousAt r x) (hl : ContinuousAt l x)
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) :
    ContinuousAt (fun y => mk (q y) (k y) (r y) (l y) (a y) (b y)) x :=
  ((hq.prodMk hk).prodMk (hr.prodMk hl)).prodMk (ha.prodMk hb)
end Coordinates

/-! ### Branch restrictions -/

variable {s : State} {z : ℝ}

lemma f_zero (s : State) (hz : z ≤ 0) : s.o.f z = 0 := ite_eq_right hz.not_gt

lemma f_eq (s : State) (hz : 0 < z) :
    s.o.f z =
      let E := energy s.o.q z
      if E < 0 then band.lift s.b (-E)
      else if E < z then band.lift s.a E else band.lift s.b E :=
  ite_eq_left hz

namespace Ok

lemma f_pos_support (h : s.Ok) (hz : 0 < z)
    (he : |energy s.o.q z| ∉ shelf) : s.o.f z = 0 := by
  rw [f_eq s hz]
  dsimp only
  split_ifs with hn
  · exact h.b.supp.lift (abs_of_neg hn ▸ he)
  · exact h.a.supp.lift (abs_of_nonneg (not_lt.mp hn) ▸ he)
  · exact h.b.supp.lift (abs_of_nonneg (not_lt.mp hn) ▸ he)

lemma support (h : s.Ok) (hf : s.o.f z ≠ 0) : |energy s.o.q z| ∈ shelf := by
  have hz : 0 < z := not_le.mp (fun hz => hf (s.f_zero hz))
  by_contra he
  exact hf (h.f_pos_support hz he)

lemma gas (h : s.Ok) : s.o.Gas := by
  constructor
  · intro z
    rcases le_or_gt z 0 with hz|hz
    · exact (s.f_zero hz).ge
    rw [f_eq s hz]
    dsimp only
    split_ifs
    · exact h.b.lift _
    · exact h.a.lift _
    · exact h.b.lift _
  · intro z hf
    have hz : 0 < z := not_le.mp (fun hz => hf (s.f_zero hz))
    exact ⟨hz,z_upper h.zone hz (shelf_band (h.support hf))⟩

lemma plus_val (h : s.Ok) (e : band.S) : s.o.f (plus s.o.q e) = s.a e := by
  have he := band_pos e.property
  have hd := gap h.zone e.property
  rw [s.f_eq (plus_pos _ he),energy_plus he hd.le]
  dsimp only
  rw [ite_eq_right he.not_gt, plus, ite_eq_left (lt_add_of_pos_right _ (disc_pos hd)), band.lift_val]

lemma minus_val (h : s.Ok) (e : band.S) : s.o.f |minus s.o.q e| = s.b e := by
  have he := band_pos e.property
  have hd := gap h.zone e.property
  by_cases hq : s.o.q = 0
  · rw [hq, h.zero hq, minus_zero he.le, abs_zero]
    exact s.f_zero le_rfl
  rw [s.f_eq (abs_pos.mpr (minus_ne hq he))]
  rcases abs_choice (minus s.o.q e) with h|h
  · rw [h, energy_minus hq he hd.le]
    have hz : minus s.o.q e < e := sub_lt_self _ (disc_pos hd)
    dsimp only
    rw [ite_eq_right he.not_gt,ite_eq_right hz.not_gt,band.lift_val]
  · rw [h, energy_neg, energy_minus hq he hd.le]
    dsimp only
    rw [ite_eq_left (neg_neg_of_pos he),neg_neg,band.lift_val]

lemma small (h : s.Ok) (hz : 0 < z) (hz' : z < 1) :
    s.o.f z = band.lift s.b (energy s.o.q z) + band.lift s.b (-energy s.o.q z) := by
  have ne (x : ℝ) (h : x < 1) : x ∉ shelf := fun hx => by rarith [h,hx.1]
  rw [s.f_eq hz]
  dsimp only
  split_ifs with hn hlt
  · rw [h.b.supp.lift (ne _ (hn.trans zero_lt_one)),zero_add]
  · rw [h.a.supp.lift (ne _ (hlt.trans hz')), h.b.supp.lift (ne _ (hlt.trans hz')),
      h.b.supp.lift (ne (-_) (by rarith [not_lt.mp hn])), add_zero]
  · rw [h.b.supp.lift (ne (-_) (by rarith [not_lt.mp hn])), add_zero]

lemma gap_zero (h : s.Ok) : ∀ᶠ z in 𝓝 (0:ℝ), s.o.f z = 0 := by
  by_cases hq : s.o.q = 0
  · filter_upwards [gt_mem_nhds zero_lt_one] with z hz
    rcases le_or_gt z 0 with hz|hp
    · exact s.f_zero hz
    rw [h.small hp hz,h.zero hq]
    exact add_zero _
  have hb : 8000 * 0 < |s.o.q| := by rw [mul_zero]; exact abs_pos.mpr hq
  filter_upwards [(continuousAt_id.const_mul (8000:ℝ)).eventually (gt_mem_nhds hb)] with z hz
  by_contra hf
  exact (z_lower h.zone (h.gas.support z hf).1 (shelf_band (h.support hf))).not_gt hz

end Ok

/-! ### Local description at z>0 -/

section
variable {X : Type} [TopologicalSpace X] (g : X → State) {x : X}

def gas (r : X × ℝ) := (g r.1).o.f r.2
def label (r : X × ℝ) := |energy (g r.1).o.q r.2|

variable {g}

private lemma ce (cg : ContinuousAt g x) (hz : 0 < z) :
    ContinuousAt (fun r => energy (g r.1).o.q r.2) (x,z) :=
  (((continuousAt_snd.pow 2).div_const _).sub
    (cQ (cg.comp (x := (x,z)) continuousAt_fst))).div continuousAt_snd hz.ne'

lemma clabel (cg : ContinuousAt g x) (hz : 0 < z) :
    ContinuousAt (label g) (x,z) := (ce cg hz).abs

lemma local_zero (cg : ContinuousAt g x) (ho : ∀ᶠ y in 𝓝 x, (g y).Ok)
    (hz : 0 < z) (he : label g (x,z) ∉ shelf) :
    gas g =ᶠ[𝓝 (x,z)] fun _ => 0 := by
  filter_upwards [continuousAt_fst.eventually ho, (clabel cg hz).eventually
    (shelf_compact.isClosed.isOpen_compl.mem_nhds he)] with r hr he
  exact not_ne_iff.mp (fun hf => he (hr.support hf))

lemma branch (cg : ContinuousAt g x) (ho : (g x).Ok)
    (hz : 0 < z) (he : label g (x,z) ∈ shelf) :
    (gas g =ᶠ[𝓝 (x,z)] fun r => band.lift (g r.1).a (label g r)) ∨
    ((g x).o.q ≠ 0 ∧ gas g =ᶠ[𝓝 (x,z)] fun r => band.lift (g r.1).b (label g r)) := by
  have hp := continuous_snd.continuousAt (x := (x,z)) |>.eventually (lt_mem_nhds hz)
  change |energy (g x).o.q z| ∈ shelf at he
  have hn := abs_pos.mp (band_pos (shelf_band he))
  have c := ce cg hz
  rcases hn.lt_or_gt with hh|hh
  · refine .inr ⟨fun hq => hh.not_gt (energy_pos hq.le hz),?_⟩
    filter_upwards [hp,c.eventually (gt_mem_nhds hh)] with r hz hn
    rw [gas,f_eq _ hz,label,abs_of_neg hn]
    dsimp only
    rw [ite_eq_left hn]
  rw [abs_of_pos hh] at he
  have hd := gap ho.zone (shelf_band he)
  rw [energy_sq _ hz.ne'] at hd
  rcases (sub_ne_zero.mp (sq_pos_iff.mp hd)).symm.lt_or_gt with hl|hl
  · left
    filter_upwards [hp,c.eventually (lt_mem_nhds hh),
      c.eventually_lt continuousAt_snd hl] with r hz hn hl
    rw [gas,f_eq _ hz,label,abs_of_pos hn]
    dsimp only
    rw [ite_eq_right hn.not_gt,ite_eq_left hl]
  · refine .inr ⟨fun hq => hl.not_gt (energy_lt hq.ge hz),?_⟩
    filter_upwards [hp,c.eventually (lt_mem_nhds hh),
      continuousAt_snd.eventually_lt c hl] with r hz hn hl
    rw [gas,f_eq _ hz,label,abs_of_pos hn]
    dsimp only
    rw [ite_eq_right hn.not_gt,ite_eq_right hl.not_gt]

end

lemma Ok.f_bound (h : s.Ok) (z : ℝ) : |s.o.f z| ≤ max ‖s.a‖ ‖s.b‖ := by
  by_cases hf : s.o.f z = 0
  · rw [hf,abs_zero]
    exact (norm_nonneg s.a).trans (le_max_left ..)
  have hz := (h.gas.support _ hf).1
  rw [f_eq s hz]
  dsimp only
  split_ifs
  · exact le_max_of_le_right (s.b.norm_coe_le_norm _)
  · exact le_max_of_le_left (s.a.norm_coe_le_norm _)
  · exact le_max_of_le_right (s.b.norm_coe_le_norm _)

lemma Ok.small_bound (h : s.Ok) (hz : z < 1) : |s.o.f z| ≤ 2*‖s.b‖ := by
  by_cases hp : 0 < z
  · rw [h.small hp hz,two_mul]
    exact (abs_add_le ..).trans (add_le_add (s.b.norm_coe_le_norm _) (s.b.norm_coe_le_norm _))
  rw [s.f_zero (not_lt.mp hp),abs_zero]
  positivity

lemma gas_cont {X : Type} [TopologicalSpace X] {g : X → State} {x : X}
    (cg : ContinuousAt g x) (ho : ∀ᶠ y in 𝓝 x, (g y).Ok) (z : ℝ) :
    ContinuousAt (gas g) (x,z) := by
  rcases lt_or_ge 0 z with hz|hz
  · have c := continuousAt_fst.prodMk (clabel cg hz)
    by_cases he : label g (x,z) ∈ shelf
    · rcases branch cg ho.self_of_nhds hz he with h|⟨_,h⟩
      · exact ((trace_cont (cA cg) _).comp_of_eq c rfl).congr_of_eventuallyEq h
      · exact ((trace_cont (cB cg) _).comp_of_eq c rfl).congr_of_eventuallyEq h
    exact continuousAt_const.congr_of_eventuallyEq (local_zero cg ho hz he)
  by_cases hq : (g x).o.q = 0
  · have h := ho.self_of_nhds.zero hq
    rw [ContinuousAt, gas, (g x).f_zero hz]
    have tb := (cB cg).norm.const_mul 2
    have tc : Tendsto (fun y => 2*‖(g y).b‖) (𝓝 x) (𝓝 0) := by
      simpa only [ContinuousAt,h,norm_zero,mul_zero] using tb
    refine squeeze_zero_norm' ?_ (tc.comp continuousAt_fst)
    filter_upwards [continuousAt_fst.eventually ho,
      continuousAt_snd.eventually (gt_mem_nhds (hz.trans_lt zero_lt_one))] with r ho hz
    exact ho.small_bound hz
  have hh : 8000*z < |(g x).o.q| := by rarith [hz,abs_pos.mpr hq]
  have cq := ((cQ cg).comp (x := (x,z)) continuousAt_fst).abs
  refine continuousAt_const.congr_of_eventuallyEq (f := fun _ => 0) ?_
  filter_upwards [continuousAt_fst.eventually ho,
    (continuousAt_snd.const_mul 8000).eventually_lt cq hh] with r ho h
  by_contra hf
  exact (z_lower ho.zone (ho.gas.support _ hf).1 (shelf_band (ho.support hf))).not_gt h

lemma Ok.good (h : s.Ok) : s.o.Good := by
  refine ⟨h.gas,continuous_iff_continuousAt.mpr fun z => ?_⟩
  by_cases hz : z = 0
  · subst z
    exact continuousAt_const.congr_of_eventuallyEq
      (h.gap_zero.mono fun _ hf => s.o.den_zero hf)
  have cf : ContinuousAt s.o.f z :=
    (gas_cont (g := fun _ : ℝ => s) (x := 0) continuousAt_const (.of_forall fun _ => h) z).comp
      (f := fun z => (0,z)) (continuousAt_const.prodMk continuousAt_id)
  exact (continuousAt_const.mul (cf.pow 2)).div (continuousAt_id.pow 3) (pow_ne_zero 3 hz)

/-! ### High regularity -/

/-- Divided tail. -/
def tail (s : State) (n : ℕ) : Packet :=
  (s.o.q ^ depth n)⁻¹ • s.b

lemma Ok.tail_eq (h : s.Ok) (n : ℕ) : s.o.q ^ depth n • s.tail n = s.b := by
  by_cases hz : s.o.q = 0
  · rw [tail,h.zero hz,smul_zero,smul_zero]
  exact smul_inv_smul₀ (pow_ne_zero _ hz) _

lemma Ok.supp_tail (h : s.Ok) (n : ℕ) : Supported (s.tail n) :=
  h.b.supp.smul _

structure High (n : ℕ) (g : X → State) (x : X) : Prop where
  ev : ∀ᶠ y in 𝓝 x, (g y).Ok
  cd : ContDiffAt ℝ n g x
  a : Fiber n (fun y => (g y).a) x
  tail : Fiber n (fun y => (g y).tail n) x

namespace High

variable {g j : X → State} {x : X}

lemma ok (h : High n g x) : (g x).Ok := h.ev.self_of_nhds

lemma b (h : High n g x) : Fiber n (fun y => (g y).b) x :=
  (h.tail.smul ((cdQ h.cd).pow _)).congr (h.ev.mono fun _ hy => (hy.tail_eq n).symm)

lemma comp {y : Y} {f : Y → X} (h : High n g (f y)) (cf : ContDiffAt ℝ n f y) :
    High n (fun z => g (f z)) y :=
  ⟨cf.continuousAt.eventually h.ev,h.cd.comp _ cf,h.a.comp cf,h.tail.comp cf⟩

lemma congr (h : High n g x) (he : j =ᶠ[𝓝 x] g) : High n j x :=
  ⟨(he.and h.ev).mono fun _ h => h.1.symm ▸ h.2,h.cd.congr_of_eventuallyEq he,
    h.a.congr (ecomp he State.a), h.tail.congr (ecomp he fun s => s.tail n)⟩

lemma eventually (h : High n g x) : ∀ᶠ y in 𝓝 x, High n g y := by
  filter_upwards [eventually_eventually_nhds.mpr h.ev,h.cd.eventually (by simp),
    h.a.eventually (h.ev.mono fun _ h => h.a.supp),
    h.tail.eventually (h.ev.mono fun _ h => h.supp_tail n)]
    with y o c a t
  exact ⟨o,c,a,t⟩

lemma of_ne (hq : (g x).o.q ≠ 0)
    (ev : ∀ᶠ y in 𝓝 x, (g y).Ok)
    (cd : ContDiffAt ℝ n g x)
    (a : Fiber n (fun y => (g y).a) x)
    (b : Fiber n (fun y => (g y).b) x) :
    High n g x :=
  ⟨ev,cd,a,b.smul (((cdQ cd).pow (depth n)).inv (pow_ne_zero _ hq))⟩

private lemma pos (h : High n g x) (hz : 0 < z) :
    ContDiffAt ℝ n (gas g) (x,z) := by
  by_cases he : label g (x,z) ∈ shelf
  · have c : ContDiffAt ℝ n (label g) (x,z) := by
      have hn := abs_pos.mp (band_pos (shelf_band he))
      unfold label
      simp_rw [← Real.sqrt_sq_eq_abs]
      exact ((contDiffAt_energy ((cdQ h.cd).comp (x,z) (f := Prod.fst) contDiffAt_fst)
        contDiffAt_snd hz.ne').pow 2).sqrt (pow_ne_zero _ hn)
    let f (r : X × ℝ) := (r.1,label g r)
    have cf : ContDiffAt ℝ n f (x,z) := contDiffAt_fst.prodMk c
    rcases branch h.cd.continuousAt h.ok hz he with e|⟨_,e⟩
    · exact ((h.a _ (shelf_in he)).comp (x,z) (f := f) cf).congr_of_eventuallyEq e
    · exact ((h.b _ (shelf_in he)).comp (x,z) (f := f) cf).congr_of_eventuallyEq e
  · exact contDiffAt_const.congr_of_eventuallyEq (local_zero h.cd.continuousAt h.ev hz he)

/-- High joint regularity, including in radial variables. -/
lemma point (h : High n g x) : Point.High n (fun y => (g y).o) x := by
  refine ⟨h.ev.mono (fun _ h => h.gas),cdQ h.cd,cdK h.cd,cdR h.cd,cdL h.cd,?_⟩
  let f := tracePacket (fun y => (g y).tail n)
  refine (angular (g := gas g) (.of_forall fun y _ hz => (g y).f_zero hz) (fun _ => h.pos)
    (cdQ h.cd) (f := fun r => f r + f (r.1,-r.2)) (B := 2000) ?_ ?_ ?_).2
  · have hs (v : ℝ) (hv : 2000 < |v|) : v ∉ shelf := by
      intro h
      rw [abs_of_pos (band_pos (shelf_band h))] at hv
      exact hv.not_ge h.2
    filter_upwards [h.ev] with y hy
    intro v hv
    exact add_eq_zero_iff_eq_neg.mpr (by
      dsimp only [f,tracePacket]
      rw [(hy.supp_tail n).lift (hs _ hv),(hy.supp_tail n).lift (hs (-v) (by rwa [abs_neg])),
        neg_zero])
  · filter_upwards [h.tail.ev_all (h.ev.mono fun _ h => h.supp_tail n)] with y cy
    intro v
    exact (cy v).add ((cy (-v)).comp (f := fun r : X × ℝ => (r.1,-r.2)) (y,v)
      (contDiffAt_fst.prodMk contDiffAt_snd.neg))
  · filter_upwards [continuousAt_fst.eventually h.ev,
      continuousAt_snd.eventually (gt_mem_nhds zero_lt_one)] with r ho hz hp
    rw [gas,ho.small hp hz,mul_add,← ho.tail_eq n]
    rfl

end High

/-! ## Dynamics -/

/-- At a low-regularity horizon, joint differentiability of the transverse
packet still follows from the packet equation and energy differentiability
on the one slice. -/
private lemma diff_trace {a : ℝ → Packet} {v : Packet} {y e : ℝ}
    (ha : HasDerivAt a v y) (hd : DifferentiableAt ℝ (band.lift (a y)) e) :
    DifferentiableAt ℝ (tracePacket a) (y,e) := by
  let p := (y,e)
  let f (r : ℝ × ℝ) := band.lift (a r.1) r.2 - band.lift (a y) r.2
  let g := band.lift v
  have df : HasFDerivAt f (g e • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have ev : ∀ᶠ e' in 𝓝 e, ‖g e' - g e‖ ≤ c/2 :=
      ((band.continuous_lift v).continuousAt.sub continuousAt_const).norm.eventually
        (ge_mem_nhds (show ‖g e - g e‖ < _ by rw [sub_self,norm_zero]; exact half_pos hc))
    filter_upwards [(continuous_fst.tendsto p).eventually (ha.isLittleO.bound (half_pos hc)),
      (continuous_snd.tendsto p).eventually ev] with r h he
    have t₁ : ‖f r - (r.1-y)*g r.2‖ ≤ c/2 * ‖r.1-y‖ :=
      ((a r.1 - a y - (r.1-y) • v).norm_coe_le_norm (band.proj r.2)).trans h
    have t₂ := mul_le_mul_of_nonneg_right he (norm_nonneg (r.1-y))
    rw [← norm_mul] at t₂
    change ‖f r - f p - g e * (r.1-y)‖ ≤ _
    have le : ‖r.1-y‖ ≤ ‖r-p‖ := norm_fst_le (r-p)
    rw [show f r - f p - g e * (r.1-y) =
      (f r - (r.1-y)*g r.2) + (g r.2-g e)*(r.1-y) by rw [show f p = 0 by simp [f,p]]; rarith]
    exact (norm_add_le ..).trans ((add_le_add t₁ t₂).trans (by rarith [hc * le]))
  have eq : tracePacket a = fun r => f r + band.lift (a y) r.2 :=
    funext fun _ => (sub_add_cancel ..).symm
  rw [eq]
  exact df.differentiableAt.add (hd.comp (y,e) (f := Prod.snd) differentiableAt_snd)

private lemma diff_horizon {g : ℝ → State} {y : ℝ}
    (ho : ∀ᶠ t in 𝓝 y, (g t).Ok) (gc : ContinuousAt g y)
    (hq : (g y).o.q = 0) (dq : DifferentiableAt ℝ (fun t => (g t).o.q) y)
    (da : DifferentiableAt ℝ (fun t => (g t).a) y)
    (ea : ∀ e ∈ inside, DifferentiableAt ℝ (band.lift (g y).a) e)
    (hz : 0 < z) :
    DifferentiableAt ℝ (gas g) (y,z) := by
  by_cases he : label g (y,z) ∈ shelf
  · obtain hh := (branch gc ho.self_of_nhds hz he).resolve_right (fun h => h.1 hq)
    have dn := abs_pos.mp (band_pos (shelf_band he))
    have d₀ : DifferentiableAt ℝ (fun r => energy (g r.1).o.q r.2) (y,z) :=
      ((contDiffAt_energy (n := 1) (x := ((g y).o.q,z))
        contDiffAt_fst contDiffAt_snd hz.ne').differentiableAt one_ne_zero).comp
          (y,z) (f := fun r : ℝ × ℝ => ((g r.1).o.q,r.2))
          ((dq.comp (y,z) (f := Prod.fst) differentiableAt_fst).prodMk differentiableAt_snd)
    have d : DifferentiableAt ℝ (label g) (y,z) := by
      unfold label
      simp_rw [← Real.sqrt_sq_eq_abs]
      exact (d₀.pow 2).sqrt (pow_ne_zero _ dn)
    have dt := diff_trace da.hasDerivAt (ea _ (shelf_in he))
    exact (dt.comp (y,z) (f := fun r : ℝ × ℝ => (r.1,label g r)) (differentiableAt_fst.prodMk d))
      |>.congr_of_eventuallyEq hh
  · exact (differentiableAt_const _).congr_of_eventuallyEq (local_zero gc ho hz he)

end State

/-! ### The transverse multiplier -/

def mult (q e : ℝ) := (disc q e * plus q e)⁻¹
def μ (q : ℝ) : Packet := band.pull (mult q)

lemma mult_cd (hq : q ∈ zone) (he : e ∈ band.S) :
    ContDiffAt ℝ n (fun r : ℝ × ℝ => mult r.1 r.2) (q,e) := by
  have gap := gap hq he
  have hn := (mul_pos (disc_b hq he) (plus_b q he)).ne'
  exact ((contDiffAt_disc contDiffAt_fst contDiffAt_snd gap).mul
    (contDiffAt_plus contDiffAt_fst contDiffAt_snd gap)).inv hn

lemma μ_eval (hq : q ∈ zone) (e : band.S) : μ q e = mult q e := by
  have c : ContinuousOn (mult q) band.S := fun e he =>
    ((mult_cd (n := 0) hq he).continuousAt.comp
      (f := fun e => (q,e)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  exact band.pull_eval c e

lemma μ_cd (hq : q ∈ zone) : ContDiffAt ℝ n μ q :=
  band.pull_cd (g := fun r => mult r.1 r.2) (fun e => mult_cd hq e.property)

lemma μ_fiber (hq : q ∈ zone) : Fiber n μ q :=
  Fiber.of_eval (g := fun r => mult r.1 r.2)
    ((eventually_mem_set.mpr (zone_open.mem_nhds hq)).mono fun _ h => μ_eval h)
    (fun _ he => mult_cd hq (in_band he))

lemma μ_minus (hq : q ∈ zone) (hn : q ≠ 0) (e : band.S) :
    q⁻¹ - μ q e = (-disc q e * minus q e)⁻¹ := by
  rw [μ_eval hq,mult]
  have d := disc_b hq e.property
  have p := plus_b q e.property
  have m := minus_ne hn (band_pos e.property)
  field_simp
  have e₁ := plus_mul_minus (gap hq e.property).le
  have e₂ : plus q e - minus q e = 2 * disc q e := by unfold plus minus; rarith
  rarith [e₁ * disc q e,e₂ * q]

namespace State

variable {g : ℝ → State} {y : ℝ}

private structure Tangent (g : ℝ → State) (y : ℝ) (z : ℝ → ℝ) (m : ℝ) : Prop where
  pos : 0 < z y
  time : m * ((z y)^2/2 + (g y).o.q) = 1
  dz : HasDerivAt z (m * (-(g y).o.k * z y)) y

private lemma tangent_plus (ho : (g y).Ok)
    (dq : HasDerivAt (fun t => (g t).o.q) (-(g y).o.k) y)
    (e : band.S) :
    Tangent g y (fun t => plus (g t).o.q e) (μ (g y).o.q e) := by
  rw [μ_eval ho.zone,mult]
  have d := disc_b ho.zone e.property
  have p := plus_b (g y).o.q e.property
  have gap := gap ho.zone e.property
  refine ⟨p,?_,(deriv_plus dq (hasDerivAt_const _ (e:ℝ)) gap).congr_deriv ?_⟩
  · field_simp
    unfold plus
    rarith [disc_sq gap.le]
  · field_simp
    rarith

private lemma tangent_minus (ho : (g y).Ok)
    (dq : HasDerivAt (fun t => (g t).o.q) (-(g y).o.k) y)
    (hn : (g y).o.q ≠ 0) (e : band.S) :
    Tangent g y (fun t => |minus (g t).o.q e|) ((g y).o.q⁻¹ - μ (g y).o.q e) := by
  rw [μ_minus ho.zone hn]
  have d := disc_b ho.zone e.property
  have m := minus_ne hn (band_pos e.property)
  have gap := gap ho.zone e.property
  refine ⟨abs_pos.mpr m,?_,?_⟩
  · rw [sq_abs]
    field_simp
    unfold minus
    rarith [disc_sq gap.le]
  · let z t := minus (g t).o.q e
    have dz : HasDerivAt z ((-disc (g y).o.q e * z y)⁻¹ * (-(g y).o.k * z y)) y := by
      refine (deriv_minus dq (hasDerivAt_const _ (e:ℝ)) gap).congr_deriv ?_
      dsimp only [z]
      field_simp
      rarith
    change HasDerivAt (fun t => |z t|) (_ * (_ * |z y|)) y
    rcases (show z y ≠ 0 from m).lt_or_gt with hz|hz
    · rw [abs_of_neg hz,mul_neg,mul_neg]
      exact dz.neg.congr_of_eventuallyEq ((dz.continuousAt.eventually (gt_mem_nhds hz)).mono
        fun _ h => abs_of_neg h)
    · rw [abs_of_pos hz]
      exact dz.congr_of_eventuallyEq ((dz.continuousAt.eventually (lt_mem_nhds hz)).mono
        fun _ h => abs_of_pos h)

private def Trans (g : ℝ → State) (y z : ℝ) : Prop :=
  fderiv ℝ (gas g) (y,z) (z^2/2 + (g y).o.q, -(g y).o.k * z) = (g y).o.f z

private def Diff (g : ℝ → State) (y : ℝ) : Prop :=
  ∀ z, 0 < z → DifferentiableAt ℝ (gas g) (y,z)

private lemma tangent_iff {z : ℝ → ℝ} {m : ℝ} (h : Tangent g y z m)
    (hd : Diff g y) {f : ℝ → ℝ} (he : ∀ᶠ t in 𝓝 y, (g t).o.f (z t) = f t) :
    Trans g y (z y) ↔ HasDerivAt f (m * f y) y := by
  let d := ((z y)^2/2 + (g y).o.q, -(g y).o.k * z y)
  have e : (1,m * (-(g y).o.k * z y)) = m • d :=
    Prod.ext h.time.symm rfl
  have df := dir_pair (g := fun x => x) (hd _ h.pos) (hasDerivAt_id' y) h.dz
  rw [e,map_smul,smul_eq_mul] at df
  have df' := df.congr_of_eventuallyEq (f₁ := f) (he.mono fun _ h => h.symm)
  have hm : m ≠ 0 := left_ne_zero_of_mul_eq_one h.time
  rw [Trans, he.self_of_nhds]
  exact ⟨fun he => df'.congr_deriv (congrArg _ he), fun hd' =>
    mul_left_cancel₀ hm (df'.unique hd')⟩

def da (s : State) : Packet := μ s.o.q * s.a
def db (s : State) : Packet := s.o.q⁻¹ • s.b - μ s.o.q * s.b

private lemma plus_iff (ho : ∀ᶠ t in 𝓝 y, (g t).Ok) (hd : Diff g y)
    (dq : HasDerivAt (fun t => (g t).o.q) (-(g y).o.k) y) (e : band.S) :
    Trans g y (plus (g y).o.q e) ↔
      HasDerivAt (fun t => (g t).a e) ((g y).da e) y :=
  tangent_iff (z := fun t => plus (g t).o.q e) (tangent_plus ho.self_of_nhds dq e) hd
    (ho.mono fun _ h => h.plus_val e)

private lemma minus_iff (ho : ∀ᶠ t in 𝓝 y, (g t).Ok) (hd : Diff g y)
    (dq : HasDerivAt (fun t => (g t).o.q) (-(g y).o.k) y)
    (hn : (g y).o.q ≠ 0) (e : band.S) :
    Trans g y |minus (g y).o.q e| ↔
      HasDerivAt (fun t => (g t).b e) ((g y).db e) y := by
  simpa only [sub_mul] using! tangent_iff (z := fun t => |minus (g t).o.q e|)
    (f := fun t => (g t).b e)
    (tangent_minus ho.self_of_nhds dq hn e) hd (ho.mono fun _ h => h.minus_val e)

private lemma ray (ho : ∀ᶠ t in 𝓝 y, (g t).Ok) (hg : ContinuousAt g y) (hd : Diff g y)
    (dq : HasDerivAt (fun t => (g t).o.q) (-(g y).o.k) y)
    (ha : HasDerivAt (fun t => (g t).a) (g y).da y)
    (hb : (g y).o.q ≠ 0 → HasDerivAt (fun t => (g t).b) (g y).db y) :
    Point.Ray (fun t => (g t).o) y := by
  refine ⟨hd, fun z hz => ?_⟩
  change Trans g y z
  by_cases he : label g (y,z) ∈ shelf
  · let e : band.S := ⟨_,shelf_band he⟩
    rcases energy_classify (g y).o.q hz with h|h
    · rw [h]
      exact (plus_iff ho hd dq e).mpr (band.eval_deriv ha e)
    have hn : (g y).o.q ≠ 0 := by
      intro hn
      change z = |minus _ e| at h
      rw [hn,minus_zero (band_pos e.property).le,abs_zero] at h
      exact hz.ne' h
    rw [h]
    exact (minus_iff ho hd dq hn e).mpr (band.eval_deriv (hb hn) e)
  · have hh := local_zero hg ho hz he
    rw [Trans,hh.fderiv_eq,(hasFDerivAt_const (0:ℝ) _).fderiv]
    exact hh.self_of_nhds.symm

/-- Band dynamics at a point. At a low horizon we make no claim of a
derivative on the tail packet. -/
structure Run (g : ℝ → State) (y : ℝ) : Prop where
  ok : (g y).Ok
  cont : ContinuousAt g y
  point : Point.Run (fun t => (g t).o) y
  da : HasDerivAt (fun t => (g t).a) (g y).da y
  db : (g y).o.q ≠ 0 → HasDerivAt (fun t => (g t).b) (g y).db y

lemma Run.congr {j : ℝ → State} (h : Run g y) (he : j =ᶠ[𝓝 y] g) : Run j y := by
  refine ⟨he.self_of_nhds.symm ▸ h.ok,h.cont.congr_of_eventuallyEq he,
    h.point.congr (ecomp he _),?_,?_⟩
  · rw [he.self_of_nhds]
    exact h.da.congr_of_eventuallyEq (ecomp he a)
  · rw [he.self_of_nhds]
    exact fun hn => (h.db hn).congr_of_eventuallyEq (ecomp he b)

theorem High.run (hn : 2 ≤ n) (h : High n g y)
    (dq : HasDerivAt (fun t => (g t).o.q) (-(g y).o.k) y)
    (dk : HasDerivAt (fun t => (g t).o.k) (g y).o.dk y)
    (dr : HasDerivAt (fun t => (g t).o.r) (-(g y).o.l) y)
    (dl : HasDerivAt (fun t => (g t).o.l) (g y).o.dl y)
    (ha : HasDerivAt (fun t => (g t).a) (g y).da y)
    (hb : (g y).o.q ≠ 0 → HasDerivAt (fun t => (g t).b) (g y).db y) :
    Run g y := by
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have cg := h.cd.continuousAt
  have hd : Diff g y := fun _ hz => (h.pos hz).differentiableAt hn'
  exact ⟨h.ok,cg,h.point.run hn (ray h.ev cg hd dq ha hb) ⟨dq,dk,dr,dl.continuousAt,fun _ => dl⟩ dl,
    ha,hb⟩

-- Useful for casting the turn computation onto a band.

theorem High.run_of_point (hn : 2 ≤ n) (h : High n g y)
    (hp : Point.Run (fun t => (g t).o) y) :
    Run g y := by
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨h.ok,h.cd.continuousAt,hp,?_,fun hz => ?_⟩
  · have d := ((cdA h.cd).differentiableAt hn').hasDerivAt
    refine d.congr_deriv (ContinuousMap.ext fun e => (band.eval_deriv d e).unique ?_)
    exact (plus_iff h.ev hp.ray.diff hp.dq _).mp (hp.ray.trans _ (plus_b _ e.property))
  · have d := ((cdB h.cd).differentiableAt hn').hasDerivAt
    refine d.congr_deriv (ContinuousMap.ext fun e => (band.eval_deriv d e).unique ?_)
    exact (minus_iff h.ev hp.ray.diff hp.dq hz _).mp
      (hp.ray.trans _ (abs_pos.mpr (minus_ne hz (band_pos e.property))))

/-- Extension across a simple low horizon. The continuity hypotheses for
the moments will reduce to control on qD alone. -/
theorem run_punctured
    (ho : ∀ᶠ t in 𝓝 y, (g t).Ok) (cg : ContinuousAt g y)
    (hz : (g y).o.q = 0)
    (hn : ∀ᶠ t in 𝓝[≠] y, (g t).o.q ≠ 0)
    (h : ∀ᶠ t in 𝓝[≠] y, Run g t)
    (ea : ∀ e ∈ inside, DifferentiableAt ℝ (band.lift (g y).a) e)
    (hc : ContinuousAt (fun t => (g t).o.C) y)
    (hn' : ContinuousAt (fun t => (g t).o.N) y)
    (hw : ContinuousAt (fun t => (g t).o.W) y) :
    Run g y := by
  have o := ho.self_of_nhds
  have dq : HasDerivAt (fun t => (g t).o.q) (-(g y).o.k) y :=
    removable (cQ cg) (cK cg).neg (h.mono fun _ h => h.point.dq)
  have dk : ContinuousAt (fun t => (g t).o.dk) y :=
    (((((cL cg).const_mul 2).mul (((cQ cg).mul (cL cg)).const_sub 1)).const_mul 3).const_add
      (-2)).add (hc.const_mul 3)
  have dr : Point.Rates (fun t => (g t).o) y :=
    ⟨dq, removable (cK cg) dk (h.mono fun _ h => h.point.dk),
      removable (cR cg) (cL cg).neg (h.mono fun _ h => h.point.dr),cL cg,fun he => (he hz).elim⟩
  have ca : ContinuousAt (fun t => (g t).da) y :=
    ((μ_cd (n := 0) o.zone).continuousAt.comp (f := fun t => (g t).o.q) (cQ cg)).mul (cA cg)
  have da := removable (cA cg) ca (h.mono fun _ h => h.da)
  have hd : Diff g y := fun _ => diff_horizon ho cg hz dq.differentiableAt da.differentiableAt ea
  have hr := ray ho cg hd dq da (fun he => (he hz).elim)
  exact ⟨o,cg,Point.run_punctured o.good hr dr hn' hw (h.mono fun _ h => h.point) hn,
    da,fun he => (he hz).elim⟩

end State

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting
