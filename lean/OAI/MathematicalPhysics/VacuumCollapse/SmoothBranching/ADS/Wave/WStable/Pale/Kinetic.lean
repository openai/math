module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale.Seat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS2.WaveWStablePaleMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment

/-!
# Finite differences and kinetic entries

Here and in subsequent files we estimate entries of the sideband
Hessian. This file treats the kinetic part and log detuning via the
kinetic row expansion.

For context and comparison with ADS (stability of the primary).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow

/-!
## Pulling the winding through a small interval

The direct-block perturbation will be compared with a slowly varying
analytic model, even after two frequency differences. We set up some
tools for that: arcs with bounds on the unit open disc, their one- and
two-step stencils, and analytic variation of the oscillator scale.
-/

section
open ZoomCalc Pack WGeo Mem Fan
open WGeo.Pose (major minor logPlume beta f omega)
open WGeo.Prime (pose stem)
open scoped ComplexConjugate

/-! ### Bounds on arcs -/

section

variable [Zoom] {A : Type}

/-- Analytic with price bound on the whole open disc. -/
structure ArcBound [Arcs A] [Prices A] (p : ℝ) (F : K → A) : Prop where
  arc : Arc F
  price : ∀ t ∈ delta, Price p (F t)

variable [Arcs A] [Prices A]
variable {p q : ℝ} {F G : K → A} {t : K}

lemma ArcBound.congr (h : ArcBound p F) (e : ∀ t ∈ delta, F t = G t) : ArcBound p G :=
  ⟨h.arc.congr e, fun t ht => e t ht ▸ h.price t ht⟩

lemma ArcBound.center (h : ArcBound p F) : Price p (F 0) := h.price _ zero_mem_delta

lemma ArcBound.const {x : A} (hx : Price p x) : ArcBound p (fun _ => x) :=
  ⟨.const _, fun _ _ => hx⟩

variable [AddCommGroup A] [Module K A] [Cart A]

lemma ArcBound.add (h : ArcBound p F) (j : ArcBound p G) : ArcBound p fun t => F t + G t :=
  ⟨h.arc.add j.arc, fun t ht => (h.price t ht).add (j.price t ht)⟩

lemma ArcBound.sum {ι : Type} {f : ι → K → A} {s : Finset ι} (h : ∀ i ∈ s, ArcBound p (f i)) :
    ArcBound p fun t => ∑ i ∈ s, f i t :=
  ⟨.sum (fun i hi => (h i hi).arc), fun t ht => .sum (fun i hi => (h i hi).price t ht)⟩

lemma ArcBound.sub (h : ArcBound p F) (j : ArcBound p G) : ArcBound p fun t => F t - G t :=
  ⟨h.arc.sub j.arc, fun t ht => (h.price t ht).sub (j.price t ht)⟩

lemma ArcBound.smul {C : K → K} (h : ArcBound p C) (j : ArcBound q F) :
    ArcBound (p + q) fun t => C t • F t :=
  ⟨h.arc.smul j.arc, fun t ht => (h.price t ht).smul (j.price t ht)⟩

variable [ArcTheory]

lemma ArcBound.shift (h : ArcBound p F) : ArcBound p (shiftZ F) :=
  ⟨h.arc.shift, h.arc.price_shift h.price⟩

lemma ArcBound.dif (h : ArcBound p F) : Price p (difZ F 0 1) := by
  simpa only [shiftZ, slopeZ_zero] using h.shift.center

lemma ArcBound.gap (h : ArcBound p F) (ht : t ∈ delta) (hp : Price q t) :
    Price (p + q) (F t - F 0) := by
  rw [← smul_shiftZ, add_comm]
  exact hp.smul (h.shift.price t ht)

end

/-! ### Three-sample estimates -/

section

variable [Request] [Design] [Block]

/-- Step used in the stencils. A shift in rescaled angular frequency. -/
def step (k : K) := plank * k

@[simp] lemma step_neg (k : K) : step (-k) = -step k := mul_neg ..
@[simp] lemma step_zero : step 0 = 0 := mul_zero _

/-- The linear stencils we test: forward slope and centered second difference. -/
def rises (k : K) (F : K → KC) : KC := (step k)⁻¹ • (F k - F 0)
/-- Centered second difference divided by step squared. -/
def bends (k : K) (F : K → KC) : KC := (step k ^ 2)⁻¹ • ((F k - F 0) - (F 0 - F (-k)))

/-- Price bound through two differences. -/
structure Mild (p : ℝ) (k : K) (F : K → KC) : Prop where
  center : Price p (F 0)
  first : Price p (rises k F)
  second : Price p (bends k F)

variable {p q : ℝ} {k : K} {F G : K → KC}

lemma Mild.congr (h : Mild p k F) (e₀ : F 0 = G 0) (e₁ : F k = G k)
    (e₂ : F (-k) = G (-k)) : Mild p k G := by
  constructor
  · rw [← e₀]; exact h.center
  · rw [rises, ← e₁, ← e₀]; exact h.first
  rw [bends, ← e₁, ← e₀, ← e₂]; exact h.second

lemma Mild.mono (h : Mild p k F) (e : q ≤ p) : Mild q k F :=
  ⟨h.center.mono e, h.first.mono e, h.second.mono e⟩

lemma rises_sub (k : K) (F G : K → KC) :
    rises k (fun t => F t - G t) = rises k F - rises k G := by
  unfold rises
  rw [← smul_sub]
  congr 1
  dsimp only
  abel

lemma bends_sub (k : K) (F G : K → KC) :
    bends k (fun t => F t - G t) = bends k F - bends k G := by
  unfold bends
  rw [← smul_sub]
  congr 1
  dsimp only
  abel

lemma Mild.sub (h : Mild p k F) (j : Mild p k G) : Mild p k (fun t => F t - G t) :=
  ⟨h.center.sub j.center, rises_sub .. ▸ h.first.sub j.first,
    bends_sub .. ▸ h.second.sub j.second⟩

lemma Mild.zero : Mild p k (fun _ => 0) := by
  constructor <;> simp [rises, bends]

lemma Mild.add (h : Mild p k F) (j : Mild p k G) : Mild p k (fun t => F t + G t) := by
  simpa only [zero_sub, sub_neg_eq_add] using h.sub (.sub .zero j)

lemma Mild.sum {ι : Type} {f : ι → K → KC} {s : Finset ι}
    (h : ∀ i ∈ s, Mild p k (f i)) : Mild p k (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (.zero : Mild p k _)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

lemma Mild.scale {c : K} (hc : Price q c) (h : Mild p k F) :
    Mild (q + p) k (fun t => c • F t) := by
  refine ⟨hc.smul h.center, ?_, ?_⟩
  · rw [rises, ← smul_sub, smul_comm]
    exact hc.smul h.first
  rw [bends]
  simp only [← smul_sub]
  rw [smul_comm]
  exact hc.smul h.second

lemma Mild.small (h : Mild p 1 F) (e : 0.9 ≤ p) : SmallDiff F := by
  have m := h.mono e
  refine ⟨m.center, ?_, ?_⟩
  · simpa only [rises, step, mul_one] using m.first
  simpa only [bends, step, mul_one] using m.second

lemma mild_of_second {x : K} (h : Sideband.Second p (-(step k)) G x) :
    Mild p k (fun t => G (x + step t)) := by
  constructor
  · simpa only [step_zero, add_zero] using h.center
  · simpa only [Sideband.slope, rises, step_zero, add_zero, inv_neg, neg_smul, ← smul_neg,
      neg_sub, sub_neg_eq_add] using h.first
  have b := h.second
  simp only [Sideband.slope, neg_add_cancel_right, ← smul_sub, smul_smul, ← sq, inv_pow,
    neg_sq, sub_neg_eq_add] at b
  simp only [bends, step_neg, step_zero, add_zero]
  rw [← neg_sub (G x), ← neg_sub (G (x + -step k)), neg_sub_neg]
  exact b

lemma rises_arcBound (F : K → KC) (ht : step k ≠ 0) :
    rises k (fun t => F (step t)) = shiftZ F (step k) := by
  rw [rises, step_zero, ← smul_shiftZ, inv_smul_smul₀ ht]

lemma bends_arcBound (F : K → KC) (ht : step k ≠ 0) :
    bends k (fun t => F (step t)) =
      shiftZ (shiftZ F) (step k) + shiftZ (shiftZ F) (- step k) := by
  simp only [bends, step_zero, step_neg]
  rw [← neg_sub (F (-step k)), sub_neg_eq_add, ← smul_shiftZ, ← smul_shiftZ,
    neg_smul, ← sub_eq_add_neg, ← smul_sub,
    ← sub_sub_sub_cancel_right _ _ (shiftZ F 0), ← smul_shiftZ, ← smul_shiftZ, neg_smul,
    sub_neg_eq_add, ← smul_add, smul_smul (step k), ← sq, inv_smul_smul₀ (pow_ne_zero _ ht)]

variable [ArcTheory]

lemma ArcBound.mild (h : ArcBound p F) (ht : step k ≠ 0) (hd : step k ∈ delta) :
    Mild p k fun t => F (step t) := by
  constructor
  · rw [step_zero]; exact h.center
  · rw [rises_arcBound _ ht]; exact h.shift.price _ hd
  rw [bends_arcBound _ ht]
  exact (h.shift.shift.price _ hd).add (h.shift.shift.price _ (mem_delta.mp hd).neg)

lemma ArcBound.rise (h : ArcBound p F) (ht : step k ≠ 0) (hd : step k ∈ delta)
    (hp : Price q (step k)) :
    Price (p + q) (rises k (fun t => F (step t)) - difZ F 0 1) := by
  rw [rises_arcBound _ ht]
  simpa only [shiftZ, slopeZ_zero] using h.shift.gap hd hp

lemma ArcBound.bend (h : ArcBound p F) (ht : step k ≠ 0) (hd : step k ∈ delta)
    (hp : Price q (step k)) :
    Price (p + q) (bends k (fun t => F (step t)) - (2 : K) • coeffZ F 2) := by
  rw [bends_arcBound _ ht, ← h.arc.coeffZ_shift 1, ← h.shift.arc.coeffZ_shift 0, coeffZ_zero,
    two_smul, add_sub_add_comm]
  exact (h.shift.shift.gap hd hp).add (h.shift.shift.gap (mem_delta.mp hd).neg hp.neg)

end

section
variable [Zoom]

lemma coeff_two_at (P : K → K) (x : K) :
    2 * coeffZ (fun t => P (x + t)) 2 = difZ (fun t => difZ P t 1) x 1 := by
  have e (f : K → K) (t : K) : difZ (fun t => f (x + t)) t 1 = difZ f (x + t) 1 := by
    refine difZ_congr_line (Filter.Eventually.of_forall fun s => ?_)
    rw [add_assoc]
  rw [coeffZ, iterZ_succ, smul_eq_mul, ← mul_assoc]
  norm_num [Nat.factorial, iterZ_succ, e]
  simpa only [add_zero] using e (fun t => difZ P t 1) 0

end

/-! ### Width arcs -/

section
variable [Zoom]

/-- Analytic, positive, of unit order in haze on the unit disc. -/
structure WideArc (F : K → K) : Prop where
  arc : Arc F
  pos (t : K) : t ∈ delta → 0 < F t
  size (t : K) : t ∈ delta → F t ≐ₖ[haze] 1

variable {F G : K → K} {c : K}

lemma WideArc.cost (h : WideArc F) (t : K) (ht : t ∈ delta) : ExactPrice 0 (F t) := by
  kgrow [h.size t ht]

lemma WideArc.arcBound (h : WideArc F) : ArcBound 0 F :=
  ⟨h.arc, fun t ht => (h.cost t ht).price⟩

lemma WideArc.const (hp : 0 < c) (hs : c ≐ₖ[haze] 1) : WideArc (fun _ => c) :=
  ⟨.const _, fun _ _ => hp, fun _ _ => hs⟩

lemma WideArc.mul (h : WideArc F) (j : WideArc G) : WideArc (fun t => F t * G t) :=
  ⟨h.arc.mul j.arc, fun t ht => mul_pos (h.pos t ht) (j.pos t ht),
    fun t ht => by kgrow [h.size t ht, j.size t ht]⟩

lemma WideArc.sqrt [ElemTheory] (h : WideArc F) : WideArc (fun t => K.sqrt (F t)) :=
  ⟨h.arc.sqrt (h.cost 0 zero_mem_delta).low
      (fun t ht => (h.arcBound.price t ht).sub h.arcBound.center),
    fun t ht => K.sqrt_pos.mpr (h.pos t ht),
    fun t ht => by kgrow [h.pos t ht, h.size t ht]⟩

variable [ArcTheory]

lemma WideArc.inv (h : WideArc F) : WideArc (fun t => (F t)⁻¹) :=
  ⟨h.arc.inv h.arcBound.price (h.cost 0 zero_mem_delta).low,
    fun t ht => inv_pos.mpr (h.pos t ht), fun t ht => by kgrow [h.size t ht]⟩

lemma WideArc.div (h : WideArc F) (j : WideArc G) : WideArc (fun t => F t / G t) := by
  simpa only [div_eq_mul_inv] using h.mul j.inv

lemma WideArc.walk (h : WideArc F) (t : K) (ht : t ∈ delta) :
    High 0 (F t / F 0 - 1) := by
  have d := h.arc.high_sub h.arcBound.price ht zero_mem_delta
  rw [← div_self (ne_of_gt (h.pos 0 zero_mem_delta)), ← sub_div]
  zprice [d, h.cost 0 zero_mem_delta]

end

section

variable [Zoom]

structure ProfileArc (u : K → Profile) : Prop extends ArcBound 0 u where
  band : ∀ t ∈ delta, Band 0 (u t)

variable {u : K → Profile}

lemma ProfileArc.fit (h : ProfileArc u) (t : K) (ht : t ∈ delta) : Sideband.Fit (u t) :=
  ⟨h.band t ht, h.price t ht⟩

lemma ProfileArc.const {v : Profile} (hv : Sideband.Fit v) : ProfileArc (fun _ => v) where
  arc := .const _
  price _ _ := hv.price
  band _ _ := hv.band

lemma ProfileArc.eval (h : ProfileArc u) (y : Y) : ArcBound 0 (fun t => u t y) :=
  ⟨h.arc.apply y, fun t ht => h.price t ht y⟩

lemma ProfileArc.dil [ArcTheory] [QuadTheory] {s : K → K} (hs : WideArc s) (h : ProfileArc u) :
    ProfileArc (fun t => qDil (s t) (u t)) where
  arc := arc_qDil hs.arc h.arc h.band (by simp) (by simpa using hs.walk)
  price t ht := by simpa using price_qDil (h.price t ht) (hs.cost t ht).low
  band t ht := by simpa using phaseBand_qDil (h.band t ht) (hs.cost t ht)

lemma ProfileArc.dir [ArcTheory] [IntegrationTheory] [GenericTheory] {v : Y}
    (h : ProfileArc u) (hv : Price 0 v) : ProfileArc (fun t y => difZ (u t) y v) where
  arc y := arc_of_hasDifZ (fun t ht => ((h.band t ht).holAt y).hasDifZ v)
    (Filter.Eventually.of_forall fun _ => h.arc.apply _)
  price t ht y := by simpa using (h.band t ht).price_difZ (h.price t ht) hv y
  band t ht := (h.band t ht).difZ _

end

section
variable [Request] [Design] [Book] [Block]

/-- Profile temporal frequency as angular frequency changes. -/
def freq (i : Side) (t : K) : K := (g i 0 + t) / beta i

lemma freq_step (i : Side) (k : K) : freq i (step k) = g i k / beta i := by
  rw [freq, step, ← from_center]

lemma freq_linear (i : Side) (t : K) : freq i t = f i + t / beta i := by
  rw [freq, add_div, center_eq, mul_div_cancel_right₀ _ (beta_ne i)]

lemma freq_zero (i : Side) : freq i 0 = f i := by rw [freq_linear, zero_div, add_zero]

def diam (i : Side) (t : K) := K.sqrt (|beta i| * freq i t)

def width (i : Side) (t : K) := |beta i| / diam i t

def scaled (i : Side) (u : Profile) (t : K) := qDil (diam i t)⁻¹ u

variable [Loom] [Prime]

lemma scaled_step (i : Side) (u : Profile) (k : K) : scaled i u (step k) = unscale i k u := by
  rw [scaled, diam, freq_step]
  rfl

variable [Blue]

lemma beta_wideArc (i : Side) : WideArc (fun _ => |beta i|) :=
  .const (abs_pos.mpr (beta_ne i)) (by kgrow [Blue.beta_size i])

lemma freq_wideArc (i : Side) : WideArc (freq i) where
  arc := by
    simp_rw [show freq i = _ from funext (freq_linear i), div_eq_mul_inv]
    exact .add (.const _) (.mul .id (.const _))
  pos t ht := by
    rw [freq_linear]
    kgrow [Blue.beta_size i, Blue.f_size i, Blue.f_pos i, mem_delta.mp ht]
  size t ht := by
    rw [freq_linear]
    kgrow [Blue.beta_size i, Blue.f_size i, mem_delta.mp ht]

variable [ElemTheory]

lemma diam_wideArc (i : Side) : WideArc (diam i) :=
  ((beta_wideArc i).mul (freq_wideArc i)).sqrt

variable [ArcTheory]

lemma width_wideArc (i : Side) : WideArc (width i) := (beta_wideArc i).div (diam_wideArc i)

lemma profileArc_scaled [QuadTheory] (i : Side) {u : Profile} (hu : Sideband.Fit u) :
    ProfileArc (scaled i u) :=
  (ProfileArc.const hu).dil (diam_wideArc i).inv

end

/-! ### Angular integrals -/

section
variable [Zoom] [IntegrationTheory] [GenericTheory] {p : ℝ}

lemma arcBound_circle {F : K → K → KC} (hr : ∀ ψ, ArcBound p (fun t => F t ψ))
    (hl : ∀ t ∈ delta, Lifts (F t)) : ArcBound p (fun t => integralZ circleZ (F t)) where
  arc := arc_integralZ_finite (fun ψ _ => (hr ψ).arc) (fun t ht => (hl t ht).restrict _)
  price t ht := price_circleZ ((hl t ht).restrict _) (fun ψ _ => (hr ψ).price t ht)

/-- Pair a profile arc with an arc with price bound in the unit region. -/
lemma ProfileArc.pair {u : K → Profile} (h : ProfileArc u) {v : K → K → Profile}
    (ha : Arc v)
    (hl : ∀ t ∈ delta, Lifts (Function.uncurry (v t)))
    (hp : ∀ t ∈ delta, ∀ ψ y, Price 0 y → Price p (v t ψ y)) :
    ArcBound p (fun t => ∫ᶻ ψ, kip2 (u t) (v t ψ) ∂circleZ) := by
  unfold kip2
  have nz t ψ y (hy : kip (u t y) (v t ψ y) ≠ 0) : u t y ≠ 0 := by
    intro e; simp [e] at hy
  have sup t (ht : t ∈ delta) ψ y (hy : kip (u t y) (v t ψ y) ≠ 0) : Price 0 y := by
    simpa using (h.band t ht).support y (nz t ψ y hy)
  apply arcBound_circle
  · intro ψ
    have l t (ht : t ∈ delta) : Lifts (fun y => kip (u t y) (v t ψ y)) :=
      (h.band t ht).lifts.kip ((LiftsOn.pair (.const ψ) .id).post (hl t ht))
    constructor

    · apply arc_integralZ
      · exact fun y _ => (h.arc.apply y).bilinear ((ha.apply ψ).apply y) kipLinear
      · exact fun t ht => integrableZ_volumeZ.mpr ⟨l t ht, 0, sup t ht ψ⟩
    · intro t ht
      have P y : Price p (kip (u t y) (v t ψ y)) := by
        by_cases he : kip (u t y) (v t ψ y) = 0
        · rw [he]; exact .zero
        simpa only [zero_add] using (h.price t ht y).kip (hp t ht ψ y (sup t ht ψ _ he))
      simpa using price_volumeZ (l t ht) P (sup t ht ψ)
  · intro t ht
    apply LiftsOn.integralZ
    · exact ((LiftsOn.snd .id).post (h.band t ht).lifts).kip ((hl t ht).restrict _)
    · obtain ⟨s, hs, hi⟩ := hasCompactSupportZ_iff_bound.mpr ⟨_, (h.band t ht).support⟩
      exact ⟨_, hs, Set.subset_univ _, fun ψ _ y _ hy => hi.2 _ trivial (nz t ψ y hy)⟩

end

/-! ### Analytic kinetic kernel

Suppressing the actual radiation, this is the kernel one obtains by
unpacking a same-carrier kinetic pairing. Both profiles can vary in
this lemma; in application they vary only by the oscillator dilation.
-/

section

variable [Request] [Design] [Book] [Block] [Loom] [Prime]

/-- Sky multiplier. The argument order is sheared longitude, then profile position. -/
def skyEval (i : Side) (U : KS2 → K) : K → Profile :=
  fun ψ y => U ((Fan.line i).sky plume ψ y)

/-- Leading angular factor: harmonic (of the transfer from bra to ket)
times the multiplier at the equator. -/
def harmonicCoeff (c : K → KC) (k : K) : KC :=
  ∫ᶻ ψ, KC.phase (k * ψ) * c ψ ∂circleZ

def dLong (u : Profile) (y : Y) : KC := difZ u y (arr2 1 0)

/-- The scaled kinetic operator applied to a fixed profile on the transverse
plane. Here we also include the angular phase needed in pairing with a bra. -/
def kinAct (i : Side) (V : K → Profile) (k a : K) (v : Profile) : K → Profile :=
  fun ψ y => KC.phase (k * ψ) * V ψ y *
    (a • v y + (plume / |beta i|) • ((-KC.I) * dLong v y))

/-- One-helicity model, bra first. -/
def kinKernel (i : Side) (V : K → Profile) (k a : K) (u v : Profile) : KC :=
  ∫ᶻ ψ, kip2 u (kinAct i V k a v ψ) ∂circleZ

/-- The multiplier is approximately constant in the transverse plane;
the estimate on `gap` is only used on the effective support. -/
structure FlatRim (p : ℝ) (V : K → Profile) (c : K → KC) : Prop where
  order : p ≤ 1 - a₀
  lifts : Lifts (Function.uncurry V)
  price : Price 0 V
  coeff : Lifts c
  gap : ∀ ψ y, Price 0 y → Price p (V ψ y - c ψ)

variable [Blue] [IntegrationTheory] [GenericTheory] [ArcTheory]
variable {V : K → Profile} {c : K → KC} {p : ℝ} {u v : K → Profile} {F : K → K}

lemma FlatRim.arcBound (m : FlatRim p V c) (hu : ProfileArc u) (hv : ProfileArc v)
    (hF : ArcBound 0 F)
    (i : Side) (k : K) :
    ArcBound p (fun t => kinKernel i V k (F t) (u t) (v t) -
      harmonicCoeff c k * (F t • kip2 (u t) (v t))) := by
  have hn : ProfileArc (fun t => dLong (v t)) := hv.dir (by
    intro j; fin_cases j
    · exact Price.one
    · exact Price.zero)
  let E : K → K → Profile := fun t ψ =>
    kinAct i V k (F t) (v t) ψ - (KC.phase (k * ψ) * c ψ) • F t • v t
  refine (hu.pair (v := E) ?_ ?_ ?_).congr ?_
  · intro ψ y
    exact Arc.sub (.mul (.const _) (.add (.smul hF.arc (hv.arc.apply y))
      (.smul (.const _) (.mul (.const _) (hn.arc.apply y)))))
      (.mul (.const _) (.smul hF.arc (hv.arc.apply y)))

  · intro t ht
    have P : Lifts (fun z : K × Y => KC.phase (k * z.1)) :=
      .phase (.mul (.const _) (.fst .id))
    have T : Lifts (fun z : K × Y => F t • v t z.2) :=
      .smul (.const _) ((LiftsOn.snd .id).post (hv.band t ht).lifts)
    exact LiftsOn.sub ((P.mul m.lifts).mul (T.add (.smul (.const _) (.mul (.const _)
      ((LiftsOn.snd .id).post (hn.band t ht).lifts)))))
      ((P.mul ((LiftsOn.fst .id).post m.coeff)).mul T)
  · intro t ht ψ y hy
    simp only [E, kinAct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_add, add_sub_right_comm, ← sub_mul, ← mul_sub]
    have pw : Price p (plume / |beta i|) := by
      refine Price.mono ?_ m.order
      kgrow [plume_price, Blue.beta_size i]
    zprice [m.gap ψ y hy, m.price ψ y, hF.price t ht, hv.price t ht y, hn.price t ht y, pw,
      Price.phase (k * ψ)]
  · intro t _
    simp only [E, kip2_sub_right, kip2_smul_right, kip2_real_right, integralZ_sub,
      kinKernel, integralZ_mul_const_c, harmonicCoeff]

end

section

variable [Request] [Design] [Block]

lemma sign_mul (b c : Bool) (j) : sign b j * sign c j = sign (b == c) j := by
  cases b <;> cases c <;> simp [sign, shade]
  split <;> simp

lemma sign_cost (b : Bool) (j) : Price 0 (sign b j) := by
  unfold sign
  split
  · exact .one
  kgrow [shade_size b]

lemma pol_sign (b j u) : pol b j u = sign b j • pol true j u := by
  rcases bit j with rfl|rfl
  · simp [sign, pol_zero]
  · rw [pol_one, pol_one, show shade true = 1 from rfl, one_smul, smul_comm]
    rfl

lemma pol_ip [IntegrationTheory] [LinChangeTheory] {u v : Profile}
    (hu : Band 0 u) (hv : Band 0 v) (j) :
    kip2 (pol true j u) (pol true j v) = (2 : K)⁻¹ • kip2 u v := by
  rcases bit j with rfl|rfl
  · rw [pol_zero, pol_zero, kip2_real_left, kip2_real_right, smul_smul, root_sq]
  rw [pol_one, pol_one, show shade true = 1 from rfl, one_smul, one_smul, kip2_real_left,
    kip2_real_right, smul_smul, root_sq, reflect_ip hu.softZ hv.softZ]

variable [Book]

/-- Model for the polarized pairing, including both helicities. The
parity argument is true for matching parities. -/
def kinBeam (i : Side) (V : K → Profile) (k : K) (b : Bool) (u v : Profile) (s t : K) : KC :=
  ∑ j, sign b j • kinKernel i V k (freq i t)
    (scaled i (pol true j u) s) (scaled i (pol true j v) t)

variable {V : K → Profile} {c : K → KC} {p : ℝ} {u v : Profile}

-- Also use the estimate with no subtraction.

omit [Book] in
lemma FlatRim.whole (m : FlatRim p V c) : FlatRim 0 V 0 :=
  ⟨expense.le, m.lifts, m.price, .const _, fun ψ y _ => by simpa using m.price ψ y⟩

variable [Loom] [Prime] [Blue] [IntegrationTheory] [GenericTheory] [ArcTheory]

lemma FlatRim.kinKernel (m : FlatRim p V c) {u v : K → Profile} {F : K → K}
    (hu : ProfileArc u) (hv : ProfileArc v) (hF : ArcBound 0 F) (i : Side) (k : K) :
    ArcBound 0 (fun t => kinKernel i V k (F t) (u t) (v t)) := by
  refine (m.whole.arcBound hu hv hF i k).congr (fun t _ => ?_)
  simp [harmonicCoeff]

variable [QuadTheory] [ElemTheory]

lemma FlatRim.rows (m : FlatRim p V c) (hu : Sideband.Fit u) (hv : Sideband.Fit v)
    (i : Side) (k : K) (b : Bool) :
    ArcBound 0 (kinBeam i V k b u v 0) ∧ ArcBound 0 (fun t => kinBeam i V k b u v t 0) := by
  have a j := profileArc_scaled i (pol_fit hu true j)
  have d j := profileArc_scaled i (pol_fit hv true j)
  constructor <;> refine ArcBound.sum
    (fun j _ => zero_add (0 : ℝ) ▸ (ArcBound.const (sign_cost b j)).smul ?_)
  · exact m.kinKernel (.const ((a j).fit _ zero_mem_delta)) (d j) (freq_wideArc i).arcBound i k
  · exact m.kinKernel (a j) (.const ((d j).fit _ zero_mem_delta))
      (.const ((freq_wideArc i).arcBound.center)) i k

variable [LinChangeTheory]

lemma FlatRim.diag (m : FlatRim p V c) (hu : Sideband.Fit u) (hv : Sideband.Fit v)
    (i : Side) (k : K) (b : Bool) :
    ArcBound p (fun t => kinBeam i V k b u v t t -
      harmonicCoeff c k * (freq i t • (if b then kip2 u v else 0))) := by
  have entry (j : Fin 2) :=
    (ArcBound.const (sign_cost b j)).smul
      (m.arcBound (profileArc_scaled i (pol_fit hu true j))
        (profileArc_scaled i (pol_fit hv true j)) (freq_wideArc i).arcBound i k)
  have h := ArcBound.sum (s := Finset.univ) fun j _ => entry j
  rw [zero_add] at h
  apply h.congr
  intro t ht
  simp only [smul_sub, Finset.sum_sub_distrib, kinBeam]
  congr 1
  have kip (j : Fin 2) :
      kip2 (scaled i (pol true j u) t) (scaled i (pol true j v) t) =
      (2 : K)⁻¹ • kip2 u v := by
    rw [scaled, scaled,
      kip2_qDil (pol_band hu.band true j).softZ (pol_band hv.band true j).softZ
        (diam_wideArc i |>.inv.cost t ht |>.ne_zero), pol_ip hu.band hv.band]
  simp_rw [kip, Fin.sum_univ_two]
  rw [show sign b 0 = 1 from rfl, one_smul]
  cases b
  · rw [show sign false 1 = -1 from rfl, neg_one_smul, add_neg_cancel]
    simp
  rw [sign_true, one_smul, ← mul_add, ← smul_add, ← add_smul,
    show (2 : K)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul, ite_eq_left rfl]

end

end

/-!
## Kinetic entries and moments

We pass to the packet representation of the kinetic term **exactly**,
even between two nearby longitude modes. The kinetic kernel estimates
then control two frequency differences in the direct (same-slot,
same-mode) kinetic entry. We also need certain momentum rows on the
modes 0, ±1, for keeping track of log detuning; there we need sufficiently
strong cancellation in the *difference* of the two phase entries. Both
estimates come from the same kernel.
-/

open ZoomCalc Pack WGeo Mem Fan
open WGeo.Pose (major minor logPlume beta f omega)
open WGeo.Prime (pose stem)
open scoped ComplexConjugate

/-! ### The kinetic kernel identity -/

lemma primitive_const [Zoom] [IntegrationTheory] (c x : K) :
    primitive (fun _ => c) x = x * c := by
  have zero : ∫ᶻ t : K, t - K.pi ∂circleZ = 0 := by
    rw [circleZ_eq_boxZ, integralZ_eq_sub (f := fun t => t * (t * 2⁻¹ - K.pi))
      (.mul .id (.sub (.mul .id (.const _)) (.const _))) (.sub .id (.const _))]
    · rw [smul_eq_mul]; ring
    intro t _
    have d : HasDifZ (fun w => w) t 1 1 := .id
    convert d.mul ((d.mul (.const 2⁻¹)).sub (.const K.pi)) using 1
    ring
  simp only [primitive, saw, circleZ_const, smul_eq_mul, integralZ_mul_const, zero, zero_mul,
    zero_add]

section
variable [Request] [Design] [Book] [Block] [Loom] [Prime]
variable (i : Side)

omit [Loom] [Prime] in
lemma chirp_eq (l k : K) : g i k = g i l + plank * (k - l) := by
  unfold g Fan.freq; ring

lemma retune [IntegrationTheory] (k l) (j a ψ) :
    (Fan.line i).unpackOne plume j (fun _ => g i l) a ψ =
      conj (KC.phase ((l - k) * ψ)) • (Fan.line i).unpackOne plume j (fun _ => g i k) a ψ := by
  rw [show (fun _ : K => g i l) =
        (fun _ => g i k) + fun _ => plank * (l - k) from funext fun _ => chirp_eq ..,
    Line.unpackOne_stamp_add, stamp, primitive_const, mul_comm plank, ← mul_assoc, plank,
    mul_div_cancel_right₀ _ (pow_ne_zero _ plume_pos.ne'), mul_comm ψ]

lemma energy_mul [ArcTheory] {v : Profile} (hv : Band 0 v) (k ψ z : K) (y : Y) :
    plank • (Fan.line i).energy plume (fun _ => g i k) (fun _ => z • v) ψ y =
      z • (freq i (step k) • v y + (plume / |beta i|) • ((-KC.I) * dLong v y)) := by
  have d w : difZ (z • v) y w = z • difZ v y w :=
    (((hv.holAt y).hasDifZ w).const_smul z).difZ
  rw [Line.energy, axle, d, difZ_const, mul_zero, add_zero, Pi.smul_apply, smul_add, smul_add,
    mul_smul_comm z]
  rw [dLong, freq_step, show (Fan.line i).β = beta i from rfl, plank]
  simp only [smul_smul]
  have := plume_pos.ne'
  congr 2 <;> field_simp

variable [Rotor] [Through] [FanTheory]
variable {k l : K} {u v : Profile} {U : KS2 → K}

/-- Both stamps work on the row of `l`. -/
lemma tuned_row (hk : GoodK k) (hl : GoodK l) (h : Price 0 (l - k)) :
    Tuned (row i l) (1 - a₀) (1 - a₀) (1 - a₀) plume (Fan.line i) (fun _ => g i k) := by
  have a := tuned_low i hk
  have b := tuned_low i hl
  have e : g i k / plume ^ 2 = g i l / plume ^ 2 - (l - k) := by
    rw [chirp_eq i k l, add_div, plank, mul_div_cancel_left₀ _ (pow_ne_zero _ plume_pos.ne'),
      add_sub_cancel_right]
  refine { b with ribbon := a.ribbon, wind := a.wind, lip := a.lip, closeF := ?_, closeG := ?_ }
  all_goals intro ψ; rw [e, sub_right_comm]
  · exact (b.closeF _).sub (h.mono (neg_nonpos.mpr expense.le))
  exact (b.closeG _).sub (h.mono (neg_nonpos.mpr expense.le))

variable [Blue] [QuadTheory] [Kinematics]

lemma wavelet_tube (hk : GoodK k) (hl : GoodK l) (h : Price 0 (l - k))
    (b) (hu : Band 0 u) : Tube (1 - a₀) (row i l) (wavelet i k b u) := by
  rw [split_ray i hk b hu]
  exact TunedPair.render_tube (g := fun _ _ => g i k) (u := fun j _ => unscale i k (pol b j u))
    (fun _ => tuned_row i hk hl h) (fun _ => cut_sheet i hk (pol_band hu _ _))

variable [IntegrationTheory] [ArcTheory] [MomentTheory]

theorem kinetic_kernel (hk : GoodK k) (hl : GoodK l) (h : Price 0 (l - k))
    (b b') (hu : Band 0 u) (hv : Band 0 v) (hU : RegularZ (1 - a₀) U Set.univ) :
    kip2 (wavelet i k b u) (mADens (fun n => U n) (wavelet i l b' v)) =
      kinBeam i (skyEval i U) (l - k) (b == b') u v (step k) (step l) := by
  have a := wavelet_tube i hk hl h b hu
  have c := wavelet_tube i hl hl (by simp) b' hv
  have t := tuned_low i hl
  have pair : TunedPair _ _ _ _ _ _ (fun _ _ => g i l) := fun _ => t
  have d := dens_laws.act_tube t.row hU.ofK c
  rw [← pair.render_recover a, ← pair.render_recover d, pair.render_kip2, Finset.smul_sum]
  rotate_left
  · exact fun j => t.unpackOne_web j a
  · exact fun j => t.unpackOne_web j d
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Line.recover, kinKernel, scaled_step, ← integralZ_smul]
  congr 1
  funext ψ
  rw [t.dens _ _ c, recovered i hl b' hv, retune i k l, recovered i hk b hu, pol_sign b,
    pol_sign b', LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, kip2_smul_left,
    kip2_real_left, starRingEnd_self_apply]

  have bv : Band 0 (unscale i l (pol true j v)) := env_band i hl (pol_band hv _ _)
  rw [mul_smul_comm, smul_comm, ← sign_mul, mul_smul]
  congr 1
  rw [← kip2_smul_right, ← kip2_real_right, ← kip2_real_right]
  congr 1
  funext y
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_smul_comm, ← plank, energy_mul i bv, mul_smul_comm]
  rfl

lemma kinetic_diag (hk : GoodK k) (b) (hu : Band 0 u) (hv : Band 0 v)
    (hU : RegularZ (1 - a₀) U Set.univ) :
    kip2 (wavelet i k b u) (mADens (fun n => U n) (wavelet i k b v)) =
      kinBeam i (skyEval i U) 0 true u v (step k) (step k) := by
  simpa only [sub_self, BEq.rfl] using kinetic_kernel i hk hk (by simp) b b hu hv hU

end

/-! ### Regular multipliers -/

section

variable [Zoom]

lemma rotate_one (x : KS2) : KS2.rotate 1 x = x :=
  (Reads.ks2_rotate .one (.rep x)).eq (.rep x) (.of_forall (S2.rotate_one ..))

lemma orbit (ψ : K) :
    KS2.rotate (KS3.az ψ) (KS2.longitude 0 0) = KS2.longitude ψ 0 := by
  apply Subtype.ext
  change Matrix.mulVec (KS3.rotate (KS3.az ψ)) _ = _
  rw [KS3.az_mulVec, KS2.longitude_val _ _ (by simp), KS2.longitude_val _ _ (by simp)]
  simp

lemma lifts_longitude : Lifts (fun z : K × K => KS2.longitude z.1 z.2) :=
  ⟨fun p => S2.longitude p.1 p.2, fun _ _ _ h => h.fst.longitude h.snd⟩

def rim (U : KS2 → K) (ψ : K) : KC := U (KS2.longitude ψ 0)

end

section

variable [Request] [Design] [Block]

lemma harmonicCoeff_axial {U : KS2 → K} (h : KS2.Axial U) :
    harmonicCoeff (rim U) 0 = U (KS2.longitude 0 0) := by
  have e ψ : rim U ψ = U (KS2.longitude 0 0) := by rw [rim, ← orbit, h]
  simp [harmonicCoeff, e, circleZ_const]

/-- The multipliers here are the bare potential, the constant 1,
and the spatial momentum weights. -/
structure Gentle (U : KS2 → K) : Prop where
  reg : RegularZ (1 - a₀) U Set.univ
  cost : Price 0 U
  diff {x y : KS2} : Price (1 - a₀) (x.val - y.val) → Price (1 - a₀) (U x - U y)

lemma gentle_one : Gentle 1 := ⟨.const 1, fun _ => .one, fun _ => by simp⟩

lemma gentle_dir [KGeom] (j : Fin 3) : Gentle (fun n => n.val j) :=
  ⟨(RegularZ.ksph_val (f := fun n : KS2 => n) ⟨.id, fun _ _ => .id⟩).apply j,
    fun x => (exactPrice_ksph_val x).price j, fun h => h j⟩

variable [Book] [Loom] [Prime]

lemma sky (i ψ y) :
    (Fan.line i).sky plume ψ y =
      KS2.longitude (ψ - (Fan.line i).σ * plume * y 0) (plume * y 1) :=
  rotate_one _

lemma lifts_sky (i) : Lifts (Function.uncurry ((Fan.line i).sky plume)) := by
  unfold Function.uncurry
  simp only [sky]
  have h : Lifts (fun z : K × Y => (z.1 - (Fan.line i).σ * plume * z.2 0, plume * z.2 1)) :=
    LiftsOn.pair (.sub (.fst .id) (.mul (.const _) ((LiftsOn.snd .id).apply _)))
      (.mul (.const _) ((LiftsOn.snd .id).apply _))
  exact h.post lifts_longitude

lemma sky_diff [Blue] (i ψ) {y} (hy : Price 0 y) :
    Price (1 - a₀) (((Fan.line i).sky plume ψ y).val - (KS2.longitude ψ 0).val) := by
  have z : Price (1 - a₀) (plume * y 1) := by zprice [plume_price, hy 1]
  have s : Price 0 (Fan.line i).σ := by
    change Price 0 (beta i / |beta i|)
    kgrow [Blue.beta_size i]
  rw [sky]
  refine KS2.price_longitude_sub (z.high expense) .zero ?_ (by rwa [sub_zero])
  rw [sub_right_comm, sub_self]
  zprice [s, plume_price, hy 0]

lemma Gentle.flatRim [Blue] {U} (h : Gentle U) (i) :
    FlatRim (1 - a₀) (skyEval i U) (rim U) := by
  have l : Lifts U := by simpa using h.reg.lifts
  have r : Lifts (fun z : K => (z, (0 : K))) := .pair .id (.const _)
  refine ⟨le_rfl, ((lifts_sky i).post l).ofK, fun ψ y => (h.cost _).ofK,
    ((r.post lifts_longitude).post l).ofK, ?_⟩
  intro ψ y hy
  rw [skyEval, rim, ← KC.ofK_sub]
  exact (h.diff (sky_diff i ψ hy)).ofK

variable [Through]

lemma pot_zero : Fan.pot 0 = stem.pot := by funext n; simp [Fan.pot]

variable [PrimeLaws]

lemma pot_reg : RegularZ (1 - a₀) (Fan.pot 0) Set.univ := pot_zero ▸ PrimeLaws.pot.reg

lemma pot_axial : KS2.Axial (Fan.pot 0) := pot_zero ▸ PrimeLaws.axial_pot

lemma gentle_pot [KGeom] [KSphCalc] [IntegrationTheory] [ArcTheory] :
    Gentle (Fan.pot 0) := by
  rw [pot_zero]
  refine ⟨PrimeLaws.pot.reg, PrimeLaws.pot_price, fun h => ?_⟩
  simpa only [zero_add] using
    KS2.price_sub_of_grad PrimeLaws.pot.reg.smoothZ PrimeLaws.pot_grad expense h

end

/-! ### Direct diagonal -/

section
variable [Request] [Design] [Block]
variable {k : K} {p : ℝ} {F G : K → KC}

lemma step_nd (h : k ≠ 0) : step k ≠ 0 := mul_ne_zero plank_pos.ne' h
lemma step_mem (hk : GoodK k) : step k ∈ delta := step_tiny hk

lemma ArcBound.mild_good [ArcTheory] (h : ArcBound p F) (hk : GoodK k) :
    Mild p k fun t => F (step t) := by
  by_cases e : k = 0
  · subst k
    constructor
    · rw [step_zero]; exact h.center
    · simp [rises]
    · simp [bends]
  exact h.mild (step_nd e) (step_mem hk)

lemma Mild.cong (h : Mild p k F) (hk : GoodK k) (e : ∀ t, GoodK t → F t = G t) :
    Mild p k G :=
  h.congr (e _ .zero) (e _ hk) (e _ hk.neg)

omit [Block] in
lemma expense_high : 0.9 ≤ 1 - a₀ := by kgrow []

end

section
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor] [Through]
variable [Blue] [FanTheory] [QuadTheory] [Kinematics] [MomentTheory] [LinChangeTheory]
variable [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]

lemma kinetic_error {U} (hU : Gentle U) (ha : KS2.Axial U) {k} (hk : GoodK k)
    (i b) {u v} (hu : Sideband.Fit u) (hv : Sideband.Fit v) :
    Mild (1 - a₀) k (fun t =>
      kip2 (wavelet i t b u) (mADens (fun n => U n) (wavelet i t b v)) -
        (U (KS2.longitude 0 0) * (g i t / beta i)) • kip2 u v) := by
  refine (((hU.flatRim i).diag hu hv i 0 true).mild_good hk).cong hk (fun t ht => ?_)
  rw [kinetic_diag i ht b hu.band hv.band hU.reg, harmonicCoeff_axial ha, freq_step, ite_eq_left rfl,
    ← KC.smul_def, smul_smul]

lemma sample_pot [PrimeLaws] [KGeom] [KSphCalc] (i) {u v} (hu : Sideband.Fit u)
    (hv : Sideband.Fit v) :
    SmallDiff (potError 1 i u v) ∧ SmallDiff (potError (Fan.pot 0) i u v) :=
  ⟨(kinetic_error gentle_one (fun _ _ => rfl) .one i true hu hv).small expense_high,
   (kinetic_error gentle_pot pot_axial .one i true hu hv).small expense_high⟩

end

/-! ### Hermitian pairing -/

section
variable [Zoom]

lemma flip_ksmul (a : K) (z : KC) : conj (a • z) = a • conj z := by
  simp [KC.smul_def]

variable [MomentTheory] {r : ℝ} {U : KS2 → K} {x y : Rad}

lemma adj (h : RegularZ r U Set.univ) (hx : RadNice x) (hy : RadNice y) :
    kip2 x (mADens (fun n => U n) y) = kip2 (mADens (fun n => U n) x) y := by
  have e : star (fun n => (U n : KC)) = fun n => (U n : KC) := funext fun _ => KC.conj_ofK _
  rw [dens_laws.adj h.ofK.smoothZ hy hx, e]

lemma dens_scale (h : RegularZ r U Set.univ) (hx : RadNice x) (c : K) :
    mADens (fun n => U n) (c • x) = c • mADens (fun n => U n) x := by
  rw [← IsScalarTower.algebraMap_smul KC, (dens_laws.act_lin h.ofK.smoothZ).smul hx,
    IsScalarTower.algebraMap_smul]

end

section

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor] [Through]
variable [Blue] [FanTheory] [QuadTheory] [Kinematics] [TubeTheory]

lemma wavelet_nice (i) {k} (hk : GoodK k) (b) {u} (hu : Band 0 u) : RadNice (wavelet i k b u) :=
  ⟨_, (wavelet_tube i hk hk (by simp) b hu).rad (tuned_low i hk).row⟩

lemma pack_nice (i) {k} (hk : GoodK k) (j) {u} (hu : Band 0 u) : RadNice (pack i k j u) :=
  ⟨_, ((tuned_low i hk).packOne_tube j (cut_sheet i hk hu)).rad (tuned_low i hk).row⟩

end

/-! ### Momentum rows

The logarithmic term contributes a signed sum of rank-one forms.
We isolate the moment rows (already scaled here). The estimates are:
* price-zero on price-zero vectors in the narrow sector;
* **one** extra profile-scale gain in the odd-parity sector, or on
  transverse excitations;
* **two** profile-scale gains on phase columns.

Here one profile scale is `plume`, valuation `1-a₀`.
-/

section

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor]

def fluxRaw (k : K) (b : Bool) (u : pins.V) (U : KS2 → KC) : KC :=
  ∑ i, (kip2 (mADens U (X i)) (emit k b u i) +
        kip2 (echo k b u i) (mADens U (X i)))

/-- Moment of a pins vector. Log detuning of Hessian entries factors through these, at
momentum multipliers. -/
def flux (k : K) (b : Bool) (u : pins.V) (U : KS2 → K) : KC :=
  plume • fluxRaw k b u (fun n => U n)

lemma rank_def (k b v i U) :
    rank k b v i U = fluxRaw k b v U • mADens U (X i) := rfl

variable [Through] [FanTheory]

lemma drift_flip (k b v U) :
    conj (fluxRaw (-k) b (sharp v) U) = fluxRaw k b v U := by
  simp only [fluxRaw, map_sum, map_add, kip2_conj_symm, emit_sharp, echo_sharp, neg_neg]
  exact Finset.sum_congr rfl fun _ _ => add_comm ..

def rankTerm (k : K) (b : Bool) (u v : pins.V) (U : KS2 → K) (i : Side) : KC :=
  kip2 (emit k b u i) (rank k b v i fun n => U n) +
    conj (kip2 (echo k b u i) (rank (-k) b (sharp v) i fun n => U n))

lemma flux_pair (k b u v U) : plank • ∑ i, rankTerm k b u v U i =
    flux k b v U * conj (flux k b u U) := by
  simp only [rankTerm, rank_def, kip2_smul_right, map_mul, drift_flip, ← mul_add, ← Finset.mul_sum]
  rw [flux, flux, flip_ksmul, smul_mul_assoc, mul_smul_comm, smul_smul, plank, sq]
  simp only [fluxRaw, map_sum, map_add, kip2_conj_symm]

theorem detune (L : K) {k} (hk : GoodK k) (b) (u v : pins.V) :
    u.ip (H L k b v) - u.ip (H 0 k b v) =
      L • (flux k b v 1 * conj (flux k b u 1) - ∑ j : Fin 3,
        flux k b v (fun n => n.val j) * conj (flux k b u (fun n => n.val j))) := by
  simp only [← flux_pair]
  rw [ip_H hk, ip_H hk, ← Finset.smul_sum, Finset.sum_comm (s := Finset.univ (α := Fin 3)),
    ← smul_sub, ← mul_smul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [FanTheory.send_detune L hk, FanTheory.send_detune L hk.neg]
  simp only [kip2_add_right, kip2_real_right, map_add, flip_ksmul]
  rw [add_add_add_comm, add_sub_cancel_left, ← smul_add]
  congr 1
  simp only [rankTerm, Pi.one_apply, KC.ofK_one, kip2_sub_right, kip2_sum_right, map_sub, map_sum,
    sub_add_sub_comm, ← Finset.sum_add_distrib]
  rfl

end

section

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor]

/-- Price on all moments. -/
def Weight (p : ℝ) (k : K) (b : Bool) (v : pins.V) : Prop :=
  ∀ ⦃U⦄, Gentle U → Price p (flux k b v U)

variable {p q : ℝ} {k : K} {b : Bool} {u v : pins.V}

lemma Weight.mono (h : Weight p k b u) (e : q ≤ p) : Weight q k b u :=
  fun _ hU => (h hU).mono e

variable [Through] [FanTheory]

lemma Weight.add (h : Weight p k b u) (hk : GoodK k) (g : Weight p k b v) :
    Weight p k b (u + v) := by
  intro U hU
  have e : fluxRaw k b (u + v) = fluxRaw k b u + fluxRaw k b v := by
    funext Z
    simp only [fluxRaw, FanTheory.emit_add hk, echo_add hk, Pi.add_apply, kip2_add_left,
      kip2_add_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => add_add_add_comm ..
  rw [flux, e, Pi.add_apply, smul_add]
  exact (h hU).add (g hU)

lemma Weight.scale (h : Weight p k b u) (hk : GoodK k) {c : K} (hc : Price q c) :
    Weight (q + p) k b (c • u) := by
  intro U hU
  simp only [flux, fluxRaw, emit_ksmul hk, echo_ksmul hk, Pi.smul_apply,
    kip2_real_left, kip2_real_right, ← smul_add, ← Finset.smul_sum]
  rw [smul_comm]
  exact hc.smul (h hU)

lemma Weight.entry [KGeom] (h : Weight p k b u) {L} (hk : GoodK k) (hL : Price 0 L)
    (g : Weight q k b v) : Price (p + q) (u.ip (H L k b v) - u.ip (H 0 k b v)) := by
  have r {U} (hU : Gentle U) : Price (p + q) (flux k b v U * conj (flux k b u U)) := by
    zprice [h hU, g hU]
  rw [detune L hk]
  simpa using hL.smul ((r gentle_one).sub (Price.sum (s := Finset.univ)
    (fun j _ => r (gentle_dir j))))

end

/-! ### Computing the rows -/

section

variable [Request] [Design] [Book] [Block] [Loom] [Prime]

/-- One of the two summands in the `i`-th entry of the flux. -/
def fluxSlot (i : Side) (k : K) (b : Bool) (u : Profile) (U : KS2 → K) (top : Bool) : KC :=
  if top then kip2 (mADens (fun n => U n) (X i)) (wavelet i k b u)
  else kip2 (wavelet i (-k) b u) (mADens (fun n => U n) (X i))

lemma fluxSlot_scale (i k b u U t) (a : K) :
    fluxSlot i k b (a • u) U t = a • fluxSlot i k b u U t := by
  unfold fluxSlot
  split
  · rw [LinearMap.map_smul_of_tower, kip2_real_right]
  rw [LinearMap.map_smul_of_tower, kip2_real_left]

lemma fluxSlot_zero (i k b U t) : fluxSlot i k b 0 U t = 0 := by simp [fluxSlot]

variable [Rotor] {k : K} {b : Bool}
variable {u : pins.V} {x y : Side → Profile}

lemma Cast.flux_eq (h : Cast k b u x y) (U) :
    flux k b u U = ∑ i, (fluxSlot i k b (x i) U true + fluxSlot i k b (y i) U false) := by
  simp only [flux, fluxRaw, fluxSlot, ↓reduceIte, Bool.false_eq_true, wavelet_eq, kip2_real_left,
    kip2_real_right, ← smul_add, ← Finset.smul_sum, h.emit, h.echo]

end

section

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor] [Through]
variable [Blue] [FanTheory] [QuadTheory] [Kinematics] [MomentTheory] [TubeTheory]
variable [IntegrationTheory] [ArcTheory]
variable {k : K} {u : Profile} {U : KS2 → K}

theorem fluxSlot_eq (hk : GoodK k) (pk : Price 0 k) (i b) (hu : Band 0 u)
    (hU : Gentle U) :
    fluxSlot i k b u U true =
      vol i • kinBeam i (skyEval i U) k b (seed i) u 0 (step k) ∧
    fluxSlot i k b u U false =
      vol i • kinBeam i (skyEval i U) k b u (seed i) (step (-k)) 0 := by
  have n := wavelet_nice i .zero true (seed_band i)
  rw [fluxSlot, fluxSlot, packet_X, LinearMap.map_smul_of_tower, dens_scale hU.reg n]
  constructor
  · rw [ite_eq_left rfl, kip2_real_left, ← adj hU.reg n (wavelet_nice i hk b hu),
      kinetic_kernel i .zero hk (by simpa using pk) _ _ (seed_band i) hu hU.reg]
    simp
  rw [ite_eq_right (by decide), kip2_real_right,
    kinetic_kernel i hk.neg .zero (by simpa using pk) _ _ hu (seed_band i) hU.reg]
  simp

variable [ElemTheory] [KIPTheory] [GenericTheory]

lemma fluxSlot_difference (hk : GoodK k) (pk : Price 0 k) (i b) (hU : Gentle U) :
    Price (2 * (1 - a₀)) (fluxSlot i k b (seed i) U true - fluxSlot i k b (seed i) U false) := by
  obtain ⟨a, d⟩ := fluxSlot_eq hk pk i b (seed_band i) hU
  obtain ⟨r, s⟩ := (hU.flatRim i).rows (seed_fit i) (seed_fit i) i k b
  have hp : Price (2 * (1 - a₀)) (step k) := by unfold step; zprice [pk, plank_price]
  have hp' : Price (2 * (1 - a₀)) (step (-k)) := by rw [step_neg]; exact hp.neg
  have pr := (vol_price i).price.smul ((r.gap (step_mem hk) hp).sub (s.gap (step_mem hk.neg) hp'))
  rw [a, d, ← smul_sub]
  simpa only [sub_sub_sub_cancel_right, zero_add] using pr

variable [LinChangeTheory]

lemma fluxSlot_cost (hk : GoodK k) (pk : Price 0 k) (i b t)
    (hu : Sideband.Fit u) (hU : Gentle U) {p} (hp : p ≤ 1 - a₀)
    (he : p ≤ 0 ∨ b = false ∨ kip2 (seed i) u = 0) :
    Price p (fluxSlot i k b u U t) := by
  have lift {l} (hl : GoodK l) (pl : Price 0 l) {F : K → KC} (r : ArcBound 0 F)
      (c : ¬ p ≤ 0 → Price (1 - a₀) (F 0)) : Price p (vol i • F (step l)) := by
    have px : Price p (F (step l)) := by
      by_cases h : p ≤ 0
      · exact (r.price _ (step_mem hl)).mono h
      have ps : Price (1 - a₀) (step l) := by unfold step; kgrow [pl, plank_price]
      have g := r.gap (step_mem hl) ps
      rw [zero_add] at g
      simpa using (g.add (c h)).mono hp
    simpa using (vol_price i).price.smul px
  obtain ⟨a, d⟩ := fluxSlot_eq hk pk i b hu.band hU
  have m := hU.flatRim i
  cases t
  · rw [d]
    apply lift hk.neg pk.neg (m.rows hu (seed_fit i) i k b).2
    intro h
    have e : (if b then kip2 u (seed i) else 0) = 0 := by
      rcases he.resolve_left h with rfl|e
      · rfl
      rw [← kip2_conj_symm, e]
      simp
    simpa only [e, smul_zero, mul_zero, sub_zero] using (m.diag hu (seed_fit i) i k b).center
  rw [a]
  apply lift hk pk (m.rows (seed_fit i) hu i k b).1
  intro h
  have e : (if b then kip2 (seed i) u else 0) = 0 := by
    rcases he.resolve_left h with rfl|e <;> simp [*]
  simpa only [e, smul_zero, mul_zero, sub_zero] using (m.diag (seed_fit i) hu i k b).center

end

lemma root_cost [Zoom] : Price 0 root := by unfold root; kgrow []

section

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor] [Through]
variable [Blue] [FanTheory] [QuadTheory]
variable [IntegrationTheory] [GenericTheory] [KIPTheory]
variable {k : K} {v : pins.V}

omit [GenericTheory] in
lemma seedSlot_fit (i j) : Sideband.Fit (seedSlot i j) := by
  by_cases e : j = i
  · simpa only [seedSlot, e, Pi.single_eq_same] using scale_fit (seed_fit i) root_cost
  exact ⟨seedSlot_band i j, by simp [seedSlot, e]⟩

lemma R_cost (hk : GoodK k) (b i) : Price 0 (R k b i) :=
  (cast_R hk b i).price hk (seedSlot_fit i) (seedSlot_fit i)

lemma Dipole.info (h : Dipole k v) (hk : GoodK k) : Thin v ∧ Price 0 v := by
  obtain ⟨x, y, rfl, g⟩ := h
  have c := cast_lift hk false (fun i => (g i).1.band) (fun i => (g i).2.1.band)
  exact ⟨c.thin hk, c.price hk (fun i => (g i).1) (fun i => (g i).2.1)⟩

end

section
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor] [Through]
variable [Blue] [FanTheory] [QuadTheory] [Kinematics] [MomentTheory] [LinChangeTheory]
variable [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]
variable [TubeTheory] [KIPTheory]

variable {k : K} (hk : GoodK k) (pk : Price 0 k)
variable {b : Bool} {v : pins.V}
include hk pk

omit [LinChangeTheory] in
theorem weight_P (i : Side) : Weight (2 * (1 - a₀)) k b (P k b i) := by
  intro U hU
  rw [(cast_P hk b i).flux_eq U]
  apply Price.sum
  intro j _
  by_cases e : j = i
  · subst j
    rw [Pi.neg_apply, seedSlot, Pi.single_eq_same, ← neg_smul,
      fluxSlot_scale, fluxSlot_scale, neg_smul,
      ← sub_eq_add_neg, ← smul_sub]
    simpa using root_cost.smul (fluxSlot_difference hk pk i b hU)
  simp [seedSlot, e, fluxSlot_zero]

theorem weight_thin (hv : Thin v) (pv : Price 0 v) : Weight 0 k b v := by
  intro U hU
  obtain ⟨_, _, c⟩ := cast hk b hv
  rw [c.flux_eq U]
  apply Price.sum
  intro i _
  obtain ⟨f, g⟩ := c.fit hk pv i
  exact (fluxSlot_cost hk pk _ _ _ f hU expense.le (.inl le_rfl)).add
    (fluxSlot_cost hk pk _ _ _ g hU expense.le (.inl le_rfl))

theorem weight_trans (hv : Thin v) (pv : Price 0 v) (h : b = false ∨ Trans k b v) :
    Weight (1 - a₀) k b v := by
  intro U hU
  obtain ⟨_, _, c⟩ := cast hk b hv
  rw [c.flux_eq U]
  apply Price.sum
  intro i _
  obtain ⟨f, g⟩ := c.fit hk pv i
  exact (fluxSlot_cost hk pk _ _ _ f hU le_rfl (.inr (h.imp_right fun t => (c.null hk t i).1))).add
    (fluxSlot_cost hk pk _ _ _ g hU le_rfl (.inr (h.imp_right fun t => (c.null hk t i).2)))

theorem weight_spin (i) : Weight (1 - a₀) k false (R k false i) :=
  weight_trans hk pk ((cast_R hk false i).thin hk) (R_cost hk false i) (.inl rfl)

omit hk pk in
theorem weight_aim (i s) : Weight (1 - a₀) 1 true (aim i s) := by
  have a := weight_thin (b := true) .one .one ((cast_R .one true i).thin .one) (R_cost .one true i)
  have b := weight_P (b := true) .one .one i
  have pa : Price 0 (shade s) := by kgrow [shade_size s]
  have pb : Price (-2 * (1 - a₀)) (2 * g i 0 / plank) := by kgrow [center_size i, plank_price]
  have c : Price (1 - a₀) (plume / (2 * K.sqrt (f i))) := by
    kgrow [plume_price, Blue.f_size i, Blue.f_pos i]
  have a := a.scale .one pa
  have b := b.scale .one pb
  rw [zero_add] at a
  rw [neg_mul, neg_add_cancel] at b
  simpa only [aim, add_zero] using (a.add .one b).scale .one c

end

/-! ### Applying detuning -/

section

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor] [Through]

def AimPrice (L : K) : Prop :=
  ∀ i s,
    (∀ j t, Price 0 (plank⁻¹ • (aim i s).ip (H L 1 true (aim j t)))) ∧
    ∀ x : pins.V, Thin x → Trans 1 true x → Price 0 x →
      Price 0 (plume⁻¹ • (aim i s).ip (H L 1 true x))

end

lemma lift_price [Zoom] {x y : KC} {p q} (h : Price p y) (d : Price q (x - y)) (e : p ≤ q) :
    Price p x := by
  simpa using (d.mono e).add h

section

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor] [Through]
variable [Blue] [FanTheory] [QuadTheory] [Kinematics] [MomentTheory] [LinChangeTheory]
variable [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]
variable [TubeTheory] [KIPTheory] [KGeom]

theorem AimPrice.detune {L} (hL : Price 0 L) (a : AimPrice 0) : AimPrice L := by
  intro i s
  obtain ⟨f, g⟩ := a i s
  constructor
  · intro j t
    have d := (weight_aim i s).entry .one hL (weight_aim j t)
    apply lift_price (q := 0) (f j t) _ le_rfl
    rw [← smul_sub]
    zprice [plank_price, d]
  intro x hx tx px
  have d := (weight_aim i s).entry .one hL (weight_thin .one .one hx px)
  apply lift_price (q := 0) (g x hx tx px) _ le_rfl
  rw [← smul_sub]
  zprice [plume_price, d]

theorem Spin.detune {L k} (hL : Price 0 L) (hk : GoodK k) (pk : Price 0 k)
    (s : Spin 0 k) : Spin L k := by
  have a i := weight_spin hk pk i
  have c i := weight_P (b := false) hk pk i
  constructor
  · exact fun i j => lift_price (s.rr i j) ((a i).entry hk hL (a j)) (by kgrow [])
  · exact fun i j => lift_price (s.pp i j) ((c i).entry hk hL (c j)) (by kgrow [])
  · obtain ⟨w, h, g⟩ := s.rp
    refine ⟨w, h, fun i j => lift_price (q := (1 - a₀) + 2 * (1 - a₀)) (g i j) ?_ ?_⟩
    · rw [sub_sub_sub_cancel_right]
      exact (a i).entry hk hL (c j)
    · kgrow []
  · intro i x hx tx px
    obtain ⟨p, q⟩ := s.cross i x hx tx px
    have r := weight_thin (b := false) hk pk hx px
    exact ⟨lift_price p ((a i).entry hk hL r) (by kgrow []),
      lift_price q ((c i).entry hk hL r) (by kgrow [])⟩
  · intro i x d
    obtain ⟨hx, px⟩ := d.info hk
    obtain ⟨e, f, p, q⟩ := s.dipole i x d
    have r := weight_trans hk pk hx px (.inl rfl)
    exact ⟨e, f, lift_price p ((a i).entry hk hL r) (by kgrow []),
      lift_price q ((c i).entry hk hL r) (by kgrow [])⟩

theorem trans_detune {L k} (hL : Price 0 L) (hk : GoodK k) (b)
    {x : pins.V} (hx : Thin x) (tx : Trans k b x) (px : Price 0 x) :
    Price (2 * (1 - a₀)) (x.ip (H L k b x) - x.ip (H 0 k b x)) := by
  by_cases h : 1 < |k|
  · rw [FanTheory.H_detune L hk h, sub_self]
    exact .zero
  have pk : Price 0 k := by kgrow [not_lt.mp h]
  have a := weight_trans hk pk hx px (.inr tx)
  rw [two_mul]
  exact a.entry hk hL a

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale
