module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory

/-!
# Averaging and one-dimensional homotopy

Used three times in the geodesic normalizations (`Ray`): for the
fast axial translation in the separated layer (J only), for the
elliptic linear flow in the pilot construction, then for the true
actions of that pilot. Common feature: a torus motion with constant
velocity per orbit. Instead of inverting Fourier modes one by one,
use a finite-time primitive. The remaining error is not just small:
in this field, convolution along a line segment with a bump function
**kills** all harmonics whose phase increment doesn't have price 0.
This permits a coarse spectral bookkeeping: arbitrary harmonics may
survive inside a specified band around resonance; those outside are
removed altogether. The approach also costs no analytic width, e.g.
even close to a vanishing divisor.

Formulas `Kernel.avg` and `prim`, for a function along an orbit
in time units chosen by the caller:

* `avg f = ∫ -φ'(t) f(t)` averaging operator, not necessarily positive;
* `prim f = ∫ φ(t) f(t)` kills constants;
* `slope`: differentiating the latter along the orbit gives
  `avg f - f 0`.

`φ` smooth, 1 near 0, 0 near 1, integral zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

namespace Kernel

def wing (u : K) := u * (1 - u.smoothTransition)

def φ (u : K) := difZ wing u 1

def ψ (u : K) := -difZ φ u 1

def prim (f : K → K) : K := ∫ᶻ u, φ u * f u ∂unitZ

def avg (f : K → K) : K := ∫ᶻ u, ψ u * f u ∂unitZ

theorem prim_congr {f g : K → K} (h : Set.EqOn f g unitZ.set) :
    prim f = prim g :=
  integralZ_congr fun _ hu => congrArg (_ * ·) (h hu)

theorem prim_add (f g : K → K) :
    prim (fun u => f u + g u) = prim f + prim g := by
  simp only [prim, mul_add, integralZ_add]

theorem prim_const_mul (a : K) (f : K → K) :
    prim (fun u => a * f u) = a * prim f := by
  simp only [prim, mul_left_comm (φ _) a, integralZ_const_mul]

theorem avg_congr {f g : K → K} (h : Set.EqOn f g unitZ.set) :
    avg f = avg g :=
  integralZ_congr fun _ hu => congrArg (_ * ·) (h hu)

theorem avg_add (f g : K → K) :
    avg (fun u => f u + g u) = avg f + avg g := by
  simp only [avg, mul_add, integralZ_add]

theorem avg_const_mul (a : K) (f : K → K) :
    avg (fun u => a * f u) = a * avg f := by
  simp only [avg, mul_left_comm (ψ _) a, integralZ_const_mul]

theorem unit_price {u : K} (hu : u ∈ unitZ.set) : Price 0 u := by
  rw [unitZ_set_k] at hu
  exact Price.one.of_le hu.1 hu.2

private theorem lifts_wing : Lifts wing :=
  .mul .id (.sub (.const _) LiftsOn.id.smoothTransition)

private theorem φ_left {u} (hu : High 0 u) : φ u = 1 := by
  refine (HasDifZ.id.congr (g := wing) (x := u) ?_).difZ
  refine ⟨0, fun v hv => ?_⟩
  have h : High 0 v := by simpa using (mem_disc.mp hv).add hu
  change v = wing v
  simp only [wing, K.smoothTransition.zero_of_small h, sub_zero, mul_one]

private theorem φ_right {u} (hu : High 0 (u - 1)) : φ u = 0 := by
  refine ((HasDifZ.const 0).congr (g := wing) (x := u) ?_).difZ
  refine ⟨0, fun v hv => ?_⟩
  have h : High 0 (1 - v) := by simpa using ((mem_disc.mp hv).add hu).neg
  change 0 = wing v
  simp only [wing, K.smoothTransition.one_of_small h, sub_self, mul_zero]

private theorem ψ_left {u} (hu : High 0 u) : ψ u = 0 := by
  apply neg_eq_zero.mpr
  refine ((HasDifZ.const 1).congr (g := φ) (x := u) ?_).difZ
  exact ⟨0, fun _ hv => (φ_left (by simpa using (mem_disc.mp hv).add hu)).symm⟩

private theorem ψ_right {u} (hu : High 0 (u - 1)) : ψ u = 0 := by
  apply neg_eq_zero.mpr
  refine ((HasDifZ.const 0).congr (g := φ) (x := u) ?_).difZ
  exact ⟨0, fun _ hv => (φ_right (by simpa using (mem_disc.mp hv).add hu)).symm⟩

variable [ElemTheory]

private theorem hol_wing (u) : Hol wing (disc 0 u) :=
  .mul .id (.sub (.const _) (hol_smoothTransition u))

variable [ArcTheory]

private theorem hol_φ (u) : Hol φ (disc 0 u) :=
  (hol_wing u).hol_difZ_const (.disc ..) _

private theorem hol_ψ (u) : Hol ψ (disc 0 u) :=
  ((hol_φ u).hol_difZ_const (.disc ..) _).neg

private theorem price_φ {u} (hu : Price 0 u) : Price 0 (φ u) := by
  have h v (hv : v ∈ disc 0 u) : Price 0 (wing v) := by
    have : Price 0 v := by simpa using (mem_disc.mp hv).price.add hu
    simpa only [zero_add, wing] using this.mul (Price.one.sub (.smoothTransition _))
  simpa only [φ, zero_add, sub_zero] using (hol_wing u).price_difZ_disc h mem_disc_self Price.one

private theorem price_ψ {u} (hu : Price 0 u) : Price 0 (ψ u) := by
  have h v (hv : v ∈ disc 0 u) : Price 0 (φ v) :=
    price_φ (by simpa using (mem_disc.mp hv).price.add hu)
  simpa only [ψ, zero_add, sub_zero] using ((hol_φ u).price_difZ_disc h mem_disc_self Price.one).neg

variable [TransferTheory] [FilterTheory]

omit [ArcTheory] in
theorem lifts_φ : Lifts φ :=
  (lifts_wing.difZ_local (fun u _ => ⟨Set.subset_univ _, hol_wing u⟩)).comp (f := fun u => (u, 1))
    (.pair .id (.const 1)) (fun _ _ => ⟨trivial, trivial⟩)

theorem lifts_ψ : Lifts ψ :=
  ((lifts_φ.difZ_local (fun u _ => ⟨Set.subset_univ _, hol_φ u⟩)).comp (f := fun u => (u, 1))
    (.pair .id (.const 1)) (fun _ _ => ⟨trivial, trivial⟩)).neg

variable [IntegrationTheory]

@[simp] theorem prim_const (a : K) : prim (fun _ => a) = 0 := by
  have h : integralZ unitZ φ = wing 1 - wing 0 :=
    integralZ_eq_sub (lifts_wing.mono (Set.subset_univ _)) (lifts_φ.mono (Set.subset_univ _))
      (fun u _ => ((hol_wing u).atZ (.disc ..)).hasDifZ _)
  rw [prim, integralZ_mul_const, h]
  simp [wing]

@[simp] theorem avg_const (a : K) : avg (fun _ => a) = a := by
  have h : integralZ unitZ ψ = -φ 1 - -φ 0 :=
    integralZ_eq_sub (lifts_φ.neg.mono (Set.subset_univ _)) (lifts_ψ.mono (Set.subset_univ _))
      (fun u _ => (((hol_φ u).atZ (.disc ..)).hasDifZ _).neg)
  rw [avg, integralZ_mul_const, h, φ_right (by simp), φ_left .zero]
  simp

omit [ArcTheory] in
theorem arc_prim {f : K → K → K}
    (ha : ∀ u ∈ unitZ.set, Arc (fun t => f t u))
    (hl : ∀ t ∈ delta, LiftsOn (f t) unitZ.set) :
    Arc (fun t => prim (f t)) :=
  arc_integralZ_finite (fun u hu => .mul (.const _) (ha u hu))
    (fun t ht => .mul (lifts_φ.mono (Set.subset_univ _)) (hl t ht))

omit [ArcTheory] in
theorem lifts_prim [GenericTheory] {A R : Type} [Reps A R] {S : Set A} {f : A → K → K}
    (hl : LiftsOn (Function.uncurry f) (S ×ˢ unitZ.set)) :
    LiftsOn (fun x => prim (f x)) S :=
  .integralZ_finite (.mul (lifts_φ.comp (f := Prod.snd) LiftsOn.id.snd (fun _ _ => trivial)) hl)

theorem price_prim [GenericTheory] {f : K → K} {p : ℝ}
    (hl : LiftsOn f unitZ.set) (hp : ∀ u ∈ unitZ.set, Price p (f u)) :
    Price p (prim f) := by
  rw [← zero_add p]
  refine price_integralZ_finite (by rw [unitZ_mass]; exact .one)
    (.mul (lifts_φ.mono (Set.subset_univ _)) hl) (fun u hu => ?_)
  simpa only [zero_add] using (price_φ (unit_price hu)).mul (hp u hu)

theorem arc_avg {f : K → K → K}
    (ha : ∀ u ∈ unitZ.set, Arc (fun t => f t u))
    (hl : ∀ t ∈ delta, LiftsOn (f t) unitZ.set) :
    Arc (fun t => avg (f t)) :=
  arc_integralZ_finite (fun u hu => .mul (.const _) (ha u hu))
    (fun t ht => .mul (lifts_ψ.mono (Set.subset_univ _)) (hl t ht))

theorem lifts_avg [GenericTheory] {A R : Type} [Reps A R] {S : Set A} {f : A → K → K}
    (hl : LiftsOn (Function.uncurry f) (S ×ˢ unitZ.set)) :
    LiftsOn (fun x => avg (f x)) S :=
  .integralZ_finite (.mul (lifts_ψ.comp (f := Prod.snd) LiftsOn.id.snd (fun _ _ => trivial)) hl)

theorem price_avg [GenericTheory] {f : K → K} {p : ℝ}
    (hl : LiftsOn f unitZ.set) (hp : ∀ u ∈ unitZ.set, Price p (f u)) :
    Price p (avg f) := by
  rw [← zero_add p]
  refine price_integralZ_finite (by rw [unitZ_mass]; exact .one)
    (.mul (lifts_ψ.mono (Set.subset_univ _)) hl) (fun u hu => ?_)
  simpa only [zero_add] using (price_ψ (unit_price hu)).mul (hp u hu)

variable {f : K → K}

/- Move the parameter out of the integrand f; there is just one boundary term. -/

omit [ElemTheory] [ArcTheory] [TransferTheory] [FilterTheory] in
private theorem shift (hf : Lifts f) {k : K → K} {a t : K} (hk : Lifts k)
    (l : ∀ {u}, High 0 u → k u = a) (r : ∀ {u}, High 0 (u-1) → k u = 0)
    (ht : High 0 t) :
    (∫ᶻ u, k u * f (u+t) ∂unitZ) =
      (∫ᶻ u, k (u-t) * f u ∂unitZ) - a * integralZ (boxZ 0 t) f := by
  let g (u : K) := k (u-t) * f u
  have hg (S) : LiftsOn g S :=
    .mul (hk.comp (f := (· - t)) (.sub .id (.const _)) (fun _ _ => trivial))
      (hf.mono (Set.subset_univ _))
  have h := boxZ_translate (a := 0) (b := 1) (t := t) (hg _)
  simp only [g, add_sub_cancel_right, zero_add] at h
  refine h.trans (eq_sub_iff_add_eq'.mpr ?_)
  have hl : integralZ (boxZ 0 t) g = a * integralZ (boxZ 0 t) f := by
    rw [← integralZ_const_mul]
    refine integralZ_congr (fun u hu => ?_)
    rw [boxZ_set_k] at hu
    have hu' : High 0 (u-t) := ht.of_abs_le (by
      rw [abs_sub_comm]; simpa using Set.abs_sub_right_of_mem_uIcc hu)
    exact congrArg (· * _) (l hu')
  have hr : integralZ (boxZ 1 (1+t)) g = 0 := by
    rw [← integralZ_zero (boxZ 1 (1+t))]
    refine integralZ_congr (fun u hu => ?_)
    rw [boxZ_set_k] at hu
    have hu' : High 0 (u-t-1) := ht.of_abs_le (by
      rw [sub_sub, add_comm, abs_sub_comm]
      simpa using Set.abs_sub_right_of_mem_uIcc hu)
    change k (u-t) * _ = 0
    rw [r hu', zero_mul]
  change _ + integralZ (boxZ t (1+t)) g = integralZ (boxZ 0 1) g
  rw [← hl, boxZ_add_k (hg _), ← boxZ_add_k (b := 1) (hg _), hr, add_zero]

theorem arc_avg_shift (hf : Lifts f) :
    Arc (fun t => avg (fun u => f (u+t))) := by
  have h : Arc (fun t => ∫ᶻ u, ψ (u-t) * f u ∂unitZ) := by
    refine arc_integralZ_finite (fun u _ => .mul ?_ (.const _)) (fun t _ => ?_)
    · refine hol_ψ u (.sub (.const _) .id) (fun t ht => ?_)
      rw [mem_disc, sub_right_comm, sub_self, zero_sub]
      exact (show High 0 t from ht).neg
    · exact .mul (lifts_ψ.comp (f := (· - t)) (.sub .id (.const _)) (fun _ _ => trivial))
        (hf.mono (Set.subset_univ _))
  refine h.congr (fun t ht => ?_)
  rw [avg, shift hf lifts_ψ ψ_left ψ_right ht, zero_mul, sub_zero]

theorem slope (hf : Lifts f) :
    HasDifZ (fun t => prim (fun u => f (u+t))) 0 1 (avg f - f 0) := by
  have lift {w} (hw : Lifts w) (S) :
      LiftsOn (fun z : K × K => w (z.2-z.1) * f z.2) S :=
    .mul (hw.comp (f := fun z : K × K => z.2-z.1) (.sub LiftsOn.id.snd LiftsOn.id.fst)
      (fun _ _ => trivial)) (hf.comp (f := Prod.snd) LiftsOn.id.snd (fun _ _ => trivial))
  have h : HasDifZ (fun t => ∫ᶻ u, φ (u-t) * f u ∂unitZ) 0 1
      (∫ᶻ u, ψ (u-0) * f u ∂unitZ) := by
    refine hasDifZ_integralZ (g := fun t u => ψ (u-t) * f u)
      .univ (lift lifts_φ _) (lift lifts_ψ _) (fun t _ u _ => ?_)
    have dx : HasDifZ (u - ·) t 1 (-1) := by
      rw [← zero_sub]; exact .sub (.const _) .id
    have p := (hol_φ (u-t)).atZ (.disc ..)
    simpa only [p.difZ_dir_neg, mul_zero, add_zero, ψ] using
      (dx.comp p).mul (.const (f u))
  simp only [sub_zero] at h
  refine (h.sub (hasDifZ_primitive (a := 0) hf (Set.subset_univ _) .univ)).congr ?_
  refine ⟨0, fun t ht => ?_⟩
  have : High 0 t := by simpa using mem_disc.mp ht
  dsimp
  rw [prim, shift hf lifts_φ φ_left φ_right this, one_mul]

end Kernel

/-! ## Spectral bookkeeping on the unit torus -/

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f g : A → K}

/-- Complex coefficient of a real-valued function. -/
def coef (f : A → K) (k : A) : KC :=
  fourierCoeffZ (fun x => KC.ofK (f x)) k

theorem coef_apply (f : A → K) (k : A) :
    coef f k = ∫ᶻ x, f x • waveZ (-k) x ∂unitZ := by
  rw [coef, fourierCoeffZ_apply]
  refine integralZ_congr fun x _ => ?_
  rw [smul_eq_mul, Algebra.smul_def, mul_comm]
  rfl

theorem coef_zero (k : A) : coef (fun _ => 0) k = 0 := by
  simp only [coef, KC.ofK_zero, fourierCoeffZ_zero]

theorem coef_add (f g : A → K) (k : A) :
    coef (fun x => f x + g x) k = coef f k + coef g k := by
  simp only [coef, KC.ofK_add, fourierCoeffZ_add]

theorem coef_mul (a : K) (f : A → K) (k : A) :
    coef (fun x => a * f x) k = (a : KC) * coef f k := by
  simp only [coef, KC.ofK_mul]
  exact fourierCoeffZ_smul ..

variable {R : Type} [Reps A R]

/-- The function lifts, is periodic, and its spectrum is contained in S. -/
structure Spec (S : A → Prop) (f : A → K) : Prop where
  lifts : Lifts f
  periodic : PeriodicZ f
  mem {k} : CartInt k → coef f k ≠ 0 → S k

namespace Spec

variable {S T U : A → Prop}

theorem out (hf : Spec S f) {k} (hk : CartInt k) (h : ¬ S k) : coef f k = 0 :=
  not_ne_iff.mp (mt (hf.mem hk) h)

theorem mono (hf : Spec S f) (h : ∀ k, S k → T k) : Spec T f :=
  ⟨hf.lifts, hf.periodic, fun hk hn => h _ (hf.mem hk hn)⟩

theorem periodicC (hf : Spec S f) : PeriodicZ (fun x => KC.ofK (f x)) :=
  fun x z hz => congrArg _ (hf.periodic x z hz)

theorem zero : Spec S (fun _ => 0) :=
  ⟨.const _, fun _ _ _ => rfl, fun _ hn => (hn (coef_zero _)).elim⟩

theorem add (hf : Spec S f) (hg : Spec S g) : Spec S (fun x => f x + g x) := by
  refine ⟨hf.lifts.add hg.lifts,
    fun x z hz => by rw [hf.periodic x z hz, hg.periodic x z hz], ?_⟩
  intro k hk hn
  by_contra h
  exact hn (by rw [coef_add, hf.out hk h, hg.out hk h, add_zero])

theorem const_mul (hf : Spec S f) (a : K) : Spec S (fun x => a * f x) := by
  refine ⟨(LiftsOn.const _).mul hf.lifts,
    fun x z hz => by rw [hf.periodic x z hz], ?_⟩
  intro k hk hn
  by_contra h
  exact hn (by rw [coef_mul, hf.out hk h, mul_zero])

theorem neg (hf : Spec S f) : Spec S (fun x => -f x) := by
  simpa only [neg_one_mul] using hf.const_mul (-1)

theorem sub (hf : Spec S f) (hg : Spec S g) : Spec S (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]

section

variable [FourierTheory]

theorem ext (hf : Spec S f) (hg : Spec T g)
    (h : ∀ k, CartInt k → coef f k = coef g k) :
    f = g :=
  funext fun x => KC.ofK_injective (congrFun (fourierCoeffZ_inj
    hf.lifts.ofK hf.periodicC hg.lifts.ofK hg.periodicC h) x)

theorem const (h : S 0) (a : K) : Spec S (fun _ => a) := by
  refine ⟨.const _, fun _ _ _ => rfl, ?_⟩
  intro k hk hn
  rw [coef, fourierCoeffZ_const _ hk] at hn
  split at hn
  · subst k; exact h
  · contradiction

theorem mul (hf : Spec S f) (hg : Spec T g)
    (h : ∀ l m, S l → T m → U (l+m)) : Spec U (fun x => f x * g x) := by
  refine ⟨hf.lifts.mul hg.lifts,
    fun x z hz => by rw [hf.periodic x z hz, hg.periodic x z hz], ?_⟩
  intro k hk hn
  simp only [coef, KC.ofK_mul] at hn
  obtain ⟨l, hl, hne⟩ := exists_of_fourierCoeffZ_bilin_ne (LinearMap.mul KC KC)
    hf.lifts.ofK hf.periodicC hg.lifts.ofK hg.periodicC hk hn
  change coef f l * coef g (k-l) ≠ 0 at hne
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
  simpa using h l (k-l) (hf.mem hl h1) (hg.mem (hk.sub hl) h2)

theorem coef_shift (hf : Spec S f) (y) {k} (hk : CartInt k) :
    coef (fun x => f (x+y)) k = waveZ k y * coef f k :=
  fourierCoeffZ_translate hf.lifts.ofK hf.periodicC y hk

theorem shift (hf : Spec S f) (y) : Spec S (fun x => f (x+y)) := by
  refine ⟨hf.lifts.comp (f := (· + y)) (.add .id (.const _)) (fun _ _ => trivial),
    fun x z hz => by rw [add_right_comm, hf.periodic _ _ hz], ?_⟩
  intro k hk hn
  rw [hf.coef_shift _ hk] at hn
  exact hf.mem hk (mul_ne_zero_iff.mp hn).2

theorem invariant (hf : Spec S f) {y} (h : ∀ k, S k → pairZ k y = 0)
    (x) : f (x+y) = f x := by
  refine congrFun ((hf.shift y).ext hf (fun k hk => ?_)) x
  rw [hf.coef_shift _ hk]
  by_cases hn : coef f k = 0
  · rw [hn, mul_zero]
  · rw [waveZ, h k (hf.mem hk hn), KC.wave_zero, one_mul]

theorem narrow (hf : Spec S f) {v}
    (ha : ∀ x, Arc (fun t => f (x+t • v))) :
    Spec (fun k => S k ∧ Price 0 (pairZ k v)) f :=
  ⟨hf.lifts, hf.periodic,
    fun hk hn => ⟨hf.mem hk hn, (arc_line_iff_fourierCoeffZ hf.lifts.ofK hf.periodicC).mp
      (fun x => (ha x).ofK) _ hk hn⟩⟩

end

variable [IntegrationTheory]

/-- Integrating a family of functions cannot introduce new modes. -/
theorem integral [GenericTheory] {B T : Type} [Reps B T] {μ : MeasureZ B} [μ.Finite]
    {F : A → B → K} (hl : LiftsOn (Function.uncurry F) (Set.univ ×ˢ μ.set))
    (hs : ∀ u ∈ μ.set, Spec S (fun x => F x u)) :
    Spec S (fun x => integralZ μ (F x)) := by
  refine ⟨.integralZ_finite hl,
    fun x z hz => integralZ_congr (fun u hu => (hs u hu).periodic x z hz), ?_⟩
  intro k hk hn
  by_contra h
  apply hn
  rw [coef_apply]
  simp only [← integralZ_smul_const]
  rw [integralZ_swap_finite]
  · refine (integralZ_congr (g := fun _ => 0) (fun u hu => ?_)).trans (integralZ_zero _)
    exact (coef_apply _ _).symm.trans ((hs u hu).out hk h)
  · exact .smul (hl.mono (fun _ hz => ⟨trivial, hz.2⟩))
      ((LiftsOn.const (-k)).pairZ LiftsOn.id.fst).wave

omit [IntegrationTheory] in
open Ultra in
private theorem extend_lifts (hp : PeriodicZ f) (hl : LiftsOn f unitZ.set) : Lifts f := by
  obtain ⟨g, hg⟩ := hl
  let c := RepsCart.coord (A := A) (R := R)
  refine ⟨fun r : R => g (c.symm fun i => Int.fract (c r i)), ?_⟩
  intro x _ r hr
  have hw (i : Cart.Index A) : ∃ w : K, Reads w (Int.fract (c r i)) := by
    apply Moderate.exists_value
    exact (Moderate.const 1).of_bound (.of_le
      (.of_forall (Int.fract_nonneg _))
      (.of_forall (Int.fract_lt_one _).le))
  choose w hw using hw
  let y := Cart.coord.symm w
  have hy : y ∈ unitZ.set := by
    rw [mem_unitZ_set]
    intro i
    simp only [y, LinearEquiv.apply_symm_apply]
    exact ⟨(hw i).nonneg (.of_forall (Int.fract_nonneg _)),
      (hw i).le .one (.of_forall (Int.fract_lt_one _).le)⟩
  have hxy : CartInt (x-y) := by
    intro i
    simp only [map_sub, Pi.sub_apply, y, LinearEquiv.apply_symm_apply]
    refine ⟨(⌊(c r i : ℝ)⌋ : Hy ℤ), ?_⟩
    simpa only [c, Int.fract, sub_sub_cancel] using
      (RepsCart.reads_iff.mp hr i).sub (hw i)
  have e := hp y _ hxy
  rw [add_sub_cancel] at e
  rw [e]
  apply hg hy
  rw [RepsCart.reads_iff]
  intro i
  simpa only [y, c, LinearEquiv.apply_symm_apply] using hw i

/-- In an arc of periodic functions, taking the derivative cannot introduce
new modes either. Joint lifts are not required. -/
theorem deriv {F : K → A → K} {v : K}
    (ha : ∀ x, Arc (fun t => F t x)) (hs : ∀ t ∈ delta, Spec S (F t))
    (hd : ∀ x, HasDifZ (fun t => F t x) 0 v (f x)) :
    Spec S f := by
  have h0 {t} (ht : t ∈ disc 0 (0 : K)) : t ∈ delta :=
    show High 0 t by simpa using mem_disc.mp ht
  have hp : PeriodicZ f :=
    fun x z hz => (hd (x+z)).uniq ((hd x).congr
      ⟨0, fun t ht => ((hs t (h0 ht)).periodic x z hz).symm⟩)
  refine ⟨extend_lifts hp ?_, hp, ?_⟩
  · have hi : ∀ t ∈ delta, IntegrableZ (F t) unitZ :=
      fun t ht => ((hs t ht).lifts.mono (Set.subset_univ _)).integrableZ
    have hi' := integrableZ_difZ_arc v (fun x _ => ha x) hi zero_mem_delta
    exact hi'.1.congr fun x _ => (hd x).difZ
  intro k hk hn
  by_contra h
  apply hn
  let G (t : K) (x : A) := F t x • waveZ (-k) x
  have hi (t) (ht : t ∈ delta) : IntegrableZ (G t) unitZ :=
    LiftsOn.integrableZ (.smul ((hs t ht).lifts.mono (Set.subset_univ _))
      ((LiftsOn.const (-k)).pairZ .id).wave)
  have hd' := hasDifZ_integralZ_arc v (f := G)
    (fun x _ => (ha x).smul (.const _)) hi zero_mem_delta
  rw [coef_apply]
  refine Eq.trans (integralZ_congr ?_) (hd'.uniq ?_)
  · intro x _
    exact ((hd x).linear (LinearMap.toSpanSingleton K KC (waveZ (-k) x))).difZ.symm
  · refine (HasDifZ.const 0).congr ⟨0, fun t ht => ?_⟩
    exact ((coef_apply _ _).symm.trans ((hs t (h0 ht)).out hk h)).symm

variable [GenericTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  {F : A → K → K}

theorem prim (hl : LiftsOn (Function.uncurry F) (Set.univ ×ˢ unitZ.set))
    (hs : ∀ u ∈ unitZ.set, Spec S (fun x => F x u)) :
    Spec S (fun x => Kernel.prim (F x)) :=
  integral (.mul (Kernel.lifts_φ.comp (f := Prod.snd) LiftsOn.id.snd (fun _ _ => trivial)) hl)
    (fun u hu => (hs u hu).const_mul _)

variable [ArcTheory]

theorem avg (hl : LiftsOn (Function.uncurry F) (Set.univ ×ˢ unitZ.set))
    (hs : ∀ u ∈ unitZ.set, Spec S (fun x => F x u)) :
    Spec S (fun x => Kernel.avg (F x)) :=
  integral (.mul (Kernel.lifts_ψ.comp (f := Prod.snd) LiftsOn.id.snd (fun _ _ => trivial)) hl)
    (fun u hu => (hs u hu).const_mul _)

theorem filter [FourierTheory] (hf : Spec S f) (v) :
    Spec (fun k => S k ∧ Price 0 (pairZ k v))
      (fun x => Kernel.avg (fun u => f (x+u • v))) := by
  apply narrow
  · refine avg ?_ (fun u _ => hf.shift _)
    exact hf.lifts.comp (f := fun z : A × K => z.1 + z.2 • v)
      (.add LiftsOn.id.fst (.smul LiftsOn.id.snd (.const _))) (fun _ _ => trivial)
  intro x
  refine (Kernel.arc_avg_shift (hf.lifts.comp (f := fun u => x + u • v)
    (.add (.const _) (.smul .id (.const _))) (fun _ _ => trivial))).congr ?_
  intro t _
  refine Kernel.avg_congr (fun u _ => ?_)
  rw [add_comm u, add_smul, add_assoc]

end Spec

end

/-! ## The translation plane -/

namespace Tempo

open T.Glide

variable (t : Tempo)

def angle (x : K × K) : K × K :=
  (x.1 * (2*K.pi/t.freq), x.2 * (2*K.pi))

def param (x : K × K) : K × K :=
  (t.freq * x.1 / (2*K.pi), x.2 / (2*K.pi))

theorem lifts_angle : Lifts t.angle :=
  .pair (.mul LiftsOn.id.fst (.const _)) (.mul LiftsOn.id.snd (.const _))

theorem lifts_param : Lifts t.param := by
  unfold param
  simp only [div_eq_mul_inv]
  exact .pair (.mul (.mul (.const _) LiftsOn.id.fst) (.const _))
    (.mul LiftsOn.id.snd (.const _))

theorem angle_add (x y) : t.angle (x+y) = t.angle x + t.angle y := by
  simp [angle, add_mul]

theorem angle_smul (u : K) (x) : t.angle (u • x) = u • t.angle x := by
  simp [angle, mul_assoc]

theorem freqOf_zero : t.freqOf 0 = 0 := by simp [freqOf]
theorem freqOf_add (k l) : t.freqOf (k+l) = t.freqOf k + t.freqOf l := by
  simp [freqOf, add_mul]

theorem lattice (y) :
    CartInt (t.param y) ↔ Turn (t.freq*y.1) ∧ Turn y.2 := by
  rw [cartInt_prod, cartInt_k, cartInt_k]
  rfl

theorem pair_param (k x) :
    pairZ (t.freqOf k) x = 2*K.pi * pairZ k (t.param x) := by
  simp only [pairZ_prod, pairZ_k, freqOf, param]
  have := K.pi_pos
  field_simp

/-- Spectrum (in **physical** frequency units) of a function on the plane.
Encoded using the unit torus parametrization. -/
def Range (S : Freq → Prop) (f : K × K → K) : Prop :=
  Spec (fun k => S (t.freqOf k)) (fun x => f (t.angle x))

variable {t}

theorem angle_param (ht : t.freq ≠ 0) (y) : t.angle (t.param y) = y := by
  have := K.pi_pos
  ext <;> simp only [angle, param] <;> field_simp

theorem param_angle (ht : t.freq ≠ 0) (y) : t.param (t.angle y) = y := by
  have := K.pi_pos
  ext <;> simp only [angle, param] <;> field_simp

variable {S T U : Freq → Prop} {f g : K × K → K}

namespace Range

theorem spec (hf : t.Range S f) :
    Spec (fun k => S (t.freqOf k)) (fun x => f (t.angle x)) := hf

theorem mono (hf : t.Range S f) (h : ∀ l, S l → T l) :
    t.Range T f :=
  hf.spec.mono (fun _ => h _)

theorem lifts (hf : t.Range S f) (ht : t.freq ≠ 0) : Lifts f :=
  (hf.spec.lifts.comp t.lifts_param (fun _ _ => trivial)).congr fun x _ =>
    congrArg _ (angle_param ht x)

theorem periodic (hf : t.Range S f) (ht : t.freq ≠ 0)
    (x y) (hy : Turn (t.freq*y.1)) (hz : Turn y.2) :
    f (x+y) = f x := by
  simpa only [angle_add, angle_param ht] using
    hf.spec.periodic (t.param x) _ ((t.lattice y).mpr ⟨hy, hz⟩)

theorem of (ht : t.freq ≠ 0) (hf : Lifts f)
    (hp : ∀ x y, Turn (t.freq*y.1) → Turn y.2 → f (x+y) = f x)
    (hs : ∀ k, CartInt k → coef (fun u => f (t.angle u)) k ≠ 0 → S (t.freqOf k)) :
    t.Range S f := by
  refine ⟨hf.comp t.lifts_angle (fun _ _ => trivial), fun x z hz => ?_, fun {k} => hs k⟩
  obtain ⟨h, h'⟩ := (t.lattice (t.angle z)).mp (by rwa [param_angle ht])
  rw [angle_add, hp _ _ h h']

theorem zero : t.Range S (fun _ => 0) :=
  Spec.zero

theorem add (hf : t.Range S f) (hg : t.Range S g) : t.Range S (fun x => f x + g x) :=
  hf.spec.add hg.spec

theorem sub (hf : t.Range S f) (hg : t.Range S g) : t.Range S (fun x => f x - g x) :=
  hf.spec.sub hg.spec

theorem neg (hf : t.Range S f) : t.Range S (fun x => -f x) :=
  hf.spec.neg

theorem const_mul (hf : t.Range S f) (a : K) : t.Range S (fun x => a * f x) :=
  hf.spec.const_mul a

theorem sum {ι : Type*} {f : ι → K × K → K} (s : Finset ι)
    (hf : ∀ i ∈ s, t.Range S (f i)) : t.Range S (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (t := t) (S := S))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

section

variable [FourierTheory]

theorem const (h : S 0) (a : K) : t.Range S (fun _ => a) :=
  Spec.const (by rwa [freqOf_zero]) _

theorem mul (hf : t.Range S f) (hg : t.Range T g)
    (h : ∀ l m, S l → T m → U (l+m)) : t.Range U (fun x => f x * g x) :=
  hf.spec.mul hg.spec (fun l m => by rw [freqOf_add]; exact h _ _)

theorem shift (hf : t.Range S f) (ht : t.freq ≠ 0) (y) :
    t.Range S (fun x => f (x+y)) := by
  simpa only [Range, angle_add, angle_param ht] using hf.spec.shift (t.param y)

theorem invariant (hf : t.Range S f) (ht : t.freq ≠ 0) {y}
    (h : ∀ l, S l → pairZ l y = 0) (x) :
    f (x+y) = f x := by
  have h' k (hk : S (t.freqOf k)) : pairZ k (t.param y) = 0 := by
    have e := h _ hk
    rw [pair_param] at e
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero two_ne_zero K.pi_pos.ne')
  simpa only [angle_add, angle_param ht] using hf.spec.invariant h' (t.param x)

theorem axial (hf : t.Range S f) (ht : t.freq ≠ 0)
    (h : ∀ l, S l → l.2 = 0) (x a) :
    f (x+(0,a)) = f x :=
  hf.invariant ht (fun l hl => by simp [pairZ_prod, h l hl]) _

theorem narrow (hf : t.Range S f) (ht : t.freq ≠ 0) {v}
    (ha : ∀ x, Arc (fun u => f (x+u • v))) :
    t.Range (fun l => S l ∧ Price 0 (pairZ l v)) f := by
  refine (hf.spec.narrow (v := t.param v) ?_).mono (fun k hk => ⟨hk.1, ?_⟩)
  · intro x
    simp only [angle_add, angle_smul, angle_param ht]
    exact ha _
  · rw [pair_param]
    simpa only [zero_add, K.pi] using
      ((Price.ofNat 2).mul (Price.real Real.pi)).mul hk.2

end

variable [IntegrationTheory]

theorem deriv {F : K → K × K → K} {v : K}
    (ha : ∀ x, Arc (fun u => F u x)) (hs : ∀ u ∈ delta, t.Range S (F u))
    (hd : ∀ x, HasDifZ (fun u => F u x) 0 v (f x)) :
    t.Range S f :=
  Spec.deriv (F := fun u x => F u (t.angle x)) (fun _ => ha _)
    (fun u hu => (hs u hu).spec) (fun _ => hd _)

variable [GenericTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  {F : K × K → K → K}

theorem prim (hl : LiftsOn (Function.uncurry F) (Set.univ ×ˢ unitZ.set))
    (hs : ∀ u ∈ unitZ.set, t.Range S (fun x => F x u)) :
    t.Range S (fun x => Kernel.prim (F x)) :=
  Spec.prim
    (hl.comp (f := fun z : (K × K) × K => (t.angle z.1, z.2))
      (.pair (t.lifts_angle.comp (f := Prod.fst) LiftsOn.id.fst (fun _ _ => trivial))
        LiftsOn.id.snd)
      (fun _ hz => ⟨trivial, hz.2⟩))
    (fun u hu => (hs u hu).spec)

variable [ArcTheory]

theorem avg (hl : LiftsOn (Function.uncurry F) (Set.univ ×ˢ unitZ.set))
    (hs : ∀ u ∈ unitZ.set, t.Range S (fun x => F x u)) :
    t.Range S (fun x => Kernel.avg (F x)) :=
  Spec.avg
    (hl.comp (f := fun z : (K × K) × K => (t.angle z.1, z.2))
      (.pair (t.lifts_angle.comp (f := Prod.fst) LiftsOn.id.fst (fun _ _ => trivial))
        LiftsOn.id.snd)
      (fun _ hz => ⟨trivial, hz.2⟩))
    (fun u hu => (hs u hu).spec)

theorem filter [FourierTheory] (hf : t.Range S f) (ht : t.freq ≠ 0) (v) :
    t.Range (fun l => S l ∧ Price 0 (pairZ l v))
      (fun x => Kernel.avg (fun u => f (x+u • v))) := by
  have h := hf.spec.filter (t.param v)
  simp only [angle_add, angle_smul, angle_param ht] at h
  refine h.mono (fun k hk => ⟨hk.1, ?_⟩)
  rw [pair_param]
  simpa only [zero_add, K.pi] using
    ((Price.ofNat 2).mul (Price.real Real.pi)).mul hk.2

end Range

end Tempo

/-! ## Slide notation and the Active interface -/

open T.Glide

def stepVec (x : K × K) : X4 :=
  ![x.1, x.2, 0, 0]

def walk {A : Type} (x : K × K) (z : X4 × A) : X4 × A :=
  (z.1 + stepVec x, z.2)

theorem walk_def {A : Type} (x) (z : X4 × A) :
    walk x z = (slide x.1 x.2 z.1, z.2) := rfl

theorem stepVec_add (x y) : stepVec (x+y) = stepVec x + stepVec y := by
  ext i; fin_cases i <;> simp [stepVec]

theorem stepVec_smul (u : K) (x) : stepVec (u • x) = u • stepVec x := by
  ext i; fin_cases i <;> simp [stepVec]

@[simp] theorem stepVec_zero : stepVec 0 = 0 := by
  ext i; fin_cases i <;> rfl

theorem walk_add {A : Type} (x y) (z : X4 × A) :
    walk (x+y) z = walk y (walk x z) := by
  simp [walk, stepVec_add, add_assoc]

@[simp] theorem walk_zero {A : Type} (z : X4 × A) : walk 0 z = z := by
  simp [walk]

theorem lifts_stepVec : Lifts stepVec := by
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact LiftsOn.id.fst
  · exact LiftsOn.id.snd
  all_goals exact LiftsOn.const 0

theorem arc_stepVec {x : K → K × K} (hx : Arc x) : Arc (fun u => stepVec (x u)) := by
  intro i
  fin_cases i
  · exact hx.fst
  · exact hx.snd
  all_goals exact Arc.const 0

variable {t : Tempo}

theorem deck_stepVec (hm : IntK t.m) {x : K × K}
    (h : Turn (t.freq*x.1)) (h' : Turn x.2) : t.Deck (stepVec x) := by
  refine ⟨h, ?_, rfl, ?_⟩
  · rw [Turn, mul_div_assoc]; exact hm.mul h'
  · change IntK (0 / _)
    rw [zero_div]; exact .zero

theorem walk_period {A : Type} {f : X4 × A → K} {z : X4 × A}
    (hm : IntK t.m)
    (hp : ∀ x v, t.Deck v → f ((walk x z).1+v,z.2) = f (walk x z))
    (x y) (hy : Turn (t.freq*y.1)) (hz : Turn y.2) :
    f (walk (x+y) z) = f (walk x z) := by
  rw [walk_add]
  exact hp _ _ (deck_stepVec hm hy hz)

variable {H : Graph} {z : Point} {S : Freq → Prop}

theorem Tempo.Periodic.range (hp : t.Periodic H) (ht : t.freq ≠ 0) (hm : IntK t.m)
    (hz : z.2 ≠ 0) (hl : Lifts (fun x => H (walk x z)))
    (hs : ∀ l, t.Active H z l → S l) :
    t.Range S (fun x => H (walk x z)) :=
  .of ht hl (walk_period hm (fun x => hp (walk x z) hz))
    (fun k hk hn => hs _ ⟨k, hk, rfl, hn⟩)

theorem Tempo.Range.active (h : t.Range S (fun x => H (walk x z))) {l}
    (ha : t.Active H z l) : S l := by
  obtain ⟨k, hk, rfl, hn⟩ := ha
  exact h.spec.mem hk hn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray
