module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.CellSolWheels
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFRibbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveAngle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar

/-!
# Estimates across trial arcs

Reflecting proof, membrane perturbation.
We want both analyticity on some macroscopic paths, and small
secants among all trials. The latter would be easy if we had
analyticity even along certain amplified chords: a Cauchy bound
(or Schwarz lemma) would finish. We have a technical issue: some terms,
although small, support a smaller radius of analyticity; and for
some conclusions we only want to test the result if **extra** hypotheses
hold at the two sample points of interest on the chord.

We can put the estimates in a uniform framework:
make bounds on the **printed curve** of a `Scene`. This uses the given
data, or affine interpolation from two samples. Estimates follow if
we can interpolate the samples by **some** analytic arc with given
bounds, so for instance we may feed printed curves through nonlinear
expressions.

* `Scene`, `BoundArc`, `Scene.Mark`, `Stroll`, `Scene.Quick`:
  estimates on printed curves and control of longitude increments.
* `Tour`: analytic arc of profile trials; `Tour.Report`: estimates
  for true versus leading equations in a tour.
* We prove the Wheels contract assuming the report and control of
  the effect of tilt (`TripTheory`). For the macroscopic paths this
  is by freezing some frame/phase variables, and for secant estimates by
  considering trial paths that amplify the secant.
* `Click`: localized tests and recovery of estimates on ribbons/webs;
  estimates for saw primitive of such tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

open scoped RealArith

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc

open Set
section
variable [Zoom]

/-- A sampling regime. -/
inductive Scene where
  | whole
  | twin (e : ℝ) (pos : 0 < e)

namespace Scene

def samples : Scene → Set K
  | whole => delta
  | twin e _ => {0, mon e}

def second : Scene → K → K
  | whole => id
  | twin e _ => fun _ => mon e

def coeff : Scene → K → K
  | whole => fun _ => 1
  | twin e _ => fun t => t * mon (-e)

variable (S : Scene)

theorem samples_subset : S.samples ⊆ delta := by
  cases S with
  | whole => exact subset_rfl
  | twin e he =>
    rintro _ (rfl|rfl)
    · exact zero_mem_delta
    · exact (Price.mon e).high he

theorem zero_mem : (0 : K) ∈ S.samples := by
  cases S
  · exact zero_mem_delta
  · exact .inl rfl

theorem second_mem {t} (ht : t ∈ delta) : S.second t ∈ S.samples := by
  cases S
  · exact ht
  · exact .inr rfl

section
variable {A : Type} [AddCommGroup A] [Module K A]

/-- The given curve or an affine interpolation. -/
def print (f : K → A) (t : K) : A :=
  f 0 + S.coeff t • (f (S.second t) - f 0)

@[simp] theorem print_whole (f : K → A) : whole.print f = f := by
  funext t
  simp [print, coeff, second]

theorem print_eq (f : K → A) {t} (ht : t ∈ S.samples) : S.print f t = f t := by
  cases S with
  | whole => rw [print_whole]
  | twin e he =>
    rcases ht with (rfl|rfl) <;>
      simp [print, coeff, second, ←mon_add]

theorem print_const (a : A) : S.print (fun _ => a) = fun _ => a := by
  funext; simp [print]

variable {S} {f g : K → A}

theorem print_congr (h : ∀ t ∈ S.samples, f t = g t) :
    ∀ t ∈ delta, S.print f t = S.print g t := by
  intro t ht
  rw [print, print, h 0 S.zero_mem, h _ (S.second_mem ht)]

variable (S f g)

theorem print_add :
    S.print (fun t => f t + g t) = fun t => S.print f t + S.print g t := by
  funext
  rw [print, print, print, add_sub_add_comm, smul_add]
  exact add_add_add_comm ..

theorem print_neg : S.print (fun t => -f t) = fun t => -(S.print f t) := by
  funext
  simp only [print, ← neg_sub', smul_neg, neg_add]

theorem print_sub :
    S.print (fun t => f t - g t) = fun t => S.print f t - S.print g t := by
  simp only [sub_eq_add_neg, print_add, print_neg]

theorem print_smul (a : K) :
    S.print (fun t => a • f t) = fun t => a • S.print f t := by
  funext
  simp only [print, ←smul_sub, smul_add, smul_comm _ a]
end
end Scene

/-- Estimate on an actual analytic curve. -/
structure BoundArc {A : Type} [Prices A] [Arcs A] (q : ℝ) (f : K → A) : Prop where
  arc : Arc f
  price : ∀ t ∈ delta, Price q (f t)

section
variable {A : Type} [Prices A] [Arcs A] {f g : K → A} {q r : ℝ}

namespace BoundArc

theorem const {a : A} (h : Price q a) : BoundArc q (fun _ => a) :=
  ⟨.const _, fun _ _ => h⟩

theorem mono (hf : BoundArc q f) (h : r ≤ q) : BoundArc r f :=
  ⟨hf.arc, fun _ ht => (hf.price _ ht).mono h⟩

theorem congr (hf : BoundArc q f) (h : ∀ t ∈ delta, f t = g t) : BoundArc q g :=
  ⟨hf.arc.congr (fun t => h t), fun t ht => h t ht ▸ hf.price t ht⟩

variable [AddCommGroup A] [Module K A] [Gauze A]

theorem zero : BoundArc q (fun _ => (0 : A)) := const .zero

theorem add (hf : BoundArc q f) (hg : BoundArc q g) :
    BoundArc q (fun t => f t + g t) :=
  ⟨hf.arc.gadd hg.arc, fun _ ht => (hf.price _ ht).add (hg.price _ ht)⟩

theorem sub (hf : BoundArc q f) (hg : BoundArc q g) :
    BoundArc q (fun t => f t - g t) :=
  ⟨hf.arc.gsub hg.arc, fun _ ht => (hf.price _ ht).sub (hg.price _ ht)⟩

theorem neg (hf : BoundArc q f) : BoundArc q (fun t => -f t) :=
  ⟨hf.arc.gneg, fun _ ht => (hf.price _ ht).neg⟩

theorem smul {a : K → K} (ha : BoundArc r a) (hf : BoundArc q f) :
    BoundArc (r + q) (fun t => a t • f t) :=
  ⟨ha.arc.gsmul hf.arc, fun _ ht => (ha.price _ ht).smul (hf.price _ ht)⟩

theorem mul {a b : K → K} (ha : BoundArc r a) (hb : BoundArc q b) :
    BoundArc (r + q) (fun t => a t * b t) :=
  ha.smul hb

variable [ArcTheory]

theorem price_sub (hf : BoundArc q f) {s t}
    (hs : s ∈ delta) (ht : t ∈ delta) (h : Price r (s - t)) :
    Price (q + r) (f s - f t) := by
  apply Gauze.price
  intro e
  rw [e.sub]
  exact (e.arc hf.arc).price_sub (fun _ hu => e.price (hf.price _ hu)) hs ht h

theorem comp (hf : BoundArc q f) {a} (ha : Arc a) (hd : MapsTo a delta delta) :
    BoundArc q (fun t => f (a t)) :=
  ⟨hf.arc.gcomp ha hd, fun _ ht => hf.price _ (hd ht)⟩

theorem exactPrice {f : K → K} (hf : BoundArc q f) (h : Low q (f 0)) :
    ∀ t ∈ delta, ExactPrice q (f t) := by
  intro t ht
  have less := hf.arc.high_sub hf.price ht zero_mem_delta
  exact ⟨hf.price t ht, fun g => h (by simpa using g.sub less)⟩

theorem inv {f : K → K} (hf : BoundArc q f) (h : Low q (f 0)) :
    BoundArc (-q) (fun t => (f t)⁻¹) :=
  ⟨hf.arc.inv hf.price h, fun _ ht => (hf.exactPrice h _ ht).inv.price⟩
end BoundArc
end

namespace Scene

/-- Estimate on the printed curve. -/
structure Mark {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    (S : Scene) (q : ℝ) (f : K → A) : Prop extends BoundArc q (S.print f)

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
  {S : Scene} {f g : K → A} {q r : ℝ}

namespace Mark

theorem const {a : A} (h : Price q a) : S.Mark q (fun _ => a) :=
  ⟨by rw [print_const]; exact .const h⟩

theorem mono (hf : S.Mark q f) (h : r ≤ q) : S.Mark r f :=
  ⟨hf.toBoundArc.mono h⟩

theorem congr (hf : S.Mark q f) (h : ∀ t ∈ S.samples, f t = g t) : S.Mark q g :=
  ⟨hf.toBoundArc.congr (print_congr h)⟩

theorem sample (hf : S.Mark q f) {t} (ht : t ∈ S.samples) : Price q (f t) :=
  S.print_eq f ht ▸ hf.price _ (S.samples_subset ht)

theorem whole_iff : whole.Mark q f ↔ BoundArc q f :=
  ⟨fun h => print_whole f ▸ h.toBoundArc, fun h => ⟨by rwa [print_whole]⟩⟩

variable [Gauze A]

theorem zero : S.Mark q (fun _ => (0 : A)) := const .zero

theorem add (hf : S.Mark q f) (hg : S.Mark q g) :
    S.Mark q (fun t => f t + g t) :=
  ⟨by rw [print_add]; exact hf.toBoundArc.add hg.toBoundArc⟩

theorem sub (hf : S.Mark q f) (hg : S.Mark q g) :
    S.Mark q (fun t => f t - g t) :=
  ⟨by rw [print_sub]; exact hf.toBoundArc.sub hg.toBoundArc⟩

theorem neg (hf : S.Mark q f) : S.Mark q (fun t => -f t) :=
  ⟨by rw [print_neg]; exact hf.toBoundArc.neg⟩

theorem sum {ι : Type*} {s : Finset ι} {f : K → ι → A}
    (h : ∀ i ∈ s, S.Mark q (fun t => f t i)) :
    S.Mark q (fun t => ∑ i ∈ s, f t i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem of_pair {e he} (h₀ : Price q (f 0)) (hd : Price (q + e) (f (mon e) - f 0)) :
    (twin e he).Mark q f := by
  constructor
  have : BoundArc (-e) (fun t => (t : K) * mon (-e)) :=
    ⟨.mul .id (.const _), fun _ ht => ((mem_delta.mp ht).price.mul (.mon _)).mono (by simp)⟩
  exact .add (.const h₀) ((this.smul (.const hd)).mono (by rarith []))

variable [ArcTheory]

theorem price_sub (hf : S.Mark q f) {s t}
    (hs : s ∈ S.samples) (ht : t ∈ S.samples) (h : Price r (s - t)) :
    Price (q + r) (f s - f t) := by
  rw [←S.print_eq f hs, ←S.print_eq f ht]
  exact hf.toBoundArc.price_sub (S.samples_subset hs) (S.samples_subset ht) h

theorem of_boundArc (hf : BoundArc q f) : S.Mark q f := by
  cases S with
  | whole => exact whole_iff.mpr hf
  | twin e he =>
    refine of_pair (hf.price _ zero_mem_delta) ?_
    exact hf.price_sub ((Price.mon e).high he) zero_mem_delta (by rw [sub_zero]; exact .mon _)

/-- Extend samples to an actual arc (may be more convenient to do non-linear
operations on such arcs). -/
theorem extend (hf : BoundArc q f) (h : ∀ t ∈ S.samples, f t = g t) : S.Mark q g :=
  (of_boundArc hf).congr h

theorem smul {a : K → K} (ha : S.Mark r a) (hf : S.Mark q f) :
    S.Mark (r + q) (fun t => a t • f t) := by
  refine extend (ha.toBoundArc.smul hf.toBoundArc) fun t ht => ?_
  rw [S.print_eq _ ht, S.print_eq _ ht]

theorem mul {a b : K → K} (ha : S.Mark r a) (hb : S.Mark q b) :
    S.Mark (r + q) (fun t => a t * b t) := ha.smul hb

theorem inv {f : K → K} (hf : S.Mark q f) (h : Low q (f 0)) :
    S.Mark (-q) (fun t => (f t)⁻¹) :=
  extend (hf.toBoundArc.inv (by rwa [S.print_eq _ S.zero_mem])) fun _ ht =>
    congrArg Inv.inv (S.print_eq _ ht)

/-- In the case of two samples one can also have a tighter estimate,
and the arc property only on a smaller disc. -/
theorem of_small {e he} (hr : 0 ≤ r)
    (hp : ∀ t ∈ delta, Price (q + r) (f t))
    (ha : Arc (fun t => f (mon r * t))) :
    (twin e he).Mark q f := by
  refine of_pair ((hp _ zero_mem_delta).mono (by rarith [hr])) ?_
  by_cases p : r < e
  · have a : BoundArc (q + r) (fun t => f (mon r * t)) := by
      refine ⟨ha, fun t ht => hp _ ?_⟩
      simpa only [zero_add, mem_delta] using ((Price.mon r).mono hr).mul_high (mem_delta.mp ht)
    have h := a.price_sub ((Price.mon (e - r)).high (sub_pos.mpr p)) zero_mem_delta
      (r := e - r) (by rw [sub_zero]; exact .mon _)
    rw [mul_zero, ←mon_add, add_sub_cancel r e] at h
    exact h.mono (by rarith [])
  · exact ((hp _ ((Price.mon e).high he)).sub (hp _ zero_mem_delta)).mono (by rarith [p])
end Mark
end

section

variable {ι : Type} {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B]
  {S : Scene} {q : ℝ}

theorem mark_apply {f : K → ι → A} :
    S.Mark q f ↔ ∀ i, S.Mark q (fun t => f t i) :=
  ⟨fun h i => ⟨h.arc i, fun t ht => h.price t ht i⟩, fun h =>
    ⟨fun i => (h i).arc, fun t ht i => (h i).price t ht⟩⟩

theorem Mark.apply {f : K → ι → A} (hf : S.Mark q f) (i) :
    S.Mark q (fun t => f t i) := mark_apply.mp hf i

theorem mark_prod {f : K → A × B} :
    S.Mark q f ↔ S.Mark q (fun t => (f t).1) ∧ S.Mark q (fun t => (f t).2) :=
  ⟨fun h =>
    ⟨⟨h.arc.1, fun t ht => (h.price t ht).1⟩, ⟨h.arc.2, fun t ht => (h.price t ht).2⟩⟩,
    fun ⟨a, b⟩ => ⟨⟨a.arc, b.arc⟩, fun t ht => ⟨a.price t ht, b.price t ht⟩⟩⟩
end

section
variable {A B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem print_integral (S : Scene) (μ : MeasureZ A) (f : K → A → B) :
    S.print (fun t => integralZ μ (f t)) = fun t => integralZ μ (S.print f t) := by
  funext t
  unfold print
  rw [←integralZ_sub, ←integralZ_smul, ←integralZ_add]
  rfl

variable {T : Type} [Reps B T] [AddCommGroup T] [Module ℝ T] [RepsCart B T] {S : Scene}

theorem print_lifts {R : Type} [Reps A R] {f : K → A → B} {U : Set A}
    (h : ∀ t ∈ S.samples, LiftsOn (f t) U) :
    ∀ t ∈ delta, LiftsOn (S.print f t) U := by
  intro t ht
  have h₀ := h _ S.zero_mem
  exact h₀.add ((LiftsOn.const _).smul ((h _ (S.second_mem ht)).sub h₀))

variable [IntegrationTheory] {q : ℝ}

/-- For a circle average one only needs to lift the integrand on the samples. -/
theorem mark_circle [GenericTheory] {f : K → K → B}
    (h : ∀ ψ ∈ circleZ.set, S.Mark q (fun t => f t ψ))
    (hl : ∀ t ∈ S.samples, LiftsOn (f t) circleZ.set) :
    S.Mark q (fun t => integralZ circleZ (f t)) := by
  constructor
  rw [print_integral]
  refine ⟨arc_integralZ_finite (fun ψ hψ => (h ψ hψ).arc) (print_lifts hl), fun t ht => ?_⟩
  exact price_circleZ (print_lifts hl t ht) (fun ψ hψ => (h ψ hψ).price t ht)

/-- Likewise for lattice sums with support of price zero. -/
theorem mark_grid {R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] {f : K → A → B}
    (h : ∀ x, CartInt x → S.Mark q (fun t => f t x))
    (hl : ∀ t ∈ S.samples, LiftsOn (f t) gridZ.set)
    (hs : ∀ t ∈ S.samples, ∀ x, CartInt x → f t x ≠ 0 → Price 0 x) :
    S.Mark q (fun t => integralZ gridZ (f t)) := by
  have sup t (ht : t ∈ delta) (x) (hx : CartInt x) (hn : S.print f t x ≠ 0) : Price 0 x := by
    by_contra np
    have z y (hy : y ∈ S.samples) : f y x = 0 := not_ne_iff.mp (mt (hs y hy x hx) np)
    simp only [print, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, z 0 S.zero_mem,
      z _ (S.second_mem ht), sub_zero, smul_zero, add_zero, ne_eq, not_true_eq_false] at hn
  constructor
  rw [print_integral]
  constructor
  · exact arc_integralZ (fun x hx => (h x hx).arc) (fun t ht =>
      (print_lifts hl t ht).integrable_gridZ ⟨_, sup t ht⟩)
  · intro t ht
    simpa using price_gridZ (print_lifts hl t ht) (fun x hx => (h x hx).price t ht) (sup t ht)
end

end Scene

/-! ## One longitude derivative -/

/-- Lipschitz bound on very small increments. We can use this (in both directions)
to estimate derivatives along longitude. -/
def Stroll {A : Type} [Sub A] [Prices A] (q : ℝ) (g : K → A) : Prop :=
  ∀ ⦃x y⦄ ⦃d : ℝ⦄, 100 ≤ d → Price d (x - y) → Price (q + d) (g x - g y)

namespace Stroll

section
variable {A : Type} [AddCommGroup A] [Prices A] {f g : K → A} {q r : ℝ}

theorem mono (hf : Stroll q f) (h : r ≤ q) : Stroll r f :=
  fun _ _ _ hd hxy => (hf hd hxy).mono (add_le_add_left h _)

variable [PriceGroup A]

theorem const (a : A) : Stroll q (fun _ => a) :=
  fun _ _ _ _ _ => by simp

theorem add (hf : Stroll q f) (hg : Stroll q g) : Stroll q (fun x => f x + g x) := by
  intro _ _ _ hd hxy
  rw [add_sub_add_comm]
  exact (hf hd hxy).add (hg hd hxy)

theorem sub (hf : Stroll q f) (hg : Stroll q g) : Stroll q (fun x => f x - g x) := by
  intro _ _ _ hd hxy
  rw [sub_sub_sub_comm]
  exact (hf hd hxy).sub (hg hd hxy)

theorem neg (hf : Stroll q f) : Stroll q (fun x => -f x) := by
  intro _ _ _ hd hxy
  rw [←neg_sub']
  exact (hf hd hxy).neg

theorem speed [Module K A] [PriceSMul K A] (hf : Stroll q f)
    (hh : ∀ x, HasDifZ f x 1 (difZ f x 1)) : Speed q f := by
  refine ⟨hh, fun x => ?_⟩
  obtain ⟨s, hs⟩ := hh x q
  let b := max 100 s
  have h := ExactPrice.mon b
  have d := hs _ (h.price.mono (le_max_right ..)) h.ne_zero
  rw [smul_eq_mul, mul_one] at d
  have px := hf (le_max_left ..) (show Price b (x + mon b - x) by simpa using h.price)
  simpa using ((h.inv.price.smul px).mono (show q ≤ -b + (q + b) by rarith [])).sub d
end
end Stroll

section
variable [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {p q r s : ℝ} {f : K → A}

theorem stroll_of_difZ (hh : ∀ x, Hol f (disc p x)) (hp : p < 100)
    (hf : ∀ x, Price q (difZ f x 1)) :
    Stroll q f := by
  intro x y d hd hxy
  refine (hh y).price_sub_disc_of_dir (fun z hz => ?_)
    (mem_disc.mpr (hxy.high (hp.trans_le hd))) mem_disc_self
  rw [((hh y).at_disc hz).difZ_eq_smul, add_comm]
  exact hxy.smul (hf z)

variable {R : Type} [Reps A R]

theorem Ribbon.stroll_difZ (h : Ribbon p f) (hp : p < 100)
    (hf : ∀ x, Price q (difZ f x 1)) : Stroll q f :=
  stroll_of_difZ h.hol hp hf

theorem Ribbon.speed_of_stroll (h : Ribbon p f) (hf : Stroll q f) :
    Speed q f :=
  hf.speed fun x => ((h.hol x).at_disc mem_disc_self).hasDifZ _

variable {u : Pattern A}

omit [ArcTheory] [Module K A] [Prices A] [Cart A] in
private theorem slice (h : Web p r s u) (y : Y) (x) :
    Hol (fun ψ => u ψ y) (disc p x) :=
  fun g ha hm => h.hol x y (g := fun t => (g t, y))
    ⟨ha, .const y⟩ (fun _ ht => ⟨hm ht, mem_disc_self⟩)

theorem Web.stroll_difZ (h : Web p r s u) (hp : p < 100)
    (hu : ∀ y x, Price q (difZ (fun ψ => u ψ y) x 1)) :
    Stroll q u :=
  fun _ _ _ hd hxy y => stroll_of_difZ (slice h y) hp (hu y) hd hxy

theorem Web.speed_of_stroll (h : Web p r s u) (hu : Stroll q u) (y : Y) :
    Speed q (fun ψ => u ψ y) :=
  Stroll.speed (fun _ _ _ hd hxy => hu hd hxy y)
    (fun x => ((slice h y x).at_disc mem_disc_self).hasDifZ _)

end

namespace Scene

/-- Printed stroll estimate, formulated to behave well under
pointwise identities, even modulo constant functions. -/
def Quick (S : Scene) {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    (q : ℝ) (g : K → K → A) : Prop :=
  ∀ ⦃x y : K⦄ ⦃d : ℝ⦄, 100 ≤ d → Price d (x - y) →
    S.Mark (q + d) (fun t => g t x - g t y)

namespace Quick
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
  {S : Scene} {f g : K → K → A} {q r : ℝ}

theorem mono (hf : S.Quick q f) (h : r ≤ q) : S.Quick r f :=
  fun _ _ _ hd hxy => (hf hd hxy).mono (add_le_add_left h _)

theorem congrDiff (hf : S.Quick q f)
    (h : ∀ t ∈ S.samples, ∀ x y, f t x - f t y = g t x - g t y) :
    S.Quick q g :=
  fun _ _ _ hd hxy => (hf hd hxy).congr fun t ht => h t ht _ _

theorem congr (hf : S.Quick q f) (h : ∀ t ∈ S.samples, f t = g t) :
    S.Quick q g :=
  hf.congrDiff fun t ht _ _ => by rw [h t ht]

theorem sample (hf : S.Quick q f) {t} (ht : t ∈ S.samples) : Stroll q (f t) :=
  fun _ _ _ hd hxy => (hf hd hxy).sample ht

theorem printed (hf : S.Quick q f) {t} (ht : t ∈ delta) : Stroll q (S.print f t) := by
  intro x y d hd hxy
  have h := (hf hd hxy).price t ht
  rw [print_sub] at h
  exact h

theorem const {a : K → A} (h : Stroll q a) : S.Quick q (fun _ => a) :=
  fun _ _ _ hd hxy => Mark.const (h hd hxy)

variable [Gauze A]

theorem add (hf : S.Quick q f) (hg : S.Quick q g) :
    S.Quick q (fun t x => f t x + g t x) :=
  fun _ _ _ hd hxy =>
    ((hf hd hxy).add (hg hd hxy)).congr fun _ _ => (add_sub_add_comm ..).symm

theorem sub (hf : S.Quick q f) (hg : S.Quick q g) :
    S.Quick q (fun t x => f t x - g t x) :=
  fun _ _ _ hd hxy =>
    ((hf hd hxy).sub (hg hd hxy)).congr fun _ _ => (sub_sub_sub_comm ..).symm

theorem center (hf : S.Quick q f) : S.Quick q (fun t => f t - f 0) :=
  hf.sub (.const (hf.sample S.zero_mem))

variable [ArcTheory]

theorem of_stroll (ha : Arc f) (hs : ∀ t ∈ delta, Stroll q (f t)) :
    S.Quick q f :=
  fun x y _ hd hxy =>
    Mark.of_boundArc ⟨(ha x).gsub (ha y), fun t ht => hs t ht hd hxy⟩

theorem stroll_sub (hf : S.Quick q f) {s t}
    (hs : s ∈ S.samples) (ht : t ∈ S.samples) (h : Price r (s - t)) :
    Stroll (q + r) (f s - f t) := by
  intro x y d hd hxy
  rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, add_right_comm]
  exact (hf hd hxy).price_sub hs ht h

end Quick
end Scene

end

/-! ## Touring the trial configurations -/

variable [Request] [Design] [Block] [Loom]

/-- An analytic path of trials on `delta`, sampled either twice or
everywhere. In the two-sample case only the trial moves, not the pose.
We assume sharp widths at the samples, not necessarily throughout. -/
structure Tour where
  M : Meter
  p : ℝ
  lock : Bool
  S : Scene
  s : K → Seat
  z : K → Vars
  lam : K → K
  width : M.Width p
  sturdy : ∀ ⦃t⦄, t ∈ delta → (s t).Sturdy M
  fit : ∀ ⦃t⦄, t ∈ delta → ((s t).venue M.r M.sat p).Fit (z t)
  ball : ∀ ⦃t⦄, t ∈ delta → M.Ball (-M.H) (z t)
  splash : ∀ ⦃t⦄, t ∈ delta → (s t).Splash M p lock (lam t)
  tight : ∀ ⦃t⦄, t ∈ S.samples → M.primary = true → Price M.r (z t).f

  arc_z : Arc z
  arc_lam : Arc lam
  fixed : ∀ ⦃t⦄, t ∈ delta → (s t).marks = (s 0).marks ∧
    (s t).frm = (s 0).frm ∧ (s t).χ = (s 0).χ
  arc_base : Arc fun t => (s t).base
  arc_times : Arc fun t => (s t).τ
  arc_w : Arc fun t => (s t).w
  field (ψ) {v} : Price (M.r - 4 * M.m p) v → Arc fun t => (s t).W (Pack.lon 1 ψ v)
  step : ∀ ⦃t⦄, t ∈ delta → Price (M.a * c 16) ((s t).pace (s 0))

  stalled : S ≠ .whole → ∀ t, s t = s 0
  axial : S = .whole → M.primary = true → ∀ t ∈ delta, (z t).Rest
  small : S = .whole → M.primary = false → ∀ t ∈ delta, M.Ball (20 * M.H) (z t - z 0)

namespace Tour
variable (T : Tour)

abbrev m : ℝ := T.M.m T.p

def v (t) := (T.s t).venue T.M.r T.M.sat T.p

def x (t) := (T.s t).atZ (T.z t)

theorem good : T.M.Good := (T.sturdy zero_mem_delta).good

variable {t : K}

theorem sound (ht : t ∈ delta) : (T.s t).Sound T.M.primary T.M.r T.M.sat :=
  (T.sturdy ht).toSound

theorem stop (ht : t ∈ delta) :
    (T.s t).Stop T.M.primary T.M.r T.M.sat T.p (T.z t) :=
  ⟨T.sound ht, T.width.1, T.width.2, T.good.ball_visit (T.fit ht) (T.ball ht)⟩

theorem permit (ht : t ∈ delta) :
    (T.s t).Permit T.M.sat T.p (T.lam t) := (T.splash ht).permit T.good

theorem opening (ht : t ∈ T.S.samples) :
    (T.s t).Opening T.M.primary T.M.r T.M.sat T.p (T.z t) T.p :=
  ⟨le_rfl, by price [T.width],
    .inr ⟨(T.stop (T.S.samples_subset ht)).visit, T.tight ht⟩⟩

section
variable [Through] [CoverTheory]

theorem frame (ht : t ∈ delta) :
    (T.s t).Frame T.M.primary T.M.r T.M.sat T.p (T.z t) (T.lam t) :=
  CoverTheory.frame (T.stop ht) (T.permit ht)

theorem view (ht : t ∈ delta) :
    (T.s t).View T.M.primary T.M.r T.M.sat T.p (T.x t) :=
  (T.frame ht).view

theorem window (ht : t ∈ T.S.samples) :
    (T.s t).Window T.M.primary T.M.r T.M.sat T.p (T.x t) T.p :=
  (T.frame (T.S.samples_subset ht)).window (T.opening ht)
end

variable [Through]

/-- Exact minus leading equations on the tour. -/
def error (t : K) :=
  (T.s t).eqn T.lock (T.lam t) (T.z t) - (T.s t).j T.lock (T.lam t) (T.z t)

def Fit : Prop :=
  ∀ ⦃t⦄, t ∈ T.S.samples → (T.v t).Fit (T.error t)

section

local notation "y" => T.error
local notation "q" => -(T.M.tab T.p)

/-- Estimate on carrier rows, with a better lip estimate for variation
in the twin regime (there is a cost incurred stepping off the equator in an
external field; we can, however, freeze the bad part and get a good
estimate for the rest). -/
def Fleet {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] (f : K → K → A) :
    Prop :=
  T.S.Quick (q + T.M.L) f ∧
    (T.S ≠ .whole → T.S.Quick (q + T.M.D) (fun t => f t - f 0))

/-- Report on the error. -/
structure Report : Prop where
  rows : T.S.Mark (q + T.M.D) y
  nu : T.S.Mark (q + T.M.D + T.M.k) (fun t => (y t).nu)
  harm : T.S.Mark (q + 2 * T.M.r) (fun t => (y t).harm)
  spin_m : T.S.Mark (q + (T.M.r + T.M.D - 6 * T.M.H)) (fun t => helDiff (y t).m)
  spin_f : T.S.Mark (q + T.M.r) (fun t => helDiff (y t).f)
  spin_u : T.S.Mark (q + T.M.r) (fun t => helDiff (y t).u)
  m (i j) : T.Fleet (fun t => (y t).m i j)
  f (i j) : T.Fleet (fun t => (y t).f i j)
  u (i j) : T.Fleet (fun t => (y t).u i j)
  tilt {a} : a ∈ T.S.samples → T.M.Load (T.M.R - T.M.tab T.p) (y a - (T.s a).tilt)

variable [ArcTheory] {T}

namespace Report

theorem value (h : T.Report) (hf : T.Fit) (ht : t ∈ T.S.samples) :
    T.M.Box q (y t) := by
  have l : T.M.Load (q + T.M.D) (y t) := ⟨h.rows.sample ht, h.nu.sample ht⟩
  have v := hf ht
  exact
    { load := l
      clear :=
        { toLoad := l.mono (by rarith [T.good.ledger])
          dm i j := ((v.m i).ribbon j).speed_of_stroll ((h.m i j).1.sample ht)
          df i j := ((v.f i).ribbon j).speed_of_stroll ((h.f i j).1.sample ht)
          du i j := ((v.u i).web j).speed_of_stroll ((h.u i j).1.sample ht) }
      harm := h.harm.sample ht
      spin_m := h.spin_m.sample ht
      spin_f := h.spin_f.sample ht
      spin_u := h.spin_u.sample ht }

omit [Through] in
private theorem fleet_sub {A : Type} [AddCommGroup A] [Module K A] [Prices A]
    [Arcs A] [Gauze A] {f : K → K → A} (hf : T.Fleet f)
    (htw : T.S ≠ .whole) {r : ℝ}
    (ht : t ∈ T.S.samples) (g : Price r t) :
    Stroll (q + r + T.M.D) (f t - f 0) := by
  rw [add_right_comm]
  simpa only [sub_self, sub_zero] using
    (hf.2 htw).stroll_sub ht T.S.zero_mem (r := r) (by rwa [sub_zero])

theorem diff [CoverTheory] (h : T.Report) (hf : T.Fit)
    (htw : T.S ≠ .whole) {r : ℝ}
    (ht : t ∈ T.S.samples) (g : Price r t) :
    T.M.Raised (q + r) (y t - y 0) := by
  have ht' := hf ht
  rw [show T.v t = T.v 0 by unfold Tour.v; rw [T.stalled htw t]] at ht'
  have v := ht'.sub (hf T.S.zero_mem)
  have gd : Price r (t - 0) := by rwa [sub_zero]
  have l : T.M.Load (q + r + T.M.D) (y t - y 0) :=
    ⟨by rw [add_right_comm]; exact h.rows.price_sub ht T.S.zero_mem gd,
     by rw [add_right_comm _ r, add_right_comm _ r]; exact h.nu.price_sub ht T.S.zero_mem gd⟩
  have c : T.M.Clear (q + r + T.M.D) (y t - y 0) :=
    { toLoad := l
      dm i j := ((v.m i).ribbon j).speed_of_stroll (fleet_sub (h.m i j) htw ht g)
      df i j := ((v.f i).ribbon j).speed_of_stroll (fleet_sub (h.f i j) htw ht g)
      du i j := ((v.u i).web j).speed_of_stroll (fleet_sub (h.u i j) htw ht g) }
  refine ⟨⟨l, c.mono (by rarith [T.good.ledger]), ?_, ?_, ?_, ?_⟩, c⟩
    <;> rw [add_right_comm]
  · exact h.harm.price_sub ht T.S.zero_mem gd
  all_goals
    intro i
    simp only [helDiff, Vars.sub_m, Vars.sub_f, Vars.sub_u, Pi.sub_apply]
    rw [sub_sub_sub_comm]
  · exact h.spin_m.price_sub ht T.S.zero_mem gd i
  · exact h.spin_f.price_sub ht T.S.zero_mem gd i
  · exact h.spin_u.price_sub ht T.S.zero_mem gd i

end Report
end
end Tour

/-- Criterion now at the level of tours. -/
class TripTheory [Through] : Prop where
  report (T : Tour) : T.Fit → T.Report
  tilt {s : Seat} {M} : s.Sturdy M →
    s.Pool M M.r M.primary s.tilt ∧ M.Clear (M.D - M.toll M.r) s.tilt

/-! ## From tour estimates to Wheels -/

namespace Seat

variable {s : Seat} {M : Meter} {full lock still : Bool} {p : ℝ}

/-- Touring at fixed pose. -/
def fixedTour (h : s.Sturdy M) (hp : M.Width p)
    {z : K → Vars} {lam : K → K} (az : Arc z) (al : Arc lam)
    (hf : ∀ t ∈ delta, (s.venue M.r M.sat p).Fit (z t))
    (hb : ∀ t ∈ delta, M.Ball (-M.H) (z t))
    (hs : ∀ t ∈ delta, s.Splash M p lock (lam t))
    {e} (he : 0 < e)
    (ht : ∀ t ∈ (Scene.twin e he).samples, M.primary = true → Price M.r (z t).f) :
    Tour where
  M := M
  p := p
  lock := lock
  S := .twin e he
  s := fun _ => s
  z := z
  lam := lam
  width := hp
  sturdy _ _ := h
  fit _ := hf _
  ball _ := hb _
  splash _ := hs _
  tight _ := ht _
  arc_z := az
  arc_lam := al
  fixed _ _ := ⟨rfl, rfl, rfl⟩
  arc_base := .const _
  arc_times := .const _
  arc_w := .const _
  field _ _ _ := .const _
  step _ _ := by simp only [pace, sub_self]; exact Price.zero
  stalled _ _ := rfl
  axial e := nomatch e
  small e := nomatch e

variable [Through]

private theorem drift_error (s : Seat) (lock) (lam) (z) :
    s.drift lock lam z =
      (s.eqn lock lam z - s.j lock lam z) + s.rem lock lam z := by
  unfold drift rem
  abel

variable [CoverTheory] [ArcTheory]

namespace Cabin

variable (h : s.Cabin M full p lock still)
local notation "R" => s.Ride M p lock still
local notation "D" => s.drift lock
include h

omit [ArcTheory] in
theorem fit_error {lam z} (a : R lam z) :
    (s.venue M.r M.sat p).Fit (s.eqn lock lam z - s.j lock lam z) := by
  rw [eq_sub_iff_add_eq.mpr (drift_error ..).symm]
  have r := h.ker.rem a.splash a.pool (a.ball.mono (by rarith [M.totals p]))
  exact ((h.drift_pool a).sub r.1).1

variable [TripTheory]

private theorem path {z : K → Vars} {lam : K → K}
    (az : Arc z) (al : Arc lam)
    (hf : ∀ t ∈ delta, s.Pool M p still (z t))
    (hb : ∀ t ∈ delta, M.Ball (-M.H) (z t))
    (hs : ∀ t ∈ delta, s.Splash M p lock (lam t))
    {e} (he : 0 < e)
    (hz : ∀ t ∈ (Scene.twin e he).samples, R (lam t) (z t)) :
    M.Box (-M.tab p) (D (lam 0) (z 0)) ∧
    M.Load (M.R - M.tab p) (D (lam 0) (z 0) - s.tilt) ∧
    M.Raised (-M.tab p + e) (D (lam (mon e)) (z (mon e)) - D (lam 0) (z 0)) := by
  let T := fixedTour h.toSturdy h.width az al (fun t ht => (hf t ht).1) hb hs he
    (fun t ht => (hz t ht).static)
  have ft : T.Fit := fun _ ht => h.fit_error (hz _ ht)
  have rep := TripTheory.report T ft
  have E (t) : D (lam t) (z t) = T.error t + s.rem lock (lam t) (z t) := drift_error ..
  have cost : -M.tab p ≤ -M.fee p := by rarith [M.totals p]
  have dc : -M.fee p + M.D ≤ M.R - M.fee p := by
    rw [le_sub_iff_add_le]
    apply le_min <;> rarith [h.good.ledger]
  have rm t (ht : t ∈ delta) := h.ker.rem (hs t ht) (hf t ht) (hb t ht)
  have rm0 := rm _ zero_mem_delta
  rw [E, E]

  refine ⟨Meter.Box.add (rep.value ft T.S.zero_mem) (rm0.2.1.mono cost), ?_, ?_⟩
  · rw [add_sub_right_comm]
    exact Meter.Load.add (rep.tilt T.S.zero_mem) (rm0.2.2.toLoad.mono (by rarith [cost]))
  · have a : Engine.ArcBall h.raised (-M.tab p) (fun t => s.rem lock (lam t) (z t)) :=
      ⟨h.ker.arc_rem al az (fun t ht => ⟨hs t ht, hf t ht, hb t ht⟩),
       fun t ht =>
         let r := rm t ht
         ⟨r.1, Meter.Raised.mono ⟨r.2.1, r.2.2.mono dc⟩ cost⟩⟩
    rw [add_sub_add_comm]
    exact Meter.Raised.add
      (rep.diff ft (by nofun) (show mon e ∈ T.S.samples from Or.inr rfl) (.mon _))
      (a.first he (.mon e)).2

theorem motion : s.Motion M p lock still where
  value a :=
    let r := h.path (.const _) (.const _) (fun _ _ => a.pool)
      (fun _ _ => a.ball.mono (by rarith [M.totals p])) (fun _ _ => a.splash)
      M.H_pos (fun _ _ => a)
    ⟨r.1, r.2.1⟩
  lip := by
    intro l z l' z' q a a' hq hl hz
    have c := M.totals p
    let e := q + M.H
    have he : 0 < e := by unfold e; rarith [c, hq]
    let S := Scene.twin e he
    let v (t : K) := t * mon (-e)
    have av : Arc v := .mul .id (.const _)
    have pv {t} (ht : t ∈ delta) : Price (-e) (v t) :=
      ((mem_delta.mp ht).price.mul (.mon _)).mono (by simp)
    let y t := z' + v t • (z - z')
    let g t := l' + v t • (l - l')
    have hy : Arc y := .gadd (.const _) (.gsmul av (.const _))
    have hg : Arc g := .gadd (.const _) (.gsmul av (.const _))
    have E0 : y 0 = z' ∧ g 0 = l' := by simp [y, g, v]
    have E1 : y (mon e) = z ∧ g (mon e) = l := by simp [y, g, v, ←mon_add]
    have py t (_ht : t ∈ delta) : s.Pool M p still (y t) :=
      a'.pool.add ((a.pool.sub a'.pool).smul _)
    have by' t (ht : t ∈ delta) : M.Ball (-M.H) (y t) :=
      (a'.ball.mono (by rarith [c])).add ((hz.smul (pv ht)).mono (by unfold e; rarith []))

    have sp t (ht : t ∈ delta) : s.Splash M p lock (g t) := by
      refine ⟨a'.splash.val.add (((pv ht).smul hl).mono (by unfold e; rarith [])), fun ne => ?_⟩
      by_cases h1 : l = 0
      · apply a'.splash.on
        intro h2
        simp [g, h1, h2] at ne
      · exact a.splash.on h1
    have hr : ∀ t ∈ S.samples, R (g t) (y t) := by
      rintro _ (rfl|rfl)
      · rwa [E0.1, E0.2]
      · rwa [E1.1, E1.2]
    have r := (h.path hy hg py by' sp he hr).2.2
    rw [E0.1, E0.2, E1.1, E1.2] at r
    exact r.mono (by unfold e; rarith [c])

end Cabin

omit [Through] [CoverTheory] [ArcTheory] in
private theorem turn_zero (v : Vars) : v.turn 0 = v := by
  have : GeoVec.turn 0 v.geo = v.geo := by
    funext i k
    fin_cases k <;> simp [GeoVec.turn]
  simp [Vars.turn, this]

private def fixSeat (s : Seat) : Seat := {s with frm := 1, χ := 0}

omit [Through] [CoverTheory] [ArcTheory] in
private theorem next_fix (s : Seat) : s.next 0 1 0 = s.fixSeat := by
  have a : KS3.az 0 = 1 := by rw [←KS3.exp_az, zero_div, zero_smul, KS3.exp_zero]
  have e (v) : (KS3.az 0).rotate.mulVec v = v := by
    rw [KS3.az_mulVec]
    funext i
    fin_cases i <;> simp
  have f (n : KS2) : KS2.rotate (KS3.az 0)⁻¹ n = n := by
    rw [a, inv_one, ←a]
    exact Subtype.ext (e n.val)
  rw [next, e, Function.comp_def, turn_zero]
  simp only [f]
  rfl

omit [ArcTheory] in
private theorem Cabin.fix (h : s.Cabin M full p lock still) {z}
    (a : s.Ride M p lock still 0 z) :
    s.fixSeat.Sturdy M ∧
    (s.fixSeat.venue M.r M.sat p).Fit = (s.venue M.r M.sat p).Fit ∧
    (s.fixSeat.eqn lock 0 z - s.fixSeat.j lock 0 z) = s.eqn lock 0 z - s.j lock 0 z := by
  have t := CoverTheory.turns (h.stop a) (a.splash.permit h.good) 0 1 0
  have b : s.fixSeat.Sound M.primary M.r M.sat := by rw [← next_fix]; exact t.stop.toSound
  have e := t.eqn lock
  rw [turn_zero, turn_zero, next_fix] at e
  refine ⟨?_, CoverTheory.same b h.toSound rfl rfl rfl p, ?_⟩
  · refine { h.toSturdy with toSound := b, rest := ?_ }
    intro hp
    exact { h.rest hp with }
  · rw [e]
    rfl

private theorem arc_drift [TripTheory] {s : K → Seat} {a : K} {z}
    (h : Seat.HeadArc s M full) (ha : Price 0 a) (hz : Arc z)
    (hr : ∀ t ∈ delta, (s (a * t)).Ride M M.r (!M.primary) M.primary 0 (z t))
    (hd : M.primary = false → ∀ t ∈ delta, M.Ball (20 * M.H) (z t - z 0)) :
    Arc fun t => (s (a * t)).drift (!M.primary) 0 (z t) := by
  have ac : Arc fun t => a * t := .mul (.const a) .id
  have d : MapsTo (fun t => a * t) delta delta :=
    fun _ ht => mem_delta.mpr (by simpa using ha.mul_high (mem_delta.mp ht))
  have k t (ht : t ∈ delta) := (h.head (a * t) (d ht)).cabin
  have f t (ht : t ∈ delta) := (k t ht).fix (hr t ht)
  let T : Tour :=
    { M := M
      p := M.r
      lock := !M.primary
      S := .whole
      s := fun t => (s (a * t)).fixSeat
      z := z
      lam := fun _ => 0
      width := (k _ zero_mem_delta).width
      sturdy t ht := (f t ht).1
      fit t ht := by rw [(f t ht).2.1]; exact (hr t ht).pool.1
      ball t ht := (hr t ht).ball.mono (by rarith [M.totals M.r])
      splash _ _ := .zero
      tight t ht := (hr t ht).static
      arc_z := hz
      arc_lam := .const _
      fixed t ht := ⟨by rw [mul_zero]; exact h.fixed _ (d ht), rfl, rfl⟩
      arc_base := h.base.gcomp ac d
      arc_times := h.times.gcomp ac d
      arc_w := h.w.gcomp ac d

      field ψ _ hv := (h.field ψ hv).gcomp ac d
      step t ht := by rw [mul_zero]; exact h.step _ (d ht)
      stalled p := (p rfl).elim
      axial _ hp t ht := (hr t ht).pool.2 hp
      small _ := hd }
  have fit : T.Fit := by
    intro t ht
    unfold Tour.error Tour.v
    dsimp only [T]
    rw [(f t ht).2.1, (f t ht).2.2]
    exact (k t ht).fit_error (hr t ht)
  have ar := (Scene.Mark.whole_iff.mp (TripTheory.report T fit).rows).arc
  refine (ar.gadd (h.rem ha hz (fun t ht => ⟨(hr t ht).pool, (hr t ht).ball⟩))).congr ?_
  intro t ht
  unfold Tour.error
  dsimp only [T]
  rw [(f t ht).2.2, drift_error]

end Seat

theorem wheels [Through] [CoverTheory] [ArcTheory] [TripTheory] : Wheels where
  tilt := TripTheory.tilt
  motion h := Seat.Cabin.motion h
  arc := Seat.arc_drift

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.wheels

end
end

/-!
# Localized longitude tests

Reflective membrane perturbation.
`Click` is a scalar longitude tester of unit amplitude, localized at its
ribbon scale. These detect prices (we rescale and use line-band
duality locally) and hence can also be used to test marked estimates,
even for families where we seek analyticity. To test webs we can use
separable testers: a click times a transverse-band state.
-/

noncomputable section

open ZoomCalc Pack Set

variable [Zoom]

@[expose] public section

/-- A tester localized at its ribbon scale. -/
structure Click (p : ℝ) (τ : K → K) : Prop where
  ribbon : Ribbon p τ
  price : Price 0 τ
  support : ∃ α, ∀ ψ, τ ψ ≠ 0 → Price p (wrapAngle (ψ - α))

/-- Integration against a click (or another tester). -/
def tap (τ : K → K) : (K → K) →ₗ[K] K where
  toFun f := ∫ᶻ ψ, τ ψ * f ψ ∂circleZ
  map_add' _ _ := by simp only [Pi.add_apply, mul_add, integralZ_add]
  map_smul' a _ := by simp only [Pi.smul_apply, mul_smul_comm, integralZ_smul, RingHom.id_apply]

theorem tap_apply (τ f) : tap τ f = ∫ᶻ ψ, τ ψ * f ψ ∂circleZ := rfl

end

namespace Click

/-! ## Zooming to a single point -/

private theorem mask [ElemTheory] :
    ∃ b : K → K, Band 0 b ∧ Price 0 b ∧ b 0 = 1 := by
  let T := K.smoothTransition
  refine ⟨fun x => T (x + 1) * T (1 - x), ⟨?_, ?_, ?_⟩,
    fun x => ((Price.smoothTransition _).mul (.smoothTransition _)).mono (by simp), ?_⟩
  · exact (LiftsOn.id.add (.const _)).smoothTransition.mul
      ((LiftsOn.const _).sub .id).smoothTransition
  · intro x hn
    obtain ⟨l, r⟩ := mul_ne_zero_iff.mp hn
    have b : |x| ≤ 1 :=
      (abs_lt.mpr ⟨neg_lt_iff_pos_add.mpr
        (lt_of_not_ge (mt K.smoothTransition.zero_of_nonpos l)),
        sub_pos.mp (lt_of_not_ge (mt K.smoothTransition.zero_of_nonpos r))⟩).le
    simpa using Price.one.of_abs_le (b.trans (le_abs_self _))

  · intro x
    refine ((hol_smoothTransition (x + 1)).comp (.add .id (.const _)) ?_).mul
      ((hol_smoothTransition (1 - x)).comp (.sub (.const _) .id) ?_)
    · intro _ hx; simpa only [mem_disc, add_sub_add_right_eq_sub] using hx
    · intro _ hx
      rw [mem_disc, sub_sub_sub_cancel_left, ←neg_sub]
      exact (mem_disc.mp hx).neg
  · dsimp only
    rw [sub_zero, zero_add, show T 1 = 1 from K.smoothTransition.one_of_one_le le_rfl, one_mul]

variable {p q : ℝ} {f b : K → K}

private theorem small (hp : 0 < p) (hb : Band 0 b) (u) (hn : b u ≠ 0) :
    |u| < K.pi / mon p := by
  rw [lt_div_iff₀ (mon_pos p), ←abs_of_pos (mon_pos p), ←abs_mul]
  exact ((hb.support u hn).mul (.mon p) |>.high (by simpa using hp)).abs_lt_pi

private def tick (p : ℝ) (b : K → K) : K → K :=
  fun ψ => b (wrapAngle ψ / mon p)

private theorem sup (hb : Band 0 b) (ψ) (hn : tick p b ψ ≠ 0) :
    Price p (wrapAngle ψ) := by
  simpa only [div_mul_cancel₀ _ (mon_pos p).ne', neg_zero, zero_add] using
    (hb.support _ hn).mul (.mon p)

private theorem tick_ribbon (hp : 0 < p) (hb : Band 0 b) :
    Ribbon p (tick p b) := by
  refine ⟨periodicAngle_wrapAngle.post (fun u => b (u / mon p)),
    lifts_wrapAngle_div (mon_pos p) hb.lifts (small hp hb),
    fun ψ => ?_⟩
  by_cases hw : High 0 (wrapAngle ψ)
  · have hw' x (hx : x ∈ disc p ψ) : wrapAngle x = wrapAngle ψ + (x - ψ) :=
      sub_eq_iff_eq_add'.mp (wrapAngle_inc hw ((mem_disc.mp hx).mono hp.le))
    have hi := (Hol.add (.const (wrapAngle ψ)) (Hol.id.sub (.const ψ))).mul (.const (mon p)⁻¹)
      (U := disc p ψ)
    refine (hb.hol (wrapAngle ψ / mon p)).comp (hi.congr ?_) ?_
    · intro x hx
      dsimp only
      rw [hw' x hx, div_eq_mul_inv]
    · intro x hx
      rw [mem_disc, ←sub_div, hw' x hx, add_sub_cancel_left]
      simpa using (mem_disc.mp hx).div (ExactPrice.mon p).low
  · refine (Hol.const (0 : K)).congr fun x hx => ?_
    symm
    refine not_ne_iff.mp fun hn => hw ?_
    simpa only [sub_sub_cancel] using
      ((sup hb x hn).wrapAngle_sub (mem_disc.mp hx).price.wrap_angle).high hp

private theorem patch (hf : Ribbon p f) (hb : Band 0 b) :
    Band 0 (fun u => b u * f (mon p * u)) where
  lifts := hb.lifts.mul (((LiftsOn.const _).mul .id).post hf.lifts)
  support _ hn := hb.support _ (mul_ne_zero_iff.mp hn).1
  hol x := (hb.hol x).mul ((hf.hol (mon p * x)).comp (.mul (.const _) .id) fun y hy =>
    mem_disc.mpr (by rw [←mul_sub]; simpa using (Price.mon p).mul_high (mem_disc.mp hy)))

variable [IntegrationTheory]

private theorem tap_tick (hp : 0 < p) (hf : Ribbon p f) (hb : Band 0 b) :
    (2 * K.pi / mon p) * tap (tick p b) f = ∫ᶻ u, b u * f (mon p * u) := by
  have b := patch hf hb
  rw [←circleZ_wrapAngle_div (mon_pos p) b.lifts (small hp b)]
  simp only [mul_div_cancel₀ _ (mon_pos p).ne', hf.periodic.wrapAngle_eq]
  rfl

variable [ElemTheory] [KIPTheory]

-- Measure L² of a local slice using a normalized self-test.

private theorem read_zero (hp : 0 < p) (hf : Ribbon p f)
    (h : ∀ τ, Click p τ → Price (q + p) (tap τ f)) : Price q (f 0) := by
  obtain ⟨b, hb, pb, b0⟩ := mask
  let u x := b x * f (mon p * x)
  have hu := patch hf hb
  suffices Price q (knorm2 u) by
    simpa [b0] using hu.price_of_price_knorm2 this 0
  by_cases h0 : knorm2 u = 0
  · rw [h0]
    exact Price.zero
  let c := (knorm2 u)⁻¹
  let v := c • u
  have hv : Band 0 v := hu.const_smul c
  have pv : Price 0 v := by
    have : knorm2 v = 1 := by
      rw [knorm2_smulK, abs_of_nonneg (inv_nonneg.mpr (knorm2_nonneg _)), inv_mul_cancel₀ h0]
    simpa using hv.price_of_price_knorm2 (b := 0) (by rw [this]; exact Price.one)
  have hz := hv.mul hb
  have r := h _ ⟨tick_ribbon hp hz,
    fun _ => ((pv _).mul (pb _)).mono (by simp),
    0, fun x hn => by simpa using sup hz x hn⟩
  have e : (∫ᶻ x, v x * b x * f (mon p * x)) = knorm2 u := by
    calc
      _ = ∫ᶻ x, c • pairZ (u x) (u x) := by
        simp only [pairZ_k, v, Pi.smul_apply, mul_assoc, smul_mul_assoc]
        rfl
      _ = _ := by
        rw [integralZ_smul, ←KIPTheory.knorm2_sq hu.integrableZ, smul_eq_mul, sq,
          inv_mul_cancel_left₀ h0]
  rw [←e, ←tap_tick hp hf hz]
  exact ((((Price.ofNat 2).mul Price.pi_const).div (ExactPrice.mon p).low).mul r).mono
    (by rarith [])

end Click

@[expose] public section

def roll {A : Type} (a : K) (f : K → A) : K → A := fun x => f (x + a)

@[simp] theorem roll_apply {A : Type} (a : K) (f : K → A) (x) : roll a f x = f (x + a) := rfl

variable {p q : ℝ} {τ f : K → K}

theorem Click.roll (h : Click p τ) (a) : Click p (Mem.roll a τ) := by
  obtain ⟨α, b⟩ := h.support
  refine ⟨h.ribbon.translate a, fun _ => h.price _, α - a, fun ψ hn => ?_⟩
  rw [sub_sub_eq_add_sub]
  exact b _ hn

section
variable [IntegrationTheory]

theorem tap_right_roll (hτ : Ribbon p τ) (hf : Ribbon p f) (a) :
    tap τ (roll a f) = tap (roll (-a) τ) f := by
  have b := (hτ.translate (-a)).mul hf
  simp only [tap_apply, roll_apply]
  rw [←circleZ_translate a b.periodic b.lifts]
  simp

omit [IntegrationTheory] in
theorem tap_left_sub (τ τ' f) : tap (τ - τ') f = tap τ f - tap τ' f := by
  simp only [tap_apply, Pi.sub_apply, sub_mul, integralZ_sub]

variable [ElemTheory] [KIPTheory]

/-- Price from localized tests. -/
theorem tap_read (hp : 0 < p) (hf : Ribbon p f)
    (h : ∀ τ, Click p τ → Price (q + p) (tap τ f)) : Price q f := by
  intro x
  simpa using Click.read_zero hp (hf.translate x) (q := q) (fun τ hτ => by
    change Price _ (tap τ (roll x f))
    rw [tap_right_roll hτ.ribbon hf x]; exact h _ (hτ.roll (-x)))

end

namespace Scene

/-- Recover marked estimates from testing by a family detecting errors
up to a fixed price loss. `arc_of_linear` lets us use the price test
for analyticity (apply to polynomial interpolation errors). -/
private theorem via [ArcTheory] {X A B ι : Type} [AddCommGroup A] [Module K A] [Prices A]
    [Arcs A] [Cart A] [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {S : Scene} {F : K → X → A}
    (U : Submodule K (X → A)) (L : ι → (X → A) →ₗ[K] B)
    (read : ∀ r, ∀ f ∈ U, (∀ i, Price (r + p) (L i f)) → Price r f)
    (h : ∀ t ∈ S.samples, F t ∈ U)
    (hL : ∀ i, S.Mark (q + p) (fun t => L i (F t))) :
    S.Mark q F := by
  have a (i) : BoundArc (q + p) (fun t => L i (S.print F t)) :=
    (hL i).toBoundArc.congr fun t _ => by simp [print]
  have m t (ht : t ∈ delta) : S.print F t ∈ U :=
    U.add_mem (h 0 S.zero_mem) (U.smul_mem _ (U.sub_mem (h _ (S.second_mem ht))
      (h 0 S.zero_mem)))
  refine ⟨?_, fun t ht => read _ _ (m t ht) (fun i => (a i).price t ht)⟩
  intro x
  refine arc_of_linear (fun i => (a i).arc)
    (fun t ht => ⟨_, fun i => (a i).price t ht⟩)
    (fun r => ⟨r + p, fun n t u c ht hu _ hL => ?_⟩)
  simpa using read r _ (U.sub_mem (m t ht)
    (U.sum_mem (t := Finset.univ) fun j _ => U.smul_mem (c j) (m _ (hu j))))
    (by simpa using hL) x

variable [IntegrationTheory] [ArcTheory] [KIPTheory]
  {S : Scene} {w s : ℝ}

omit [ArcTheory] in
private theorem transverse {u : Y → KC} (hu : PhaseBand s w u)
    (h : ∀ b, PhaseBand s w b → Price (-w) b → Price (q + w) (kip2 b u).re) :
    Price q u := by
  have card : Nat.card (Cart.Index Y) = 2 := by
    simpa using card_index_pi_k (Fin 2)
  have sub (r) : r - Nat.card (Cart.Index Y) * w / 2 = r - w := by
    rw [card]
    push_cast
    rarith []
  suffices Price (q + w) (knorm2 u) by
    simpa only [sub, add_sub_cancel_right] using hu.price_of_price_knorm2 this
  by_cases h0 : knorm2 u = 0
  · rw [h0]
    exact Price.zero
  let v := (knorm2 u)⁻¹ • u
  have hv : PhaseBand s w v := hu.const_smul (knorm2 u)⁻¹
  have pv : Price (-w) v := by
    have : knorm2 v = 1 := by
      rw [knorm2_smulK, abs_of_nonneg (inv_nonneg.mpr (knorm2_nonneg _)), inv_mul_cancel₀ h0]
    simpa only [sub, zero_sub] using hv.price_of_price_knorm2
      (b := 0) (by rw [this]; exact Price.one)
  have e : (kip2 v u).re = knorm2 u := by
    rw [kip2_real_left, KC.smul_re, kip2_re,
      ←KIPTheory.knorm2_sq hu.integrableZ, sq, inv_mul_cancel_left₀ h0]
  exact e ▸ h v hv pv

theorem mark_kip {F : K → Y → KC}
    (hu : ∀ t ∈ S.samples, PhaseBand s w (F t))
    (h : ∀ b, PhaseBand s w b → Price (-w) b →
      S.Mark (q + w) (fun t => (kip2 b (F t)).re)) :
    S.Mark q F :=
  via
    { carrier := {u | PhaseBand s w u}
      zero_mem' := PhaseBand.zero
      add_mem' := PhaseBand.add
      smul_mem' := fun c _ h => PhaseBand.const_smul h c }
    (fun b : {b : Y → KC // PhaseBand s w b ∧ Price (-w) b} =>
      KC.reₗ.comp (kip2Linear b.val))
    (fun _ _ h r => transverse h fun b hb pb => r ⟨b, hb, pb⟩)
    hu (fun b => h b.val b.2.1 b.2.2)

variable [ElemTheory]

theorem mark_tap {F : K → K → K}
    (hp : 0 < p) (hu : ∀ t ∈ S.samples, Ribbon p (F t))
    (h : ∀ τ, Click p τ → S.Mark (q + p) (fun t => tap τ (F t))) :
    S.Mark q F :=
  via
    { carrier := {u | Ribbon p u}
      zero_mem' := Ribbon.zero
      add_mem' := Ribbon.add
      smul_mem' := fun c _ h => (Ribbon.const c).mul h }
    (fun τ : {τ // Click p τ} => tap τ.val)
    (fun _ _ h r => tap_read hp h fun τ ht => r ⟨τ, ht⟩)
    hu (fun τ => h τ.val τ.2)

theorem quick_tap {F : K → K → K}
    (hp : 0 < p) (hu : ∀ t ∈ S.samples, Ribbon p (F t))
    (h : ∀ {d} {a : K}, 100 ≤ d → Price d a →
      ∀ τ, Click p τ → S.Mark (q + d + p) (fun t => tap (roll a τ - τ) (F t))) :
    S.Quick q F := by
  intro x y d hd hxy
  let a := x - y
  have r : S.Mark (q + d) (fun t => roll a (F t) - F t) :=
    mark_tap hp (fun t ht => ((hu t ht).translate a).sub (hu t ht)) fun τ ht =>
      (h hd (show Price d (-a) from hxy.neg) τ ht).congr fun t ht' => by
        rw [map_sub, tap_right_roll ht.ribbon (hu t ht'), tap_left_sub]
  simpa [a] using r.apply y

variable [RibbonTheory] {F : K → Pattern KC}

omit [IntegrationTheory] [ArcTheory] [KIPTheory] [ElemTheory] in
private theorem wsp {u : Pattern KC} (hu : Web p w s u) {b} (hb : PhaseBand s w b) :
    Ribbon p (fun ψ => (kip2 b (u ψ)).re) := by
  simp only [kip2_kc]
  exact (((Web.const hb).conj.mul hu).integral_y).re

theorem mark_web (hp : 0 < p)
    (hu : ∀ t ∈ S.samples, Web p w s (F t))
    (h : ∀ b, PhaseBand s w b → Price (-w) b →
      ∀ τ, Click p τ → S.Mark (q + w + p) (fun t => tap τ (fun ψ => (kip2 b (F t ψ)).re))) :
    S.Mark q F :=
  mark_apply.mpr fun ψ =>
    mark_kip (fun t ht => (hu t ht).band ψ) fun b hb pb =>
      (mark_tap hp (fun t ht => wsp (hu t ht) hb) (h b hb pb)).apply ψ

theorem quick_web (hp : 0 < p)
    (hu : ∀ t ∈ S.samples, Web p w s (F t))
    (h : ∀ b, PhaseBand s w b → Price (-w) b →
      ∀ {d} {a : K}, 100 ≤ d → Price d a →
      ∀ τ, Click p τ →
        S.Mark (q + w + d + p) (fun t => tap (roll a τ - τ) (fun ψ => (kip2 b (F t ψ)).re))) :
    S.Quick q F := by
  intro x y d hd hxy
  refine mark_kip (fun t ht => ((hu t ht).band x).sub ((hu t ht).band y)) fun b hb pb => ?_
  simp only [kip2_sub_right, KC.sub_re]
  rw [add_right_comm]
  exact quick_tap hp (fun t ht => wsp (hu t ht) hb) (h b hb pb) hd hxy

end Scene

/-! ## Operations on clicks -/

namespace Click

variable [IntegrationTheory]

private theorem mean {f g : K → K} (h : Lifts f) (hd : ∀ x, HasDifZ f x 1 (g x)) (a b) :
    ∃ x ∈ uIcc a b, f b - f a = g x * (b - a) := by
  rcases lt_trichotomy a b with p|rfl|p
  · obtain ⟨x, b, c⟩ := mean_valueZ p (h.restrict _) (fun x _ => hd x)
    exact ⟨x, mem_uIcc.mpr (.inl ⟨b.1.le, b.2.le⟩), c⟩
  · exact ⟨_, left_mem_uIcc, by simp⟩
  · obtain ⟨x, b, c⟩ := mean_valueZ p (h.restrict _) (fun x _ => hd x)
    exact ⟨x, mem_uIcc.mpr (.inr ⟨b.1.le, b.2.le⟩), by rw [←neg_sub, c, ←mul_neg, neg_sub]⟩

omit [IntegrationTheory] in
private theorem mid (a b : K) : (a + b) / 2 ∈ uIcc a b := by
  rcases le_total a b with h|h
  · rw [uIcc_of_le h]
    constructor <;> linarith only [h]
  · rw [uIcc_of_ge h]
    constructor <;> linarith only [h]

omit [IntegrationTheory] in
private theorem between {a b c d : K} (hc : c ∈ uIcc a b) (hd : d ∈ uIcc c b) :
    c ∈ uIcc a d := by
  rcases mem_uIcc.mp hc with l|l
  · rw [uIcc_of_le l.2] at hd
    exact mem_uIcc.mpr (.inl ⟨l.1, hd.1⟩)
  · rw [uIcc_of_ge l.1] at hd
    exact mem_uIcc.mpr (.inr ⟨hd.2, l.2⟩)

variable [RibbonTheory] {α : K}

-- On a half turn from the center, take the midpoint *value* of
-- the primitive. If nontrivial, the click must be supported at
-- some point between this midpoint and the outer endpoint.

private theorem move (h : Click p τ)
    (ha : ∀ ψ, τ ψ ≠ 0 → Price p (wrapAngle (ψ - α)))
    (x) (hx : |x - α| ≤ K.pi) :
    Price p (primitive τ x - primitive τ α) := by
  let g := primitive τ
  have hg : Lifts g :=
    h.ribbon.saw_ribbon.lifts.add (LiftsOn.id.smul (.const _))
  obtain ⟨z, hz, e⟩ := intermediate_valueZ (hg.restrict _) (mid (g α) (g x))
  obtain ⟨v, hv, ev⟩ := mean hg h.ribbon.hasDifZ_primitive z x
  by_cases hv' : τ v = 0
  · rw [hv', zero_mul, e] at ev
    rw [show primitive τ x - primitive τ α = 0 by
      change g x - g α = 0
      linear_combination 2 * ev]
    exact Price.zero
  have bv := (abs_sub_left_of_mem_uIcc (uIcc_subset_uIcc_right hz hv)).trans hx
  have pz := (ha v hv').of_abs_le ((abs_sub_left_of_mem_uIcc (between hz hv)).trans
    (abs_wrapAngle_eq bv).ge)
  obtain ⟨u, _, eu⟩ := mean hg h.ribbon.hasDifZ_primitive α z
  change Price _ (g x - g α)
  rw [show g x - g α = 2 * (g z - g α) by rw [e]; ring, eu]
  simpa using (Price.ofNat 2).mul ((h.price u).mul pz)

theorem mean_price (h : Click p τ) : Price p (integralZ circleZ τ) := by
  obtain ⟨α, ha⟩ := h.support
  have b := (move h ha (α - K.pi + 2 * K.pi) (by
    rw [show _ - α = K.pi by ring, abs_of_pos K.pi_pos])).sub
    (move h ha (α - K.pi) (by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos K.pi_pos]))
  rw [sub_sub_sub_cancel_right, h.ribbon.primitive_sub,
    boxZ_turn _ h.ribbon.periodic h.ribbon.lifts, smul_eq_mul] at b
  have c : Price 0 (2 * K.pi)⁻¹ := by zprice []
  simpa only [inv_mul_cancel_left₀ K.two_pi_pos.ne', zero_add] using c.mul b

theorem saw_price [GenericTheory] (h : Click p τ) : Price p (saw τ) := by
  obtain ⟨α, ha⟩ := h.support
  have s := h.ribbon.saw_ribbon
  have e x : Price p (saw τ x - saw τ α) := by
    have b := move h ha (α + wrapAngle (x - α)) (by
      rw [add_sub_cancel_left]; exact abs_wrapAngle_le_pi _)
    rw [primitive, primitive, add_sub_add_comm, ←sub_smul, add_sub_cancel_left] at b
    have c := (s.periodic.translate' α).wrapAngle_eq (x - α)
    rw [c, add_sub_cancel] at b
    simpa using b.sub (((price_wrapAngle (x - α)).smul h.mean_price).mono (by simp))
  have b := price_circleZ ((s.lifts.restrict _).sub (.const _)) (fun x _ => e x)
  rw [integralZ_sub, circleZ_const, h.ribbon.mean_saw] at b
  intro x
  simpa using (e x).sub b

end Click

theorem saw_roll (a : K) (τ) : saw (roll a τ) = roll a (saw (A := K) τ) := by
  funext x
  simp only [saw, roll_apply]
  simp only [add_right_comm _ _ a]

theorem saw_sub (τ f) : saw (τ - f) = saw (A := K) τ - saw f := sawLinear.map_sub τ f

namespace Click

variable [IntegrationTheory] [RibbonTheory] {d : ℝ} {a : K}

theorem roll_saw_price (h : Click p τ) (hp : 0 ≤ p) (ha : Price d a) :
    Price d (saw (Mem.roll a τ - τ)) := by
  rw [saw_sub, saw_roll]
  intro x
  obtain ⟨z, _, e⟩ := mean h.ribbon.saw_ribbon.lifts h.ribbon.hasDifZ_saw x (x + a)
  rw [Pi.sub_apply, roll_apply, e, add_sub_cancel_left]
  simpa using ((h.price z).sub (h.mean_price.mono hp)).mul ha

theorem roll_saw_support (h : Click p τ) (hd : p ≤ d) (ha : Price d a) :
    ∃ α, ∀ ψ, Price p (wrapAngle (ψ - α)) ∨ Price (d + p) (saw (Mem.roll a τ - τ) ψ) := by
  obtain ⟨α, b⟩ := h.support
  refine ⟨α, fun x => ?_⟩
  obtain ⟨z, hz, e⟩ := mean h.ribbon.saw_ribbon.lifts h.ribbon.hasDifZ_saw x (x + a)
  by_cases n : τ z = 0
  · right
    rw [saw_sub, saw_roll, Pi.sub_apply, roll_apply, e, add_sub_cancel_left, n, zero_sub, add_comm]
    exact h.mean_price.neg.mul ha
  left
  have w := (ha.mono hd).of_abs_le
    (show |z - x| ≤ |a| by simpa using abs_sub_left_of_mem_uIcc hz)
  simpa using (b z n).wrapAngle_sub w.wrap_angle

omit [IntegrationTheory] [RibbonTheory] in
theorem roll_sub_support (h : Click p τ) (hd : p ≤ d) (ha : Price d a) :
    ∃ α, ∀ ψ, (Mem.roll a τ - τ) ψ ≠ 0 → Price p (wrapAngle (ψ - α)) := by
  obtain ⟨α, b⟩ := h.support
  refine ⟨α, fun x n => ?_⟩
  by_cases e : τ x ≠ 0
  · exact b _ e
  rw [Pi.sub_apply, roll_apply, not_ne_iff.mp e, sub_zero] at n
  simpa only [sub_right_comm _ α a, add_sub_cancel_right] using
    (b _ n).wrapAngle_sub (ha.mono hd).wrap_angle

omit [IntegrationTheory] in
theorem roll_sub_price [ArcTheory] (h : Click p τ) (hp : p < 100)
    (hd : 100 ≤ d) (ha : Price d a) :
    Price (d - p) (Mem.roll a τ - τ) := by
  intro x
  exact (h.ribbon.stroll_difZ hp (h.ribbon.price_deriv h.price) hd
    (show Price d (x + a - x) by simpa using ha)).mono (by rarith [])

end Click
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
