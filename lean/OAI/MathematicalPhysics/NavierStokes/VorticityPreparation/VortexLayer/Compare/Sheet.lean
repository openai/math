module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.ChartTheory
public import OAI.Analysis.AsymptoticField.Symbol.Comp
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Geometry
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac

/-!
# Comparing weak observables on a sheet

Abstract setting for the spatial estimates of Paper I ("Comparison with
the planar Euler launch"). Freeze a time. We have a volume chart, and a
version of the chart read in a transported longitude (the graph). We
integrate fields in physical space by pulling them back to the graph.

We have four scenarios sharing the chart but with their own graph
reparametrizations: two fluids and two parameter values for each.
Compare both fields and variations (implemented by finite differences).
The graph states are already controlled and compared to some precision
on a common interior. Outside, for direct planar launch the impulse is
already tiny. We use no equations of motion here.
-/

open OAI.Analysis.AsymptoticField.Symbol OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Bookkeeping for the comparison with first variation

In comparing the two fluids by changing variables in integrals
(Paper I, "Comparison of induced velocities"), we estimate four integrands.
For each fluid we have parameter 0 and a tiny parameter step `h`.
The estimates take the following form, times a size:

* the values are controlled;
* changes in the parameter are of order `h`;
* changes from one fluid to the other of order `Δ²`, for an allowance `Δ`;
* the mixed difference of order `Δ * h`.

Thus we compare not only values but secants. This only needs two derivatives
of the kernels and of the expressions computing physical positions,
impulses and Jacobians from graph states.

Everything here is pointwise, with subpower losses.
-/

namespace VorticityPreparation.VortexLayer.Compare

open Analysis.AsymptoticField _root_.MeasureTheory Set

section

/-- A face of the comparison square (fluid axis, parameter axis). -/
inductive Face where
| point (j b : Bool)
| step (j : Bool)
| jump (b : Bool)
| mixed

def Face.factor (Δ h : RepresentativeSequence ℝ) : Face → RepresentativeSequence ℝ
  | .point .. => 1
  | .step .. => h
  | .jump .. => Δ ^ 2
  | .mixed => Δ * h

/-- Difference on a face; signed sum of corner values. -/
def Face.delta {E : Type*} [Sub E] (f : Face) (x : Bool → Bool → E) : E :=
  match f with
  | .point j b => x j b
  | .step j => x j true - x j false
  | .jump b => x true b - x false b
  | .mixed => (x true true - x true false) - (x false true - x false false)

variable [Scale] {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The estimates above on the square with comparison allowance `Δ`,
parameter step `h` and overall size `A`. -/
def Grid (Δ h : RepresentativeSequence ℝ) (x : Bool → Bool → RepresentativeSequence E)
    (A : RepresentativeSequence ℝ) : Prop :=
  ∀ f : Face, f.delta x ≼ f.factor Δ h * A

namespace Grid

variable {Δ h A B : RepresentativeSequence ℝ} {x y : Bool → Bool → RepresentativeSequence E}

lemma size (hx : Grid Δ h x A) (j b : Bool) : x j b ≼ A := by
  simpa only [Face.delta, Face.factor, one_mul] using hx (.point j b)

lemma step (hx : Grid Δ h x A) (j : Bool) :
    x j true - x j false ≼ h * A :=
  hx (.step j)

lemma jump (hx : Grid Δ h x A) (b : Bool) :
    x true b - x false b ≼ Δ ^ 2 * A :=
  hx (.jump b)

lemma mixed (hx : Grid Δ h x A) :
    (x true true - x true false) - (x false true - x false false) ≼ Δ * h * A :=
  hx .mixed

lemma mk
    (h₁ : ∀ j b, x j b ≼ A)
    (h₂ : ∀ j, x j true - x j false ≼ h * A)
    (h₃ : ∀ b, x true b - x false b ≼ Δ ^ 2 * A)
    (h₄ : (x true true - x true false) - (x false true - x false false) ≼ Δ * h * A) :
    Grid Δ h x A := by
  intro f; cases f
  · rw [Face.factor, one_mul]; exact h₁ _ _
  · exact h₂ _
  · exact h₃ _
  · exact h₄

lemma weaken (hx : Grid Δ h x A) (hab : A ≼ B) : Grid Δ h x B :=
  fun f => (hx f).trans ((Growth.refl _).mul hab)

lemma add (hx : Grid Δ h x A) (hy : Grid Δ h y A) :
    Grid Δ h (x + y) A := by
  intro f
  have : f.delta (x + y) = f.delta x + f.delta y := by
    cases f <;> simp only [Face.delta, Pi.add_apply] <;> abel
  rw [this]
  exact (hx f).add (hy f)

private lemma smallFactors (hd : Δ ≼ 1) (hh : h ≼ Δ) (f : Face) :
    Δ * h ≼ f.factor Δ h := by
  cases f <;> rw [Face.factor] <;> growth [hd, hh]

lemma of_small (hd : Δ ≼ 1) (hh : h ≼ Δ) (hx : ∀ j b, x j b ≼ Δ * h * A) :
    Grid Δ h x A := by
  intro f
  refine Growth.trans ?_ ((smallFactors hd hh f).mul (Growth.refl A))
  cases f with
  | point => exact hx _ _
  | step | jump => exact (hx _ _).sub (hx _ _)
  | mixed => exact ((hx _ _).sub (hx _ _)).sub ((hx _ _).sub (hx _ _))

lemma perturb (hx : Grid Δ h x A) (hd : Δ ≼ 1) (hh : h ≼ Δ)
    (hxy : ∀ j b, y j b - x j b ≼ Δ * h * A) :
    Grid Δ h y A := by
  have he : Grid Δ h (y - x) A := of_small hd hh hxy
  simpa only [sub_add_cancel] using he.add hx

lemma prod {y : Bool → Bool → RepresentativeSequence F}
    (hx : Grid Δ h x A) (hy : Grid Δ h y A) :
    Grid Δ h (fun j b i => (x j b i, y j b i)) A := by
  intro f
  refine (hx f).add_bound (hy f) (holds_of_all fun i => ?_)
  rw [Prod.norm_def]
  cases f <;> exact max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))

lemma congr (hx : Grid Δ h x A) (e : Ev i, ∀ j b, x j b i = y j b i) :
    Grid Δ h y A := by
  intro f
  apply (hx f).congr
  internal i
  cases f <;> simp only [Face.delta, Pi.sub_apply, e]

lemma smul [NormedSpace ℝ E] (hx : Grid Δ h x A) (c : RepresentativeSequence ℝ) :
    Grid Δ h (fun j b i => c i • x j b i) (c * A) := by
  intro f
  rw [mul_left_comm]
  apply ((Growth.refl c).smul (hx f)).congr
  refine holds_of_all fun i => ?_
  cases f <;> simp only [Face.delta, Pi.sub_apply, smul_sub]

lemma of_row {y : Bool → RepresentativeSequence E} (h₁ : ∀ b, y b ≼ A)
    (h₂ : y true - y false ≼ h * A) :
    Grid Δ h (fun _ => y) A := by
  apply mk (fun _ => h₁) (fun _ => h₂)
  · intro b; rw [sub_self]; exact Growth.zero
  · rw [sub_self]; exact Growth.zero

lemma zero : Grid Δ h (fun _ _ => (0 : RepresentativeSequence E)) A := by
  apply of_row (fun _ => Growth.zero)
  rw [sub_self]
  exact Growth.zero

section Integral

variable {X : Type*} [MeasurableSpace X] [NormedSpace ℝ E]

omit [Scale] in
private lemma integral_delta
    {g : Bool → Bool → X → E} {μ : Measure X}
    (hg : ∀ j b, Integrable (g j b) μ) (f : Face) :
    (∫ y, f.delta (fun j b => g j b y) ∂μ) = f.delta (fun j b => ∫ y, g j b y ∂μ) := by
  cases f with
  | point => rfl
  | step | jump => exact integral_sub (hg _ _) (hg _ _)
  | mixed =>
    simp only [Face.delta]
    rw [integral_sub, integral_sub (hg _ _) (hg _ _), integral_sub (hg _ _) (hg _ _)]
    all_goals exact (hg _ _).sub (hg _ _)

omit [Scale] [NormedSpace ℝ E] in
private lemma delta_apply (g : Bool → Bool → RepresentativeSequence E) (f : Face) (i : ℕ) :
    f.delta g i = f.delta (fun j b => g j b i) := by
  cases f <;> rfl

/-- Integrate estimates of the same form, with a common weight. -/
lemma setIntegral [Nonempty X] {s : RepresentativeSequence (Set X)} {μ : Measure X}
    {w : RepresentativeSequence (X → ℝ)} {g : Bool → Bool → RepresentativeSequence (X → E)}
    (hs : Ev i, MeasurableSet (s i))
    (hw : Ev i, IntegrableOn (w i) (s i) μ)
    (hw₀ : Ev i, ∀ z ∈ s i, 0 ≤ w i z)
    (hw₁ : (fun i => ∫ z in s i, w i z ∂μ) ≼ 1)
    (hg : Ev i, ∀ j b, IntegrableOn (g j b i) (s i) μ)
    (bound : ∀ z : RepresentativeSequence X, (Ev i, z i ∈ s i) →
      Grid Δ h (fun j b i => g j b i (z i)) (fun i => A i * w i (z i))) :
    Grid Δ h (fun j b i => ∫ z in s i, g j b i z ∂μ) A := by
  intro f
  let B := f.factor Δ h * A
  let k (i : ℕ) (z : X) := f.delta (fun j b => g j b i z)
  have hi : (fun i => ∫ z in s i, k i z ∂μ) ≼ B := by
    refine (Growth.setIntegral_mul (A := B) hs hw hw₀ ?_).trans ?_
    · intro z hz
      refine ((bound z hz f).congr ?_).congr_right ?_
      · exact holds_of_all fun i => delta_apply _ _ _
      · exact holds_of_all fun i => (mul_assoc ..).symm
    · simpa only [mul_one] using! (Growth.refl B).mul hw₁
  refine hi.congr ?_
  internal i [hg]
  rw [delta_apply]
  exact integral_delta hg f

end Integral
end Grid

/-! ### Nonlinear expressions -/

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Symbol bounds through two derivatives. -/
abbrev Jet2 (r : RepresentativeSequence ℝ) (f : RepresentativeSequence (E → F))
    (x : RepresentativeSequence E) (A : RepresentativeSequence ℝ) : Prop :=
  GJetAt (.upto 2) 2 r f x A

omit [Scale] in
lemma one_mem_two : 1 ∈ Depth.upto 2 := holds_of_all fun _ => Nat.le_succ 1

omit [Scale] in
lemma unit_nonzero : Ev i, (1 : RepresentativeSequence ℝ) i ≠ 0 := holds_of_all fun _ => one_ne_zero

private lemma lip {A : RepresentativeSequence ℝ}
    {f : RepresentativeSequence (E → F)} {d : Depth} (hd : 1 ∈ d)
    (hf : ∀ z : RepresentativeSequence E, z ≼ 1 → GJetAt d 2 1 f z A)
    {x y : RepresentativeSequence E} (hx : x ≼ 1) (hy : y ≼ 1)
      {B : RepresentativeSequence ℝ} (h : y - x ≼ B * 1) :
    (fun i => f i (y i) - f i (x i)) ≼ B * A :=
  (HAt.lipschitz_segment (fun z hz => (hf z (Growth.segment hx hy hz)).toHAt)
    hd unit_nonzero).trans (by growth [h])

/-- The four-corner estimate. For the mixed difference freeze one parameter
increment and then correct to the other using the input mixed bound. -/
lemma Grid.map {Δ h A : RepresentativeSequence ℝ}
    {x : Bool → Bool → RepresentativeSequence E} {f : RepresentativeSequence (E → F)}
    (hx : Grid Δ h x 1) (hd : Δ ≼ 1) (hh : h ≼ Δ)
    (hf : ∀ z : RepresentativeSequence E, z ≼ 1 → Jet2 1 f z A) :
    Grid Δ h (fun j b i => f i (x j b i)) A := by
  refine Grid.mk (fun j b => (hf _ (hx.size j b)).value)
    (fun j => lip one_mem_two hf (hx.size _ _) (hx.size _ _) (hx.step j))
    (fun b => lip one_mem_two hf (hx.size _ _) (hx.size _ _) (hx.jump b)) ?_

  let a := x false true - x false false
  have ha : a ≼ h := by simpa only [mul_one] using hx.step false
  let g i z := f i (z + a i) - f i z
  have hg (z) (hz : z ≼ 1) : GJetAt (.upto 1) 2 1 g z (A / 1 * h) := by
    refine HAt.id.comp_diff (d' := .upto 2) (GJetAt.const ha) (hh.trans hd)
      unit_nonzero ?_ ?_
    · exact fun k hk => hk.mono fun _ h => Nat.succ_le_succ h
    · intro t ht
      apply fun h => (hf _ h).toHAt
      simp only [uIcc_of_le zero_le_one, mem_Icc] at ht
      growth [hz, ht, ha, hh, hd]
  have move := lip (Depth.mem_upto_self 1) hg (hx.size _ _) (hx.size _ _) (hx.jump false)
  have error : x true true - (x true false + a) ≼ Δ * h * 1 := by
    rw [← sub_sub]
    exact hx.mixed
  have correction := lip one_mem_two hf
    ((hx.size _ _).add (ha.trans (hh.trans hd))) (hx.size _ _) error
  refine (correction.add (move.trans (by growth [hd]))).congr (holds_of_all fun i => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, g, a, add_sub_cancel]
  abel

end

/-! ## Sheet hypotheses -/

/-- Geometry data and an interior region in labels. Only used at one time `t`.
The chart's depth is `R`, its geometry budget `K`, torus period `L`. -/
structure Sheet where
  fr : Frame
  I : Set ℝ
  t : ℝ
  K : ℝ
  L : ℝ
  region : Set R3

namespace Sheet

variable (s : Sheet)

abbrev R := s.fr.R s.t

def cell : Set R3 := perBox s.L
def core : Set R3 := s.fr.F s.t '' s.region
def labels : Set R3 := fund s.region s.fr.per

structure Fits : Prop where
  time : s.t ∈ s.I
  bounds : ChartBound s.fr.toChart s.I s.K
  fits : ChartFits s.fr.toChart s.I s.L
  region : Vertical s.fr.toChart s.region
  frame : s.fr.fast = false

/-! Functions of state values. -/

/-- Physical position (computed from the shift in the state). -/
def place (x : R3) (u : GS) := s.fr.F s.t (s.fr.flat s.t x u)

def offset (x : R3) (u : GS) := s.R • (s.place x u - s.fr.F s.t x)

/-- Chart differential in depth axes. -/
def axes (x : R3) (u : GS) := s.fr.L s.t (s.fr.flat s.t x u)

/-- Change of variables factor for integrals. -/
def jac (u : GS) := invJ (s.fr.c s.t)⁻¹ u

/-- Physical impulse reconstructed from the state. -/
def imp (x : R3) (u : GS) :=
  (s.R ^ 2)⁻¹ • transp (s.axes x u).inverse (GS.m u)

end Sheet

/-- Fields for one scenario (e.g. Euler, parameter zero): state in labels,
impulse and vorticity in physical space. -/
structure Sample where
  g : R3 → GS
  m : R3 → R3
  ω : R3 → R3

/-- One scenario: hypotheses of change of variables on the core. -/
structure Sample.On (a : Sample) (s : Sheet) : Prop where
  reg : ContDiff ℝ 1 a.m
  period : IsPer s.L a.m
  identity : curl a.m = a.ω
  chg : Chg s.labels s.core (fun x => s.place x (a.g x)) (fun x => s.jac (a.g x))
  impulse : ∀ x ∈ s.region, a.m (s.place x (a.g x)) = s.imp x (a.g x)

/-! ## Sequence assumptions -/

abbrev depth (s : RepresentativeSequence Sheet) : RepresentativeSequence ℝ := fun i => (s i).R

/-- Deep cheap geometry. -/
structure Background [Scale] (s : RepresentativeSequence Sheet) : Prop where
  fit : Ev i, (s i).Fits
  cheap : (fun i => (s i).K) ≼ 1
  deep : (1 : RepresentativeSequence ℝ) ≺ depth s

/-- The error allowance is Δ² for values, Δ for variations; h is the parameter step.
Interior state comparisons; tiny impulse on the exterior. -/
structure Compared [Scale] (s : RepresentativeSequence Sheet)
    (a : Bool → Bool → RepresentativeSequence Sample) (Δ h : RepresentativeSequence ℝ) : Prop
    extends Background s where
  ok : Ev i, ∀ j b, (a j b i).On (s i)
  allowance : Δ ≼ 1
  step : h ≼ Δ
  state (x : RepresentativeSequence R3) (hx : Ev i, x i ∈ (s i).region) :
    Grid Δ h (fun j b i => (a j b i).g (x i)) 1
  exterior (y : RepresentativeSequence R3) (hy : Ev i, y i ∈ (s i).cell \ (s i).core) (j b : Bool) :
    (fun i => (a j b i).m (y i)) ≼ Δ * h / depth s ^ 2

/-- An observation where longitude shifts stay in the chart. -/
structure Valid (s : RepresentativeSequence Sheet) (x : RepresentativeSequence R3) : Prop where
  dom : Ev i, x i ∈ (s i).fr.dom
  flat : Ev i, ∀ u, (s i).fr.flat (s i).t (x i) u ∈ (s i).fr.dom

namespace Sheet.Fits

variable {s : Sheet} (hf : s.Fits)
include hf

lemma chg : Chg s.labels s.core (s.fr.F s.t) (fun _ => 1) :=
  hf.region.chg_flat hf.bounds.toIsChart hf.time

lemma sub : s.core ⊆ s.cell := by
  rintro _ ⟨x, hx, rfl⟩
  exact hf.fits.mem_box_F hf.time (hf.region.sub hx)

lemma depth_one : 1 ≤ s.R := hf.bounds.R_one _ hf.time
lemma pos : 0 < s.R := zero_lt_one.trans_le hf.depth_one

lemma place_eq (x : R3) (u : GS) :
    s.place x u = s.fr.F s.t x + s.R⁻¹ • s.offset x u := by
  rw [offset, inv_smul_smul₀ hf.pos.ne', add_sub_cancel]

end Sheet.Fits

namespace Background

variable [Scale] {s : RepresentativeSequence Sheet} (hs : Background s)
include hs

lemma Rpos : Ev i, 0 < depth s i := hs.fit.mono fun _ h => h.pos

lemma Kone : Ev i, 1 ≤ (s i).K := hs.fit.mono fun _ h => h.bounds.one

lemma valid_cyl {x : RepresentativeSequence R3} (xcyl : Ev i, ∀ d : ℝ, x i + d • ez ∈ (s i).fr.dom) :
    Valid s x := by
  constructor
  · exact xcyl.mono fun _ hx => by simpa only [zero_smul, add_zero] using hx 0
  have h := hs.fit
  internal i
  intro u
  rw [Frame.flat, h.frame, ite_eq_right (by decide), sub_eq_add_neg, ← neg_smul]
  exact xcyl _

lemma valid {x : RepresentativeSequence R3} (hx : Ev i, x i ∈ (s i).region) : Valid s x := by
  apply hs.valid_cyl
  have h := hs.fit
  internal i
  exact fun d => h.region.sub (h.region.shift _ hx d)

end Background

/-- Conditions on the splitting radius. -/
structure Split [Scale] (s : RepresentativeSequence Sheet) (r : RepresentativeSequence ℝ) : Prop where
  interval : Ev i, 0 < r i ∧ r i ≤ (s i).L
  lower : (depth s)⁻¹ ≼ r
  log : (fun i => Real.log (2 * (s i).L / r i)) ≼ 1

end VorticityPreparation.VortexLayer.Compare

end

end OAI.MathematicalPhysics.NavierStokes
