module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Fabric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAlmanac

/-!
# Applying multilinear responses to joint profiles

Terminology for F.D6–8 (the tensor step). See also `Fabric`.
The separated inputs to a response such as

* `a : (Part → YT → KC) → KC`, or
* `a : (YT → KC) → (XT → KC) → KC`

are compact profiles on the intercept or spacetime box. The first kind models an
edge payment: one profile per part, at its leg of the specified edge. The second
models using a missing equation correction. Any polarization choices, output
components etc. are fixed outside `a`. We need these responses extended to joint
inputs (`extW`, multiple intercept arguments, or `extK`, spacetime times one
intercept). Joint inputs thus play the role of tensors.

Use cardinal Fourier modes, packaged as a sampler. `evalW` and `evalK` are
simply the results of expanding the joint inputs into table sums of separated
modes and applying the multilinear response inside. These are the formulas for
`extW`, `extK` whenever the sampler expands the inputs exactly and the response
obeys the indicated laws. Exactness is in the zoom field; we define the
extensions using an arbitrary sampler that works.

In this file, definitions only.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Tensor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Place Function Filter

section

variable [Zoom] {P A A' : Type} [Reps A A']

/-- Fixed-parameter analogue of `Comfy`. -/
structure Fit (b : Box P A) (p : P) (f : A → KC) : Prop where
  lift : Lifts f
  arc {x} : b.tests.walk x → Arc fun r => f (x r)
  tie {x y} : b.tests.tie x y → f x = f y
  supp {x} : f x ≠ 0 → b.fits p x

/-- Linearity in one slot. Used alongside joint liftability in all slots. -/
structure Slot (b : Box P A) (p : P) (a : (A → KC) → KC) : Prop where
  mul {f} : Fit b p f → ∀ c : KC, a (c • f) = c * a f
  tab (J : Tablet) {f : J → A → KC} :
    Lifts (uncurry f) → (∀ j, Fit b p (f j)) →
      a (fun x => ∫ᶻ j, f j x ∂tabZ J) = ∫ᶻ j, a (f j) ∂tabZ J

end

variable [Zoom] {d : Dim} {k : Kind} {P : Type} (l : Layout d k P)

abbrev KernelW (d : Dim) := (d.Part → YT → KC) → KC
abbrev KernelK := (YT → KC) → (XT → KC) → KC

abbrev Fits (p : P) (e : d.Edge k) (f : d.Part → YT → KC) :=
  ∀ v, Fit (l.Y (d.hit e v)) p (f v)

structure SoundW (p : P) (e : d.Edge k) (a : KernelW d) : Prop where
  slot {f} : Fits l p e f → ∀ v, Slot (l.Y (d.hit e v)) p (fun g => a (update f v g))
  lifts (J : Tablet) {f : d.Part → J → YT → KC} :
    (∀ v, Lifts (uncurry (f v))) → (∀ j, Fits l p e fun v => f v j) →
      Lifts fun j => a (fun v => f v j)

structure SoundK (p : P) (i : d.Leg k) (a : KernelK) : Prop where
  left {g} : Fit l.X p g → Slot (l.Y i) p (fun f => a f g)
  right {f} : Fit (l.Y i) p f → Slot l.X p (a f)

  lifts (J : Tablet) {f : J → YT → KC} {g : J → XT → KC} :
    Lifts (uncurry f) → Lifts (uncurry g) →
    (∀ j, Fit (l.Y i) p (f j)) → (∀ j, Fit l.X p (g j)) →
      Lifts fun j => a (f j) (g j)

variable {P' : Type} [Reps P P']

/-- The additional slow-dependence test respects table sums. -/
def Fluent (s : Tracks P) : Prop :=
  ∀ (J : Tablet) {f : P → J → KC}, Lifts (uncurry f) →
    ∀ {p}, s.plot p → (∀ j, s.code.ok fun z => f (p z) j) →
      s.code.ok fun z => ∫ᶻ j, f (p z) j ∂tabZ J

/-- Layout supports the sampling argument with a given cost per intercept. -/
structure Setup (fee : ℝ) : Prop where
  compact : CompactZ (Set.univ : Set P)
  discrete : l.tests.toTests = .discrete _
  fluent : Fluent l.tests
  mark : ∀ i, Lifts (l.mark i)
  plots : ∀ i {p}, l.tests.plot p → ∀ z z', l.mark i (p z) = l.mark i (p z')
  spot : l.widths.spot ≤ l.widths.x
  pulse : l.widths.pulse ≤ l.widths.b
  mesh :
    ∃ (f μ : K) (q r : ℝ), 0 ≤ q ∧ 0 ≤ r ∧ Price 0 μ ∧ Price (-q) f ∧ Low r f ∧
      (l.passive.walk = (Tests.boxK fun _ => q).walk) ∧
      (∀ u v, l.passive.tie u v ↔ Round f μ (u 1 - v 1) (u 0 - v 0)) ∧
      (l.widths.x - l.widths.spot) + (l.widths.b - l.widths.pulse) + ((q+r)+q) ≤ fee

open Classical in
/-- A system of interpolation nodes and modes, on each intercept. The dependence
on parameters is through the mark. -/
structure Sampler where
  J : Tablet
  node : d.Leg k → P → J → YT
  mode : d.Leg k → P → J → YT → KC
  nonempty : Nonempty J
  lift_node (i) : Lifts (uncurry (node i))
  lift_mode (i) : Lifts (fun z : P × J × YT => mode i z.1 z.2.1 z.2.2)
  comfy (i j) : Comfy l.tests (l.Y i) (fun p => mode i p j)
  price (i p j) : Price 0 (mode i p j)
  node_eq (i) {p p'} : l.mark i p = l.mark i p' → node i p = node i p'
  mode_eq (i) {p p'} : l.mark i p = l.mark i p' → mode i p = mode i p'
  cardinal (i p j j') : mode i p j (node i p j') = if j = j' then 1 else 0

variable {l}

section
variable (s : Sampler l)

def Sampler.nodes (e : d.Edge k) (p : P) (j : d.Part → s.J) (v : d.Part) : YT :=
  s.node (d.hit e v) p (j v)

def Sampler.modes (e : d.Edge k) (p : P) (j : d.Part → s.J) (v : d.Part) : YT → KC :=
  s.mode (d.hit e v) p (j v)

def SampW (p : P) (e : d.Edge k) (w : (d.Part → YT) → KC) : Prop :=
  ∀ z, w z = ∫ᶻ j, w (s.nodes e p j) * (∏ v, s.modes e p j v (z v)) ∂tabZ _

def SampK (p : P) (i : d.Leg k) (g : XT × YT → KC) : Prop :=
  ∀ x y, g (x,y) = ∫ᶻ j, s.mode i p j y * g (x, s.node i p j) ∂tabZ _

def evalW (p : P) (e : d.Edge k) (a : KernelW d) (w : (d.Part → YT) → KC) : KC :=
  ∫ᶻ j, w (s.nodes e p j) * a (s.modes e p j) ∂tabZ _

def evalK (p : P) (i : d.Leg k) (a : KernelK) (g : XT × YT → KC) : KC :=
  ∫ᶻ j, a (s.mode i p j) (fun x => g (x, s.node i p j)) ∂tabZ _

end

variable (l)

open Classical in
def extW (p : P) (e : d.Edge k) (a : KernelW d) (w : (d.Part → YT) → KC) : KC :=
  if w = 0 then 0 else
  if h : ∃ s : Sampler l, SampW s p e w then evalW h.choose p e a w else 0

open Classical in
def extK (p : P) (i : d.Leg k) (a : KernelK) (g : XT × YT → KC) : KC :=
  if g = 0 then 0 else
  if h : ∃ s : Sampler l, SampK s p i g then evalK h.choose p i a g else 0

@[simp] theorem extW_zero (p : P) (e : d.Edge k) (a : KernelW d) : extW l p e a 0 = 0 :=
  ite_eq_left rfl

@[simp] theorem extK_zero (p : P) (i : d.Leg k) (a : KernelK) : extK l p i a 0 = 0 :=
  ite_eq_left rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Tensor
