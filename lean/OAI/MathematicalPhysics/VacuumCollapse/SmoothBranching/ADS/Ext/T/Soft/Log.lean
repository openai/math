module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanWidth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonKVec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs

/-!
# Newton potentials on the meridian plane

We use these in ADS for the soft gravitational fields of the rings (including
their dipole tests and the private pupil), and to formulate the log interaction
in the vortex problem.

`pot f` is the potential of a compactly supported source `f`: the integral of
`kernel (x - y) • f y` (log distance, *including* the factor 1/(2π)).
As the singular kernel doesn't lift we define this in polar coordinates, as in
`Wave.Mem.Menu`. All applications are to integrable (in particular liftable)
sources where it's also a regularization limit. We have linearity even off
this domain.

`LogTheory`: laws and estimates. See in particular `Pot.Gain` for the price gains at
value and gradient level for thin annular support (no angular regularity needed).
The Hessian estimate is at exact price, no cost from the small analytic width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

section
variable [Zoom]

def kernel (x : KV 2) : K :=
  K.log (x ⬝ᵥ x) / (4 * K.pi)

namespace Pot

/-- Regularized kernel. -/
def screen (s : K) (x : KV 2) : K :=
  K.log (s^2 + x ⬝ᵥ x) / (4 * K.pi)

/-- Signed polar chart. -/
def polar (r θ : K) : KV 2 := fun i =>
  if i.val == 0 then r * K.cos θ else r * K.sin θ

end Pot

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

def Pot.approx (s : K) (f : KV 2 → A) (x : KV 2) : A :=
  ∫ᶻ y, screen s (x - y) • f y

-- Seal the double integral to avoid expensive accidental unfolding.

private opaque Pot.pack :
    {N : (KV 2 → A) → KV 2 → A // N = fun f x =>
      (2 * K.pi)⁻¹ • ∫ᶻ r, (|r| * K.log |r| / 2) •
        ∫ᶻ θ in 0..2*K.pi, f (x - polar r θ)} :=
  ⟨_, rfl⟩

@[no_expose] def pot (f : KV 2 → A) (x : KV 2) : A := Pot.pack.val f x

lemma pot_eq (f : KV 2 → A) (x : KV 2) :
    pot f x = (2 * K.pi)⁻¹ • ∫ᶻ r, (|r| * K.log |r| / 2) •
      ∫ᶻ θ in 0..2*K.pi, f (x - Pot.polar r θ) :=
  congrFun (congrFun Pot.pack.property f) x

lemma pot_translate (f : KV 2 → A) (c x : KV 2) :
    pot (fun y => f (y + c)) x = pot f (x + c) := by
  simp only [pot_eq, sub_add_eq_add_sub]

lemma pot_map (f : KV 2 → A) (L : A →ₗ[K] B) (x : KV 2) :
    pot (fun y => L (f y)) x = L (pot f x) := by
  simp only [pot_eq, map_integralZ, map_smul]

lemma pot_add (f g : KV 2 → A) (x : KV 2) :
    pot (fun y => f y + g y) x = pot f x + pot g x := by
  simp only [pot_eq, smul_add, integralZ_add]

lemma pot_smul (a : K) (f : KV 2 → A) (x : KV 2) :
    pot (fun y => a • f y) x = a • pot f x :=
  pot_map (B:=A) f (a • LinearMap.id) x

lemma pot_smul_const (f : KV 2 → K) (a : A) (x : KV 2) :
    pot (fun y => f y • a) x = pot f x • a :=
  pot_map f (LinearMap.toSpanSingleton K A a) x

lemma coord_pot (f : KV 2 → A) (x : KV 2) (i : Cart.Index A) :
    Cart.coord (pot f x) i = pot (fun y => Cart.coord (f y) i) x :=
  (pot_map f ((LinearMap.proj i).comp Cart.coord.toLinearMap) x).symm

lemma pot_apply {ι : Type} [Finite ι] (f : KV 2 → ι → A) (x : KV 2) (i : ι) :
    pot f x i = pot (fun y => f y i) x :=
  (pot_map f (LinearMap.proj i) x).symm

def potAt (x : KV 2) : (KV 2 → A) →ₗ[K] A where
  toFun f := pot f x
  map_add' f g := pot_add f g x
  map_smul' a f := pot_smul a f x

lemma potAt_apply (x : KV 2) (f : KV 2 → A) : potAt x f = pot f x := rfl

@[simp] lemma pot_zero (x : KV 2) : pot (fun _ => (0 : A)) x = 0 :=
  map_zero (potAt (A:=A) x)

lemma pot_neg (f : KV 2 → A) (x : KV 2) : pot (fun y => - f y) x = - pot f x :=
  map_neg (potAt x) f

lemma pot_sub (f g : KV 2 → A) (x : KV 2) :
    pot (fun y => f y - g y) x = pot f x - pot g x :=
  map_sub (potAt x) f g

lemma pot_sum {ι : Type*} (s : Finset ι) (f : ι → KV 2 → A) (x : KV 2) :
    pot (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, pot (f i) x := by
  simp only [← potAt_apply, ← Finset.sum_apply, map_sum]

end

section
variable [Zoom]

def lap2 {A : Type} [AddCommGroup A] [Module K A] [Prices A]
    (f : KV 2 → A) (x : KV 2) : A :=
  ∑ i : Fin 2, difZ (fun y => difZ f y (Pi.single i 1)) x (Pi.single i 1)

namespace Pot

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {R : Type} [Reps A R]

/-- Price budgets for a source. Includes its far estimate by a point source. -/
structure Gain (f : KV 2 → A) (a b : ℝ) : Prop where
  mass : Price a (∫ᶻ y, f y)
  value (x) : Price a (pot f x)
  slope (hs : SmoothZ f Set.univ) (x) {v} (hv : Price 0 v) :
    Price b (difZ (pot f) x v)
  far {c : KV 2} {r} (hsupp : ∀ y, f y ≠ 0 → Price r (y - c))
    {x t} (hx : Low t (x - c)) :
    Price (a+r-t) (pot f x - kernel (x - c) • ∫ᶻ y, f y)

/-- Laws for each integrable source. -/
structure Laws (f : KV 2 → A) : Prop where
  approx_limit (x) :
    Convs (fun n => approx (mon n) f x) (pot f x)
  off {x : KV 2} {w} (h : ∀ y, f y ≠ 0 → Low w (x - y)) :
    pot f x = ∫ᶻ y, kernel (x - y) • f y
  hol_off {x : KV 2} {w} (h : ∀ y, f y ≠ 0 → Low w (x - y)) :
    Hol (pot f) (disc w x)
  lifts : Lifts (pot f)
  scale {t : K} (ht : t ≠ 0) (x : KV 2) :
    t^2 • pot (fun y => f (t • y)) x =
      pot f (t • x) - (K.log t / (2 * K.pi)) • ∫ᶻ y, f y
  orthogonal (L : KV 2 →ₗ[K] KV 2) (hL : ∀ y, L y ⬝ᵥ L y = y ⬝ᵥ y) (x) :
    pot (fun y => f (L y)) x = pot f (L x)
  reciprocity {g : KV 2 → K} (hg : IntegrableZ g volumeZ) :
    (∫ᶻ x, g x • pot f x) = ∫ᶻ y, pot g y • f y
  regular {w} (hw : RegularZ w f Set.univ) :
    RegularZ w (pot f) Set.univ
  dif (hs : SmoothZ f Set.univ) (x v) :
    difZ (pot f) x v = pot (fun y => difZ f y v) x
  lap (hs : SmoothZ f Set.univ) (x) :
    lap2 (pot f) x = f x
  pot_lap (hs : SmoothZ f Set.univ) (x) :
    pot (lap2 f) x = f x
  hessian (hs : SmoothZ f Set.univ) {p} (hp : ∀ y, Price p (f y))
    (x) {v u} (hv : Price 0 v) (hu : Price 0 u) :
    Price p (difZ (fun z => difZ (pot f) z v) x u)
  ball {p} (hp : ∀ y, Price p (f y)) {c : KV 2} {a}
    (hsupp : ∀ y, f y ≠ 0 → Price a (y - c)) :
    Gain f (p+2*a) (p+a)
  ring {p} (hp : ∀ y, Price p (f y)) {a} (ha : 0 ≤ a)
    (hsupp : ∀ y, f y ≠ 0 → Price a (y ⬝ᵥ y - 1)) :
    Gain f (p+a) (p+a)

end Pot
end

class LogTheory : Prop where
  pot_laws [Zoom] {A R : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {f : KV 2 → A} :
    IntegrableZ f volumeZ → Pot.Laws f
  arc_pot [Zoom] {A R : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {f : K → KV 2 → A}
    (ha : ∀ y, Arc (fun t => f t y)) (hi : ∀ t ∈ delta, IntegrableZ (f t) volumeZ) (x) :
    Arc (fun t => pot (f t) x)
  dif_pot [Zoom] {A R : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {f : K → KV 2 → A}
    (ha : ∀ y, Arc (fun t => f t y)) (hi : ∀ t ∈ delta, IntegrableZ (f t) volumeZ)
    {t} (ht : t ∈ delta) (v x) :
    difZ (fun s => pot (f s) x) t v = pot (fun y => difZ (fun s => f s y) t v) x
  liftsOn_pot [Zoom] {A R : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {P Q : Type} [Reps P Q] {U : Set P} {f : P → KV 2 → A}
    (hl : LiftsOn (Function.uncurry f) (U ×ˢ Set.univ))
    {a} (hsupp : ∀ t ∈ U, ∀ y, f t y ≠ 0 → Price a y) :
    LiftsOn (fun z => pot (f z.1) z.2) (U ×ˢ Set.univ)
  price_kernel [Zoom] (x) : Price 0 (kernel x)
  hol_kernel [Zoom] {x : KV 2} {w} (hx : Low w x) :
    Hol kernel (disc w x)
  dif_kernel [Zoom] {x : KV 2} (hx : x ≠ 0) (v) :
    difZ kernel x v = (x ⬝ᵥ v) / (x ⬝ᵥ x) / (2 * K.pi)
  price_integral_weight [Zoom] {A R : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {f : K → A} (hi : IntegrableZ f volumeZ) {p} {b : K}
    (hp : ∀ y, Price p ((y - b) • f y)) :
    Price p (∫ᶻ y, f y)

export LogTheory
  (pot_laws arc_pot dif_pot liftsOn_pot price_kernel hol_kernel dif_kernel price_integral_weight)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft
