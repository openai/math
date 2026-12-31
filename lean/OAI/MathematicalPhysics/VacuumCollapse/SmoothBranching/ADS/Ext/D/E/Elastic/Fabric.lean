module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonKVec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Shape
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Spaces of compact profiles

A small amount of shared language for F.D5,6,8 (compact control in the
axial reduction). In a transaction, launch profiles along several legs
of an edge. The response is multilinear, and we want to extend to joint
inputs (the W tensors). Passive arguments are carried as well, with
independent copies in joint profiles. This file describes the needed
spaces.

Active variables: in the slot, spacetime `x=(b,X,s)`; off the legs, free
intercept arguments `y` (two coordinates). Both have compact support
conditions. Passive variables `(T,v)` have periodic decks. There are also
parameters `P`: for example which slot, which tag values (cf. F.D6).

`Tests` describe the two kinds of motion under which profiles are
respectively analytic (arc sense) and invariant. `Widths` the scales
for analyticity windows and for support. `Box` takes care of the
products to handle joint profiles and their support requirements.
`Comfy` the resulting profile condition: these three, plus liftability.
`Layout` packages box centers/tolerances in the nomenclature used later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open ZoomCalc Ultra

variable [Zoom]

abbrev X3 := KV 3
abbrev Y2 := KV 2
abbrev TV := KV 2
abbrev XT := X3 × TV
abbrev YT := Y2 × TV

structure Tests (A : Type) where
  walk : (K → A) → Prop
  tie : A → A → Prop
  const (x : A) : walk (fun _ => x)
  self (x : A) : tie x x

namespace Tests

variable {A B : Type}

def discrete (A : Type) : Tests A where
  walk f := f = fun _ => f 0
  tie := Eq
  const _ := rfl
  self _ := rfl

def mkWalk (walk : (K → A) → Prop) (const : ∀ x, walk (fun _ => x)) : Tests A :=
  ⟨walk, Eq, const, fun _ => rfl⟩

def discK (w : ℝ) : Tests K :=
  mkWalk (fun x => Arc x ∧ ∀ t ∈ delta, High w (x t - x 0))
    fun x => ⟨.const _, fun t _ => by rw [sub_self]; exact .zero⟩

def prod (s : Tests A) (t : Tests B) : Tests (A × B) where
  walk f := s.walk (fun x => (f x).1) ∧ t.walk (fun x => (f x).2)
  tie x y := s.tie x.1 y.1 ∧ t.tie x.2 y.2
  const _ := ⟨s.const _, t.const _⟩
  self _ := ⟨s.self _, t.self _⟩

def pi {ι : Type} {A : ι → Type} (s : ∀ i, Tests (A i)) : Tests (∀ i, A i) where
  walk f := ∀ i, (s i).walk fun x => f x i
  tie x y := ∀ i, (s i).tie (x i) (y i)
  const _ i := (s i).const _
  self _ i := (s i).self _

def boxK {ι : Type} (w : ι → ℝ) : Tests (ι → K) :=
  let t := pi (fun i => discK (w i))
  mkWalk t.walk t.const

end Tests

/-- Boxes for support (allowed to depend on parameters), and tests (uniform). -/
structure Box (P A : Type) where
  tests : Tests A
  fits : P → A → Prop

namespace Box

variable {P A B : Type}

def prod (s : Box P A) (t : Box P B) : Box P (A × B) where
  tests := s.tests.prod t.tests
  fits p x := s.fits p x.1 ∧ t.fits p x.2

def pi {ι : Type} {A : ι → Type} (s : ∀ i, Box P (A i)) : Box P (∀ i, A i) where
  tests := Tests.pi (fun i => (s i).tests)
  fits p x := ∀ i, (s i).fits p (x i)

def boxK {ι : Type} (width radius : ι → ℝ) (center : P → ι → K) : Box P (ι → K) where
  tests := Tests.boxK width
  fits p x := ∀ i, Price (radius i) (x i - center p i)

def free (t : Tests A) : Box P A := ⟨t, fun _ _ => True⟩

end Box

set_option linter.dupNamespace false in
/-- An optional additional slow-profile test, e.g. for dependence on one of
the hidden tags in D6 by arbitrary accuracy of polynomial interpolation. -/
structure Code where
  D : Type
  ok : (D → KC) → Prop
  const (a) : ok fun _ => a
  add {f g} : ok f → ok g → ok (f + g)
  mul {f g} : ok f → ok g → ok (f * g)
  neg {f} : ok f → ok (-f)
  close {f} : (∀ p, ∃ g, ok g ∧ Price p (f - g)) → ok f

/-- Parameter tests. The code applies on indicated slices, at *fixed* points
of the active and passive variables. -/
structure Tracks (P : Type) extends Tests P where
  code : Code
  plot : (code.D → P) → Prop

/-- Add independent parameters, frozen during code tests. -/
def Tracks.join {P Q : Type} (s : Tracks P) (t : Tests Q) : Tracks (P × Q) where
  toTests := s.toTests.prod t
  code := s.code
  plot z := ∃ p q, s.plot p ∧ z = fun d => (p d, q)

/-- A compact, liftable, regular profile. -/
structure Comfy {P A P' A' : Type} [Reps P P'] [Reps A A']
    (s : Tracks P) (t : Box P A) (f : P → A → KC) : Prop where
  lift : Lifts (Function.uncurry f)
  arc {p : K → P} {x : K → A} :
    s.walk p → t.tests.walk x → Arc fun r => f (p r) (x r)
  tie {p p' : P} {x x' : A} :
    s.tie p p' → t.tests.tie x x' → f p x = f p' x'
  supp {p x} : f p x ≠ 0 → t.fits p x
  slow : ∀ {p} (x : A), s.plot p → s.code.ok fun d => f (p d) x

/-- Active widths and support radii exponents. -/
structure Widths where
  -- regularity
  x : ℝ
  b : ℝ
  -- support
  spot : ℝ
  pulse : ℝ

namespace Widths
open scoped Matrix
variable (w : Widths) {P : Type}

def X (center : P → X3) : Box P X3 :=
  .boxK ![w.b, w.x, w.x] ![w.pulse, w.spot, w.spot] center

def Y (center : P → Y2) : Box P Y2 :=
  .boxK ![w.x, w.b] ![w.spot, w.pulse] center

end Widths

open Place

/-- A configuration of spots in slot space and in intercept space, and tests
for the parameter space. -/
structure Pattern (d : Dim) (k : Kind) (P : Type) where
  widths : Widths
  center : P → X3
  mark : d.Leg k → P → Y2
  tests : Tracks P

/-- Include a passive space as well, with its periods. -/
structure Layout (d : Dim) (k : Kind) (P : Type) extends Pattern d k P where
  passive : Tests TV

namespace Pattern

variable {d : Dim} {k : Kind} {P : Type} (l : Pattern d k P)

def x : Box P X3 := l.widths.X l.center
def y (i : d.Leg k) : Box P Y2 := l.widths.Y (l.mark i)
def e (e : d.Edge k) : Box P (d.Part → Y2) := Box.pi (fun j => l.y (d.hit e j))
def m (i : d.Leg k) : Box P (X3 × Y2) := l.x.prod (l.y i)

end Pattern

namespace Layout

variable {d : Dim} {k : Kind} {P : Type} (l : Layout d k P)

def tv : Box P TV := .free l.passive
def X : Box P XT := l.x.prod l.tv
def Y (i : d.Leg k) : Box P YT := (l.y i).prod l.tv
def W (e : d.Edge k) : Box P (d.Part → YT) := Box.pi (fun j => l.Y (d.hit e j))
def M (i : d.Leg k) : Box P (XT × YT) := l.X.prod (l.Y i)

end Layout

/-! ## Packets

A `Span` tensor on an edge describes a joint input via primary launches.
It splits over polarization words (two choices per leg). An `Open` family
describes a missing leg interaction: as outputs of the elastic map,
the missing equations; as inputs, compact metric terms on the missing-leg
frequencies which are to help zero those equations. The two polarizations
are now that of the open argument and that of the test or metric. A
`Bulk` packet has no free leg and just uses spacetime tensor indices.
-/

namespace Joint

abbrev Span (d : Dim) (k : Kind) (P : Type) :=
  d.Edge k → (d.Part → Fin 2) → P → (d.Part → YT) → KC

abbrev Open (d : Dim) (k : Kind) (P : Type) :=
  d.Leg k → Fin 2 → Fin 2 → P → XT × YT → KC

abbrev Bulk (P : Type) :=
  Fin 4 → Fin 4 → P → XT → KC

end Joint

namespace Layout

open Joint

variable {d : Dim} {k : Kind} {P P' : Type} [Reps P P'] (l : Layout d k P)

def SpanOK (f : Span d k P) : Prop :=
  ∀ e w, Comfy l.tests (l.W e) (f e w)

def OpenOK (f : Open d k P) : Prop :=
  ∀ i a b, Comfy l.tests (l.M i) (f i a b)

def BulkOK (f : Bulk P) : Prop :=
  ∀ a b, Comfy l.tests l.X (f a b)

end Layout

/-! ## Profile helpers -/

namespace Comfy

variable {P A P' A' : Type} [Reps P P'] [Reps A A']
  {s : Tracks P} {t : Box P A} {f g : P → A → KC}

theorem zero : Comfy s t (0 : P → A → KC) where
  lift := LiftsOn.const 0
  arc _ _ := Arc.const 0
  tie _ _ := rfl
  supp h := False.elim (h rfl)
  slow _ _ := s.code.const _

theorem add (hf : Comfy s t f) (hg : Comfy s t g) : Comfy s t (f + g) where
  lift := hf.lift.add hg.lift
  arc p x := (hf.arc p x).add (hg.arc p x)
  tie p x := congrArg₂ (·+·) (hf.tie p x) (hg.tie p x)
  supp := by
    intro p x h
    by_cases z : f p x = 0
    · exact hg.supp (by simpa [z] using h : g p x ≠ 0)
    · exact hf.supp z
  slow x p := s.code.add (hf.slow x p) (hg.slow x p)

theorem neg (hf : Comfy s t f) : Comfy s t (-f) where
  lift := hf.lift.neg
  arc p x := (hf.arc p x).neg
  tie p x := congrArg Neg.neg (hf.tie p x)
  supp h := hf.supp (neg_ne_zero.mp h)
  slow x p := s.code.neg (hf.slow x p)

theorem sub (hf : Comfy s t f) (hg : Comfy s t g) : Comfy s t (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem mul_left (hf : Comfy s t f) (hg : Comfy s (.free t.tests) g) :
    Comfy s t (g * f) where
  lift := hg.lift.mul hf.lift
  arc p x := (hg.arc p x).mul (hf.arc p x)
  tie p x := congrArg₂ (·*·) (hg.tie p x) (hf.tie p x)
  supp h := hf.supp (right_ne_zero_of_mul h)
  slow x p := s.code.mul (hg.slow x p) (hf.slow x p)

theorem free (hf : Comfy s t f) : Comfy s (.free t.tests) f :=
  ⟨hf.lift, hf.arc, hf.tie, (fun _ => trivial), hf.slow⟩

theorem mul (hf : Comfy s t f) (hg : Comfy s t g) : Comfy s t (f * g) :=
  hg.mul_left hf.free

theorem cmul (c : KC) (hf : Comfy s t f) : Comfy s t (c • f) :=
  hf.mul_left (g := fun _ _ => c)
    ⟨.const _, fun _ _ => .const _, fun _ _ => rfl, fun _ => trivial, fun _ _ => s.code.const _⟩

theorem sum {ι : Type} (I : Finset ι) {f : ι → P → A → KC}
    (hf : ∀ i ∈ I, Comfy s t (f i)) : Comfy s t (∑ i ∈ I, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero hf

/-- Profile conditions pass to uniform limits. -/
theorem closed (h : ∀ r, ∃ g, Comfy s t g ∧ Price r (f - g)) : Comfy s t f where
  lift := LiftsOn.limit fun r =>
    let ⟨_, g, hg⟩ := h r
    ⟨_, g.lift, fun z _ => (hg.apply z.1 |>.apply z.2).sub_symm⟩
  arc {p} {x} hp hx := arc_of_approx fun _ _ r =>
    let ⟨_, g, hg⟩ := h r
    ⟨_, g.arc hp hx, fun t _ => hg.apply (p t) |>.apply (x t)⟩
  tie {p p'} {x x'} hp hx := sub_eq_zero.mp <| zero_of_price fun r => by
    obtain ⟨g, ok, hg⟩ := h r
    have hp1 : Price r (f p x - g p x) := hg p x
    have hp2 : Price r (f p' x' - g p' x') := hg p' x'
    rw [ok.tie hp hx] at hp1
    simpa only [sub_sub_sub_cancel_right] using hp1.sub hp2
  supp {p x} hn := by
    by_contra hno
    exact hn <| zero_of_price fun r => by
      obtain ⟨g, ok, hg⟩ := h r
      have : g p x = 0 := not_ne_iff.mp fun h => hno (ok.supp h)
      simpa only [Pi.sub_apply, this, sub_zero] using (hg p x : Price r (f p x - g p x))
  slow {p} x hp := s.code.close fun r =>
    let ⟨_, g, pg⟩ := h r
    ⟨_, g.slow x hp, fun d => pg (p d) x⟩

/-- Substitution. -/
theorem comp {Q B Q' B' : Type} [Reps Q Q'] [Reps B B']
    (hf : Comfy s t f)
    {u : Tracks Q} {v : Box Q B}
    (p : Q → B → P) (x : Q → B → A)
    (hl : Lifts (fun z : Q × B => (p z.1 z.2, x z.1 z.2)))
    (hw : ∀ ⦃q y⦄, u.walk q → v.tests.walk y →
      s.walk (fun z => p (q z) (y z)) ∧ t.tests.walk (fun z => x (q z) (y z)))
    (ht : ∀ ⦃q q' y y'⦄, u.tie q q' → v.tests.tie y y' →
      s.tie (p q y) (p q' y') ∧ t.tests.tie (x q y) (x q' y'))
    (hs : ∀ ⦃q y⦄, t.fits (p q y) (x q y) → v.fits q y)
    (hc : ∀ ⦃q⦄ y, u.plot q → u.code.ok fun d => f (p (q d) y) (x (q d) y)) :
    Comfy u v (fun q y => f (p q y) (x q y)) where
  lift := hf.lift.comp hl (Set.mapsTo_univ ..)
  arc h k := hf.arc (hw h k).1 (hw h k).2
  tie h k := hf.tie (ht h k).1 (ht h k).2
  supp h := hs (hf.supp h)
  slow _ := hc _

end Comfy

/-! ## Iterating to exact solutions on profile spaces

The additive structure suffices; invertibility here is onto, and doesn't
include uniqueness or require a specified kernel section.
-/

section Correction

omit [Zoom]

variable {X Y : Type}
  [AddCommGroup X] [AddCommGroup Y]
  [Prices X] [Prices Y]

/-- A closed additive condition. For example, any system of `Comfy` profiles. -/
structure Firm (S : X → Prop) : Prop where
  zero : S 0
  add {x y} : S x → S y → S (x + y)
  neg {x} : S x → S (-x)
  close {x} : (∀ r, ∃ y, S y ∧ Price r (x - y)) → S x

theorem Firm.sub {S : X → Prop} (h : Firm S)
    {x y} (hx : S x) (hy : S y) : S (x - y) :=
  sub_eq_add_neg x y ▸ h.add hx (h.neg hy)

theorem Firm.prod {S : X → Prop} {T : Y → Prop} (hs : Firm S) (ht : Firm T) :
    Firm (fun z : X × Y => S z.1 ∧ T z.2) where
  zero := ⟨hs.zero, ht.zero⟩
  add h k := ⟨hs.add h.1 k.1, ht.add h.2 k.2⟩
  neg h := ⟨hs.neg h.1, ht.neg h.2⟩
  close h := ⟨hs.close fun r => let ⟨_, g, p⟩ := h r; ⟨_, g.1, p.1⟩,
    ht.close fun r => let ⟨_, g, p⟩ := h r; ⟨_, g.2, p.2⟩⟩

theorem Firm.pi {ι : Type} {Z : ι → Type} [∀ i, AddCommGroup (Z i)]
    [∀ i, Prices (Z i)] {S : (i : ι) → Z i → Prop} (h : ∀ i, Firm (S i)) :
    Firm (fun z : ∀ i, Z i => ∀ i, S i (z i)) where
  zero i := (h i).zero
  add hx hy i := (h i).add (hx i) (hy i)
  neg hx i := (h i).neg (hx i)
  close g i := (h i).close fun r => let ⟨_, a, p⟩ := g r; ⟨_, a i, p i⟩

variable [PriceGroup X]

theorem Firm.price (p : ℝ) : Firm (Price p (A := X)) where
  zero := .zero
  add := Price.add
  neg := Price.neg
  close g := by
    obtain ⟨_, a, b⟩ := g p
    simpa only [sub_add_cancel] using b.add a

theorem Firm.withPrice {S : X → Prop} (h : Firm S) (p : ℝ) :
    Firm (fun x => S x ∧ Price p x) where
  zero := ⟨h.zero, .zero⟩
  add g k := ⟨h.add g.1 k.1, g.2.add k.2⟩
  neg g := ⟨h.neg g.1, g.2.neg⟩
  close g := ⟨h.close fun r => let ⟨_, a, b⟩ := g r; ⟨_, a.1, b⟩,
    (Firm.price p).close fun r => let ⟨_, a, b⟩ := g r; ⟨_, a.2, b⟩⟩

open Filter in
theorem via_gain [PriceComplete X] (S : ℝ → X → Prop)
    (c : ℝ) {e p : ℝ} (he : 0 < e)
    (start : ∃ x, S p x)
    (step : ∀ r ≥ p, ∀ x, S r x → ∃ y, S (r + e) y ∧ Price (r - c) (y - x)) :
    ∃ z, ∀ q, ∃ r ≥ q, ∃ y, S r y ∧ Price q (z - y) := by
  let R (n : ℕ) := p + n * e
  have grows : Monotone R := fun i j h => by unfold R; gcongr
  have big (a : ℝ) : ∀ᶠ n in atTop, a ≤ R n := by
    obtain ⟨n, hn⟩ := exists_nat_ge ((a - p) / e)
    have : a ≤ R n := by unfold R; linarith [(div_le_iff₀ he).mp hn]
    exact (eventually_ge_atTop n).mono fun m h => this.trans (grows h)
  let T (n : ℕ) := {x // S (R n) x}
  have : ∀ n (x : T n), ∃ y : T (n + 1), Price (R n - c) (y.1 - x.1) := by
    intro n x
    obtain ⟨y, hy, h⟩ := step _ (by simpa [R] using grows (Nat.zero_le n)) _ x.2
    exact ⟨⟨y, by simpa [R, add_mul, ← add_assoc] using hy⟩, h⟩
  choose g hg using this
  obtain ⟨a, ha⟩ := start
  let u : ∀ n, T n := Nat.rec ⟨a, by simpa [R]⟩ g
  have hc : PriceCauchy (fun n => (u n).1) := by
    intro q
    obtain ⟨n, hn⟩ := eventually_atTop.mp (big (q + c))
    have aux (k : ℕ) (hk : n ≤ k) : Price q ((u k).1 - (u n).1) := by
      induction k, hk using Nat.le_induction with
      | base => rw [sub_self]; exact .zero
      | succ k hk ih =>
        have h : Price q ((u (k + 1)).1 - (u k).1) :=
          (hg k (u k)).mono (by linarith [hn k hk])
        simpa only [sub_add_sub_cancel] using h.add ih
    exact ⟨n, fun i hi j hj => by
      simpa only [sub_sub_sub_cancel_right] using (aux i hi).sub (aux j hj)⟩
  obtain ⟨z, hz⟩ := hc.complete
  exact ⟨z, fun q =>
    let ⟨n, hb, h⟩ := ((big q).and (hz q)).exists
    ⟨_, hb, _, (u n).2, h.sub_symm⟩⟩

/-- For a fixed closed additive class of admissible inputs,
turn an approximate right inverse with gain and a fixed price loss
into an exact solution. The residual grading may have offsets from
the ordinary price (e.g., differing component weights). -/
theorem correct [PriceComplete X] [PriceGroup Y]
    {S : X → Prop} (valid : Firm S)
    (f : X → Y)
    (add : ∀ ⦃x x'⦄, S x → S x' → f (x + x') = f x + f x')
    (cont : ∀ q, ∃ r, ∀ x, S x → Price r x → Price q (f x))
    (T : ℝ → Y → Prop)
    (small : ∀ q, ∃ r, ∀ r' ≥ r, ∀ y, T r' y → Price q y)
    (loss : ℝ) {p e : ℝ} (he : 0 < e)
    (approx : ∀ r ≥ p, ∀ y, T r y →
      ∃ x, S x ∧ Price (r - loss) x ∧ T (r + e) (y - f x))
    (y : Y) (hy : T p y) : ∃ x, S x ∧ f x = y := by
  let L r x := S x ∧ T r (y - f x)
  have z : f 0 = 0 := by simpa using (add valid.zero valid.zero).symm
  have start : ∃ x, L p x := ⟨0, valid.zero, by simpa [z]⟩
  obtain ⟨x, hx⟩ := via_gain L loss he start fun r hr x hx => by
    obtain ⟨a, sa, pa, ha⟩ := approx r hr _ hx.2
    refine ⟨x + a, ⟨valid.add hx.1 sa, ?_⟩, by simpa using pa⟩
    rwa [add hx.1 sa, ← sub_sub]
  have sx := valid.close fun r => let ⟨_, _, _, h, k⟩ := hx r; ⟨_, h.1, k⟩
  refine ⟨x, sx, (sub_eq_zero.mp (zero_of_price ?_)).symm⟩
  intro q
  obtain ⟨a, ha⟩ := cont q
  obtain ⟨b, hb⟩ := small q
  obtain ⟨r, hr, u, ⟨su, tu⟩, h⟩ := hx (max a b)
  have h₁ := hb _ (le_trans (le_max_right ..) hr) _ tu
  have h₂ := ha _ (valid.sub sx su) (h.mono (le_max_left ..))
  simpa only [← sub_add_eq_sub_sub, ← add su (valid.sub sx su), add_sub_cancel]
    using h₁.sub h₂

/-- Version with price grading. -/
theorem correct_price [PriceComplete X] [PriceGroup Y]
    {S : X → Prop} (valid : Firm S)
    (f : X → Y)
    (add : ∀ ⦃x x'⦄, S x → S x' → f (x + x') = f x + f x')
    (cont : ∀ q, ∃ r, ∀ x, S x → Price r x → Price q (f x))
    (T : Y → Prop) (loss : ℝ) {p e : ℝ} (he : 0 < e)
    (approx : ∀ r ≥ p, ∀ y, T y → Price r y →
      ∃ x, S x ∧ Price (r - loss) x ∧ T (y - f x) ∧ Price (r + e) (y - f x))
    (y : Y) (hy : T y) (py : Price p y) :
    ∃ x, S x ∧ Price (p - loss) x ∧ f x = y := by
  have h := correct (valid.withPrice (p - loss)) f (fun _ _ a b => add a.1 b.1)
    (fun q => let ⟨r, h⟩ := cont q; ⟨r, fun x a => h x a.1⟩)
    (fun r y => T y ∧ Price r y) (fun q => ⟨q, fun _ h _ h' => h'.2.mono h⟩)
    loss he
    (fun r hr y h =>
      let ⟨x, s, p, k⟩ := approx r hr y h.1 h.2
      ⟨x, ⟨s, p.mono (sub_le_sub_right hr _)⟩, p, k⟩) y ⟨hy, py⟩
  simpa only [and_assoc] using h

end Correction

theorem firm_comfy {P A P' A' : Type} [Reps P P'] [Reps A A']
    (s : Tracks P) (t : Box P A) :
    Firm (X := P → A → KC) (Comfy s t) :=
  ⟨.zero, Comfy.add, Comfy.neg, Comfy.closed⟩

namespace Layout
variable {d : Dim} {k : Kind} {P P' : Type} [Reps P P'] (l : Layout d k P)

theorem firm_span : Firm l.SpanOK :=
  .pi fun _ => .pi fun _ => firm_comfy _ _

theorem firm_open : Firm l.OpenOK :=
  .pi fun _ => .pi fun _ => .pi fun _ => firm_comfy _ _

theorem firm_bulk : Firm l.BulkOK :=
  .pi fun _ => .pi fun _ => firm_comfy _ _

end Layout

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic
