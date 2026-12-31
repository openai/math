module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Wage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Active profiles in families

F.D5. Infrastructure for proving the Schur structure in the stencil
system (compare F.D5b finite jet reduction). Basic strategy: run
ordinary compact-profile operations on many inputs at once. Keep track
of additivity on selected triples, and uniform estimates (uniform
across placements and zooms as well). Also keep track of *all* diagonal
jets by testing their dependence on inputs. For instance, that
dependence could be via universal Weyl operators; this is how a
non-finite-jet operation (extending from a leg to a joint profile) can
still contribute to the algebraic minor argument.

* `Room`: placement, frequencies as polynomial variables, aperture
  geometry, bounds. A family fiber.
* `Bench`: testing data on a whole family.
* `Sings`: all these conditions hold, for profiles in one of three
  formats (`Pad`), the base, missing leg, and joint.
* `Carrier`: linear maps between spaces; pullback with a compact
  cutoff.
* `Normal`: normal coordinates and the Hadamard division lemma.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Rows

set_option autoImplicit false
set_option synthInstance.maxSize 256
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open ZoomCalc Ultra
open Place Symbol Stencil Minor
open scoped Matrix

variable [Boards]

section

def cost {d : Dim} {k : Kind} : Knob d k → ℕ
  | .germ i => Rotor.order i + 1
  | _ => 1

variable [Zoom]
/-- Data on one cloth, with parameters (including optional passive
variables). Two prices are important, the nominal price `t` and the
auxiliary fee `q`. Elementary operations will be cheap: cost at most
a *fixed* constant times `q`. -/
structure Room (d : Dim) (k : Kind) where
  t : ℝ
  q : ℝ
  t0 : 0 ≤ t
  q0 : 0 < q
  P : Type
  R : Type
  [reps : Reps P R]
  l : Pattern d k P
  z : P → Stamp d k (Knob d k)
  -- Coefficient layout
  tau p : (z p).values (.dial .tau) = (z p).tau
  zeta p : (z p).values .zeta = (z p).zeta
  slot p i : (z p).values (Knob.slot i) = (board d k).values (z p).s i
  fuel p : (board d k).Works (z p).s
  price_tau p : Price t (z p).tau
  price (a p) : Price (-(cost a * q)) ((z p).values a)
  lift (a) : Lifts (fun p => (z p).values a)
  slow (a) {p} : l.tests.plot p → l.tests.code.ok fun i => (z (p i)).values a
  walk {p} : l.tests.walk p → ∀ i j, z (p i) = z (p j)
  tie {p p'} : l.tests.tie p p' → z p = z p'
  plot {p} : l.tests.plot p → ∀ i j,
    (z (p i)).s.x = (z (p j)).s.x ∧
    (z (p i)).drift = (z (p j)).drift
  -- Geometry
  spot : 0 ≤ l.widths.spot
  spot_x : l.widths.spot < l.widths.x
  pulse : l.widths.spot ≤ l.widths.pulse
  pulse_b : l.widths.pulse < l.widths.b
  xWidth : l.widths.x ≤ l.widths.b
  bWidth : l.widths.b ≤ q
  center (p) : Price 0 (l.center p)
  hit (p i) : (l.y i).fits p ((z p).intercept i (l.center p))
  x (p i) : Price 0 ((z p).s.x i)
  drift (p i) : Price (max (l.widths.pulse - l.widths.spot) (l.widths.b - l.widths.x))
    ((z p).drift i)
  sep (p i j) : i ≠ j → Low 0 ((z p).s.x i - (z p).s.x j)

attribute [instance] Room.reps

end

/-- Three formats. -/
inductive Pad (d : Dim) (k : Kind)
  | x
  | m (i : d.Leg k)
  | w (e : d.Edge k)

variable {d : Dim} {k : Kind}
section

namespace Pad

structure Vector [Zoom] where
  Z : Type
  Raw : Type
  [group : AddCommGroup Z]
  [mod : Module K Z]
  [price : Prices Z]
  [arc : Arcs Z]
  [cart : Cart Z]
  [reps : Reps Z Raw]
  [groupR : AddCommGroup Raw]
  [modR : Module ℝ Raw]
  [repr : RepsCart Z Raw]

attribute [instance] Vector.group Vector.mod Vector.price Vector.arc Vector.cart Vector.reps
  Vector.groupR Vector.modR Vector.repr

variable [Zoom]

@[instance_reducible] def space : Pad d k → Vector
  | x => ⟨X3, Fin 3 → ℝ⟩
  | m _ => ⟨X3 × Y2, (Fin 3 → ℝ) × (Fin 2 → ℝ)⟩
  | w _ => ⟨d.Part → Y2, d.Part → Fin 2 → ℝ⟩

abbrev Z (a : Pad d k) := a.space.Z

end Pad
end

section
variable [Zoom]

abbrev Room.Sheaf (s : Room d k) (a : Pad d k) :=
  s.P → a.Z → KC

def Room.box (s : Room d k) : (a : Pad d k) → Box s.P a.Z
  | .x => s.l.x
  | .m i => s.l.m i
  | .w e => s.l.e e

def Room.diag (s : Room d k) : (a : Pad d k) → s.P → X3 → a.Z
  | .x => fun _ x => x
  | .m i => fun p x => (x, (s.z p).intercept i x)
  | .w e => fun p x => (s.z p).hit e x

/-- Regularity with *some* uniform price. -/
structure Room.Good (s : Room d k) (a : Pad d k) (f : s.Sheaf a) : Prop
    extends Comfy s.l.tests (s.box a) f where
  price : ∃ r, Price r f

def Room.eval (s : Room d k) (p : s.P) : Coeff d k →+* KC :=
  MvPolynomial.eval₂Hom KC.complex (fun v => (s.z p).values v)

end

/-- Scalar on diagonal instances represented by a universal polynomial. -/
def Solid (f : ∀ [Zoom] (s : Room d k), s.P → KC) : Prop :=
  ∃ r : Coeff d k, ∀ [Zoom] (s : Room d k) p, f s p = s.eval p r

def SolidX (f : ∀ [Zoom] (s : Room d k), s.P → X3) : Prop :=
  ∀ i, Solid fun s p => (f s p i : K)

def SolidY (f : ∀ [Zoom] (s : Room d k), s.P → Y2) : Prop :=
  ∀ i, Solid fun s p => (f s p i : K)

abbrev Way (a : Pad d k) := ∀ [Zoom] (s : Room d k), s.P → a.Z

def SolidWay : (a : Pad d k) → Way a → Prop
  | .x, f => SolidX f
  | .m _, f =>
      (SolidX fun s p => (show X3 × Y2 from f s p).1) ∧
      (SolidY fun s p => (show X3 × Y2 from f s p).2)
  | .w _, f => ∀ j, SolidY fun s p => (show d.Part → Y2 from f s p) j

/-- Tests. A fiberwise domain, a relation to be carried to addition,
and optional prices. Plus an additive condition on diagonal profiles
across the family (think Weyl), closed under the coefficient ring and
multiplication by the spatial variables. -/
structure Bench (d : Dim) (k : Kind) where
  trial : ∀ [Zoom] (_ : Room d k), Type
  joint : ∀ [Zoom] (s : Room d k), trial s → trial s → trial s → Prop
  fee : ∀ [Zoom] (s : Room d k), trial s → ℝ → Prop
  note : (∀ [Zoom] (s : Room d k), trial s → s.P → X3 → KC) → Prop
  nil : note fun _ _ _ _ => 0
  plus {f g} : note f → note g → note (fun s i p x => f s i p x + g s i p x)
  coef {f} : note f → ∀ r, note fun s i p x => s.eval p r * f s i p x
  coord {f} : note f → ∀ j, note fun s i p x => x j * f s i p x

abbrev Booklet (u : Bench d k) (a : Pad d k) :=
  ∀ [Zoom] (s : Room d k), u.trial s → s.Sheaf a

/-- Tuning through diagonal jet depth n (at n=index actual tests all
orders strictly less than n). Classes only of locally regular families. -/
def Tune {u : Bench d k} {a : Pad d k} : ℕ → Booklet u a → Prop
  | 0, f => ∀ [Zoom] (s : Room d k) i p z, HolAt (f s i p) z
  | n + 1, f =>
      Tune n f ∧
      (u.note fun s i p x => f s i p (s.diag a p x)) ∧
      ∀ v, SolidWay a v → Tune n (fun s i p z => difZ (f s i p) z (v s p))

/-- An ensemble of profiles meeting all tests. -/
structure Sings (u : Bench d k) (a : Pad d k) (f : Booklet u a) : Prop where
  good [Zoom] (s : Room d k) (i) : s.Good a (f s i)
  joint [Zoom] (s : Room d k) {i j k} :
    u.joint s i j k → f s k = f s i + f s j
  fee : ∃ c : ℝ, ∀ [Zoom] (s : Room d k) i r, u.fee s i r → Price (r - c * s.q) (f s i)
  tune (n : ℕ) : Tune n f

section

variable {u : Bench d k} {a : Pad d k} {n : ℕ} {f g : Booklet u a}

namespace Tune

theorem down (h : Tune (n + 1) f) : Tune n f := h.1

theorem hol (h : Tune n f) :
    ∀ [Zoom] (s : Room d k) i p z, HolAt (f s i p) z := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.down

theorem note (h : Tune (n + 1) f) :
    u.note fun s i p x => f s i p (s.diag a p x) := h.2.1

theorem dif (h : Tune (n + 1) f) (v : Way a) (hv : SolidWay a v) :
    Tune n (fun s i p z => difZ (f s i p) z (v s p)) := h.2.2 v hv

theorem of_eq (h : Tune n f)
    (e : ∀ [Zoom] (s : Room d k) i p z, g s i p z = f s i p z) :
    Tune n g := (show @g = @f from by funext; apply e) ▸ h

end Tune

variable [ArcTheory]

namespace Tune

omit [ArcTheory] in
theorem zero : Tune n (u := u) (a := a) (fun _ _ _ _ => 0) := by
  induction n with
  | zero => exact fun _ _ _ _ => .const _
  | succ n ih =>
    exact ⟨ih, u.nil, fun v _ => ih.of_eq (fun _ _ _ _ => difZ_const ..)⟩

theorem add (h : Tune n f) (h' : Tune n g) :
    Tune n (fun s i p z => f s i p z + g s i p z) := by
  induction n generalizing f g with
  | zero => exact fun _ _ _ _ => (h ..).add (h' ..)
  | succ n ih =>
    refine ⟨ih h.down h'.down, u.plus h.note h'.note, fun v hv =>
      (ih (h.dif v hv) (h'.dif v hv)).of_eq fun s i p z => ?_⟩
    exact (h.hol ..).difZ_add (h'.hol ..) _

theorem solid (h : Tune n f)
    {c : ∀ [Zoom] (s : Room d k), s.P → KC} (t : Solid c) :
    Tune n (fun s i p z => c s p * f s i p z) := by
  obtain ⟨r, hr⟩ := t
  induction n generalizing f with
  | zero => exact fun _ _ _ _ => (HolAt.const _).mul (h ..)
  | succ n ih =>
    refine ⟨ih h.down, ?_, fun v hv =>
      (ih (h.dif v hv)).of_eq fun s i p z => ?_⟩
    · simpa only [hr] using u.coef h.note r
    · rw [(HolAt.const _).difZ_mul (h.hol ..)]
      simp

/-- Multiplication by a linear coordinate. -/
theorem linear (h : Tune n f)
    (l : ∀ [Zoom] (s : Room d k), s.P → a.Z →ₗ[K] KC)
    (sv : ∀ v, SolidWay a v → Solid (fun s p => l s p (v s p)))
    (note : ∀ ⦃g⦄, u.note g → u.note fun s i p x => l s p (s.diag a p x) * g s i p x) :
    Tune n (fun s i p z => l s p z * f s i p z) := by
  induction n generalizing f with
  | zero => exact fun _ _ _ _ => (HolAt.id.linear _).mul (h ..)
  | succ n ih =>
    refine ⟨ih h.down, note h.note, fun v hv =>
      ((h.down.solid (sv v hv)).add (ih (h.dif v hv))).of_eq fun s i p z => ?_⟩
    rw [(HolAt.id.linear _).difZ_mul (h.hol ..), HolAt.id.difZ_linear, difZ_id]

open Filter in
theorem congr (h : Tune n f) (hg : Tune 0 g)
    (e : ∀ [Zoom] (s : Room d k) i p x, g s i p =ᶠ[nhdsZ (s.diag a p x)] f s i p) :
    Tune n g := by
  induction n generalizing f g with
  | zero => exact hg
  | succ n ih =>
    refine ⟨ih h.down hg e, ?_, fun v hv => ih (h.dif v hv)
      (fun _ _ _ _ => (hg ..).holAt_difZ_const _) ?_⟩
    · refine (congrArg u.note ?_).mpr h.note
      funext _ s i p x; exact eq_of_eventuallyEq_nhdsZ (e ..)
    · exact fun s i p x => (eventually_eventually_nhdsZ (e ..)).mono
        fun _ h => difZ_congr h _

theorem pull {b : Pad d k} (h : Tune n f)
    (l : ∀ [Zoom] (s : Room d k), s.P → b.Z →ₗ[K] a.Z)
    (sv : ∀ v, SolidWay b v → SolidWay a (fun s p => l s p (v s p)))
    (diag : ∀ [Zoom] (s : Room d k) p x, l s p (s.diag b p x) = s.diag a p x) :
    Tune (u := u) (a := b) n (fun s i p z => f s i p (l s p z)) := by
  induction n generalizing f with
  | zero => exact fun _ _ _ _ => (h ..).comp (HolAt.id.linear _)
  | succ n ih =>
    refine ⟨ih h.down, by simpa only [diag] using h.note, fun v hv =>
      (ih (h.dif _ (sv v hv))).of_eq fun s i p z => ?_⟩
    rw [(h.hol ..).difZ_comp (HolAt.id.linear _), HolAt.id.difZ_linear, difZ_id]

end Tune

end

/-! ## Polynomial coefficients -/

@[simp] theorem Room.eval_X [Zoom]
    (s : Room d k) (p : s.P) (v : Knob d k) :
    s.eval p (MvPolynomial.X v) = (s.z p).values v := by simp [Room.eval]

@[simp] theorem Room.eval_C [Zoom] (s : Room d k) (p : s.P) (z : ℂ) :
    s.eval p (MvPolynomial.C z) = KC.complex z := by simp [eval]

namespace Solid

variable {f g : ∀ [Zoom] (s : Room d k), s.P → KC}

theorem eq (hf : Solid f) (e : ∀ [Zoom] (s : Room d k) p, f s p = g s p) :
    Solid g :=
  (show @f = @g from by funext; apply e) ▸ hf

theorem eval (r : Coeff d k) : Solid fun s p => s.eval p r := ⟨r, fun _ _ => rfl⟩

theorem zero : Solid (d := d) (k := k) fun _ _ => 0 := ⟨0, fun _ _ => (map_zero _).symm⟩
theorem one : Solid (d := d) (k := k) fun _ _ => 1 := ⟨1, fun _ _ => (map_one _).symm⟩

theorem const (z : ℂ) : Solid (d := d) (k := k) fun _ _ => KC.complex z :=
  ⟨MvPolynomial.C z, fun _ _ => by simp [Room.eval]⟩

theorem dial (v : Knob d k) : Solid fun s p => ((s.z p).values v : KC) :=
  ⟨MvPolynomial.X v, fun _ _ => by simp [Room.eval]⟩

theorem add (hf : Solid f) (hg : Solid g) : Solid fun s p => f s p + g s p :=
  let ⟨r, h⟩ := hf; let ⟨r', h'⟩ := hg
  ⟨r + r', fun _ _ => by simp only [map_add, h, h']⟩

theorem mul (hf : Solid f) (hg : Solid g) : Solid fun s p => f s p * g s p :=
  let ⟨r, h⟩ := hf; let ⟨r', h'⟩ := hg
  ⟨r * r', fun _ _ => by simp only [map_mul, h, h']⟩

theorem sub (hf : Solid f) (hg : Solid g) : Solid fun s p => f s p - g s p :=
  let ⟨r, h⟩ := hf; let ⟨r', h'⟩ := hg
  ⟨r - r', fun _ _ => by simp only [map_sub, h, h']⟩

theorem price (h : Solid f) :
    ∃ c : ℝ, ∀ [Zoom] (s : Room d k) p, Price (-(c * s.q)) (f s p) := by
  obtain ⟨r, hr⟩ := h
  simp only [hr]
  clear hr
  induction r using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun _ _ => by simpa [Room.eval] using Price.complex a⟩
  | add _ _ h g =>
    obtain ⟨c, h⟩ := h; obtain ⟨e, g⟩ := g
    exact ⟨max c e, fun s p => by
      rw [map_add]; have := s.q0
      exact ((h s p).mono (by gcongr; exact le_max_left ..)).add ((g s p).mono
        (by gcongr; exact le_max_right ..))⟩
  | mul_X _ v h =>
    obtain ⟨c, h⟩ := h
    exact ⟨c + cost v, fun s p => by
      rw [map_mul, s.eval_X, add_mul, neg_add]
      exact (h s p).mul (s.price v p).ofK⟩

theorem lift (h : Solid f) [Zoom] (s : Room d k) : Lifts (f s) := by
  obtain ⟨r, hr⟩ := h
  simp only [funext (hr s)]
  clear hr
  induction r using MvPolynomial.induction_on with
  | C => simp; exact .const _
  | add _ _ h g => simp; exact h.add g
  | mul_X _ v h => simp; exact h.mul (s.lift v).ofK

theorem slow (h : Solid f) [Zoom] (s : Room d k) {p} (hp : s.l.tests.plot p) :
    s.l.tests.code.ok (fun i => f s (p i)) := by
  obtain ⟨r, hr⟩ := h
  simp only [hr]
  clear hr
  induction r using MvPolynomial.induction_on with
  | C => simp; exact s.l.tests.code.const _
  | add _ _ h g => simp; exact s.l.tests.code.add h g
  | mul_X _ v h => simp; exact s.l.tests.code.mul h (s.slow _ hp)

theorem fixed (h : Solid f) [Zoom] (s : Room d k) {p p'} (e : s.z p = s.z p') :
    f s p = f s p' :=
  let ⟨_, hr⟩ := h
  by simp only [hr, Room.eval, e]

end Solid

namespace Room.Good
variable [Zoom] {s : Room d k} {a : Pad d k}
  {f g : s.Sheaf a}

theorem zero : s.Good a 0 := ⟨.zero, 0, .zero⟩

theorem add (hf : s.Good a f) (hg : s.Good a g) : s.Good a (f + g) where
  toComfy := hf.toComfy.add hg.toComfy
  price :=
    let ⟨p, hp⟩ := hf.price
    let ⟨q, hq⟩ := hg.price
    ⟨min p q, (hp.mono (min_le_left ..)).add (hq.mono (min_le_right ..))⟩

theorem neg (hf : s.Good a f) : s.Good a (-f) :=
  ⟨hf.toComfy.neg, let ⟨_, h⟩ := hf.price; ⟨_, h.neg⟩⟩

end Room.Good

namespace Sings
variable {u : Bench d k} {a b : Pad d k} {f g : Booklet u a}

theorem zero : Sings u a (fun _ _ _ _ => 0) where
  good _ _ := .zero
  joint s _ _ _ _ := (zero_add (0 : s.Sheaf a)).symm
  fee := ⟨0, fun _ _ _ _ => .zero⟩
  tune _ := .zero

theorem of_eq (h : Sings u a f)
    (e : ∀ [Zoom] (s : Room d k) i p z, g s i p z = f s i p z) :
    Sings u a g :=
  (show @g = @f from by funext; apply e) ▸ h

/-- Check an elementary operation, with fee c. -/
theorem step (h : Sings u a f)
    (op : ∀ [Zoom] (s : Room d k), s.Sheaf a → s.Sheaf b)
    (ok : ∀ [Zoom] (s : Room d k) g, s.Good a g →
      Comfy s.l.tests (s.box b) (op s g))
    (add : ∀ [Zoom] (s : Room d k) g g', s.Good a g → s.Good a g' →
      op s (g + g') = op s g + op s g')
    (c : ℝ)
    (cheap : ∀ [Zoom] (s : Room d k) g, s.Good a g →
      ∀ r, Price r g → Price (r - c * s.q) (op s g))
    (tuned : (∀ n, Tune n f) → ∀ n, Tune (a := b) n (fun s i => op s (f s i))) :
    Sings u b (fun s i => op s (f s i)) where
  good s i :=
    let hg := h.good s i
    ⟨ok s _ hg, let ⟨_, p⟩ := hg.price; ⟨_, cheap s _ hg _ p⟩⟩
  joint s _ _ _ e := by rw [h.joint s e, add _ _ _ (h.good ..) (h.good ..)]
  fee := by
    obtain ⟨c', p⟩ := h.fee
    exact ⟨c' + c, fun s i r w => by
      rw [add_mul, ← sub_sub]
      exact cheap s _ (h.good ..) _ (p s i r w)⟩
  tune := tuned h.tune

variable [ArcTheory]

theorem add (h : Sings u a f) (k : Sings u a g) :
    Sings u a (fun s i => f s i + g s i) where
  good _ _ := (h.good ..).add (k.good ..)
  joint s _ _ _ e := by rw [h.joint s e, k.joint s e, add_add_add_comm]
  fee := by
    obtain ⟨c, p⟩ := h.fee; obtain ⟨e, q⟩ := k.fee
    exact ⟨max c e, fun s i r w =>
      have := s.q0
      ((p s i r w).mono (by gcongr; exact le_max_left ..)).add
        ((q s i r w).mono (by gcongr; exact le_max_right ..))⟩
  tune n := (h.tune n).add (k.tune n)

theorem solid (h : Sings u a f) {v} (hv : Solid (d := d) (k := k) v) :
    Sings u a (fun s i p z => v s p * f s i p z) := by
  obtain ⟨c, cheap⟩ := hv.price
  refine h.step (fun s g p z => v s p * g p z) ?_ (fun _ _ _ _ _ =>
    by funext; exact mul_add ..) c ?_ (fun t n => (t n).solid hv)
  · intro _ s g hg
    refine hg.toComfy.mul_left (g := fun p _ => v s p)
      ⟨(hv.lift s).comp (LiftsOn.id.fst) (Set.mapsTo_univ ..), ?_,
        fun hp _ => hv.fixed s (s.tie hp), fun _ => trivial, fun _ => hv.slow s⟩
    exact fun hp _ => (Arc.const _).congr fun i _ => hv.fixed s (s.walk hp 0 i)
  · intro _ s g _ r pr p z
    exact Price.mono ((cheap s p).mul (pr p z)) (by linarith)

theorem neg (h : Sings u a f) : Sings u a (fun s i => -f s i) :=
  (h.solid ((Solid.zero.sub Solid.one))).of_eq (fun _ _ _ _ => by simp)

theorem sub (h : Sings u a f) (k : Sings u a g) :
    Sings u a (fun s i => f s i - g s i) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {ι : Type} (l : Finset ι) (fs : ι → Booklet u a)
    (h : ∀ j ∈ l, Sings u a (fs j)) :
    Sings u a (fun s i p z => ∑ j ∈ l, fs j s i p z) := by
  classical
  induction l using Finset.induction_on with
  | empty => simpa using zero (u := u) (a := a)
  | @insert j l hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun _ e => h _ (by simp [e]))

end Sings

/-! ## Small translations and differentiation -/

namespace Room
section
omit [Boards]
variable [Zoom] {P A B : Type} [AddCommGroup A] [Prices A] [Arcs A]

structure Swell (q : ℝ) (b : Box P A) : Prop where
  walk {f} : Arc f → (∀ t ∈ delta, High q (f t - f 0)) → b.tests.walk f
  add {f} (v : A) : b.tests.walk f → b.tests.walk fun t => f t + v
  fits {p x v} : b.fits p x → Price q v → b.fits p (x + v)
  tie {x y} : b.tests.tie x y → x = y

theorem Swell.boxK {q : ℝ} {ι : Type} {w r : ι → ℝ} (c : P → ι → K)
    (hw : ∀ i, w i ≤ q) (hr : ∀ i, r i ≤ q) : Swell q (Box.boxK w r c) where
  walk f h i := ⟨f i, fun _ t => ((h _ t).apply i).mono (hw i)⟩
  add v f i := ⟨(f i).1.add (.const _), fun _ t =>
    by simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using (f i).2 _ t⟩
  fits h g i := by rw [Pi.add_apply, add_sub_right_comm]; exact (h i).add ((g i).mono (hr i))
  tie h := h

theorem Swell.prod [AddCommGroup B] [Prices B] [Arcs B]
    {q : ℝ} {a : Box P A} {b : Box P B}
    (ha : Swell q a) (hb : Swell q b) : Swell q (a.prod b) where
  walk f g := ⟨ha.walk f.1 (fun _ t => (g _ t).fst), hb.walk f.2 (fun _ t => (g _ t).snd)⟩
  add _ f := ⟨ha.add _ f.1, hb.add _ f.2⟩
  fits h g := ⟨ha.fits h.1 g.1, hb.fits h.2 g.2⟩
  tie h := Prod.ext (ha.tie h.1) (hb.tie h.2)

theorem Swell.pi {ι : Type} {q : ℝ} {a : ι → Box P A}
    (h : ∀ i, Swell q (a i)) : Swell q (Box.pi a) where
  walk f g i := (h i).walk (f i) fun _ t => (g _ t).apply i
  add _ f i := (h i).add _ (f i)
  fits f g i := (h i).fits (f i) (g i)
  tie t := funext fun i => (h i).tie (t i)

end
variable [Zoom] (s : Room d k) (a : Pad d k)

theorem swell : Swell s.q (s.box a) := by
  have b := s.bWidth; have x := s.xWidth.trans b
  have t := s.spot_x.le.trans x; have p := s.pulse_b.le.trans b
  have hx : Swell s.q s.l.x :=
    Swell.boxK _ (by intro i; fin_cases i; exact b; exact x; exact x)
      (by intro i; fin_cases i; exact p; exact t; exact t)
  have hy i : Swell s.q (s.l.y i) :=
    Swell.boxK _ (by intro i; fin_cases i; exact x; exact b)
      (by intro i; fin_cases i; exact t; exact p)
  cases a with
  | x => exact hx
  | m _ => exact hx.prod (hy _)
  | w _ => exact Swell.pi (fun _ => hy _)

variable {s a}

namespace Good
variable {f : s.Sheaf a}

theorem discHol (h : s.Good a f) (p x) : Hol (f p) (disc s.q x) :=
  fun _ hz hz' => h.arc (s.l.tests.const p)
    ((s.swell a).walk hz (fun _ t =>
      by simpa only [sub_sub_sub_cancel_right] using
        (show High _ _ from hz' t).sub (show High _ _ from hz' zero_mem_delta)))

theorem hol (h : s.Good a f) (p x) : HolAt (f p) x :=
  ⟨_, h.discHol _ _⟩

theorem shift (h : s.Good a f) {v : a.Z} (hv : Price s.q v) :
    Comfy s.l.tests (s.box a) (fun p x => f p (x + v)) :=
  h.toComfy.comp (fun p _ => p) (fun _ x => x + v)
    (LiftsOn.id.fst.pair (LiftsOn.id.snd.add (.const _)))
    (fun _ _ p x => ⟨p, (s.swell a).add v x⟩)
    (fun _ _ _ _ p x => ⟨p, by rw [(s.swell a).tie x]; apply Tests.self⟩)
    (fun _ _ fit => by simpa using (s.swell a).fits fit hv.neg)
    (fun _ _ => h.slow _)

variable [ArcTheory]

theorem difZ_price (h : s.Good a f) {r : ℝ} (pr : Price r f)
    {v : a.Z} (hv : Price 0 v) :
    Price (r - s.q) (fun p x => difZ (f p) x v) :=
  fun p x => by simpa using
    (h.discHol p x).price_difZ_disc (fun _ _ => pr p _) mem_disc_self hv

theorem dif (h : s.Good a f) {v : a.Z} (hv : Price 0 v) :
    Comfy s.l.tests (s.box a) (fun p x => difZ (f p) x v) := by
  obtain ⟨r, pr⟩ := h.price
  refine Comfy.closed fun q => ?_
  let c := max (s.q + 1) (q - r + 2 * s.q)
  have hc : s.q < c := lt_of_lt_of_le (by linarith) (le_max_left ..)
  have ht : Price c (mon c • v) := by simpa using (Price.mon c).smul hv
  refine ⟨_, ((h.shift (ht.mono hc.le)).sub h.toComfy).cmul (mon (-c)), fun p x => ?_⟩
  have hr : Price c (x + mon c • v - x) := by simpa
  have hp := (h.discHol p x).price_sub_difZ_disc (fun _ _ => pr p _) (hr.high hc) hr
  rw [add_sub_cancel_left, (h.hol ..).difZ_dir_smul] at hp
  have hi := (Price.mon (-c)).smul hp
  rw [smul_sub, smul_smul, ← mon_add, neg_add_cancel, mon_zero, one_smul,
    KC.smul_def] at hi
  exact hi.sub_symm.mono (by linarith [show q - r + 2 * s.q ≤ c from le_max_right ..])

end Good

end Room

namespace Sings
variable {u : Bench d k} {a b : Pad d k} {f : Booklet u a}
variable [ArcTheory]

theorem dif (h : Sings u a f) (v : ∀ [Zoom], a.Z)
    (hv : ∀ [Zoom], Price 0 v) (sv : SolidWay a fun _ _ => v) :
    Sings u a (fun s i p x => difZ (f s i p) x v) :=
  h.step (fun _ g p x => difZ (g p) x v)
    (fun _ _ h => h.dif hv)
    (fun _ _ _ h h' => funext fun _ => funext fun _ => (h.hol ..).difZ_add (h'.hol ..) _)
    1 (fun _ _ h _ pr => by simpa using h.difZ_price pr hv)
    (fun hs n => (hs (n + 1)).dif _ sv)

end Sings

namespace Tune
variable [ArcTheory] {u : Bench d k} {a : Pad d k} {f g : Booklet u a} {n : ℕ}

theorem sub (h : Tune n f) (h' : Tune n g) :
    Tune n (fun s i p z => f s i p z - g s i p z) :=
  (h.add (h'.solid (Solid.zero.sub Solid.one))).of_eq fun _ _ _ _ => by simp [sub_eq_add_neg]

/-- Invert a positive scalar plus Euler operator on jets at zero
in the Euler coordinate. -/
private theorem euler
    (l : ∀ [Zoom] (s : Room d k), s.P → a.Z →ₗ[K] KC)
    (sv : ∀ v, SolidWay a v → Solid (fun s p => l s p (v s p)))
    (diag : ∀ [Zoom] (s : Room d k) p x, l s p (s.diag a p x) = 0)
    (e : Way a) (se : SolidWay a e)
    (unit : ∀ [Zoom] (s : Room d k) p, l s p (e s p) = 1)
    (h : Tune 0 f) (c : ℕ) (hc : 0 < c)
    (hyp : Tune n (fun s i p z =>
      c * f s i p z + l s p z * difZ (f s i p) z (e s p))) :
    Tune n f := by
  induction n generalizing f c with
  | zero => exact h
  | succ n ih =>
    refine ⟨ih h c hc hyp.down, ?_, ?_⟩
    · have t := (hyp.solid (Solid.const (c : ℂ)⁻¹)).note
      have : ∀ [Zoom], (c : KC) ≠ 0 := by intro; exact_mod_cast hc.ne'
      simpa [diag, this] using t
    · have deriv (v : Way a) (hv : SolidWay a v) :
          Tune n (fun s i p z =>
            c * difZ (f s i p) z (v s p) +
              l s p z * difZ (fun y => difZ (f s i p) y (v s p)) z (e s p) +
              l s p (v s p) * difZ (f s i p) z (e s p)) :=
        (hyp.dif v hv).of_eq fun s i p z => by
          have hj := h.hol s i p z
          have hk := hj.holAt_difZ_const (e s p)
          have hl := (HolAt.id (x := z)).linear (l s p)
          rw [((HolAt.const _).mul hj).difZ_add (hl.mul hk), hl.difZ_mul hk,
            (HolAt.const _).difZ_mul hj, difZ_const, HolAt.id.difZ_linear, difZ_id,
            hj.difZ_comm]
          ring
      have he : Tune n (fun s i p z => difZ (f s i p) z (e s p)) :=
        ih (fun _ _ _ _ => (h.hol ..).holAt_difZ_const _) (c + 1) (Nat.succ_pos _)
          ((deriv e se).of_eq fun _ _ _ _ => by rw [unit]; push_cast; ring)
      exact fun v hv => ih (fun _ _ _ _ => (h.hol ..).holAt_difZ_const _) c hc
        (((deriv v hv).sub (he.solid (sv v hv))).of_eq fun _ _ _ _ => by simp)

/-- Divide out a linear normal coordinate, losing one jet order. -/
theorem divide
    (l : ∀ [Zoom] (s : Room d k), s.P → a.Z →ₗ[K] KC)
    (sv : ∀ v, SolidWay a v → Solid (fun s p => l s p (v s p)))
    (diag : ∀ [Zoom] (s : Room d k) p x, l s p (s.diag a p x) = 0)
    (e : Way a) (se : SolidWay a e)
    (unit : ∀ [Zoom] (s : Room d k) p, l s p (e s p) = 1)
    (h : Tune 0 f)
    (hyp : Tune (n + 1) (fun s i p z => l s p z * f s i p z)) :
    Tune n f :=
  euler l sv diag e se unit h 1 Nat.zero_lt_one
    ((hyp.dif e se).of_eq fun _ _ _ _ => by
      rw [(HolAt.id.linear _).difZ_mul (h.hol ..), HolAt.id.difZ_linear, difZ_id, unit,
        Nat.cast_one])

end Tune

/-! ## Compact pullback -/

namespace Blanket
variable [Zoom]

def wing (r : ℝ) (x : K) : K := (1 - x * mon (-r)).smoothTransition

def cap (r : ℝ) (x : K) : KC := (wing r x * wing r (-x) : K)

omit [Boards] in
lemma crest (r : ℝ) {x : K} (h : High r x) : wing r x = 1 :=
  K.smoothTransition.one_of_small (by simpa using h.mul_price (Price.mon (-r)))

omit [Boards] in
lemma lt (r : ℝ) {x : K} (h : wing r x ≠ 0) : x * mon (-r) < 1 :=
  lt_of_not_ge fun g => h (K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr g))

omit [Boards] in
lemma support (r : ℝ) {x : K} (h : cap r x ≠ 0) : Price r x := by
  simp [cap] at h
  have hp := lt r h.1
  have hm := lt r h.2; rw [neg_mul] at hm
  have hd : Price 0 (x * mon (-r)) :=
    Price.one.of_abs_le (by simpa only [abs_one] using
      (abs_lt.mpr ⟨by simpa using neg_lt_neg hm, hp⟩).le)
  simpa [mul_assoc, ← mon_add] using hd.mul (Price.mon r)

omit [Boards] in
lemma arc [ElemTheory] (r : ℝ) {x : K → K}
    (hx : Arc x) (h : ∀ t ∈ delta, High r (x t - x 0)) :
    Arc (fun t => wing r (x t)) :=
  (hol_smoothTransition (1 - x 0 * mon (-r))).arc
    ((Arc.const _).sub (hx.mul (.const _))) <| fun _ ht => by
      show High _ _
      rw [sub_sub_sub_cancel_left, ← sub_mul]
      simpa using (h _ ht).neg.mul_price (Price.mon (-r))

variable {P A B A' B' : Type} [Reps A A'] [Reps B B'] [AddCommGroup A] [AddCommGroup B]
  [Prices A] [Prices B]

omit [Boards]

structure Covers (q : ℝ) (b : Box P A) (f : A → KC) : Prop where
  minus {x y} : b.tests.walk x → b.tests.walk y → b.tests.walk fun t => x t - y t
  lift : Lifts f
  supp {p x y} : f (x - y) ≠ 0 → b.fits p y → b.fits p x
  walk {x} : b.tests.walk x → Arc fun t => f (x t)
  one {x} : High q x → f x = 1
  price (x) : Price 0 (f x)

lemma Covers.cap [ElemTheory] {q w r : ℝ} (hw : r ≤ w) (hr : r ≤ q) (c : P → K) :
    Covers q ⟨Tests.discK w, fun p x => Price r (x - c p)⟩ (Blanket.cap r) where
  minus x y := ⟨x.1.sub y.1, fun _ h => by rw [sub_sub_sub_comm]; exact (x.2 _ h).sub (y.2 _ h)⟩
  lift := (((LiftsOn.const _).sub (LiftsOn.id.mul (.const _))).smoothTransition.mul
    ((LiftsOn.const _).sub (LiftsOn.id.neg.mul (.const _))).smoothTransition).ofK
  supp h g := by simpa only [sub_add_sub_cancel] using (support r h).add g
  walk x := ((arc r x.1 (fun _ h => (x.2 _ h).mono hw)).mul (arc r x.1.neg
    (fun _ h => by simpa [sub_eq_add_neg, add_comm] using ((x.2 _ h).mono hw).neg))).ofK
  one h := by simp [Blanket.cap, crest r (h.mono hr), crest r (h.mono hr).neg]
  price _ := Price.ofK <| by
    unfold wing
    exact ((Price.smoothTransition _).mul (.smoothTransition _)).mono (by simp)

variable {q : ℝ}

lemma Covers.prod {a : Box P A} {b : Box P B} {f : A → KC} {g : B → KC}
    (ha : Covers q a f) (hb : Covers q b g) :
    Covers q (a.prod b) (fun x => f x.1 * g x.2) where
  minus x y := ⟨ha.minus x.1 y.1, hb.minus x.2 y.2⟩
  lift := (ha.lift.comp LiftsOn.id.fst (Set.mapsTo_univ ..)).mul
    (hb.lift.comp LiftsOn.id.snd (Set.mapsTo_univ ..))
  supp h g := ⟨ha.supp (left_ne_zero_of_mul h) g.1, hb.supp (right_ne_zero_of_mul h) g.2⟩
  walk x := (ha.walk x.1).mul (hb.walk x.2)
  one x := by simp [ha.one x.fst, hb.one x.snd]
  price _ := ((ha.price _).mul (hb.price _)).mono (by simp)

lemma Covers.pi {ι : Type} [Fintype ι]
    {a : ι → Box P A} {f : ι → A → KC}
    (ha : ∀ i, Covers q (a i) (f i)) :
    Covers q (Box.pi a) (fun x => ∏ i, f i (x i)) where
  minus x y i := (ha i).minus (x i) (y i)
  lift := by
    classical
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp; exact .const _
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact ((ha i).lift.comp (LiftsOn.id.apply i) (Set.mapsTo_univ ..)).mul ih
  supp h g i := (ha i).supp (Finset.prod_ne_zero_iff.mp h _ (Finset.mem_univ _)) (g i)
  walk x := by
    classical
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp; exact .const _
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact ((ha i).walk (x i)).mul ih
  one x := Finset.prod_eq_one fun i _ => (ha i).one (x.apply i)
  price _ := Finset.prod_induction _ _ (fun _ _ h g => (h.mul g).mono (by simp)) .one
    (fun i _ => (ha i).price _)

def piece {ι : Type} [Fintype ι] (r : ι → ℝ) (x : ι → K) : KC :=
  ∏ i, cap (r i) (x i)

lemma Covers.boxK [ElemTheory] {ι : Type} [Fintype ι] {w r : ι → ℝ} (c : P → ι → K)
    (hw : ∀ i, r i ≤ w i) (hr : ∀ i, r i ≤ q) :
    Covers q (Box.boxK w r c) (piece r) := by
  have h := pi (fun i => cap (hw i) (hr i) (fun p => c p i))
  exact ⟨h.minus, h.lift, h.supp, h.walk, h.one, h.price⟩

def base (w : Widths) : X3 → KC := piece ![w.pulse, w.spot, w.spot]
def tile (w : Widths) : Y2 → KC := piece ![w.spot, w.pulse]

def sheet (w : Widths) : (a : Pad d k) → a.Z → KC
  | .x => base w
  | .m _ => fun z : X3 × Y2 => base w z.1 * tile w z.2
  | .w _ => fun z : d.Part → Y2 => ∏ i, tile w (z i)

end Blanket

theorem Room.covers [Zoom] [ElemTheory] (s : Room d k) (a : Pad d k) :
    Blanket.Covers s.q (s.box a) (Blanket.sheet s.l.widths a) := by
  have b := s.pulse_b.le
  have x := s.spot_x.le
  have t := x.trans (s.xWidth.trans s.bWidth)
  have p := b.trans s.bWidth
  have hx : Blanket.Covers s.q s.l.x (Blanket.base s.l.widths) :=
    .boxK _ (by intro i; fin_cases i; exact b; exact x; exact x)
      (by intro i; fin_cases i; exact p; exact t; exact t)
  have hy i : Blanket.Covers s.q (s.l.y i) (Blanket.tile s.l.widths) :=
    .boxK _ (by intro i; fin_cases i; exact x; exact b)
      (by intro i; fin_cases i; exact t; exact p)
  cases a with
  | x => exact hx
  | m _ => exact hx.prod (hy _)
  | w _ => exact Blanket.Covers.pi (fun _ => hy _)

/-- Equality at ties and along plot slices. -/
structure Room.Ice [Zoom] (s : Room d k) {A : Type} (f : s.P → A) : Prop where
  tie {p p'} : s.l.tests.tie p p' → f p = f p'
  plot {p} : s.l.tests.plot p → ∀ i j, f (p i) = f (p j)

theorem Room.Ice.slow [Zoom] {s : Room d k} {A : Type} {x : s.P → A}
    (hx : s.Ice x)
    {p} (hp : s.l.tests.plot p) (f : s.P → A → KC)
    (h : ∀ a, s.l.tests.code.ok fun i => f (p i) a) :
    s.l.tests.code.ok fun i => f (p i) (x (p i)) := by
  cases isEmpty_or_nonempty s.l.tests.code.D with
  | inl =>
    exact (congrArg s.l.tests.code.ok (Subsingleton.elim _ _)).mp
      (s.l.tests.code.const 0)
  | inr he =>
    obtain ⟨j⟩ := he
    refine (congrArg s.l.tests.code.ok ?_).mpr (h (x (p j)))
    funext i; rw [hx.plot hp i j]

abbrev LinkMap (a b : Pad d k) := ∀ [Zoom] (s : Room d k), s.P → a.Z → b.Z

/-- A linear map between active spaces in each fiber. -/
structure Carrier (a b : Pad d k) (l : LinkMap a b) : Prop where
  linear [Zoom] (s : Room d k) (p) : IsLinearMap K (l s p)
  solid (v) : SolidWay a v → SolidWay b fun s p => l s p (v s p)
  diag [Zoom] (s : Room d k) (p x) : l s p (s.diag a p x) = s.diag b p x
  lift [Zoom] (s : Room d k) : Lifts (Function.uncurry (l s))
  ice [Zoom] (s : Room d k) (z) : s.Ice fun p => l s p z
  walk [Zoom] (s : Room d k) {p z} : s.l.tests.walk p → (s.box a).tests.walk z →
    (s.box b).tests.walk fun i => l s (p i) (z i)
  fits [Zoom] (s : Room d k) {p z} :
    (s.box a).fits p z → (s.box b).fits p (l s p z)

namespace Carrier
variable {a b c : Pad d k} {l : LinkMap a b} {m : LinkMap b c}

theorem id : Carrier a a (fun _ _ z => z) where
  linear _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  solid _ h := h
  diag _ _ _ := rfl
  lift _ := .snd .id
  ice _ _ := ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  walk _ _ _ _ h := h
  fits _ _ _ h := h

theorem comp (g : Carrier b c m) (h : Carrier a b l) :
    Carrier a c (fun s p z => m s p (l s p z)) where
  linear s p := ⟨fun _ _ => by rw [(h.linear s p).map_add, (g.linear s p).map_add],
    fun _ _ => by rw [(h.linear s p).map_smul, (g.linear s p).map_smul]⟩
  solid v hv := g.solid _ (h.solid _ hv)
  diag _ _ _ := by rw [h.diag, g.diag]
  lift s := (g.lift s).comp (LiftsOn.id.fst.pair (h.lift s)) (Set.mapsTo_univ ..)
  ice s z := by
    constructor
    · intro p p' t; rw [(h.ice s z).tie t]; exact (g.ice s _).tie t
    · intro p t i j; rw [(h.ice s z).plot t i j]; exact (g.ice s _).plot t i j
  walk s _ _ p z := g.walk s p (h.walk s p z)
  fits s _ _ z := g.fits s (h.fits s z)

theorem free [Zoom] (h : Carrier a b l) {s : Room d k} {f : s.Sheaf b} (hf : s.Good b f) :
    Comfy s.l.tests (.free (s.box a).tests) (fun p z => f p (l s p z)) :=
  hf.toComfy.comp (fun p _ => p) (l s) (LiftsOn.id.fst.pair (h.lift s))
    (fun _ _ p z => ⟨p, h.walk s p z⟩)
    (fun _ _ _ _ p z => ⟨p, by rw [(s.swell a).tie z, (h.ice s _).tie p]; apply Tests.self⟩)
    (by intros; trivial)
    (fun _ z p => (h.ice s z).slow p f (fun x => hf.slow x p))

end Carrier

namespace Room
variable [Zoom] (s : Room d k) {a b : Pad d k}

/-- Inflate a profile from b: read back, with a compact cutoff on
what was forgotten. -/
def pad (l : s.P → a.Z → b.Z) (r : s.P → b.Z → a.Z)
    (f : s.Sheaf b) : s.Sheaf a :=
  fun p z => Blanket.sheet s.l.widths a (z - r p (l p z)) * f p (l p z)

variable {l : s.P → a.Z → b.Z} {r : s.P → b.Z → a.Z}

theorem pad_price [ElemTheory] {f : s.Sheaf b} {q : ℝ} (hf : Price q f) :
    Price q (s.pad l r f) :=
  fun p z => (((s.covers a).price _).mul (hf p _)).mono (by simp)

theorem pad_at [ElemTheory] (f : s.Sheaf b) (p z)
    (hz : r p (l p z) = z) :
    s.pad l r f p z = f p (l p z) := by
  rw [pad, hz, sub_self, (s.covers a).one .zero, one_mul]

open Filter in
theorem pad_near [ElemTheory] [ArcTheory]
    (f : s.Sheaf b) (p z) (h : HolAt (fun v => r p (l p v)) z)
    (hz : r p (l p z) = z) :
    s.pad l r f p =ᶠ[nhdsZ z] fun v => f p (l p v) := by
  refine ((HolAt.id.sub h).contAtZ.tendsto.eventually (disc_mem_nhdsZ s.q)).mono
    fun v hv => ?_
  rw [pad, (s.covers a).one, one_mul]
  simpa [hz] using (show High _ _ from hv)

end Room

namespace Carrier

variable {a b : Pad d k} {l : LinkMap a b} {r : LinkMap b a}
variable [Zoom] {s : Room d k} [ElemTheory]

theorem pad (h : Carrier a b l) (g : Carrier b a r)
    {f : s.Sheaf b} (hf : s.Good b f) :
    s.Good a (s.pad (l s) (r s) f) := by
  let w := Blanket.sheet s.l.widths a
  have hw := s.covers a
  have T := g.comp h
  have cap : Comfy s.l.tests (.free (s.box a).tests)
      (fun p z => w (z - r s p (l s p z))) := by
    refine ⟨hw.lift.comp (LiftsOn.id.snd.sub (T.lift s)) (Set.mapsTo_univ ..),
      fun hp hx => hw.walk (hw.minus hx (T.walk s hp hx)), ?_, by intros; trivial, ?_⟩
    · intro p p' z z' hp hz
      rw [(s.swell a).tie hz, (T.ice s z').tie hp]
    · intro p z hp
      exact (T.ice s z).slow hp (fun _ y => w (z - y)) (fun y => s.l.tests.code.const _)
  have free := cap.mul (h.free hf)
  obtain ⟨q, pq⟩ := hf.price
  exact ⟨⟨free.lift, free.arc, free.tie, (fun t => hw.supp
    (left_ne_zero_of_mul t) (g.fits s (hf.supp (right_ne_zero_of_mul t)))), free.slow⟩,
    q, s.pad_price pq⟩

end Carrier

namespace Sings

variable {u : Bench d k} {a b : Pad d k} {f : Booklet u b}
  {l : LinkMap a b} {r : LinkMap b a}
  [ArcTheory] [ElemTheory]

theorem pad (k : Sings u b f)
    (h : Carrier a b l) (g : Carrier b a r) :
    Sings u a (fun s i => s.pad (l s) (r s) (f s i)) :=
  k.step _
    (fun _ _ hf => (h.pad g hf).toComfy)
    (fun _ _ _ _ _ => by funext; exact mul_add ..)
    0 (fun s _ _ _ p => by rw [zero_mul, sub_zero]; exact s.pad_price p)
    (fun t n =>
      ((t n).pull (fun s p => (h.linear s p).mk' _) h.solid h.diag).congr
        (fun _ _ _ _ => (h.pad g (k.good ..)).hol ..)
        fun s _ p x => s.pad_near _ p _
          (HolAt.id.linear (((g.comp h).linear s p).mk' _))
          ((g.comp h).diag s p x))

theorem pull (hf : Sings u b f)
    (h : Carrier a b l) (g : Carrier b a r)
    (e : ∀ [Zoom] (s : Room d k) p z, r s p (l s p z) = z) :
    Sings u a (fun s i p z => f s i p (l s p z)) :=
  (hf.pad h g).of_eq (fun s _ p z => (s.pad_at _ _ _ (e s p z)).symm)

end Sings

/-! ## Compact Hadamard lemma

For a profile vanishing on the zero locus of a normal coordinate,
divide by the coordinate. The result remains compact; arc regularity
comes from a line integral (the profile is assumed liftable).
-/

abbrev ScalarMap (a : Pad d k) := ∀ [Zoom] (s : Room d k), s.P → a.Z → K

structure Normal (a : Pad d k) (n : ScalarMap a) (e : ∀ [Zoom], a.Z) : Prop where
  linear [Zoom] (s : Room d k) p : IsLinearMap K (fun z => (n s p z : KC))
  solid (v) : SolidWay a v → Solid fun s p => n s p (v s p)
  diag [Zoom] (s : Room d k) p x : n s p (s.diag a p x) = 0
  unit [Zoom] (s : Room d k) p : n s p e = 1
  ice [Zoom] (s : Room d k) z : s.Ice fun p => n s p z
  flat : Carrier a a fun s p z => z - n s p z • e
  price [Zoom] : Price 0 e
  tidy : SolidWay a fun _ _ => e

namespace Room

variable [Zoom]

omit [Boards] in
lemma mix_boxK {ι : Type} {w : ι → ℝ} {x y : K → ι → K}
    (hx : (Tests.boxK w).walk x) (hy : (Tests.boxK w).walk y)
    {t : K} (ht : Price 0 t) :
    (Tests.boxK w).walk (fun i => x i + t • (y i - x i)) := by
  intro j
  refine ⟨(hx j).1.add ((Arc.const t).mul ((hy j).1.sub (hx j).1)), ?_⟩
  intro a ha
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [add_sub_add_comm, ← mul_sub, sub_sub_sub_comm (y a j), mul_comm t]
  exact ((hx j).2 a ha).add (by simpa using
    (((hy j).2 a ha).sub ((hx j).2 a ha)).mul_price ht)

theorem mix (s : Room d k) (a : Pad d k) {x y : K → a.Z}
    (hx : (s.box a).tests.walk x) (hy : (s.box a).tests.walk y)
    {t : K} (ht : Price 0 t) :
    (s.box a).tests.walk (fun i => x i + t • (y i - x i)) := by
  cases a with
  | x => exact mix_boxK hx hy ht
  | m _ => exact ⟨mix_boxK hx.1 hy.1 ht, mix_boxK hx.2 hy.2 ht⟩
  | w _ => exact fun j => mix_boxK (hx j) (hy j) ht

def divide (s : Room d k) {a : Pad d k} (n : s.P → a.Z → K)
    (e : a.Z) (f : s.Sheaf a) : s.Sheaf a :=
  fun p z => if n p z = 0 then difZ (f p) z e else (n p z : KC)⁻¹ * f p z

end Room

namespace Normal
variable {a : Pad d k} {n : ScalarMap a} {e : ∀ [Zoom], a.Z}
  [Zoom] {s : Room d k} {f : s.Sheaf a}

theorem flat_zero (h : Normal a n e) (p : s.P) (z : a.Z) :
    n s p (z - n s p z • e) = 0 := by
  let L := (h.linear s p).mk' _
  have ht : L e = 1 := by
    change (n s p e : KC) = 1
    rw [h.unit]; simp
  have : L (z - n s p z • e) = 0 := by
    rw [map_sub, map_smul, ht, KC.smul_def, mul_one]
    exact sub_self _
  simpa using (show (n s p _ : KC) = 0 from this)

theorem divide_good [ArcTheory] [IntegrationTheory] [GenericTheory]
    (h : Normal a n e) (hf : s.Good a f)
    (van : ∀ p z, n s p z = 0 → f p z = 0) :
    s.Good a (s.divide (n s) e f) ∧
      ∀ q, Price q f → Price (q - s.q) (s.divide (n s) e f) := by
  let v p z := z - n s p z • e
  let x p z (t : K) := v p z + t • (z - v p z)
  obtain ⟨D, hd, he, hp⟩ : ∃ D : s.Sheaf a, Comfy s.l.tests (s.box a) D ∧
      (∀ p z, D p z = difZ (f p) z e) ∧
      ∀ q, Price q f → Price (q - s.q) D :=
    ⟨_, hf.dif h.price, fun _ _ => rfl, fun _ pf => hf.difZ_price pf h.price⟩
  let g p z t := D p (x p z t)
  have xl (p z) : Lifts (x p z) := (.add (.const _) (.smul .id (.const _)))
  have gl (p z) : Lifts (g p z) :=
    hd.lift.comp ((LiftsOn.const p).pair (xl p z)) (Set.mapsTo_univ ..)
  have eq (p z) : s.divide (n s) e f p z = integralZ unitZ (g p z) := by
    unfold Room.divide
    split
    · rename_i hz
      rw [← he]; simp [g, x, v, hz, unitZ_const]
    · rename_i hz
      rw [inv_mul_eq_iff_eq_mul₀ (by simpa using hz), ← KC.smul_def, ← integralZ_smul]
      have fx : Lifts (fun t => f p (x p z t)) :=
        hf.lift.comp ((LiftsOn.const p).pair (xl p z)) (Set.mapsTo_univ ..)
      have ft (t) : HasDifZ (x p z) t 1 (n s p z • e) := by
        simpa [x, v] using
          ((HasDifZ.const (x := t) (v := 1) (v p z)).add
            (HasDifZ.id.smul (HasDifZ.const (z - v p z))))
      change _ = integralZ (boxZ 0 1) _
      rw [integralZ_eq_sub (fx.mono (Set.subset_univ _))
        (((LiftsOn.const _).smul (gl p z)).mono (Set.subset_univ _)) (fun t _ => by
          unfold g; rw [he]
          simpa only [(hf.hol ..).difZ_dir_smul] using (hf.hol ..).hasDifZ_comp (ft t))]
      simp [x, van p (v p z) (h.flat_zero p z)]
  have cheap (q : ℝ) (pf : Price q f) : Price (q - s.q) (s.divide (n s) e f) := by
    intro p z
    rw [eq, ← zero_add (q - s.q)]
    exact price_integralZ_finite (by rw [unitZ_mass]; exact .one)
      ((gl p z).mono (Set.subset_univ _)) (fun t _ => hp q pf p _)
  obtain ⟨q, pq⟩ := hf.price
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, _, cheap q pq⟩, cheap⟩
  · rw [show s.divide (n s) e f = fun p z => integralZ unitZ (g p z)
        from funext fun p => funext (eq p)]
    apply LiftsOn.integralZ_finite
    have vl := (h.flat.lift s).comp
      (LiftsOn.id (A := (s.P × a.Z) × K) (U := Set.univ ×ˢ unitZ.set)).fst (Set.mapsTo_univ ..)
    exact hd.lift.comp (LiftsOn.id.fst.fst.pair
      (vl.add (LiftsOn.id.snd.smul (LiftsOn.id.fst.snd.sub vl)))) (Set.mapsTo_univ ..)
  · intro p z hp hz
    simp only [eq]
    refine arc_integralZ_finite (fun t ht => hd.arc (x := fun i => x (p i) (z i) t) hp
      (s.mix a (h.flat.walk s hp hz) hz ?_)) (fun _ _ => (gl ..).mono (Set.subset_univ _))
    rw [unitZ_set_k] at ht
    exact Price.one.of_abs_le (by simpa only [abs_one, abs_of_nonneg ht.1] using ht.2)
  · intro p p' z z' hp hz
    obtain rfl := (s.swell a).tie hz
    unfold Room.divide
    rw [(h.ice s z).tie hp]
    split
    · rw [← he, ← he]; exact hd.tie hp hz
    · rw [hf.tie hp hz]
  · intro p z
    unfold Room.divide
    split
    · rw [← he]; exact hd.supp
    · exact fun t => hf.supp (right_ne_zero_of_mul t)
  · intro p z hp
    refine (h.ice s z).slow hp (fun p y => if y = 0 then difZ (f p) z e
      else (y : KC)⁻¹ * f p z) (fun y => ?_)
    split
    · simp only [← he]; exact hd.slow _ hp
    · exact s.l.tests.code.mul (s.l.tests.code.const _) (hf.slow _ hp)

end Normal

theorem Room.divide_mul [Zoom] (s : Room d k) {a : Pad d k} (n : s.P → a.Z → K)
    (e : a.Z) (f : s.Sheaf a) (p z) (h : n p z = 0 → f p z = 0) :
    n p z * s.divide n e f p z = f p z := by
  rw [divide]
  split
  · rename_i hz; simp [hz, h hz]
  · rename_i hz; exact mul_inv_cancel_left₀ (by simpa using hz) _

theorem Sings.divide [ArcTheory] [IntegrationTheory] [GenericTheory]
    {a : Pad d k} {n : ScalarMap a} {e : ∀ [Zoom], a.Z}
    {u : Bench d k} {f : Booklet u a}
    (hf : Sings u a f) (h : Normal a n e)
    (van : ∀ [Zoom] (s : Room d k) i p z, n s p z = 0 → f s i p z = 0) :
    Sings u a (fun s i => s.divide (n s) e (f s i)) where
  good s i := (h.divide_good (hf.good s i) (van s i)).1
  joint s i j k v := by
    rw [hf.joint s v]
    funext p z
    simp only [Room.divide, Pi.add_apply]
    split
    · exact ((hf.good ..).hol ..).difZ_add ((hf.good ..).hol ..) _
    · rw [mul_add]
  fee := by
    obtain ⟨c, g⟩ := hf.fee
    exact ⟨c + 1, fun s i r t => by
      rw [add_mul, one_mul, ← sub_sub]
      exact (h.divide_good (hf.good s i) (van s i)).2 _ (g s i r t)⟩
  tune m := .divide (fun s p => (h.linear s p).mk' _) h.solid
    (fun s p x => by
      change (n s p _ : KC) = _
      simp [h.diag])
    _ h.tidy
    (fun s p => by
      change (n s p e : KC) = _
      simp [h.unit])
    (fun s i => (h.divide_good (hf.good s i) (van s i)).1.hol)
    ((hf.tune _).of_eq fun s i p z => s.divide_mul _ _ _ _ _ (van s i p z))

/-! ## Harvesting the validity and cost bounds -/

namespace Bench

def plain
    (T : ∀ [Zoom], Room d k → Type)
    (J : ∀ [Zoom] (s : Room d k), T s → T s → T s → Prop)
    (F : ∀ [Zoom] (s : Room d k), T s → ℝ → Prop) : Bench d k where
  trial := T
  joint := J
  fee := F
  note _ := True
  nil := trivial
  plus _ _ := trivial
  coef _ _ := trivial
  coord _ _ := trivial

lemma plain_tune [ArcTheory] {T J F} {a : Pad d k}
    (f : Booklet (plain T J F) a)
    (h : ∀ [Zoom] (s : Room d k) i p z, HolAt (f s i p) z) (n : ℕ) :
    Tune n f := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih => exact ⟨ih f h, trivial, fun _ _ =>
      ih _ fun _ _ _ _ => (h ..).holAt_difZ_const _⟩

lemma test [ArcTheory] {T J F} {a : Pad d k}
    {f : Booklet (plain T J F) a}
    (good : ∀ [Zoom] (s : Room d k) i, s.Good a (f s i))
    (joint : ∀ [Zoom] (s : Room d k) i j k, J s i j k → f s k = f s i + f s j)
    (price : ∀ [Zoom] (s : Room d k) i r, F s i r → Price r (f s i)) :
    Sings (plain T J F) a f where
  good := good
  joint _ := joint _ _ _ _
  fee := ⟨0, fun s i r h => by simpa using price s i r h⟩
  tune := plain_tune f fun _ _ => (good ..).hol

end Bench

open Filter in
lemma Sings.cheap {u : Bench d k} {a : Pad d k} {f : Booklet u a}
    (h : Sings u a f) :
    ∀ᶠ c in atTop, ∀ [Zoom] (s : Room d k) i r,
      u.fee s i r → Price (r - c * s.q) (f s i) :=
  let ⟨c, g⟩ := h.fee
  (eventually_ge_atTop c).mono fun _ le _ s i r t =>
    (g s i r t).mono (by have := s.q0; gcongr)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Rows
