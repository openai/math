module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Hero.Signals
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BDictMintBoost

/-!
# Keyway Credit: chord transfer

Fixed point on each slot after peeling its phase (ADS F.C).
Use the laws in all required modes; prove exact reassembly
including along ruling integrals. This file packages the
geometry conditions needed for a mode to hit the target
slot with the right gain, and gets the steps modulo these.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Hero

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc E.Engine E.Engine.Butterfly
open scoped Classical FastAdd

variable [Zoom]

/-!
## Waiting for a mode

For each slot-authorized mode, we'll put chord data into the Mode
column. The other column holds the same objects per clock. The
predicate below says Fourier analysis matches columns; and at the
slot we'd hear nothing using a slice of the clock column for any
unauthorized pitch. If one column (Mode) is quiet, the other too at
the slot.

Crucially we can run chord *operations* on both columns, including
the transport integrals. Working one point across a chord at
a time, no splitting over a chamber wall or differentiating an
integral germ.
-/

section

open Head Lyre

variable [Request] [Design] [Forecast] [E.Size]
variable {m : Menu} {n : ℕ}

namespace Studio

/-- The pitch we'll be listening for, reserved at a slot. -/
structure Bell (s : Studio m n) where
  p : s.podium
  I : Finset (Fin n)
  t : K

namespace Bell
variable {s : Studio m n} (d : s.Bell)

abbrev X (m : Menu) := Mode m K
abbrev Field (m : Menu) (A : Type) := X m → A
abbrev θ := s.angle d.p d.t
abbrev Want := s.matchesSlot d.p d.I d.t

/-- Duty implies pitch, and now a legal mode the window must handle. -/
def Duty (k) := d.Want k ∧ s.SoloMode k

variable {A A₀ : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Module KC A] [Reps A A₀]

structure Wait (f g : Field m A) : Prop where
  lifts : Lifts f
  per : PeriodicZ f
  mode (k) : CartInt k → d.Want k →
    fourierCoeffZ f k = if d.Duty k then g k else 0
  off (k) : CartInt k → ¬ d.Want k →
    fourierCoeffZ (fun x => f (d.θ + Yard.trim s.hue x)) k = 0

namespace Wait
variable {d} {f f' g g' : Field m A}

lemma zero : d.Wait (fun _ => (0:A)) (fun _ => (0:A)) where
  lifts := .const _
  per _ _ _ := rfl
  mode _ _ _ := by rw [fourierCoeffZ_zero, ite_self]
  off _ _ _ := fourierCoeffZ_zero _

variable [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

lemma add (h : d.Wait f g) (h' : d.Wait f' g') :
    d.Wait (fun x => f x + f' x) (fun x => g x + g' x) where
  lifts := h.lifts.add h'.lifts
  per x k i := congrArg₂ (· + ·) (h.per x k i) (h'.per x k i)
  mode k i w := by
    rw [fourierCoeffZ_add, h.mode k i w, h'.mode k i w]
    split <;> simp
  off k i w := by rw [fourierCoeffZ_add, h.off k i w, h'.off k i w, add_zero]

variable [IsScalarTower K KC A] {B B₀ : Type}
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Module KC B] [IsScalarTower K KC B] [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀]
  [RepsCart B B₀]

lemma map (h : d.Wait f g) (L : A →ₗ[KC] B) :
    d.Wait (fun x => L (f x)) (fun x => L (g x)) where
  lifts := h.lifts.linear (L.restrictScalars K)
  per x k i := congrArg L (h.per x k i)
  mode k i w := by
    rw [← map_fourierCoeffZ, h.mode k i w]
    split
    · rfl
    · exact map_zero L
  off k i w := by rw [← map_fourierCoeffZ, h.off k i w, map_zero]

lemma lin (h : d.Wait f g) {L : A → B} (hl : IsLinearMap KC L) :
    d.Wait (fun x => L (f x)) (fun x => L (g x)) :=
  h.map (IsLinearMap.mk' _ hl)

lemma smul (h : d.Wait f g) (c : KC) : d.Wait (fun x => c • f x) (fun x => c • g x) :=
  h.map (c • LinearMap.id)

lemma scale (h : d.Wait f g) (c : K) : d.Wait (fun x => c • f x) (fun x => c • g x) := by
  simpa only [IsScalarTower.algebraMap_smul] using h.smul (algebraMap K KC c)

lemma sub (h : d.Wait f g) (h' : d.Wait f' g') :
    d.Wait (fun x => f x - f' x) (fun x => g x - g' x) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using h.add (h'.smul (-1))

variable [IntegrationTheory] [GenericTheory] {ι R : Type} [Reps ι R] (μ : MeasureZ ι) [μ.Finite]

lemma mode_int (k) {f : ι → Field m A}
    (l : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ)) :
    fourierCoeffZ (fun x => ∫ᶻ i, f i x ∂μ) k = ∫ᶻ i, fourierCoeffZ (f i) k ∂μ := by
  simp only [fourierCoeffZ_apply, ← integralZ_csmul]
  exact integralZ_swap_finite
    ((LiftsOn.id.fst.post (wave_lifts _)).csmul
      (l.comp (.pair LiftsOn.id.snd LiftsOn.id.fst) (fun _ h => ⟨h.2, trivial⟩)))

lemma integral {f g : ι → Field m A}
    (h : ∀ i ∈ μ.set, d.Wait (f i) (g i))
    (l : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ)) :
    d.Wait (fun x => ∫ᶻ i, f i x ∂μ) (fun x => ∫ᶻ i, g i x ∂μ) where
  lifts := LiftsOn.integralZ_finite
    (l.comp (.pair LiftsOn.id.snd LiftsOn.id.fst) (fun _ h => ⟨h.2, trivial⟩))
  per x k e := integralZ_congr fun i hi => (h i hi).per x k e
  mode k e w := by
    rw [mode_int μ k l]
    by_cases t : d.Duty k
    · rw [ite_eq_left t]
      exact integralZ_congr fun i hi => ((h i hi).mode k e w).trans (ite_eq_left t)
    · rw [ite_eq_right t, ← integralZ_zero μ]
      exact integralZ_congr fun i hi => ((h i hi).mode k e w).trans (ite_eq_right t)
  off k e w := by
    refine (mode_int μ k (f := fun i x => f i (d.θ + Yard.trim s.hue x))
      (l.comp (.pair LiftsOn.id.fst (LiftsOn.id.snd.post (s.comb _)))
        (fun _ h => ⟨h.1, trivial⟩))).trans ?_
    rw [← integralZ_zero μ]
    exact integralZ_congr fun i hi => (h i hi).off k e w

end Wait

variable [FourierTheory] {d}

lemma Wait.hush (u : s.Split) {f g : Field m KC}
    (h : d.Wait f g) (e : ∀ k, d.Duty k → g k = 0) : f d.θ = 0 := by
  refine s.peel_zero h.lifts h.per (fun k ik => ?_)
  by_cases w : d.Want k
  swap
  · exact h.off k ik w
  by_contra ne
  obtain ⟨j, ij, q, v⟩ := u.audible h.lifts h.per ik ne
  have t : Yard.trim s.hue k = Yard.trim s.hue j := by rw [← q]; simp [Yard.trim]
  apply v
  rw [h.mode j ij (w.congr t)]
  split
  · exact e _ ‹_›
  · rfl

lemma Wait.quiet (u : s.Split) {f g : Field m KM}
    (h : d.Wait f g) (e : ∀ k, d.Duty k → g k = 0) : f d.θ = 0 :=
  Matrix.ext (fun i j =>
    (h.map (Matrix.entryLinearMap KC KC i j)).hush u (fun k v => by rw [e k v, map_zero]))

lemma Wait.echo (u : s.Split) {f g f' g' : Field m KM}
    (h : d.Wait f g) (h' : d.Wait f' g')
    (e : ∀ k, d.Duty k → g k = g' k) : f d.θ = f' d.θ :=
  sub_eq_zero.mp ((h.sub h').quiet u fun k w => sub_eq_zero.mpr (e k w))

variable [Pen.Press] [HullTheory] [IntegrationTheory]

structure Rings (d : s.Bell) : Prop where
  ready : s.Ready
  split : s.Split
  room : d.p.Room s.post
  proper : Solo.Proper d.I
  time : d.t ∈ Tape.window s.y.b

lemma Rings.wait (h : d.Rings) {f} (a : s.Audio d.I f) {z} (hz : z ∈ d.p.s.D) :
    d.Wait (fun θ => f d.p.σ (θ, d.p.hit z)) (fun k => Clock.mode (f d.p.σ) k (d.p.hit z)) := by
  have t i j := a.tone h.ready d.p.σ (d.p.hit z) i j
  constructor
  · exact .matrix fun i j => (t i j).lifts
  · exact fun θ k ik => Matrix.ext fun i j => (t i j).per h.ready θ k ik
  · intro k ik w
    split
    · rfl
    next ne =>
      ext i j : 1
      exact (map_fourierCoeffZ (Matrix.entryLinearMap KC KC i j) _ _).trans
        (by_contra fun v => ne ⟨w, ((t i j).active h.ready ik v h.proper).1⟩)
  · intro k ik ne
    ext i j : 1
    exact (map_fourierCoeffZ (Matrix.entryLinearMap KC KC i j) _ _).trans
      (by_contra fun v => ne ((t i j).pitch h.ready h.split h.room h.proper h.time hz ik v).1)

end Bell
end Studio

end

/-!
## Two-column closure of the metric chord laws
-/

section

open Solo SW.Rosen
open scoped Matrix

/-- The secular step before adding the seed. -/
def nullMove (c : Solo.Scene) (v : Vec2 KC) (l : KC) (y f : MF) (z : K4) : KM :=
  let p := c.mom v l z
  let r := SW.Rosen.gauge l⁻¹
  c.taper z • (
    SW.cut p r (y z) - (c.ν z)⁻¹ • SW.complement (c.m z) p r (f z) -
    c.render v z (c.average (fun x => c.label v x (y x)) z + c.take (c.drive v l f) z))

namespace Long

/-! ## Integrating along the chord -/

variable (c : Solo.Scene) (v : Vec2 KC) (l : KC)
variable {X X₀ : Type} [Reps X X₀] {U : Set X}

private lemma vec_lifts {x z : X → KC} {y : X → Vec2 KC}
    (a : LiftsOn x U) (b : LiftsOn y U) (c : LiftsOn z U) :
    LiftsOn (fun i => vec (x i) (y i) (z i)) U := by
  refine .pi (fun j => ?_)
  fin_cases j
  · exact a
  · exact b.apply 0
  · exact b.apply 1
  · exact c

private lemma pair {x y : X → KM} (a : LiftsOn x U) (b : LiftsOn y U) :
    LiftsOn (fun i => EE.pair (x i) (y i)) U :=
  .sum (fun _ _ => .sum fun _ _ => (a.entry ..).mul (b.entry ..))

variable {c} (g : c.Good)
include g

lemma u : LiftsOn c.u c.D := by
  refine .matrix (fun i j => ?_)
  have r (i) : LiftsOn (fun z => c.G z i) c.D := .pi (fun k => g.G.lifts.entry ..)
  fin_cases i
  · exact .const _
  · exact (vec_lifts (.const 0) (r 0) (.const 0)).apply j
  · exact (vec_lifts (.const 0) (r 1) (.const 0)).apply j
  · exact .const _

lemma pols (j) : LiftsOn (fun z => c.pols v z j) c.D := by
  let f z := co (c.Γ z) (c.pol z) v
  have h (i) : LiftsOn (fun z => f z i) c.D :=
    have w : LiftsOn (fun z => (c.pol z)ᵀ i) c.D := .pi (fun k => g.pol.lifts.entry ..)
    vec_lifts (.const _) (g.Γ.lifts.mulVec w)
      (.sum fun k _ => (w.apply k).mul (.const _))
  simp only [Solo.Scene.pols, SW.pols]
  split
  · exact .matrix fun i k => (((h 0).apply i).mul ((h 0).apply k)).sub
      (((h 1).apply i).mul ((h 1).apply k))
  · exact .matrix fun i k => (((h 0).apply i).mul ((h 1).apply k)).add
      (((h 1).apply i).mul ((h 0).apply k))

lemma label {z y} (z' : LiftsOn z U) (mz : Set.MapsTo z U c.D) (a : LiftsOn y U) :
    LiftsOn (fun i => c.label v (z i) (y i)) U := by
  unfold Solo.Scene.label SW.readTT
  refine (g.amp_inv.lifts.comp z' mz).smul (.pi (fun j => ?_))
  exact (LiftsOn.const _).mul (pair
    ((((u g).matMul (pols v g j)).matMul (u g)).comp z' mz) a)

lemma omega {z y} (z' : LiftsOn z U) (mz : Set.MapsTo z U c.D) (a : LiftsOn y U) :
    LiftsOn (fun i => c.omega v l (z i) (y i)) U := by
  refine .pi (fun j => LiftsOn.mul ?_ (pair ((pols v g j).comp z' mz) a))
  simp only [div_eq_mul_inv, Solo.Scene.ν, mul_inv, inv_inv]
  exact (LiftsOn.const _).mul ((((LiftsOn.const _).mul
    (g.amp_inv.lifts.comp z' mz)).mul (.const _)).mul ((g.amp.lifts.comp z' mz).pow 2))

omit g in
lemma put_lifts (z) : Lifts (put z) := by
  rw [funext (put_eq z)]
  exact (LiftsOn.const _).add ((LiftsOn.id.sub (.const _)).smul (.const _))

variable [TransferTheory] [FilterTheory]

lemma slope (z) : LiftsOn (fun t => c.slope (put z t)) (put z ⁻¹' c.D) := by
  have h := g.slab.hinge.lifts.comp ((put_lifts z).mono
    (Set.subset_univ (put z ⁻¹' c.D))) (fun _ ht => ht)
  simp only [Slab.slope, put_here, put_put]
  refine (h.difZ_local (r := c.g) ?_).comp (f := fun t => (t, 1)) (LiftsOn.id.pair (.const 1))
    (fun _ ht => ⟨ht, trivial⟩)
  intro t ht
  have m : Set.MapsTo (put z) (disc c.g t) (Solo.patch c.R c.g (put z t)) := by
    intro r hr
    simpa using put_patch (T := c.R) (z := put z t) (S := c.g) (x := r)
      (by simpa)
  refine ⟨fun r hr => g.slab.stable ht (m hr), (g.slab.hinge.width ht).comp ?_ m⟩
  rw [funext (put_eq z)]
  exact (Hol.const _).add ((Hol.id.sub (.const _)).smul (.const _))

end Long

open Head Lyre

variable [Request] [Design] [Forecast] [E.Size]
variable {m : Menu} {n : ℕ}

namespace Studio

namespace Bell

variable {s : Studio m n} {c : Solo.Scene} {d : s.Bell}

lemma Wait.virtual (z p v iq) {y y' f f'}
    (a : d.Wait y y') (b : d.Wait f f') :
    d.Wait (fun x => c.virtualStep z p v iq (y x) (f x))
      (fun x => c.virtualStep z p v iq (y' x) (f' x)) :=
  ((a.lin (SW.lin_cut ..)).sub ((b.lin (SW.lin_virtual ..)).smul _)).smul _

structure Chord {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Module KC A] [Reps A R] (d : s.Bell) (c : Solo.Scene)
    (y y' : Field m (K4 → A)) : Prop where
  wait {z} : z ∈ c.D → d.Wait (fun x => y x z) (fun x => y' x z)
  lifts : LiftsOn (Function.uncurry y) (Set.univ ×ˢ c.D)

namespace Chord

variable (g : c.Good) (v : Vec2 KC) (l : KC)
include g

lemma label {y y'} (a : d.Chord c y y') :
    d.Chord c (fun x z => c.label v z (y x z)) (fun x z => c.label v z (y' x z)) where
  wait hz := ((a.wait hz).lin (SW.lin_readTT ..)).smul _
  lifts := Long.label v g LiftsOn.id.snd (fun _ h => h.2) a.lifts

lemma drive {f f'} (a : d.Chord c f f') :
    d.Chord c (fun x => c.drive v l (f x)) (fun x => c.drive v l (f' x)) where
  lifts := (LiftsOn.const _).smul (Long.omega v l g LiftsOn.id.snd (fun _ h => h.2) a.lifts)
  wait {z} hz := by
    have w : IsLinearMap KC (c.omega v l z) := by
      constructor
      · intro y y'
        funext j
        simp only [Solo.Scene.omega, (SW.lin_pair _).map_add, Pi.add_apply, mul_add]
      · intro t y
        funext j
        simp only [Solo.Scene.omega, (SW.lin_pair _).map_smul, Pi.smul_apply, mul_smul_comm]
    exact ((a.wait hz).lin w).smul _

variable [IntegrationTheory] [GenericTheory]
variable {z : K4} (hz : z ∈ c.D)
include hz

section

variable {f f' : Field m (K4 → SW.Lane KC)} (a : d.Chord c f f')
include a

lemma interval {r t} (m : Set.uIcc r t ⊆ c.chord z) {w : K → K}
    (l : LiftsOn w (put z ⁻¹' c.D)) :
    d.Wait (fun x => ∫ᶻ s in r..t, w s • f x (put z s))
      (fun x => ∫ᶻ s in r..t, w s • f' x (put z s)) := by
  have mp : Set.MapsTo (put z) (boxZ r t).set c.D :=
    (g.slab.maps hz).mono_left (by rwa [boxZ_set_k])
  refine Wait.integral (boxZ r t) (f := fun s x => w s • f x (put z s))
    (g := fun s x => w s • f' x (put z s))
    (fun s hs => (a.wait (mp hs)).scale _) ?_
  exact (l.comp LiftsOn.id.fst (fun _ h => mp h.1)).smul (a.lifts.comp
    (LiftsOn.id.snd.pair (LiftsOn.id.fst.post (Long.put_lifts z)))
    (fun _ h => ⟨trivial, mp h.1⟩))

lemma take :
    d.Wait (fun x => c.take (f x) z) (fun x => c.take (f' x) z) := by
  have l : LiftsOn (fun s => c.hinge (put z s)) (put z ⁻¹' c.D) :=
    g.slab.hinge.lifts.comp ((Long.put_lifts z).mono (Set.subset_univ _)) (fun _ h => h)
  exact (a.interval g hz Set.subset_union_left l).add
    (a.interval g hz Set.subset_union_right ((LiftsOn.const 1).sub l))

lemma average [TransferTheory] [FilterTheory] :
    d.Wait (fun x => c.average (f x) z) (fun x => c.average (f' x) z) := by
  have m : Set.uIcc (c.left z) (c.right z) ⊆ c.chord z := by
    rw [Slab.chord, Set.uIcc_comm (c.right z)]
    exact Set.uIcc_subset_uIcc_union_uIcc
  have mp := (g.slab.maps hz).mono_left m
  exact (((a.wait (mp Set.left_mem_uIcc)).scale _).add
      ((a.wait (mp Set.right_mem_uIcc)).scale _)).add
    (a.interval g hz m (Long.slope g z))

end

variable [TransferTheory] [FilterTheory]

/-- Closure through the entire secular move. -/
lemma move {y y' f f'} (a : d.Chord c y y') (b : d.Chord c f f') :
    d.Wait (fun x => nullMove c v l (y x) (f x) z)
      (fun x => nullMove c v l (y' x) (f' x) z) := by
  have t := ((a.label g v).average g hz).add ((b.drive g v l).take g hz)
  exact ((((a.wait hz).lin (SW.lin_cut ..)).sub
    (((b.wait hz).lin (SW.lin_complement ..)).smul _)).sub
    ((t.lin (SW.lin_writeTT _)).smul _)).smul _

end Chord
end Bell
end Studio

end

/-!
## A player's pad

Abstract transfer under recalibration of one window. We compare the
coordinate systems. The little secular frequency adjustment built into
the G window cancels *exactly* while moving the equation out of the
window into the solo frame. The determinant sign in the density
boost similarly cancels.

Here we package point comparisons. Later they are engineered for the
window of a matching mode. We call the phase and enhancement together
the dress.
-/

section

open Solo SW.Rosen

/-- One boost with dress. The dress is already in its final form
(opposite phase taken into account in complement channels). -/
structure Pad where
  c : Solo.Scene
  frame : K4 → Boost.Frame
  hit : K4 → K4
  dress : K4 → KC

namespace Pad

variable (p : Pad)

def M (z : K4) : KM →ₗ[KC] KM := (p.dress z)⁻¹ • (p.frame z).metric
def F (z : K4) : KM →ₗ[KC] KM := (p.dress z * p.c.n^2)⁻¹ • (p.frame z).charge
def stripe (y : MF) : MF := fun z => p.M z (y (p.hit z))
def flow (f : MF) : MF := fun z => p.F z (f (p.hit z))

open Axis

variable (w : Window) (z q : K4) (r : KC)

/-- Degree-zero sign of the boost. -/
def sign (z) := (p.frame z).j.det / (p.frame z).fee

def factor (w : Window) (z q) := p.dress z / w.e q

structure Fits : Prop where
  seat : q ∈ w.S
  hit : w.chart q = p.hit z
  jac : w.jac q = (p.frame z).j
  fee : (p.frame z).fee ≠ 0
  scale : w.scale = ((p.frame z).α ^ 2 : KC)⁻¹
  ratio : w.n = p.c.n * r
  freq : w.n ≠ 0
  e : w.e q ≠ 0
  dress : p.dress z ≠ 0
  m : w.m q = p.c.m z
  u : w.u q = p.c.u z
  vol : w.vol q = p.sign z * p.c.ν z
  taper : w.taper q = p.c.taper z
  fine : w.fine q = r^2

structure Sings (v : Vec2 KC) (l : KC) : Prop extends p.Fits w z q r where
  mom : w.p q = p.c.mom v l z
  gauge : w.v q = gauge l⁻¹
  amp : w.amp q = p.c.amp z
  pol : w.h q = p.c.pols v z
  b : w.b q = -l⁻¹
  fineTT : w.fineTT q = r

variable {p w z q r}

namespace Fits
variable (h : p.Fits w z q r)
include h

lemma n : p.c.n ≠ 0 ∧ r ≠ 0 :=
  mul_ne_zero_iff.mp (h.ratio ▸ h.freq)

lemma factor : p.factor w z q ≠ 0 :=
  div_ne_zero h.dress h.e

lemma sign : p.sign z ≠ 0 :=
  div_ne_zero (fun e => pow_ne_zero 2 h.fee (by rw [(p.frame z).fee_sq, e]; simp)) h.fee

lemma Y (y) : w.Y y q = p.factor w z q • p.stripe y z := by
  rw [Window.Y, Window.metric, stripe, M, h.hit, h.jac, h.scale,
    LinearMap.smul_apply, Boost.Frame.metric_apply]
  simp only [smul_smul, Pad.factor]
  congr 1
  field_simp [h.dress]

lemma F (f) :
    w.F f q = (p.factor w z q * p.sign z * p.c.n^2) • p.flow f z := by
  rw [Window.F, flow, Pad.F, h.hit, h.jac, LinearMap.smul_apply, Boost.Frame.charge_apply]
  simp only [Pad.sign, Pad.factor, smul_smul]
  congr 1
  field_simp [h.dress, h.fee, h.n.1]

lemma slice (y) :
    w.slice y q = p.factor w z q • SW.cut (w.p q) (w.v q) (p.stripe y z) := by
  rw [Window.slice, h.Y, (SW.lin_cut ..).map_smul]

lemma principalScale :
    w.fine q * (w.n ^ 2 * w.vol q)⁻¹ * (p.factor w z q * p.sign z * p.c.n^2) =
      p.factor w z q * (p.c.ν z)⁻¹ := by
  rw [h.fine, h.ratio, h.vol]
  simp only [mul_inv]
  field_simp [h.n.1, h.n.2, h.sign]

lemma residual {y seed rhs} (e : w.Y (y-seed) q = p.factor w z q • rhs) :
    p.stripe y z = p.stripe seed z + rhs := by
  rw [w.lin_Y.map_sub, Pi.sub_apply, h.Y, h.Y, ← smul_sub] at e
  have e := congrArg ((p.factor w z q)⁻¹ • ·) e
  simp only [inv_smul_smul₀ h.factor] at e
  exact sub_eq_iff_eq_add'.mp e

lemma virtual {y f seed} (a : w.Answers y f (y-seed)) (sec : w.secular = false)
    {P V} (ep : w.p q = P) (ev : w.v q = V) :
    p.stripe y z = p.stripe seed z +
      p.c.virtualStep z P V (SW.sq (p.c.u z) P)⁻¹ (p.stripe y z) (p.flow f z) := by
  apply h.residual
  rw [a.virtual sec q h.seat, h.taper, Window.algebraic, h.slice, Window.principal,
    ite_eq_right (by simp [sec]), h.F, (SW.lin_virtual ..).map_smul, smul_smul,
    h.principalScale, mul_smul, ← smul_sub,
    Window.q, h.u, ep, ev, h.m, smul_comm (p.c.taper z)]
  rfl

end Fits

namespace Sings

variable {v : Vec2 KC} {l : KC} (h : p.Sings w z q r v l)
include h

lemma label (y) :
    w.label y q = p.factor w z q • p.c.label v z (p.stripe y z) := by
  rw [Window.label, h.amp, h.u, h.pol, h.toFits.Y, (SW.lin_readTT ..).map_smul, smul_comm]
  rfl

lemma make (f) :
    w.make f q = p.factor w z q • p.c.drive v l (p.flow f) z := by
  funext j
  simp only [Window.make, Solo.Scene.drive, Solo.Scene.omega, h.toFits.F, (SW.lin_pair _).map_smul,
    h.fineTT, h.pol, h.b, h.amp, Pi.smul_apply, smul_eq_mul]
  rw [h.ratio, h.vol]
  simp only [div_eq_mul_inv, mul_inv]
  field_simp [h.toFits.sign, h.toFits.n.1, h.toFits.n.2]

end Sings

/-! ## Along a ruling -/

variable (c : Solo.Scene) (R : Rail) (z : K4)

structure Route : Prop where
  now : R.now = z 3
  left : R.left = c.left z
  right : R.right = c.right z
  switch : R.switch = fun s => c.hinge (put z s)

namespace Route

variable {c R z} (h : Route c R z)
  {a : K → SW.Lane KC} {b : K4 → SW.Lane KC} {ω : KC}
  (m : ∀ s ∈ c.chord z, a s = ω • b (put z s))
include h m

omit h in
private lemma integral (g : K → K) (l r) (e : Set.uIcc l r ⊆ c.chord z) :
    ∫ᶻ s in l..r, g s • a s = ω • ∫ᶻ s in l..r, g s • b (put z s) := by
  rw [← integralZ_csmul]
  refine integralZ_congr ?_
  rw [boxZ_set_k]
  intro s hs
  dsimp only
  rw [m s (e hs), smul_comm]

lemma take : R.take a R.now = ω • c.take b z := by
  rw [Rail.take, h.left, h.right, h.now, h.switch, Slab.take, smul_add]
  exact congrArg₂ (·+·)
    (integral m _ _ _ Set.subset_union_left)
    (integral m (fun s => 1 - c.hinge (put z s)) _ _ Set.subset_union_right)

lemma average : R.average a = ω • c.average b z := by
  have e : Set.uIcc (c.left z) (c.right z) ⊆ c.chord z := by
    rw [Slab.chord, Set.uIcc_comm (c.right z)]
    exact Set.uIcc_subset_uIcc_union_uIcc
  have : R.slope = fun s => c.slope (put z s) := by
    funext s; simp only [Rail.slope, Slab.slope, put_put, put_here, h.switch]
  rw [Rail.average, h.left, h.right, h.switch, this,
    m _ (e Set.left_mem_uIcc), m _ (e Set.right_mem_uIcc), Slab.average]
  dsimp only
  rw [smul_add ω, smul_add ω, smul_comm _ ω, smul_comm (1-c.hinge _) ω,
    integral m (fun s => c.slope (put z s)) _ _ e]

end Route

variable {z R}

lemma secular {v : Vec2 KC} {l : KC} {y f seed}
    (a : w.Answers y f (y-seed)) (sec : w.secular = true)
    (h : p.Sings w z q r v l)
    (rail : w.rail q = some R) (here : R.curve R.now = q)
    (rh : Route p.c R z)
    (path : ∀ s ∈ p.c.chord z,
      p.Sings w (put z s) (R.curve s) r v l ∧
      p.factor w (put z s) (R.curve s) = p.factor w z q) :
    p.stripe y z = p.stripe seed z + nullMove p.c v l (p.stripe y) (p.flow f) z := by
  have e : w.Y (y-seed) (R.curve R.now) = _ := (a.along sec q h.seat R rail).mem
  rw [here, Window.along, here] at e
  have avg :
      R.average (fun s => w.label y (R.curve s)) = p.factor w z q •
        p.c.average (fun x => p.c.label v x (p.stripe y x)) z :=
    rh.average fun s hs => by rw [(path s hs).1.label, (path s hs).2]
  have tk :
      R.take (fun s => w.make f (R.curve s)) R.now = p.factor w z q •
        p.c.take (p.c.drive v l (p.flow f)) z :=
    rh.take fun s hs => by rw [(path s hs).1.make, (path s hs).2]
  have d := h.toFits
  apply d.residual
  rw [e, avg, tk, ← smul_add, (w.lin_render q).map_smul,
    d.taper, Window.algebraic, d.slice, Window.principal, ite_eq_left sec, d.F,
    (SW.lin_complement ..).map_smul, smul_smul, d.principalScale, mul_smul,
    ← smul_sub, ← smul_sub, h.mom, h.gauge, d.m, Window.render, h.amp, h.pol,
    smul_comm (p.c.taper z)]
  rfl

end Pad

end

/-!
## Ringing through the aperture
-/

section

open Head Lyre

variable [Request] [Design] [Forecast] [E.Size]
variable {m : Menu} {n : ℕ}

namespace Studio

open Solo SW.Rosen
open scoped Matrix

variable (s : Studio m n)

def lens (p : s.podium) (z : K4) : Boost.Frame := ⟨Keyway.unit s.y, p.jac z⟩

structure Shiny (p : s.podium) : Prop where
  hit : LiftsOn p.hit p.s.D
  jac : LiftsOn p.jac p.s.D
  valid {z} : z ∈ p.s.D → (s.lens p z).Valid

namespace Shiny
variable {s} {p : s.podium} (h : s.Shiny p)
variable {X R : Type} [Reps X R] {U : Set X} {z : X → K4}
variable (l : LiftsOn z U) (mz : Set.MapsTo z U p.s.D)
include h l mz

lemma j : LiftsOn (fun x => (s.lens p (z x)).j) U :=
  .matrix (fun i k => ((h.jac.comp l mz).entry i k).ofK)

lemma pull {g} (a : LiftsOn g U) :
    LiftsOn (fun x => (s.lens p (z x)).metric (g x)) U := by
  have t := h.j l mz
  have t' : LiftsOn (fun x => (s.lens p (z x)).jᵀ) U := .matrix (fun i k => t.entry k i)
  exact (LiftsOn.const (((Keyway.unit s.y:KC)^2)⁻¹)).smul ((t'.matMul a).matMul t)

omit [Request] [Design] [Forecast] [E.Size] h l mz in
private lemma det {f : X → Pole.Mat} (a : LiftsOn f U) :
    LiftsOn (fun x => (f x).det) U := by
  simp only [Matrix.det_apply', Fin.prod_univ_four]
  exact .sum (fun _ _ => (LiftsOn.const _).mul
    ((((a.entry ..).mul (a.entry ..)).mul (a.entry ..)).mul (a.entry ..)))

lemma charge {g} (a : LiftsOn g U) :
    LiftsOn (fun x => (s.lens p (z x)).charge (g x)) U := by
  let f x := p.jac (z x)
  have b : LiftsOn f U := h.jac.comp l mz
  have c : LiftsOn (fun x => (f x)⁻¹) U := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    refine ((det b).inv (fun _ hy => (h.valid (mz hy)).det)).smul
      (.matrix (fun i j => ?_))
    simp only [Matrix.adjugate_apply]
    refine det (.matrix (fun k l => ?_))
    by_cases e : k = j
    · subst k; simp only [Matrix.updateRow_self]; exact .const _
    · simp only [Matrix.updateRow_ne e]; exact b.entry ..
  have t : LiftsOn (fun x => (s.lens p (z x)).j⁻¹) U := by
    simp only [Boost.Frame.j_inv]
    exact .matrix (fun i k => (c.entry i k).ofK)
  have t' : LiftsOn (fun x => ((s.lens p (z x)).j⁻¹)ᵀ) U :=
    .matrix (fun i k => t.entry k i)
  exact ((det b).abs.ofK).smul ((t.matMul a).matMul t')

end Shiny

lemma Ready.over {s} (h : (s : Studio m n).Ready) {y} (a : s.hearth.Has y) (σ) : Lifts (y σ) :=
  .matrix (fun i j => ((LiftsOn.const _).pair .id).post
    (stable_lifts (h.lit .bare).full.stable (a i j)))

namespace Bell

variable {s} (d : s.Bell)
variable (ρ : K4 → KC)

abbrev pad : Pad where
  c := d.p.s
  frame := s.lens d.p
  hit := d.p.hit
  dress := ρ

abbrev Source (m : Menu) := Sky → MP (Fin (dim m))

/-- Freeze sky, evaluate clocks. -/
def val (y : Source m) (θ) := freeze (y d.p.σ) θ

/-- Freeze sky, match modes. -/
def mode (y : Source m) := Clock.mode (y d.p.σ)

abbrev y := (s.o d.I).y
abbrev seed := s.seed d.I
abbrev flux := (s.o d.I).F

def Y := (d.pad ρ).stripe (d.val d.y d.θ)
def start := (d.pad ρ).stripe (d.val d.seed d.θ)
def F := (d.pad ρ).flow (d.val d.flux d.θ)

namespace Rings
variable [Pen.Press] {d} (h : d.Rings)

include h

lemma answers [ButterflyTheory] {k} (t : d.Duty k) :
    (s.skin.window k).Answers (d.mode d.y k) (d.mode d.flux k)
      (d.mode d.y k - d.mode d.seed k) :=
  h.ready.answers (h.ready.feedback d.I) t.2 d.p.σ

variable [HullTheory] [FourierTheory] [IntegrationTheory]
variable (sh : s.Shiny d.p) (lρ : LiftsOn (fun z => (ρ z)⁻¹) d.p.s.D)

include sh lρ

lemma field {f} (a : s.Audio d.I f) :
    d.Chord d.p.s
      (fun θ => (d.pad ρ).stripe (d.val f θ))
      (fun k => (d.pad ρ).stripe (d.mode f k)) where
  wait hz := (h.wait a hz).map ((d.pad ρ).M _)
  lifts :=
    (lρ.comp LiftsOn.id.snd (fun _ hx => hx.2)).smul (sh.pull LiftsOn.id.snd
      (fun _ hx => hx.2)
      ((LiftsOn.id.fst.pair (sh.hit.comp LiftsOn.id.snd (fun _ hx => hx.2))).post
        (h.ready.over a.has d.p.σ)))

lemma flow {f} (a : s.Audio d.I f) :
    d.Chord d.p.s
      (fun θ => (d.pad ρ).flow (d.val f θ))
      (fun k => (d.pad ρ).flow (d.mode f k)) where
  wait hz := (h.wait a hz).map ((d.pad ρ).F _)
  lifts := by
    unfold Function.uncurry
    simp only [ Pad.flow, Pad.F, LinearMap.smul_apply, mul_inv]
    exact ((lρ.comp LiftsOn.id.snd (fun _ hx => hx.2)).mul (.const _)).smul
      (sh.charge LiftsOn.id.snd (fun _ hx => hx.2)
        ((LiftsOn.id.fst.pair (sh.hit.comp LiftsOn.id.snd (fun _ hx => hx.2))).post
          (h.ready.over a.has d.p.σ)))

variable [Axis.Theory] [ButterflyTheory] [GenericTheory]

theorem virtual {z} (hz : z ∈ d.p.s.D) (P V)
    (step : ∀ k, d.Duty k →
      let w := s.skin.window k
      w.secular = false ∧ ∃ q r, (d.pad ρ).Fits w z q r ∧ w.p q = P ∧ w.v q = V) :
    d.Y ρ z = d.start ρ z + d.p.s.virtualStep z P V (SW.sq (d.p.s.u z) P)⁻¹
      (d.Y ρ z) (d.F ρ z) := by
  have a := (h.field ρ sh lρ (h.ready.y d.I)).wait hz
  have b := (h.field ρ sh lρ (h.ready.seed d.I)).wait hz
  have c := (h.flow ρ sh lρ (h.ready.F d.I)).wait hz
  refine a.echo h.split (b.add (a.virtual _ _ _ _ c)) (fun k t => ?_)
  obtain ⟨sec, q, r, w, ep, ev⟩ := step k t
  exact w.virtual (h.answers t) sec ep ev

variable [TransferTheory] [FilterTheory]

theorem secular {z} (hz : z ∈ d.p.s.D) (v l)
    (step : ∀ k, d.Duty k →
      let w := s.skin.window k
      let p := d.pad ρ
      w.secular = true ∧ ∃ q r R,
        p.Sings w z q r v l ∧ w.rail q = some R ∧ R.curve R.now = q ∧
        Pad.Route p.c R z ∧ ∀ t ∈ p.c.chord z,
          p.Sings w (put z t) (R.curve t) r v l ∧
          p.factor w (put z t) (R.curve t) = p.factor w z q) :
    d.Y ρ z = d.start ρ z + nullMove d.p.s v l (d.Y ρ) (d.F ρ) z := by
  have a := h.field ρ sh lρ (h.ready.y d.I)
  have b := (h.field ρ sh lρ (h.ready.seed d.I)).wait hz
  have c := h.flow ρ sh lρ (h.ready.F d.I)
  have m := a.move h.room.setup.ready.scene v l hz c
  refine (a.wait hz).echo h.split (b.add m) (fun k t => ?_)
  obtain ⟨sec, q, r, R, w, e, here, rt, path⟩ := step k t
  exact Pad.secular (h.answers t) sec w e here rt path

end Rings
end Bell
end Studio

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Hero
