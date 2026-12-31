module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Calendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoBooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Wall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Real
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferDefs

/-!
# G iteration: persistent data, zooms and real models

Our **seed** consists of booth data, the compact metric, a pencil,
the generator and target for the optical equation, and data specifying
wall condition and gauge. We store fields globally smooth and periodic
in every argument (with dummy periods as needed).

We will be given an initial **model**: a seed at one particular zoom.
We aim to realize it by real data solving the equations exactly.
In particular, in terms of representatives for the model, this means
matching to flat error.

A **stage** of the construction is also viewed at a zoom (possibly
different!). We will need to know some results for stages whose
geometry is good in terms of the initial model. `Established`
is a framework for such results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open ZoomCalc Ultra
open scoped Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {α : Type}

structure Seed (α : Type) extends Booth α where
  charge : Charges α
  ink : Col 4 α → Sq 5 α
  cloth : Col 4 α → Sq 4 α
  send : Col 4 α → Bool → Col 4 α
  recv : Col 4 α → Bool → Col 4 α
  pot : Col 4 α → Potential α
  face : TS α → α
  loft : TS α → α

def Ticks.drum (b : Ticks α) : Drum α :=
  ⟨b.rate, b.spin⟩

namespace Seed

def g [Field α] (s : Seed α) (x : Col 4 α) : Sq 4 α :=
  evenM (s.cloth x)

def pen [Add α] (s : Seed α) : Pencil α where
  P i x := x + s.send x i
  Q i x := x + s.recv x i

section
variable [Zoom] (s : Seed K)

def a : TS K → K := rehom s.face
def hi : TS K → K := clean s.loft

/-- Compact Einstein residual. -/
def ein : KV 4 → Sq 4 K := WAction.B omega s.g

/-- Optical residual. -/
def opt : TS K → K := s.kl s.g s.a s.hi

/-- Matching residual at the wall. -/
def rim (x : KV 4) : WAction.Raw.MJ (Fin 4) K :=
  WAction.jet s.g x - WAction.jet s.drum.blank x

end

variable (s : Seed ℝ)

def aR : TS ℝ → ℝ := rehomR s.face
def hiR : TS ℝ → ℝ := cleanR s.loft

def einR : V 4 → Sq 4 ℝ := WAction.B omegaR s.g
def optR : TS ℝ → ℝ := s.klR s.g s.aR s.hiR
def rimR (x : V 4) : WAction.Raw.MJ (Fin 4) ℝ :=
  WAction.jet s.g x - WAction.jet s.drum.blankR x

end Seed

/-! ## Periods

A period vector gives one period in each coordinate.
-/

class Deck (A : Type) where
  /-- Slides allowed by the period vector p. -/
  Slides (p : A) : A → Prop

export Deck (Slides)

instance : Deck ℝ where
  Slides p t := ∃ k : ℤ, t = (k : ℝ) * p

instance [Zoom] : Deck K where
  Slides p t := ∃ k, IntK k ∧ t = k * p

instance {ι : Type} {A : ι → Type} [∀ i, Deck (A i)] : Deck (∀ i, A i) where
  Slides p t := ∀ i, Slides (p i) (t i)

instance {A B : Type} [Deck A] [Deck B] : Deck (A × B) where
  Slides p t := Slides p.1 t.1 ∧ Slides p.2 t.2

def Tiles {A B : Type} [Deck A] [Add A] (p : A) (f : A → B) : Prop :=
  ∀ ⦃t⦄, Slides p t → ∀ x, f (x+t) = f x

def dummy [Field α] : α := 1000000

/-- Period for spacetime fields. -/
def Ticks.spacePer [Field α] (b : Ticks α) : Col 4 α :=
  vec4 b.period dummy dummy dummy

def Ticks.freqPer [Field α] (b : Ticks α) : α × α :=
  (b.period / b.m, dummy)

def Ticks.optPer [Zoom] (b : Ticks K) : TS K :=
  (b.period / b.m, vec3 (2 * K.pi) dummy dummy, fun _ => dummy)

def Ticks.optPerR (b : Ticks ℝ) : TS ℝ :=
  (b.period / b.m, vec3 (2 * Real.pi) dummy dummy, fun _ => dummy)

/-! ## Field regularity -/

section Fields

variable {A B R S : Type}

/-- One field over K, at price `p` with rate `r`. -/
structure Stored [Zoom] [Deck A] [Add A] [Sub A] [Prices A] [Prices B]
    [Arcs A] [Arcs B] [Reps A R] [Reps B S]
    (p r : ℝ) (period : A) (f : A → B) : Prop where
  price (x : A) : Price p (f x)
  hol (x : A) : Hol f (disc r x)
  tile : Tiles period f
  lift : LiftsOn f Set.univ

/-- Price zero including low derivatives. -/
def Calm [Zoom] [Prices A] [Prices B] [Add A] [Sub B] [SMul K A] [SMul K B]
    (f : A → B) : Prop :=
  ∀ ⦃n⦄, n ≤ 1000 → ∀ x, ∀ ⦃v : Fin n → A⦄, Price 0 v → Price 0 (iterZ n f x v)

variable [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

structure Tiled [Deck R] (period : R) (g : R → S) : Prop where
  smooth : ContDiff ℝ ∞ g
  tile : Tiles period g

/-- Reading with tame representative. -/
structure Matches [Zoom] [Reps A R] [Reps B S] (f : A → B) (g : Hy (R → S)) : Prop where
  models : ModelsOn f g Set.univ
  tame : TameZ g (Set.univ : Set A)

end Fields

namespace Seed

variable [Zoom]

structure Ready (s : Seed K) (p r : ℝ) : Prop where
  charge : Price p s.charge
  wall : Stored p r s.spacePer s.wall
  T : Stored p r s.spacePer s.T
  boost : Stored p r dummy s.boost
  freq : Stored p r s.freqPer s.freq
  ink : Stored p r s.spacePer s.ink
  cloth : Stored p r s.spacePer s.cloth
  send : Stored p r s.spacePer s.send
  recv : Stored p r s.spacePer s.recv
  pot : Stored p r s.spacePer s.pot
  face : Stored p r s.optPer s.face
  loft : Stored p r s.optPer s.loft

structure Low (s : Seed K) : Prop where
  wall : Calm s.wall
  T : Calm s.T
  boost : Calm s.boost
  freq : Calm s.freq
  ink : Calm s.ink
  cloth : Calm s.cloth
  send : Calm s.send
  recv : Calm s.recv
  pot : Calm s.pot
  face : Calm s.face
  loft : Calm s.loft

structure CloseTo (s t : Seed K) (p : ℝ) : Prop where
  ticks : s.toTicks = t.toTicks
  charge : Price p (s.charge - t.charge)
  wall : ∀ x, Price p (s.wall x - t.wall x)
  T : ∀ x, Price p (s.T x - t.T x)
  boost : ∀ x, Price p (s.boost x - t.boost x)
  freq : ∀ x, Price p (s.freq x - t.freq x)
  ink : ∀ x, Price p (s.ink x - t.ink x)
  cloth : ∀ x, Price p (s.cloth x - t.cloth x)
  send : ∀ x, Price p (s.send x - t.send x)
  recv : ∀ x, Price p (s.recv x - t.recv x)
  pot : ∀ x, Price p (s.pot x - t.pot x)
  face : ∀ x, Price p (s.face x - t.face x)
  loft : ∀ x, Price p (s.loft x - t.loft x)

structure Filed (s : Seed ℝ) : Prop where
  ticks : s.GoodR
  wall : Tiled s.spacePer s.wall
  T : Tiled s.spacePer s.T
  boost : Tiled dummy s.boost
  freq : Tiled s.freqPer s.freq
  ink : Tiled s.spacePer s.ink
  cloth : Tiled s.spacePer s.cloth
  send : Tiled s.spacePer s.send
  recv : Tiled s.spacePer s.recv
  pot : Tiled s.spacePer s.pot
  face : Tiled s.optPerR s.face
  loft : Tiled s.optPerR s.loft

structure Traces (s : Seed K) (t : Hy (Seed ℝ)) : Prop where
  ticks : Reads s.data t.data
  charge : Reads s.charge t.charge
  filed : Ev t.Filed
  wall : Matches s.wall t.wall
  T : Matches s.T t.T
  boost : Matches s.boost t.boost
  freq : Matches s.freq t.freq
  ink : Matches s.ink t.ink
  cloth : Matches s.cloth t.cloth
  send : Matches s.send t.send
  recv : Matches s.recv t.recv
  pot : Matches s.pot t.pot
  face : Matches s.face t.face
  loft : Matches s.loft t.loft

end Seed

/-! ## The input and desired output -/

structure Model [Zoom] where
  seed : Seed K
  rawTicks : Hy (Ticks ℝ)

namespace Model

variable [Zoom] (m : Model)

structure Good : Prop where
  ticks : m.seed.toTicks.Good
  reads : Reads m.seed.data m.rawTicks.data
  raw : Ev m.rawTicks.GoodR
  ready : ∃ p r, m.seed.Ready p r

structure Realizes (t : Hy (Seed ℝ)) : Prop extends m.seed.Traces t where
  ticks_eq : Ev (t.toTicks = m.rawTicks)

end Model

section
open Ax
open scoped Matrix

variable (s : Seed ℝ)

def Seed.optMetricR (x : TS ℝ) : Sq 4 ℝ :=
  let D := polarJac x.locR
  Dᵀ * s.g (s.seatR x) * D

def Seed.optCosR (x : TS ℝ) : ℝ :=
  Real.cos ((x.2.1 + (gradTSR s.aR x).2.2) 2)

def Seed.optRegularR (x : TS ℝ) : Prop :=
  (s.optMetricR x).det ≠ 0 ∧ (s.optMetricR x)⁻¹ 0 0 ≠ 0 ∧ s.optCosR x ≠ 0

structure Seed.Exact : Prop where
  wall : ∀ x, srad x = Real.pi/2 → s.rimR x = 0
  ein : ∀ x ∈ s.LaneR 1, (s.g x).det ≠ 0 → s.einR x = 0
  opt : ∀ x ∈ s.BandR 1, s.seatR x ∈ s.LaneR 1 → s.optRegularR x → s.optR x = 0

end

def Model.Final [Zoom] (m : Model) : Prop :=
  ∃ t : Hy (Seed ℝ), m.Realizes t ∧ Ev t.Exact

/-! ## Results for stages -/

/-- A stage, at its own zoom. Its height `k` will determine prices via
the calendar. The retreat starts at `e`; for conclusion at the end
of the stage we may use `e + slide`. -/
structure Stage [Zoom] where
  k : ℕ
  seed : Seed K
  raw : Hy (Seed ℝ)
  e : K
  slide : K

structure Ticks.Frugal [Zoom] (b : Ticks K) (p : ℝ) : Prop where
  data : Price p b.data
  m : Price p b.m⁻¹
  period : Price p b.period⁻¹
  gap : Price p b.gap⁻¹
  pitch : Price p b.pitch⁻¹
  halo : Price p b.halo⁻¹
  scale : Price p b.scale⁻¹
  slack : Price p b.slack⁻¹

structure Stage.Good [Zoom] (s : Stage) : Prop where
  ticks : s.seed.toTicks.Good
  traces : s.seed.Traces s.raw
  frugal : s.seed.Frugal 0
  ready : s.seed.Ready 0 (σG/1000)
  low : s.seed.Low
  e_mem : s.e ∈ Set.Icc 0 (1/2)
  slide_pos : 0 < s.slide
  slide_le : s.slide ≤ 1/4
  slide_price : Price 0 s.slide⁻¹

abbrev StageClaim : Type := ∀ [Zoom], Stage → Prop

/-- P holds for all stages entering S with sufficiently large k. -/
def LargeOn (S : Set (Seed ℝ)) (P : StageClaim) : Prop :=
  ∃ k₀ : ℕ, ∀ [Zoom] (s : Stage), s.Good → Ev (s.raw ∈ S) → k₀ ≤ s.k → P s

variable [Zoom]

/-- An admissible set of seeds on the real side: it contains every
realization of the model.

The point is to handle low order geometry in the construction.
For example certain variables must be small in **absolute** terms,
not just having price ≥ 0. One can pass to a smaller set (still an
envelope of m) by imposing conditions of this kind. By saturation
entry into our set can be forced by finitely many low bounds.
-/
def Envelope (m : Model) (S : Set (Seed ℝ)) : Prop :=
  ∀ ⦃t : Hy (Seed ℝ)⦄, m.Realizes t → Ev (t ∈ S)

/-- The stage claim holds generally by imposing a suitable condition
on real seeds (an envelope of m) and taking stages of sufficiently
large height.

The zoom for m is not the zoom in the stage. To use this interface:
* Formulate the claim in terms of a stage at a generic zoom.
* To prove it `Established` for model m, use m to show the envelope
  property of some S.
* In the proof of the claim for sufficiently large stages, work at a
  generic zoom with access to S; you don't need m.

Or combine any (finitely many) already established results with
`Established.and` and `Established.mp`.
-/
def Established (m : Model) (P : StageClaim) : Prop :=
  ∃ S : Set (Seed ℝ), Envelope m S ∧ LargeOn S P

namespace Envelope
variable {S T : Set (Seed ℝ)} {m : Model}

theorem univ : Envelope m Set.univ :=
  fun _ _ => .of_forall (Set.mem_univ _)

theorem mono (h : Envelope m S) (hST : S ⊆ T) : Envelope m T :=
  fun _ ht => (h ht).mono fun h => hST h

theorem inter (h : Envelope m S) (h' : Envelope m T) : Envelope m (S ∩ T) :=
  fun _ ht => (h ht).and (h' ht)

end Envelope

namespace Established

variable {m : Model} {P Q : StageClaim}

theorem of_all (h : ∀ [Zoom] (s : Stage), s.Good → P s) : Established m P :=
  ⟨_, .univ, 0, fun s hs _ _ => h s hs⟩

theorem good : Established m (fun s => s.Good) :=
  of_all fun _ hs => hs

theorem entry {S : Set (Seed ℝ)} (h : Envelope m S) :
    Established m (fun s => Ev (s.raw ∈ S)) :=
  ⟨_, h, 0, fun _ _ h _ => h⟩

theorem height (n : ℕ) : Established m (fun s => n ≤ s.k) :=
  ⟨_, .univ, n, fun _ _ _ h => h⟩

theorem high (c : ℝ) : Established m (fun s => c ≤ s.k) :=
  ⟨_, .univ, ⌈c⌉₊, fun _ _ _ h => Nat.ceil_le.mp h⟩

theorem mp (h : Established m P) (next : ∀ [Zoom] (s : Stage), s.Good → P s → Q s) :
    Established m Q := by
  obtain ⟨S, h, n, f⟩ := h
  exact ⟨S, h, n, fun s hs he hk => next s hs (f s hs he hk)⟩

theorem and (h : Established m P) (h' : Established m Q) :
    Established m (fun s => P s ∧ Q s) := by
  obtain ⟨_, e, n, f⟩ := h
  obtain ⟨_, e', n', g⟩ := h'
  refine ⟨_, e.inter e', max n n', ?_⟩
  intro _ s hs he hk
  exact ⟨f s hs (he.mono fun a => a.1) (max_le_iff.mp hk).1,
    g s hs (he.mono fun a => a.2) (max_le_iff.mp hk).2⟩

/-- To prove a new result assuming P.

Nesting this, one can e.g. use
```
  refine hq.assumeAlso (hp.assumeAlso (.of_all ?_))
  intro zoom s hs hp hq
```
-/
theorem assumeAlso (h : Established m P) (h' : Established m (fun s => P s → Q s)) :
    Established m Q :=
  (h.and h').mp fun _ _ hg => hg.2 hg.1

end Established

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
