module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Folio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Theory

/-!
# Jet recipes and estimates for one-packet analysis

For the boosted wave experiment of ADS bchirp. See `Line`.
This file contains several intermediate contracts.

* `FineTheory`: postprocessing of geometry, including some
  stencil estimates.
* `RecipeTheory`: jets of the waves under cheapness assumptions.
  In particular, the density can be split into a linear part
  and the pointwise interaction tree up to a precise error.
* `BuilderTheory`: prices and regularity associated with
  tree construction; and, crucially, **obtaining cheapness**.

These results are not restricted to plateaus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open SW.Rosen (Vec2)
open scoped Matrix

/-! ## Quiet geometry fees -/

section
variable [Zoom]

namespace Scene

variable (c : Scene)

structure Model (z : K4) : Prop where
  symm : (c.m z).IsSymm
  inv : (c.m z)⁻¹ = c.u z
  det : (c.m z).det ≠ 0
  near : Price (2 * c.N - 100 * c.g) ((c.bg z)⁻¹ - c.u z)
  di : Price (2 * c.N - 100 * c.g) ((c.bg z).det⁻¹ - (c.m z).det⁻¹)
  ν_ne : c.ν z ≠ 0
  setup (v : Vec2 KC) {w : KC} (hw : w ≠ 0) :
    SW.Setup (c.m z) (c.u z) (c.mom v w z) (SW.Rosen.gauge w⁻¹)
  sq (v : Vec2 KC) (w : KC) : SW.sq (c.u z) (c.mom v w z) = 0
  frame (v : Vec2 KC) {w : KC} (hw : w ≠ 0) :
    SW.Frame (c.u z) (c.mom v w z) (SW.Rosen.gauge w⁻¹) (c.pols v z)

structure Fine : Prop where
  m : c.Gold c.m
  u : c.Gold c.u
  di : Quality c.D c.R c.g (-4 * c.g) (fun z => (c.m z).det⁻¹)
  di_bg : Quality c.D c.R c.g (-4 * c.g) (fun z => (c.bg z).det⁻¹)
  ν : Quality c.D c.R c.g (-2 * c.g) c.ν
  ν_inv : Quality c.D c.R c.g (-2 * c.g) (fun z => (c.ν z)⁻¹)
  pols {v} : Price (-c.g) v → Quality c.D c.R c.g (-10 * c.g) (c.pols v)
  mom {v w} : Price (-c.g) v → Price (-c.g) w →
    Quality c.D c.R c.g (-10 * c.g) (c.mom v w)
  model : ∀ ⦃z⦄, z ∈ c.D → c.Model z

end Scene

variable {σ : Type}

/-- Total phase frequency. -/
def Line.kSum (l : Line σ) (I : Finset σ) (z : K4) : SW.Vec KC :=
  ∑ i ∈ I, l.k i z

theorem Line.kSum_singleton (l : Line σ) (i : σ) :
    l.kSum {i} = l.k i := by funext; simp [kSum]

structure Line.Fine (l : Line σ) (c : Scene) : Prop where
  k : ∀ i, Quality c.D c.R c.w (-10 * c.g) (l.k i)
  kSum : ∀ I, Quality c.D c.R c.w (-10 * c.g) (l.kSum I)

variable [Fintype σ]

structure Tone {ι : Type} [Fintype ι] (s : Swatch ι) (c : Scene)
    (b : ι → Band σ) (l : ι → Line σ) (z : K4) : Prop where
  pols : ∀ i, Cyan s (-10 * c.g) (fun t => c.pols ((b t).v i) z)
  mom : ∀ i, Cyan s (-10 * c.g) (fun t => (b t).mom c z i)
  total : ∀ I, Cyan s (-10 * c.g) (fun t => (b t).total c I z)
  k : ∀ i, Cyan s (-10 * c.g) (fun t => (l t).k i z)
  kSum : ∀ I, Cyan s (-10 * c.g) (fun t => (l t).kSum I z)
  near : ∀ I, Cyan s (c.N - 2 * c.p)
    (fun t => (l t).kSum I z - (b t).total c I z)

end

class FineTheory : Prop where
  scene [Zoom] {c : Scene} : c.Good → c.Fine
  line [Zoom] {σ : Type} [Fintype σ] {l : Line σ} {c b} :
    l.Good c b → l.Fine c
  tone [Zoom] {σ ι : Type} [Fintype σ] [Fintype ι] {l : ι → Line σ} {s c b} :
    Inked s c b l → ∀ ⦃z⦄, z ∈ c.D → Tone s c b l z

/-! ### Helper consequences -/

section
variable [Zoom]
variable {σ ι : Type} [Fintype σ] [Fintype ι] {c : Scene} {z : K4}

theorem Cyan.empty {A : Type} [AddCommGroup A] [Module K A] [Prices A]
    [IsEmpty ι] {s : Swatch ι} {p : ℝ} {f : ι → A} : Cyan s p f := by
  intro j
  exact Fin.elim0 (Fintype.card_eq_zero (α := ι) ▸ j)

def Swatch.dot : Swatch Unit :=
  ⟨fun _ => 0, Function.injective_of_subsingleton _, 0, le_rfl⟩

theorem Line.Good.inked {b : Band σ} {l} (h : Line.Good l c b) (s : Swatch ι) :
    Inked s c (fun _ => b) (fun _ => l) where
  good _ := h
  v i := .const (h.band.v i)
  refHz i := .const (h.band.refHz i)
  refHz_inv i := .const (h.band.refHz_low i).inv
  gauge _ _ hv hz := .const ((h.band.gauge hv).price hz)
  iq _ _ hv hz := .const ((h.band.iq hv).price hz)
  hz i := .const (h.pitch.hz_sub i)
  tune i := .const (h.pitch.tune_sub i)
  tune_inv i := .const (h.pitch.tune_low i).inv
  detune i _ hz := .const (h.pitch.detune i hz)
  payment _ hz := .const (h.payment hz).price
  input i _ hz := .const (h.input i hz)

variable [FineTheory]

theorem Scene.Good.fine (h : c.Good) : c.Fine :=
  FineTheory.scene h

theorem Scene.Good.model (h : c.Good) (hz : z ∈ c.D) : c.Model z :=
  h.fine.model hz

theorem Line.Good.fine {b : Band σ} {l} (h : Line.Good l c b) : l.Fine c :=
  FineTheory.line h

theorem Inked.tone {s b} {l : ι → Line σ} (h : Inked s c b l) (hz : z ∈ c.D) :
    Tone s c b l z :=
  FineTheory.tone h hz

end

/-! ## Jets and the splitting calculation -/

section
variable [Zoom]

namespace Scene

/-- The normalized linear cost of a wave with phase momentum `k`. -/
def linearCost (c : Scene) (k : K4 → SW.Vec KC) (y : MF) (z : K4) : KM :=
  (c.n ^ 2)⁻¹ • EE.Spot.linDensity c.Λ c.μ c.bg y z +
    (KC.I * c.μ z / c.n) • SW.mid (c.bg z) (c.bg z)⁻¹ (EE.Spot.dm c.bg z)
      (k z) (EE.Spot.dv k z) (y z) (EE.Spot.dm y z) +
    c.μ z • EE.symbol (c.bg z) (c.bg z)⁻¹ (k z) (y z)

end Scene

variable {σ : Type} [Fintype σ]

namespace Line

variable (l : Line σ) (c : Scene) (b : Band σ)

/-- Jets on the carrier scale, stripped like the fields themselves. -/
def jet (I : Finset σ) (z : K4) : Rod KC :=
  (l.factor c I z)⁻¹ • (Rod.spot (l.Y I) z).scale c.n⁻¹

def jetOpp (i : σ) (z : K4) : Rod KC :=
  l.payment z • l.jet c (rest i) z

omit [Fintype σ] in
@[simp] theorem jet_g (I : Finset σ) (z : K4) :
    (l.jet c I z).g = l.y c I z := rfl

@[simp] theorem jetOpp_g (i : σ) (z : K4) :
    (l.jetOpp c i z).g = l.yOpp c i z := rfl

def Cheap : Prop :=
  ∀ ⦃I⦄, Proper I → ∀ ⦃z⦄, z ∈ c.D → Price (-(10^20 * c.p)) (l.y c I z)

structure PhaseJet (k : K4 → SW.Vec KC) (r : K4 → Rod KC) : Prop where
  dg : ∀ ⦃z⦄, z ∈ c.D → ∀ i, (r z).dg i =
    (KC.I * k z i) • (r z).g + c.n⁻¹ • Cal.D i (fun x => (r x).g) z
  ddg : ∀ ⦃z⦄, z ∈ c.D → ∀ i j, (r z).ddg i j =
    (KC.I * k z i) • (r z).dg j + c.n⁻¹ • Cal.D i (fun x => (r x).dg j) z
  symm : ∀ ⦃z⦄, z ∈ c.D → ∀ i j, (r z).ddg i j = (r z).ddg j i

/-- Exact facts for any good line. -/
structure Exact : Prop where
  metric : ∀ ⦃z⦄, z ∈ c.D → EE.Formal.IsMetricAt l.series z
  vol : ∀ ⦃z⦄, z ∈ c.D → EE.Formal.IsVolumeAt l.series (l.vol c) z
  scale : ∀ ⦃z⦄, z ∈ c.D → ∀ (a : σ → KC) I,
    (l.scale a).F c I z = (∏ i ∈ I, a i) • l.F c I z
  jet : ∀ I, PhaseJet c (l.kSum I) (l.jet c I)
  jetOpp : ∀ i, PhaseJet c (-l.k i) (l.jetOpp c i)
  singleton : ∀ ⦃z⦄, z ∈ c.D → ∀ i,
    l.f c {i} z = c.linearCost (l.k i) (l.y c {i}) z

/-- Estimates on cheap lines. -/
structure Receipt : Prop where
  jet : ∀ I, Quality c.D c.R c.w (-(10^30 * c.p)) (l.jet c I)
  jetOpp : ∀ i, Quality c.D c.R c.w (-(10^30 * c.p)) (l.jetOpp c i)
  near : ∀ I, ∀ ⦃z⦄, z ∈ c.D →
    Price (c.N - 10^30 * c.w)
      (l.jet c I z - Rod.plane (KC.I • b.total c I z) (l.y c I z))
  nearOpp : ∀ i, ∀ ⦃z⦄, z ∈ c.D →
    Price (c.N - 10^30 * c.w)
      (l.jetOpp c i z - Rod.plane (KC.I • -b.mom c z i) (l.yOpp c i z))
  y : ∀ I, Quality c.D c.R c.w (-(10^40 * c.p)) (l.y c I)
  f : ∀ ⦃I⦄, I ≠ Finset.univ → Quality c.D c.R c.w (-(10^40 * c.p)) (l.f c I)
  top : Quality c.D c.R c.w (-c.N - 10^60 * c.p) (l.f c Finset.univ)
  u : ∀ ⦃I⦄, I ≠ Finset.univ → Quality c.D c.R c.w (-(10^60 * c.p)) (l.u c I)
  up_top : Quality c.D c.R c.w (-c.N - 10^60 * c.p) (l.up Finset.univ)
  christ : ∀ I, ∀ ⦃z⦄, z ∈ c.D →
    Price (-4 * c.N) ((Coffer.form c.Λ c.μ l.series z).christ I)

/-- Keep strictly lower coefficients for the tree interaction.
`I` will be proper. -/
def below (I : Finset σ) (z : K4) (J : Finset σ) : KM := by
  classical
  exact if J = ∅ then c.m z else if J ⊂ I then l.y c J z else 0

def current (I : Finset σ) (z : K4) : KM :=
  Tree.current (b.mom c z) (l.below c I z) I

/-- Remainder after linear and interaction terms; `enh` accounts for
the fact that the interaction terms come from *unenhanced* channels. -/
def rem (I : Finset σ) (z : K4) : KM :=
  c.enh I • (l.f c I z - c.linearCost (l.kSum I) (l.y c I) z) -
    c.ν z • l.current c b I z

def remOpp (i : σ) (z : K4) : KM :=
  c.enh (rest i) • (l.fOpp c i z - c.linearCost (-l.k i) (l.yOpp c i) z) -
    (l.payment z * c.ν z) • l.current c b (rest i) z

end Line

section
variable {ι : Type} [Fintype ι]
  (s : Swatch ι) (c : Scene)
  (b : ι → Band σ) (l : ι → Line σ)

def CheapSet : Prop :=
  ∀ ⦃I⦄, Proper I → ∀ ⦃z⦄, z ∈ c.D →
    Cyan s (-(10^20 * c.p)) (fun t => (l t).y c I z)

theorem CheapSet.get {s : Swatch ι} {c : Scene} {l : ι → Line σ}
    (h : CheapSet s c l) (t : ι) : (l t).Cheap c :=
  fun _ hI _ hz => (h hI hz).price t

structure Split : Prop where
  regular : Regular s c l
  rem : ∀ ⦃I⦄, Proper I → ∀ ⦃z⦄, z ∈ c.D →
    Cyan s (3 * c.N / 4) (fun t => (l t).rem c (b t) I z)
  remOpp : ∀ i, ∀ ⦃z⦄, z ∈ c.D →
    Cyan s (3 * c.N / 4) (fun t => (l t).remOpp c (b t) i z)

end

structure Lane.Receipt (L : Lane σ) (c : Scene) : Prop where
  jet : ∀ I, LiftsOn (fun x => (L.line x.1).jet c I x.2) (L.strip c)
  jetOpp : ∀ i, LiftsOn (fun x => (L.line x.1).jetOpp c i x.2) (L.strip c)
  y : ∀ I, LiftsOn (fun x => (L.line x.1).y c I x.2) (L.strip c)
  f : ∀ I, LiftsOn (fun x => (L.line x.1).f c I x.2) (L.strip c)
  F : ∀ I, LiftsOn (fun x => (L.line x.1).F c I x.2) (L.strip c)

end

class RecipeTheory : Prop where
  exact [Zoom] {σ : Type} [Fintype σ] {l : Line σ} {c b} :
    l.Good c b → l.Exact c
  split [Zoom] {σ ι : Type} [Fintype σ] [Fintype ι] {l : ι → Line σ} {s c b} :
    Inked s c b l → CheapSet s c l → Split s c b l
  receipt [Zoom] {σ : Type} [Fintype σ] {l : Line σ} {c b} :
    l.Good c b → l.Cheap c → l.Receipt c b
  lane [Zoom] {σ : Type} [Fintype σ] {L : Lane σ} {c b} :
    L.Good c b →
    (∀ t ∈ L.window, (L.line t).Cheap c) →
    L.Receipt c

/-! ## Tree construction and cheapness -/

section
variable [Zoom] {σ : Type} [Fintype σ]

namespace Line

variable (l : Line σ) (c : Scene) (b : Band σ)

def builtCurrent (z : K4) (I : Finset σ) : KM :=
  Tree.current (b.mom c z) (l.build c b z) I

/-- For a good band, with arbitrary inputs. -/
structure Built : Prop where
  price : ∀ ⦃z⦄, z ∈ c.D → (∀ i, Price (-10 * c.p) (l.input i z)) → ∀ I,
    Price (-(10^10 * c.p)) (l.build c b z I) ∧
    Price (-(10^10 * c.p)) (l.builtCurrent c b z I)
  long : ∀ ⦃z⦄, z ∈ c.D → (∀ i, Long c.p z (l.input i)) → ∀ I,
    Long c.p z (fun x => l.build c b x I) ∧
    Long c.p z (fun x => l.builtCurrent c b x I)

structure Called : Prop where
  call : ∀ ⦃z⦄, z ∈ c.D → ∀ i, Price (-(10^11 * c.p)) (l.call c b i z)
  echo : ∀ ⦃z⦄, z ∈ c.D → ∀ i, Price (-(10^11 * c.p)) (l.echo c b i z)
  long_call : ∀ ⦃z⦄, z ∈ c.D → (∀ i, Long c.p z (l.input i)) →
    ∀ i, Long c.p z (l.call c b i)

end Line

end

class BuilderTheory : Prop where
  built [Zoom] {σ : Type} [Fintype σ] {c} {b : Band σ} :
    b.Good c → ∀ l : Line σ, l.Built c b
  called [Zoom] {σ : Type} [Fintype σ] {l : Line σ} {c b} :
    l.Good c b → l.Called c b
  cheap [Zoom] {σ : Type} [Fintype σ] {l : Line σ} {c b} :
    l.Good c b → l.Cheap c

/-! ## Helper consequences -/

section
variable [Zoom] {σ : Type} [Fintype σ] {c : Scene} {b : Band σ} {l : Line σ}

theorem Line.Good.exact [RecipeTheory] (h : l.Good c b) : l.Exact c :=
  RecipeTheory.exact h

variable [BuilderTheory]

theorem Band.Good.built (h : b.Good c) (l : Line σ) : l.Built c b :=
  BuilderTheory.built h l

namespace Line.Good

theorem built (h : l.Good c b) : l.Built c b :=
  h.band.built l

theorem called (h : l.Good c b) : l.Called c b :=
  BuilderTheory.called h

theorem cheap (h : l.Good c b) : l.Cheap c :=
  BuilderTheory.cheap h

theorem receipt [RecipeTheory] (h : l.Good c b) : l.Receipt c b :=
  RecipeTheory.receipt h h.cheap

end Line.Good

theorem Lane.Good.receipt [RecipeTheory] {L : Lane σ} (h : L.Good c b) : L.Receipt c :=
  RecipeTheory.lane h (fun _ ht => (h.good ht).cheap)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo
