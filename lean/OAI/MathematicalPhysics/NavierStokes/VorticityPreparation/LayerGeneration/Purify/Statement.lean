module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Transcript
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.PrescribingOutputHorizontalCurl

/-!
# Physical execution of Purification

Paper I: spectral preparation from packet totals. Single-point
estimates (no viscosity or environment variation to track) but
guaranteed to run over families and with the stepwise interface
`Party`. Request and encoding are entirely external to the
physical contract `Party.CanPlay`; encoding is affine, independent
of physical errors.

## Cards

The single step used for physical execution. A card denotes one
PM transcript interval: an op, or for shears half of one. Legal cards
come with plenty of geometric data (e.g. viewing depth and exterior
tether). The purification argument can hence invert control at every
stroke. We offer the physical solver a card to play with incoming
amplitude bounds on the active sites; if it pays to play that card,
we get a projection setup for a PM transcript, and weak localization
to spend on the outer margin.

Weak localization here can have fairly modest accuracy (nowhere near
enough to analyze spectral purity). It's used for:
* a better moment estimate in physical/global variables;
* making good through a large shear in the margin;
* accuracy at a much later time, after amplification;
* clean split at release.
-/

open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Purify

open Set Metric LocalizedVorticity LocalizedVorticity.Lens
open scoped FastVector

namespace Executive

/-- Card for a single stroke. -/
structure Card where
  a : ℝ
  z : ℝ
  F : Motion
  o : Op
  loading : Bool
  /-- incoming margin index -/
  i : ℕ
  /-- outgoing margin index -/
  j : ℕ

/-- How many margin points we can spend in total. -/
def points (p : TierBudgets) := 20 * count p

/-- enlargement per stroke in cells -/
def width (p : TierBudgets) := p.κ ^ (-0.9818 : ℝ)

/-- Torus screen of a port. -/
def hatch (d : Port) := port d.h d.δ d.bend

lemma hatch_eq_cell (d : Port) : (hatch d).label = d.cell := by
  funext x
  rw [Port.cell, Port.place, smul_smul, mul_comm _ d.h, ← div_eq_mul_inv]
  rfl

lemma mem_hatch {d : Port} {x : R3} (h : 0 < d.h) (δ : 0 < d.δ) :
    x ∈ (hatch d).dom ↔
    |x 0| < 0.25 * d.period ∧ |x 1| < 0.25 * d.period := by
  have e (i) : |((d.h / d.δ) • x) i| < 0.25 ↔ |x i| < 0.25 * d.period := by
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (div_pos h δ), mul_comm,
      ← lt_div_iff₀ (div_pos h δ), div_eq_mul_inv (0.25 : ℝ), inv_div]
    rfl
  exact and_congr (e 0) (e 1)

/-- Splitting off pilots for the final heat. -/
def split (p : TierBudgets) := Stage.finish.time p 2


/-- Geometry of the screen, including a room label bound. -/
structure StageSet (p : TierBudgets) (h seat : ℝ) (S : Screen) : Prop extends S.Regular h where
  size {X} (hX : X ∈ S.dom) : ‖S.label X‖ ≤ seat
  jac {X} (hX : X ∈ S.dom) : ‖fderiv ℝ S.label X‖ ≤ geo p * h
  inv {X} (hX : X ∈ S.dom) : ‖(fderiv ℝ S.label X).inverse‖ ≤ geo p / h

/-- Price at a viewing depth. -/
structure Cap (p : TierBudgets) (h : ℝ) (q : Depth) : Prop where
  bleach_le : bleach p h q ≤ p.κ ^ (-0.981999 : ℝ)
  swept : bleach p h q * h * q.m ≤ p.E ^ (-1.1 : ℝ)
  span : h * q.m ≤ p.tierBudget 170000

namespace Card

variable {p : TierBudgets} (c : Card)

abbrev I := Icc c.a c.z

def rig (S : Screen) (L : ℝ) (m : ℝ → R3 → R3) : Projector :=
  ⟨S, c.F, L, c.a, c.z, m⟩

/-- Legal relative to the room, booth and prescribed overall motion.
`G` is the *unperiodized* overall motion of the drawing. -/
structure Valid (s : Setting p) (S : Screen) (b : Booth) (G : Motion) : Prop where
  start_le : start ≤ c.a
  end_le : c.z ≤ release
  time : c.z - c.a ∈ Icc (p.tierBudget 97000)⁻¹ 1
  lt : c.i < c.j
  limit : c.j ≤ points p
  first (h : c.loading = true) : c.a = start ∧ c.o = .scrub
  screen : StageSet p s.h (c.o.seat p) S
  pose : c.o.Shows s S c.F c.a c.z
  view {t} (ht : t ∈ c.I) :
    ∃ q, S.View p s.h c.F t q ∧ Cap p s.h q
  vel : EqOn c.F.velocity (G.per b.L).velocity c.I
  per : c.F.Per b.L
  tether : ∃ U : Motion, U.Bound b.P ∧
    (∀ t x, |‖U t x‖ - ‖x‖| ≤ b.H⁻¹) ∧
    ∀ t, EqOn (c.F t) (U t) (perBox b.L \ closedBall 0 (c.o.seat p))
  radial {x} (hx : x ∈ perBox b.L) (t : ℝ) :
    ‖c.F t x‖ ≤ max (c.o.seat p) ‖x‖ + b.H⁻¹

end Card

variable {p : TierBudgets}

/-- Allowed enlargement by a stroke, the new sites in which we care
about accurate localization. In cells (`A` in to `B` out). -/
structure Warm (s : Setting p) (S : Screen) (A B : Set R3) : Prop where
  grow : thickening (width p) A ⊆ B
  inject {x} (hx : x ∈ A) :
    closedBall (S.label x) (p.κ ^ (-0.98191 : ℝ) * s.h) ⊆ S.label '' B
  inside : B ⊆ S.dom


/-- Frames change at half-shear. Wherever we were active, the
labels carry over without too much Jacobian loss. -/
def Handoff (p : TierBudgets) (P : R3 → R3) (B : Set R3) (Q : R3 → R3) (A : Set R3) : Prop :=
  ∀ x ∈ B, ∃ y ∈ A, P x = Q y ∧
    ‖(fderiv ℝ P x).inverse * fderiv ℝ Q y‖ ≤ p.tierBudget 210000 ∧
    ‖(fderiv ℝ Q y).inverse * fderiv ℝ P x‖ ≤ p.tierBudget 210000

def PairBound (z : Pair) (A : Set R3) (M : ℝ) : Prop :=
  ∀ j, ∀ x ∈ A, ‖z.get j x‖ ≤ M

abbrev cold (p : TierBudgets) := (p.bond 500)⁻¹
def warmup (p : TierBudgets) := p.D ^ (-0.07 : ℝ)

/-- Claim on physical impulse on a stroke, with an extra price
during communication. -/
structure Observation (r : Projector) (s : Setting p) (o : Op) (load : Bool) : Prop where
  valid : r.Valid s o load
  collar (ho : o = .talk) {t} (ht : t ∈ r.I) {x}
      (lo : r.L / 10 ≤ ‖x‖) (hi : ‖x‖ ≤ r.L / 2) :
    ‖curl (r.m t) x‖ ≤ p.V ^ (-100 : ℝ)
  watts (ho : o = .talk) {t} (ht : t ∈ r.I) {q}
      (hv : r.S.View p s.h r.F t q) {X} (hX : X ∈ r.S.dom) :
    let w := r.vel t ∘ r.S.place r.F t
    ‖w X‖ + ‖fderiv ℝ w X‖ ≤
      p.D ^ (-0.4 : ℝ) * s.N0 / p.V * bleach p s.h q


/-- Special geometry for the last heat. `C` incoming Cartesian
sites; `A`, `B` around data in port cells. -/
structure Seat (s : Setting p) (d : Port) (K C A B : Set R3) : Prop
    extends Warm s (hatch d) A B where
  port : B ⊆ d.inside
  near (x : R3) (hx : x ∈ B) :
    ∃ y ∈ K, dist ((hatch d).label x) (s.h • y) ≤ s.h * p.κ ^ (-0.9814 : ℝ)
  origin : C ⊆ (cart p s.h).dom
  carries {x} (hx : x ∈ C) : s.h • x ∈ closedBall p.pilot (p.tierBudget 31400) ∨
    s.h • x ∈ (hatch d).label '' A

end Executive

/-- Interface between physical continuation and purification analysis.
Active physical impulse, `body` before the split and `post` after.
The solver maintains its own `Paid` status at transitions; the
purification argument doesn't need to look inside it.

Indexed for simultaneous execution. -/
structure Party (ι : Type) where
  body : ι → ℝ → R3 → R3
  post : ι → ℝ → R3 → R3
  /-- Index spent, time, sites (Cartesian cells), placement (into physical). -/
  Paid : ℕ → ℝ → Set R3 → (R3 → R3) → Prop
  Released : Prop

namespace Party

open Executive
variable {p : TierBudgets} {ι : Type} (P : Party ι)

def home (s : Setting p) (i : ι) : ℝ → Pair :=
  (cart p s.h).pair s Motion.refl (P.body i)

def out (s : Setting p) (d : Port) (i : ι) : Pair :=
  (hatch d).pair s Motion.refl (P.post i) release

structure Reply (s : Setting p) (b : Booth) (c : Card) (B : Set R3) : Prop where
  paid : P.Paid c.j c.z B ((cart p s.h).place c.F c.z)
  sees (i) : Observation (c.rig (cart p s.h) b.L (P.body i)) s c.o c.loading
  edge (i) : PairBound ((cart p s.h).pair s c.F (P.body i) c.z)
    ((cart p s.h).dom \ B) (cold p)

structure Finale (s : Setting p) (d : Port) (b : Booth) (c : Card) : Prop where
  released : P.Released
  sees (i) : Observation (c.rig (hatch d) b.L (P.post i)) s c.o false
  join (i) :
    EqOn (P.post i (split p)) (P.body i (split p)) (ball 0 (p.tierBudget 32000))

/-- Physical continuation hypotheses. `K` canvas (in Cartesian cells).

A card before final heat can be played, yielding a projection and
edge localization, whenever paid at start and on-site amplitudes
are under control (or it's the initial load). The final heat can
then be played if parked pilots can be split off the active data. -/
structure CanPlay (s : Setting p) (d : Port) (b : Booth) (G : Motion)
    (K : Set R3) : Prop where
  cartesian {c : Card} {A B C : Set R3} {f : R3 → R3} :
    c.Valid s (cart p s.h) b G → c.z ≤ split p → c.o ≠ .finish →
    Warm s (cart p s.h) A B →
    P.Paid c.i c.a C f →
    Handoff p f C ((cart p s.h).place c.F c.a) A →
    (c.loading = false → ∀ i,
      PairBound ((cart p s.h).pair s c.F (P.body i) c.a) A (warmup p)) →
    P.Reply s b c B
  launch {c : Card} {C A B : Set R3} :
    c.Valid s (hatch d) b G → c.a = split p → c.z = release → c.o = .finish →
    c.F c.a = id → c.F c.z = id →
    Seat s d K C A B →
    P.Paid c.i c.a C (cart p s.h).label →
    (∀ i, PairBound (P.home s i c.a) (cart p s.h).dom (warmup p)) →
    P.Finale s d b c

end Party

/-! ## Running the nominal program -/

open VortexLayer Executive

/-- Initial sites (data and pilot), including site margin. -/
def initialSites (p : TierBudgets) (d : Port) (K : Set R3) :=
  thickening (p.κ ^ (-0.98145 : ℝ)) (K ∪ pilots p d)

/-- The physical party is ready (including payment at start). -/
structure Party.Ready {p : TierBudgets} {ι : Type} (P : Party ι) (s : Setting p)
    (d : Port) (b : Booth) (G : Motion) (K : Set R3) : Prop
    extends P.CanPlay s d b G K where
  start_paid : P.Paid 0 start (initialSites p d K) (cart p s.h).label

def Works {p : TierBudgets} (d : Port) (K : Set R3) (Λ : Finset ℝ)
    (s : Setting p) (pre : Code) : Prop :=
  ∀ {ι : Type} (P : Party ι) b G (f : ι → Target),
    Aperture p b →
    Drawing s (hatch d) b G →
    P.Ready s d b G K →
    (∀ i, RequestOK p d K Λ (f i)) →
    (∀ i, Loaded p d K (pre (f i)) (P.home s i start)) →
    P.Released ∧ ∀ i, RawPortrait p d Λ (f i) (P.out s d i)

def CanRun (p : TierBudgets) : Prop :=
  ∀ (d : Port) K Λ (s : Setting p),
    s.h = d.h → LegalPath s → d.OK p → CanvasOK p d K → ListOK p Λ →
    ∃ pre : Code, CanWrite p d K Λ pre ∧ Works d K Λ s pre

class ExecAPI : Prop where
  runs : ∀ᶠ p in funded, CanRun p

end VorticityPreparation.LayerGeneration.Purify

end

end OAI.MathematicalPhysics.NavierStokes
