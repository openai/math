module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Caps
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDK.Tests


open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity

open SDK
open scoped FastNormed FastVector ContDiff

/-!
## The shadow contract

This is the main compositional interface between a packet program and
the exact chamber dynamics. It is about **replaying**, for one pair of
given states or *anchors* (initial payload x, final payload y), one
reference emission J and one reference environment e.

* **Stamp.** A track obeying the equation up to very small jumps;
  we've paid also for passive propagation.
* The shadow assures we can do this not just from x and e, but
  *holomorphically* with perturbed initial data and environmental
  bias. In this ball we keep hitting near y and emitting near J.
  We're only aiming to use this around contract-legal anchors, and
  there only need a **ball** transported to a ball (with the quoted
  radius inflation). We charge at radii ≥ 1/Q (inverse service scale);
  covers analytic error/off-anchor effects and the cuts.
* Thus, as long as the radius inflation (price) stayed within budget,
  we can recover exact chambers through the specified operations,
  *removing* the cuts by the track theory.
* The contracts compose literally, even at tiny fees where it matters
  what payload the previous operation returned.

This interface supports two kinds of reasoning with big programs:
the shadow clauses concern full **literal** executions (e.g. marker
flags at their literal values), not the probing purposes or
hypothetical signal responses for which we also use the auxiliary
model. And it makes two separations of costs:
* The gain budget of a stamp can be enormous, even compared to Q
  (but the jumps will beat it). The radius inflation is much less
  than Q: it can accumulate and pay to remove support cuts and still
  retain service-small errors.
* We do not require special high norm prices throughout an uncertain
  replay. If needed for a terminal payload, this is a separate rider.
-/

/-- Reserve an extra step of jump accuracy until the gain passes
a threshold, to spend on attaching a warehouse. -/
def Caps.reserve (c : Caps) (g : ℝ) :=
  if g ≤ c.u 80000 then c.D else c.j 7800

def Caps.wallet (c : Caps) (g : ℝ) : Budget where
  amp := c.V ^ (1e6 : ℝ)
  rough := g - 1
  gain := g
  err := (g - 1) / c.reserve g

/-- A good track at SDK prices. -/
abbrev Stamp (c : Caps) (S : MotionSchedule) (g : ℝ) (e : Env)
    (F G : VF) (K : Track) : Prop :=
  Track.Good c.toRoom S e (c.wallet g) F G K

/-- Wiring notes, when extra facts must be recorded. -/
abbrev Tag (κ : Type) := Env → Track → (κ → VF) → Prop

variable {ι κ : Type}

/-- The default tag requires nothing extra. -/
def plain : Tag κ := fun _ _ _ => True

/-- Price for regularity at the output of certain operations. -/
def Dress (c : Caps) (S : MotionSchedule) : Tag κ :=
  fun e _ y => ∀ k ≤ c.depth, Pace S.J k c.high e.w →
    ∀ i, Silky k 0.65 (c.u 1500) (y i)

namespace Replay

structure Action (ι κ : Type) where
  record : Env → (ι → VF) → Track
  out : Env → (ι → VF) → κ → VF

variable (c : Caps) (S : MotionSchedule) (A : Board ι) (B : Board κ)

structure Admits (e : Env) (x : ι → VF) (u t : ℝ) (e' : Env) (f : ι → VF) : Prop where
  has : A.Has f
  near : ∀ i, SupLe (f i - x i) t
  bias : e.Nudge c.toRoom S.I t e'
  floor : c.Q⁻¹ ≤ t
  cap : u * t ≤ (c.u 5000)⁻¹

structure Hit (y : κ → VF) (J : ℝ → VF) (g tol : ℝ)
    (tag : Tag κ) (e' : Env) (f : ι → VF) (y' : κ → VF) (K : Track) : Prop where
  has : B.Has y'
  near : ∀ i, SupLe (y' i - y i) tol
  emits : ∀ s ∈ S.J, SupLe (K s - J s) tol
  stamp : Stamp c S g e' (A.weight c f) (B.weight c y') K
  tagged : tag e' K y'

structure Valid (e : Env) (x : ι → VF) (y : κ → VF) (J : ℝ → VF)
    (u g : ℝ) (tag : Tag κ) (a : Action ι κ) : Prop where
  hit {t e' f} : Admits c S A e x u t e' f →
    Hit c S A B y J g (u * t) tag e' f (a.out e' f) (a.record e' f)
  hol {t} {e' : ℂ → Env} {f : ℂ → ι → VF} :
    (∀ z ∈ disk, Admits c S A e x u t (e' z) (f z)) →
    TestEnv .hol S.I e' → (∀ i, TestVF .hol (fun z => f z i)) →
    Track.Hol S.I (fun z => a.record (e' z) (f z)) disk ∧
      ∀ i, TestVF .hol (fun z => a.out (e' z) (f z) i)

end Replay

structure Shadow (c : Caps) (S : MotionSchedule) (A : Board ι) (B : Board κ)
    (e : Env) (x : ι → VF) (y : κ → VF) (J : ℝ → VF)
    (u g : ℝ) (tag : Tag κ := plain) : Prop where
  le : S.a ≤ S.b
  price : 1 ≤ u
  gain : 1 ≤ g
  replay : ∃ a, Replay.Valid c S A B e x y J u g tag a

/-!
## Recovering from a Shadow

The computation runs in a *single* chamber: the outcome certificate
only refers to an exact uncut solution with its passenger propagation.
It extracts an outgoing payload by a deterministic linear read of
this solution. Importantly we distinguish two errors:
* matching the auxiliary anchor in emission and in the outgoing
  payload (even if the fees were tiny);
* residual at outgoing delivery (terminal vorticity not accounted
  for by those packets), which must be very much smaller.

For specific tasks we also want a trail (a Stamp witnessed as
close also in the sense of transporting passengers like the solution), and estimates with
high derivatives.
-/

abbrev Caps.delivery (c : Caps) (S : MotionSchedule) (B : Board κ) (e : Env) (F : VF) : κ → VF :=
  B.extract 2 (run c.toRoom S e F S.b)

abbrev Caps.loss (c : Caps) (S : MotionSchedule) (B : Board κ) (e : Env) (F : VF) : VF :=
  run c.toRoom S e F S.b - B.weight c (c.delivery S B e F)

/-- Chamber outcome certificate. -/
structure Recovered (c : Caps) (S : MotionSchedule) (B : Board κ) (e : Env) (F : VF)
    (y : κ → VF) (J : ℝ → VF) (g δ : ℝ) : Prop where
  plays : Plays c.toRoom S e F
  gain : Gain c.L e.ν (wind c.toRoom S e F) S.a S.b g
  emits : ∀ t ∈ S.I, SupLe (run c.toRoom S e F t - J t) δ
  has : (B.grow 2).Has (c.delivery S B e F)
  near : ∀ i, SupLe (c.delivery S B e F i - y i) δ
  residual : SupLe (c.loss S B e F) (c.j 7600)⁻¹
  rough : ∀ t ∈ S.I, SupLe (run c.toRoom S e F t) (c.V ^ (1e7 : ℝ))

/-- Full result of recovery, with some optional features. -/
structure Finds (c : Caps) (S : MotionSchedule) (B : Board κ) (e : Env) (F : VF)
    (y : κ → VF) (J : ℝ → VF) (g δ : ℝ) (tag : Tag κ) : Prop
    extends Recovered c S B e F y J g δ where
  /-- Track witness against which we can compare passenger probes. -/
  trail : ∃ K z, Stamp c S g e F (B.weight c z) K ∧ tag e K z ∧
    ProbeNear c.toRoom S e F K (c.j 7700)⁻¹
  extra : g ≤ c.u 80000 → SupLe (c.loss S B e F) (c.j 7900)⁻¹
  match_silky {k} : k ≤ c.depth → Pace S.J k c.high e.w →
    ∀ i, Silky k 0.6 (c.u 1500) (y i) →
      (tag = Dress c S ∨ (c.u 100)⁻¹ ≤ B.fee i) →
      Silky k 0.5 (c.u 4900)⁻¹ (c.delivery S B e F i - y i)

namespace Caps

/-- Certificate recovery kit. -/
structure Recovery (c : Caps) : Prop where
  recover {ι κ : Type} [Finite κ]
    {S : MotionSchedule} {A : Board ι} {B : Board κ} {e e₁ : Env}
    {x x₁ : ι → VF} {y : κ → VF} {J : ℝ → VF} {u g t} {tag} :
    Shadow c S A B e x y J u g tag → Grade c S →
    B.OK c → B.Apart → g ≤ c.u 100000 →
    (∀ a, ContinuousWithinAt (fun s => J s a) S.I S.b) →
    c.Calm S.I e₁ →
    A.Has x₁ → (∀ i, SupLe (x₁ i - x i) t) →
    e.Nudge c.toRoom S.I (t / 2) e₁ → c.Q⁻¹ ≤ t → u * t ≤ (c.u 5000)⁻¹ →
    Finds c S B e₁ (A.weight c x₁) y J g (2 * u * t) tag

end Caps

/-!
## Palette programs

A generator of shadows. Suitable when we have a holomorphic family
of executions in which the marks of all "dark" signals are
simultaneously transported through the program.

We aim to play at physical fees (mark 1), yet match the anchor data
predicted at mark zero, which is more transparent to analysis (e.g.
dark signals propagate passively). To play even very large dark
signals, the principle is to pre-scale them down and turn up the
mark, and compare to mark zero by the Schwarz lemma. The needed range
of marks may look huge; it is picked so that signals with fee at
service level remain physically tiny.
-/

structure Palette (ι κ : Type) where
  record : Env → (ι → VF) → ℂ → Track
  out : Env → (ι → VF) → ℂ → κ → VF

namespace Palette

def mark (d : ι → Bool) (s : ℂ) (i : ι) : ℂ := if d i then s else 1

structure Works (c : Caps) (S : MotionSchedule) (A : Board ι) (B : Board κ)
    (d : ι → Bool) (d' : κ → Bool) (dom : Env → (ι → VF) → ℂ → Prop)
    (g : ℝ) (P : Palette ι κ) : Prop where
  le : S.a ≤ S.b
  gain : 1 ≤ g
  has {e x s} : dom e x s → B.Has (P.out e x s)
  stamp {e x s} : dom e x s → Stamp c S g e
    (A.load c (mark d s) x)
    (B.load c (mark d' s) (P.out e x s))
    (P.record e x s)
  test {m} {e : ℂ → Env} {x : ℂ → ι → VF} {s : ℂ → ℂ} :
    (∀ z ∈ disk, dom (e z) (x z) (s z)) →
    TestEnv m S.I e → (∀ i, TestVF m (fun z => x z i)) → Test m s →
    TestTape m S.I (fun z => P.record (e z) (x z) (s z)) ∧
      ∀ i, TestVF m (fun z => P.out (e z) (x z) (s z) i)

def seq {τ : Type} (t : ℝ) (P : Palette ι κ) (R : Palette κ τ) : Palette ι τ where
  record e x s := splice t (P.record e x s) (R.record e (P.out e x s) s)
  out e x s := R.out e (P.out e x s) s

abbrev boost (c : Caps) := c.u 600

def lower (c : Caps) (d : ι → Bool) (x : ι → VF) (i : ι) : VF :=
  if d i then (boost c)⁻¹ • x i else x i

/-- Neighborhood for Cauchy estimates. -/
structure Tube (c : Caps) (S : MotionSchedule) (A : Board ι)
    (d : ι → Bool) (e : Env) (x : ι → VF)
    (e' : Env) (f : ι → VF) (s : ℂ) : Prop where
  bias : e.Nudge c.toRoom S.I c.high⁻¹ e'
  has : A.Has f
  near : ∀ i, SupLe (f i - lower c d x i) c.high⁻¹
  cap : ‖s‖ ≤ c.Q / c.high

/-- Data to obtain the shadow from such programs. We quote bounds and
calibration in the lowered scale. -/
structure Source (c : Caps) (S : MotionSchedule) (A : Board ι) (B : Board κ)
    (d : ι → Bool) (d' : κ → Bool)
    (e : Env) (x : ι → VF) (y : κ → VF) (J : ℝ → VF)
    (g : ℝ) (P : Palette ι κ) : Prop where
  has : A.Has x
  works : Works c S A B d d' (Tube c S A d e x) g P
  bound {e' f s} : Tube c S A d e x e' f s → ∀ i, SupLe (P.out e' f s i) c.high
  out : ∀ i, SupLe (P.out e (lower c d x) 0 i - lower c d' y i) c.Q⁻¹
  post : ∀ t ∈ S.J, SupLe (P.record e (lower c d x) 0 t - J t) c.Q⁻¹

end Palette

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
