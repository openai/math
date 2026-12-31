module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.Route
public import OAI.MathematicalPhysics.NewtonianGravity.Perturb
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Fast
import OAI.MathematicalPhysics.NewtonianGravity.Three.Lift

/-!
# CK preflight interface

Our physical calculation refers to probe spaces V: the given inputs
are tested as functions of v ∈ V varying on unit scale. A `Scene` is
one instance of this.

We will run the perturbation theory for long chains (Perturb).
Here we specify

* the perturbed prefix functions q and step maps f;
* tight validity properties at the query points themselves;
* the preflight contract needed for **prediction**: for a dummy
  probe parameter, validity and bounds for perturbation theory,
  as well as rough Lipschitz estimates of the output.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CK

open Filter NC Two Final CE
open scoped FastCore FastNormed

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A}
variable {ι V : Type}

namespace Stage

variable (w : Stage E)

abbrev I := w.t.S.idx
abbrev arms := w.r.arms w.t w.rom
abbrev u := 0.001 * w.k.A

abbrev Point (K : D.Env) (c : Arm) (i : Row D) :=
  w.arms.Point w.t.S w.t.l w.k K c i.1 i.2

abbrev go (c : Arm) (out : Side) (i : Row D) :=
  w.r.go w.t w.rom c out i

def Extended (K : D.Env) (c : Arm) (i : Row D) (x : D.WArgs) : Prop :=
  ∃ y, w.Point K c i y ∧ dist y x ≤ scaleL i.1 ^ (-100 : ℝ)

end Stage

lemma Stage.Ready.cost_le {w : Stage E} (h : w.Ready) (t : Lab.Tag E) :
    Lab.cost w.k t ≤ w.u := by
  have := h.strong
  have hc : Lab.compact w.k ≤ w.u := by cost
  have hp : Lab.para w.k ≤ w.u := by cost
  cases t
  · exact hc
  · rw [Lab.cost, Lab.loss]
    split <;> assumption

structure Scene (E : CB.Engine A) (V : Type) where
  w : Stage E
  c : Arm
  out : Side
  i : Row D
  y : V → D.WArgs

/-- Probe parameter × perturbation variable. Use this space even for perturbation
theory on a single trajectory (via `demo`, a constant probe). -/
abbrev Ω (D : Dim) (V : Type) := V × D.Box

namespace Scene

variable (s : Scene E V)

abbrev n := s.i.1
abbrev l := s.w.t.l
abbrev I := s.w.I
abbrev k := s.w.k
abbrev g := s.w.gauge s.i
abbrev trail := s.w.trail s.c s.out s.i
abbrev m := s.trail.len
abbrev tag := s.trail.tag
abbrev loc := s.trail.loc
abbrev result := s.w.result s.c s.out s.i

abbrev slot (j : ℕ) := s.w.t.p.realize s.out (s.tag j) s.n
abbrev move (j : ℕ) := s.l.move s.out (s.tag j) s.n
abbrev lift (a : Arr D.d) := fullLift s.I a s.g
abbrev source (v : V) := Paving.source s.w.t s.c s.i (s.y v)
abbrev raw (v : V) := Arms.args s.n (s.y v)

def fine (v : V) : D.Args :=
  ((s.raw v).1, (s.raw v).2.1, (s.k.h s.n)⁻¹ • (s.raw v).2.2)

abbrev ingress := CE.unit D.d (s.l.s s.n) (s.k.h s.n)
abbrev ingressGauge := symmetric D.d (hScale (s.l.s s.n) (s.k.h s.n))

/-- Work on a narrow ball around the given source. -/
def width := scaleL s.n ^ (-10 * s.k.A)

def shift (z : Ω D V) : D.Args :=
  ((s.source z.1).1, (s.source z.1).2 + s.width • z.2)

def args (z : Ω D V) : D.Args := ((s.source z.1).1, z.2)

/-- Nominal lifted prefix on perturbed inputs. -/
def q (j : ℕ) (z : Ω D V) : Ω D V :=
  (z.1, s.lift (s.loc j) (s.shift z))

/-- Physical step. -/
def f (j : ℕ) (z : Ω D V) : Ω D V :=
  (z.1, (s.slot j).F (s.args z))

/-- Local inverse to `q`. -/
def decode (j : ℕ) (z : Ω D V) : Ω D V :=
  (z.1, s.width⁻¹ • (s.lift (s.loc j)⁻¹ (s.args z) - (s.source z.1).2))

/-- For the perturbation theory we want a right inverse to Dq at the query inputs.
We take the derivative of the explicit decoder (at the corresponding output). -/
def B [NormedAddCommGroup V] [NormedSpace ℝ V] (j : ℕ) (z : Ω D V) :=
  fderiv ℝ (s.decode (j + 1)) (s.q (j + 1) z)

def ending (z : Ω D V) : D.Box :=
  s.lift s.result (s.shift z)

/-! ## Local predicates -/

structure UseLift (K : D.Env) (a : Arr D.d) (src : Prim D.d) (x : D.Args) : Prop where
  ok : LiftOK s.I a src s.g x
  env : (x.1, x.2.1) ∈ K
  clock : ‖x.1.lam * a.clock s.g (x.loc s.I)‖ ≤ scaleL s.n ^ (-0.5 : ℝ)

abbrev UseSlot (K : D.Env) (j : ℕ) (x : D.Args) : Prop :=
  Slot.Valid s.I K (scaleL s.n ^ (-s.w.u)) (s.move j) x

/-- Validity along the whole nominal trail at z. Such input-local checks are used
for both estimates and prediction. They make no mention of actual trajectories. -/
structure Local (K₁ K₂ K₃ : D.Env) (z : Ω D V) : Prop where
  route : s.w.r.Route s.w.t s.w.rom s.c s.out s.i
  dist : dist ((s.fine z.1).loc s.I).1 s.l.ref ≤ s.l.rad / 2
  ingress : s.UseLift K₁ s.ingress s.ingressGauge (s.fine z.1)
  on_chart : s.w.On s.c s.i ((s.shift z).loc s.I)
  result : s.UseLift K₂ s.result s.g (s.shift z)
  loc (j : ℕ) (hj : j ≤ s.m) : s.UseLift K₂ (s.loc j) s.g (s.shift z)
  slot (j : ℕ) (hj : j < s.m) : s.UseSlot K₃ j (s.args (s.q j z))

/-! ## Exact readout at an adjusted input -/

abbrev stop := s.w.r.stop s.w.t s.c s.out s.i

abbrev actual (v : V) := s.w.r.chain s.w.t s.w.rom s.c s.out s.i (s.source v)

abbrev stepInput (v : V) (j : ℕ) : D.Args :=
  ((s.source v).1, s.actual v j)

lemma shift_zero (v : V) : s.shift (v, 0) = s.source v := by simp [shift]

lemma chain_eq (v : V) (j : ℕ) :
    chain s.f j (s.q 0 (v, 0)) = (v, s.actual v j) := by
  induction j with
  | zero =>
      rw [chain_zero, q, shift_zero]
      rfl
  | succ j ih =>
      rw [chain_succ, ih, f]
      simp only [actual, Paving.chain]
      rfl

lemma stepInput_eq {v : V} {z : Ω D V} {j : ℕ}
    (eq : chain s.f j (s.q 0 (v, 0)) = s.q j z) :
    s.stepInput v j = s.args (s.q j z) := by
  rw [← eq, chain_eq]
  rfl

variable {s} {K₁ K₂ K₃ : D.Env} {z : Ω D V}

/-- When the corrected nominal endpoint gives the actual endpoint, the
nominal ending there gives the actual output exactly. -/
lemma Local.finish (h : s.Local K₁ K₂ K₃ z) (v : V)
    (eq : chain s.f s.m (s.q 0 (v, 0)) = s.q s.m z) :
    LiftOK s.I s.stop⁻¹ s.g s.g (s.stepInput v s.m) ∧
    s.w.go s.c s.out s.i (s.y v) = s.ending z := by
  have hd := (h.loc s.m le_rfl).ok
  have hd' : LiftOK s.I (s.loc s.m)⁻¹ s.g s.g (s.args (s.q s.m z)) := hd.inv
  have he : ((s.args (s.q s.m z)).1, s.lift (s.loc s.m)⁻¹ (s.args (s.q s.m z))) =
      s.shift z := Prod.ext rfl hd.fullLift_inv
  have hr := he.symm ▸ h.result.ok
  have hm : s.stop⁻¹ = s.result * (s.loc s.m)⁻¹ := by
    rw [show s.loc s.m = s.stop * s.result from h.route.stop]
    group
  change _ ∧ fullLift s.I s.stop⁻¹ s.g (s.stepInput v s.m) = _
  rw [s.stepInput_eq eq, hm, hr.fullLift_mul hd']
  exact ⟨hr.mul hd', congrArg (s.lift s.result) he⟩

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Ready for perturbation theory on our probes. -/
structure Prepared (I : D.Idx) (l : Filter ι) (σ : ι → Scene E V) : Prop where
  env : ∃ K₁ K₂ K₃ : D.Env, Dim.Bounded I K₁ ∧ Dim.Bounded I K₂ ∧ Dim.Bounded I K₃ ∧
    ∀ᶠ a in near l 0 1, (σ a.1).Local K₁ K₂ K₃ a.2
  control : Perturb.Controlled l (fun i => (σ i).m) 0 1
    (fun i => scaleL (σ i).n ^ (0.01 : ℝ))
    (fun i => scaleL (σ i).n ^ (0.01 : ℝ))
    (fun i => scaleL (σ i).n ^ (-2.99 : ℝ))
    (fun i => (σ i).q) (fun i => (σ i).f) (fun i => (σ i).B)

end Scene

namespace Stage

variable (w : Stage E) (K : D.Env) (c : Arm) (out : Side)

def demo (i : Row D) (y : D.WArgs) : Scene E ℝ :=
  ⟨w, c, out, i, fun _ => y⟩

/-- For a fixed stage. The filter in `prepared` can for instance be a single fiber
of a late context; the inputs are just points in the extended query range.
In the physical calculation, we prove `Prepared` more generally with varying probes. -/
structure Preflight : Prop where
  input : ∀ᶠ n in atTop, ∀ s x, w.Extended K c (n, s) x →
    ‖x‖ ≤ scaleL n ^ (100 : ℝ)
  output : ∀ᶠ n in atTop, ∀ s x, w.Point K c (n, s) x →
    ‖w.go c out (n, s) x‖ ≤ scaleL n ^ (100 : ℝ)
  lip : ∀ᶠ n in atTop, ∀ s x y, w.Point K c (n, s) x → dist x y ≤ scaleL n ^ (-100 : ℝ) →
    dist (w.go c out (n, s) x) (w.go c out (n, s) y) ≤
      scaleL n ^ (100 - 1 : ℝ) * dist x y
  prepared {ι : Type} (l : Filter ι) (i : ι → Row D) (y : ι → D.WArgs)
    (h : Tendsto (fun j => (i j).1) l atTop)
    (e : ∀ᶠ j in l, w.Extended K c (i j) (y j)) :
    Scene.Prepared w.I l (fun j => w.demo c out (i j) (y j))

end Stage

def Preflight : Prop :=
  ∀ {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} (w : Stage E),
    w.Ready → ∀ {K}, Dim.Bounded w.I K → ∀ c out, w.Preflight K c out

def Prediction : Prop :=
  ∀ {D : Dim} {A : CB.Alphabet D.d} (E : CB.Engine A),
    ∀ᶠ k in hierarchy, ∀ w : Stage E, w.k = k → w.Ready → ∀ {K}, Dim.Bounded w.I K →
      ∀ c out, w.arms.Prediction w.t.S w.t.l w.k K c out

end OAI.MathematicalPhysics.NewtonianGravity.Three.CK
