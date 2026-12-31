module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.PlaceSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.TickSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lab.Physical

/-!
# Terminal arms (§CK)

A terminal uses two arms, classified as steering and delivery, from a
hatch to a terminal hole via an intermediate seam. Both arms are in the
direction of tracing, i.e., backwards on the entrance terminal.

This interface is at physical λ (actual passages) and working-level
pair units throughout (unscaled offsets). Both sides of the seam use
the same physical state function of the coordinates (the base, the
offset and the parameters). The gauge here will be chosen so that
delivery acts essentially by lifted affine transformation with zero
turn, i.e., we count even through biases during delivery against the
yaw target for steering.

`Arms.Contract` is the analogous compiler theorem to `CE.Tick.Contract`:
it provides the private computations/physical operations through a
public microprogram (terminal lane), with the arms specified
after specializing the ROM.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CK

open Filter NC Two Final

inductive Arm
  | steer
  | deliver
  deriving DecidableEq

structure Arms (D : Dim) where
  rule : Rule D
  mag : ℕ → ℝ
  go : Arm → ℕ → Setting D → Side → D.WArgs → D.Box
  φ : ℕ → Setting D → Side → D.WArgs → ℝ
  seam : D.Dock

namespace Arms

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A}
variable (r : Arms D) (S : Setup D) (l : Lab E) (k : Knobs)
section
variable (K : D.Env) (c : Arm)
  (n : ℕ) (s : Setting D) (out : Side) (x : D.WArgs)

/-- Input range (slightly padded). Estimates will hold for every
fixed bounded environment K; one can use an enlarged K for buffers. -/
structure Point : Prop where
  setting : s.Good S k n
  near : S.Near l.j K n (scaleL n ^ (-1.039 * k.A)) x.1.1 x.1.2 x.2.1
  offset : ‖x.2.2‖ ≤ scaleL n ^ (-0.999 * k.A)
  thin : c = .deliver → r.mag n * ‖(pairsPC _ x.2.2).2‖ ≤ scaleL n ^ (-k.b / 2)

def args : D.Args := (D.physical n x.1.1 x.1.2, x.2)

def yaw : ℝ :=
  s.turn k n out +
    scaleL n ^ (0.019 * k.A) * ((r.go .steer n s out x).2 (.inl (s.head.axis out))) +
    r.φ n s out x

/-- Delivery target: identity on base, affine on offsets. -/
def target : D.Box :=
  let u := pairsPC _ x.2.2
  let q := r.rule.full n s out + (r.mag n)⁻¹ • u.1
  (x.2.1, (pairsPC _).symm (q + (E.score.origin (l.term out) - l.band out), (r.mag n) • u.2))

/-- Factored probe condition. The momentum width is particularly
thin during delivery (center held as given). -/
structure Test {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Filter ι) (n : ι → ℕ) (s : ι → Setting D)
    (z : ι → V) (w : ι → ℝ) (x : ι → V → D.WArgs) : Prop where
  tendsto : Tendsto n f atTop
  point : ∀ᶠ i in f, r.Point S l k K c (n i) (s i) (x i (z i))
  move : AMov f z w x (fun i => scaleL (n i) ^ (-0.8 * k.A))
  prm : AMov f z w (fun i u => ((args (n i) (x i u)).loc S.idx).1)
    (fun i => scaleL (n i) ^ (-1.039 * k.A))
  offset : AMov f z w (fun i u => (x i u).2.2)
    (fun i => scaleL (n i) ^ (-0.999 * k.A))
  thin : c = .deliver → AMov f z w (fun i u => (pairsPC _ (x i u).2.2).2)
    (fun i => scaleL (n i) ^ (-1.05 * k.A))

/-- Analytic estimates on the indicated scales. -/
structure Estimates : Prop where
  steer {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : Filter ι} {n s z w} {x : ι → V → D.WArgs}
    (h : r.Test S l k K .steer f n s z w x) :
    AEst f z w (fun i u => (r.go .steer (n i) (s i) out (x i u)).2 - (x i u).2.2)
      (fun i => scaleL (n i) ^ (-1.018 * k.A)) ∧
    AEst f z w (fun i u => (r.go .steer (n i) (s i) out (x i u)).1 -
      D.yaw (r.yaw k (n i) (s i) out (x i u)) (x i u).2.1)
      (fun i => scaleL (n i) ^ (-1 + k.A)) ∧
    AEst f z w (fun i u => r.φ (n i) (s i) out (x i u))
      (fun i => scaleL (n i) ^ (-0.989 * k.A))
  deliver {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : Filter ι} {n s z w} {x : ι → V → D.WArgs}
    (h : r.Test S l k K .deliver f n s z w x) :
    AEst f z w (fun i u => r.go .deliver (n i) (s i) out (x i u)
      - r.target l (n i) (s i) out (x i u))
      (fun i => scaleL (n i) ^ (-2 : ℝ))

def Prediction : Prop :=
  Predict (k.lo 22500) (k.hi 22500) 100 fun n s x y =>
    r.Point S l k K c n s x ∧ y = r.go c n s out x

variable {l}

def start (port : D.Dock) : D.Dock :=
  match c with
  | .steer => port
  | .deliver => r.seam

def stop (p : Lab.Physical D l) : D.Dock :=
  match c with
  | .steer => r.seam
  | .deliver => fun n _ _ x => p.emb n (args n x)

/-- Correctness from start to stop for one leg. -/
structure Correct (p : Lab.Physical D l) (port : D.Dock) : Prop where
  pass {x : D.WArgs} (hx : r.Point S l k K c n s x) :
    D.Pass S.idx (x.1.1.mass S.idx) (scaleL n)⁻¹ (scaleL n ^ k.A) out
      (r.start c port n s out x)
      (r.stop c p n s out (x.1, r.go c n s out x))
  symm (g : D.Symmetry) (hg : g.Diag) {x : D.WArgs} (hx : r.Point S l k K c n s x)
    (hy : r.Point S l k K c n s (g.coords x)) :
    r.go c n s out (g.coords x) = g.vbox (r.go c n s out x)

end

variable {l}

/-- Both arms, after ROM specialization. -/
structure Spec (p : Lab.Physical D l) (port : D.Dock) : Prop where
  placement : PlaceSpec k (fun side _ => l.band side) r.rule
  mag : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
    r.mag n ∈ Set.Icc (B⁻¹ * scaleL n ^ (1.005 * k.A)) (B * scaleL n ^ (1.005 * k.A))
  scale {ι : Type} (C : Ctx ι) : RunsR .nc C (fun i => r.mag (C.n i))
  correct {K} (hK : Dim.Bounded S.idx K) (c out) :
    ∀ᶠ n in atTop, ∀ s, r.Correct S k K c n s out p port
  estimates {K} (hK : Dim.Bounded S.idx K) (out) : r.Estimates S l k K out
  predict {K} (hK : Dim.Bounded S.idx K) (c out) : r.Prediction S l k K c out

/-- Dock from the hatch records. Its coordinates for the offset
are symmetric-gauge, absolute W units (h times the tick offset).
`out = true`: on *arrival* at a hatch state, en route to the exit.
`out = false`: entering, at *start* of tick.
-/
def station (p : Lab.Physical D l) (P : CC.Packet)
    (u : ℕ × Setting D → Side → Mask.State) (rom : ℕ) : D.Dock :=
  fun n s out x =>
    let m := CE.Tick.hatch l k P ⟨n, rom, s⟩ out (u (n, s) out) *
      CE.unit D.d (l.s n) (k.h n)
    let θ := D.physical n x.1.1 x.1.2
    p.emb n (θ, fullLift S.idx m (l.g n) (θ, x.2.1, (k.h n)⁻¹ • x.2.2))

def Compiles (E : CB.Engine A) (k : Knobs) : Prop :=
  ∀ (S : Setup D) (l : Lab E) (p : Lab.Physical D l) (M : ℕ), p.Good S k M →
  ∀ P : CC.Packet, P.Good k →
  ∀ u : ℕ × Setting D → Side → Mask.State,
    (∀ out, Runs .nc (Setting.ctx S k) (fun i => u i out)) →
    ∃ ops : Job D → List (CB.Op A), Index .nc (Job.ctx D) ops ∧
      ∀ rom, Macro.Loads E k true ops rom →
        ∃ r : Arms D, r.Spec S k p (station S k p P u rom)

def Contract : Prop :=
  ∀ {D : Dim} {A : CB.Alphabet D.d} (E : CB.Engine A),
  A.bands = CD.alphabet → E.Spec → ∀ᶠ k in hierarchy, Compiles E k

end Arms
end OAI.MathematicalPhysics.NewtonianGravity.Three.CK
