module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.AxisWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Pulse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveCore

/-!
# Ruling stream

Ruling primitives for WKB oscillators, and coupling between the ruling
operations and the inversion formulas in a window.

Take one ruling, coordinate $s$ (the affine coordinate). Endpoints
of the ruling integrals can be anywhere as long as they catch the
whole switch from 0 to 1; the warp gives us a convenient choice
(use slopes $-2$ and $2$). The operation (`ring`) on functions of
$s$ is either

* average (against the derivative of the switch), or
* primitive with switch.

See ADS bchirp, § on oscillator inversion.

Two important perspectives on the operation are

* as along a rail in a window, through a domain of calibration;
* as an integrated move in *slope* coordinates (for effective
  kernels).

The ruling move has a direction constraint. We can work with
this without needing a notion of topological closure (e.g., of
places where the switch differs from 0).

API contract: `RingTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open DSL ZoomCalc Raw Axis

section
variable [Zoom]

namespace Wing

variable (f : Wing K) (l : Launch K)

/-- The switch on this launch. -/
def latch (s : K) : K := f.hinge (l, s)

def low : K := f.warp.aff (l, -2)

def high : K := f.warp.aff (l, 2)

def tick (s : K) : K := difZ (f.latch l) s 1

/-- Moves sampled on a ruling from `s`. -/
def Pass (s t : K) : Prop :=
  t = s ∨ (t < s ∧ f.latch l t ≠ 0) ∨ (s < t ∧ f.latch l t ≠ 1)

/-- Stream on a ruling. -/
def ring (o : Use) (v : K → KC) (s : K) : KC :=
  match o with
  | .C => ∫ᶻ t in (f.low l).. (f.high l), f.tick l t • v t
  | .T => (∫ᶻ t in (f.low l).. s, f.latch l t • v t) +
          ∫ᶻ t in (f.high l).. s, (1 - f.latch l t) • v t

/-- Basic channel laws, when we are interested in the ruling.
No warp derivative data needed here. -/
structure Channel : Prop where
  low : f.latch l (f.low l) = 0
  high : f.latch l (f.high l) = 1
  latch (t) : f.latch l t ∈ Set.Icc 0 1
  mono : Monotone (f.latch l)
  lifts : Lifts (f.latch l)
  tick : Lifts (f.tick l)
  hasDif (t) : HasDifZ (f.latch l) t 1 (f.tick l t)

/-- Additional hypotheses concerning slope; used for change of variables. -/
structure Bent : Prop where
  mono : Monotone (fun y => f.warp.aff (l, y))
  inverse (s) : f.warp.aff (l, f.warp.slope (l, s)) = s
  aff : ∃ w, UniformZ w (fun y => f.warp.aff (l, y))

/-- Right-move factor in affine coordinates. -/
def aboveFactor (o : Use) (t : K) : K :=
  match o with
  | .C => f.tick l t
  | .T => f.latch l t - 1

/-- Left-move factor in affine coordinates. -/
def belowFactor (o : Use) (t : K) : K :=
  match o with
  | .C => f.tick l t
  | .T => f.latch l t

/-- An integrand after changing to slope. -/
def bySlope (w : K → K) (v : K → KC) (y : K) : KC :=
  let t := f.warp.aff (l, y)
  let d := difZ (fun y' => f.warp.aff (l, y')) y 1
  (d * w t) • v t

/-- Slope integral version, split into left and right moves. Use with
absolute value of root slope at most one. -/
def bentRing (o : Use) (v : K → KC) (y : K) : KC :=
  (∫ᶻ u in (y-3)..y, f.bySlope l (f.belowFactor l o) v u) +
  ∫ᶻ u in y..(y+3), f.bySlope l (f.aboveFactor l o) v u

/-- Rail switch matches. -/
structure Lined (r : Rail) : Prop where
  switch : r.switch = f.latch l
  left : r.switch r.left = 0
  right : r.switch r.right = 1

/-- Componentwise stream. -/
def carry (o : Use) (v : K → SW.Lane KC) (s : K) : SW.Lane KC :=
  fun j => f.ring l o (fun t => v t j) s

end Wing

namespace Axis

/-- Evaluation of a pulse with a stream. The inputs are matrices on
the ruling, as is the output. -/
def Pulse.eval (p : K → Pulse KC) (f : Wing K) (l : Launch K)
    (o : Use) (v : K → KM) (s : K) : KM :=
  let e := (p s).emit (f.carry l o (fun t => (p t).send o (v t)) s)
  match o with
  | .C => (p s).point .C (v s) - e
  | .T => (p s).point .T (v s) + e

namespace Window

variable (w : Window)

/-- Reference pixel at a point. -/
def pixel (z : K4) : Pixel KC where
  jac := w.jac z
  ijac := (w.jac z)⁻¹
  scale := w.scale
  iscale := w.scale⁻¹
  m := w.m z
  u := w.u z
  p := w.p z
  v := w.v z
  iq := (w.q z)⁻¹
  h := w.h z
  amp := w.amp z
  iamp := (w.amp z)⁻¹
  b := w.b z
  factor := (w.jac z).det / w.vol z
  n1 := w.fineTT z * KC.I / w.n
  n2 := w.fine z / w.n ^ 2

def toned (z : K4) (q : KC) : Pulse KC :=
  ((w.pixel z).along).tone (w.e z / q) (q / w.e z)

/-- Segment of ruling with pulses. -/
structure Segment where
  wing : Wing K
  l : Launch K
  pulse : K → Pulse KC
  pos : K → K4

/-- Untapered response along a segment. -/
def Segment.eval (s : Segment) (o : Use) (y : MF) (t : K) : KM :=
  Pulse.eval s.pulse s.wing s.l o (y ∘ s.pos) t

/-- Pulse criterion for ruling propagation along one rail. Use e.g.
with denominator 1, or to cancel the phase from pulse formulas in case
the phase is constant along the ruling.

The pulses themselves are in the player's spacetime frame; i.e.,
they include all boosts and returns from boost frame.
-/
structure Tuned (r : Rail) (s : Segment) : Prop where
  channel : s.wing.Channel s.l
  lined : s.wing.Lined s.l r
  pos (t) : t ∈ r.domain → s.pos t = w.chart (r.curve t)
  tone : ∃ q : KC, q ≠ 0 ∧ ∀ t ∈ r.domain, s.pulse t = w.toned (r.curve t) q
  send : ∀ (o : Use) (y : MF), Lifts y →
    Lifts (fun t => (s.pulse t).send o (y (s.pos t)))

/-- Formula for local responses, in the player's spacetime frame.
Use this with a pulse with zero emitter. -/
def UsesLocal (z : K4) (p : Pulse KC) (y f a : MF) : Prop :=
  a (w.chart z) = w.taper z •
    (p.point .C (y (w.chart z)) - p.point .T (f (w.chart z)))

/-- Formula for responses along a segment, as a germ. -/
def UsesSegment (r : Rail) (s : Segment) (y f a : MF) : Prop :=
  NearZ r.now {t | a (s.pos t) = w.taper (r.curve t) • (s.eval .C y t - s.eval .T f t)}

end Window
end Axis
end

namespace Axis

local macro "∀chan " f:ident ppSpace l:ident ", " e:term : term =>
  `(∀ [Zoom] {$f : Wing K} {$l : Launch K}, Wing.Channel $f $l → $e)

class RingTheory : Prop where
  -- Support.
  tick_mem : ∀chan f l, ∀ {t}, f.tick l t ≠ 0 →
    f.latch l t ∈ Set.Ioo 0 1
  above_pass : ∀chan f l, ∀ {s t}, s ≤ t → ∀ {o}, f.aboveFactor l o t ≠ 0 →
    f.Pass l s t
  below_pass : ∀chan f l, ∀ {s t}, t ≤ s → ∀ {o}, f.belowFactor l o t ≠ 0 →
    f.Pass l s t
  ring_congr : ∀chan f l, ∀ {v v' : K → KC} {s},
    (∀ t, f.Pass l s t → v t = v' t) →
    ∀ o, f.ring l o v s = f.ring l o v' s

  -- Comparison on two different channels. It suffices to
  -- match the functions and switch data on the moves.
  ring_pair : ∀chan f l, ∀ {f' : Wing K} {l'}, f'.Channel l' →
    ∀ {v v' : K → KC}, Lifts v → Lifts v' → ∀ {s},
    (∀ t, f.Pass l s t ∨ f'.Pass l' s t →
      f.latch l t = f'.latch l' t ∧ f.tick l t = f'.tick l' t ∧ v t = v' t) →
    ∀ o, f.ring l o v s = f'.ring l' o v' s

  -- Bent formula. The input function needs just to agree on passes
  -- with a liftable function.
  ring_bent : ∀chan f l, f.Bent l →
    ∀ {s}, f.warp.slope (l, s) ∈ Set.Icc (-1) 1 →
    ∀ {v v' : K → KC}, Lifts v' → (∀ t, f.Pass l s t → v t = v' t) →
    ∀ o, f.ring l o v s = f.bentRing l o v (f.warp.slope (l, s))

  -- Rails. Only use the endpoint values of the switch;
  -- don't need to control endpoint placement.
  samples_pass : ∀chan f l, ∀ {r}, f.Lined l r →
    ∀ t ∈ r.samples, f.Pass l r.now t
  carry_rail : ∀chan f l, ∀ {r}, f.Lined l r →
    ∀ {v}, Lifts v → ∀ t,
      f.carry l .C v t = r.average v ∧ f.carry l .T v t = r.take v t

  -- Coupling pulse evaluation to windows.
  virtual : ∀ [Zoom] {w : Window}, w.Good → w.secular = false →
    ∀ {z}, z ∈ w.S → ∀ {y f a}, w.UsesLocal z (w.pixel z).virtual y f a →
    w.Y a z = w.taper z • w.algebraic y f z
  plugged : ∀ [Zoom] {w : Window}, w.Good → w.secular = true →
    ∀ {z}, z ∈ w.S →
    ∀ {y f a}, w.UsesLocal z ((w.pixel z).plugged (w.socket z)) y f a →
    w.Y a z = w.taper z • w.plugged y f z
  along : ∀ [Zoom] {w : Window}, w.Good → w.secular = true →
    ∀ {z}, z ∈ w.S → ∀ {r}, w.rail z = some r →
    ∀ {s}, w.Tuned r s →
    ∀ {y f a}, Lifts y → Lifts f → w.UsesSegment r s y f a →
    NearZ r.now {t | w.Y a (r.curve t) = w.taper (r.curve t) • w.along y f r t}

end Axis

namespace Wing.Channel

export Axis.RingTheory (tick_mem above_pass below_pass ring_congr ring_pair
  ring_bent samples_pass carry_rail)

end Wing.Channel

/-! ## Linearity -/

variable [Zoom]

namespace Wing

variable (f : Wing K) (l : Launch K) (o : Use)

theorem Pass.refl (s : K) : f.Pass l s s := .inl rfl

theorem map_ring (v : K → KC) (s : K) (e : KC →ₗ[K] KC) :
    e (f.ring l o v s) = f.ring l o (fun t => e (v t)) s := by
  cases o with
  | C => simp only [ring, map_integralZ, map_smul]
  | T => simp only [ring, map_add, map_integralZ, map_smul]

theorem ring_linear : IsLinearMap KC (f.ring l o) where
  map_add x y := by
    funext s
    cases o <;> simp only [Pi.add_apply, ring, smul_add, integralZ_add]
    exact add_add_add_comm ..
  map_smul c x := funext fun s => (f.map_ring l o x s (LinearMap.mulLeft K c)).symm

theorem carry_linear : IsLinearMap KC (f.carry l o) where
  map_add x y := by
    funext s j
    exact congrFun ((f.ring_linear l o).map_add (fun t => x t j) (fun t => y t j)) s
  map_smul c x := by
    funext s j
    exact congrFun ((f.ring_linear l o).map_smul c (fun t => x t j)) s

end Wing

namespace Axis.Pulse

variable {p : K → Pulse KC} (f : Wing K) (l : Launch K) (o : Use)

theorem eval_linear (h : ∀ t, (p t).Linear) : IsLinearMap KC (eval p f l o) := by
  have hi : IsLinearMap KC (fun v : K → KM => fun t => (p t).point o (v t)) :=
    ⟨fun _ _ => funext fun t => ((h t).point o).map_add ..,
     fun _ _ => funext fun t => ((h t).point o).map_smul ..⟩
  have hs : IsLinearMap KC (fun v : K → KM => fun t => (p t).send o (v t)) :=
    ⟨fun _ _ => funext fun t => ((h t).send o).map_add ..,
     fun _ _ => funext fun t => ((h t).send o).map_smul ..⟩
  have he : IsLinearMap KC (fun v : K → SW.Lane KC => fun t => (p t).emit (v t)) :=
    ⟨fun _ _ => funext fun t => (h t).emit.map_add ..,
     fun _ _ => funext fun t => (h t).emit.map_smul ..⟩
  have hc := linear_comp he (linear_comp (f.carry_linear l o) hs)
  cases o with
  | C => exact (hi.mk' _ - hc.mk' _).isLinear
  | T => exact (hi.mk' _ + hc.mk' _).isLinear

theorem eval_local (v : K → KM) {t} (h : (p t).emit = 0) :
    eval p f l o v t = (p t).point o (v t) := by
  cases o with
  | C => simp only [eval, h, Pi.zero_apply, sub_zero]
  | T => simp only [eval, h, Pi.zero_apply, _root_.add_zero]

end Axis.Pulse

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
