module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.TerminalDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.QA

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Set Filter Symp Triple
open scoped ContDiff Topology

namespace Harbor

/-! ## Detection

Along probes (outgoing collinear data far out) of small positive radial
velocity near zero one might be either on an escaping branch or on part of
a returning excursion. In either case we detect the port behind us; in
the wind case we will reach the incoming port ahead. The port radii are
bounded, which suffices here to distinguish the two cases. Along the
collinear analysis one can already know that one has genuine escape,
perhaps of zero speed; then this detects the precise port.

Likewise with velocity near a prescribed positive value, but then no wind.
-/

variable (H : Harbor)

/-- Outgoing detection property near zero outer energy. -/
structure ParaProbe (m : M) (h : ℝ) : Prop where
  radius_bound : ∃ C : ℝ, ∀ u, H.safe 2 m h u → ∀ dir,
    ‖(position H.split m (H.shore 2 dir m h u)).1‖ ≤ C
  detect : ∀ᶠ v in Probe.filter 2 H.split m h 0,
    ∃ b β t : ℝ, H.safe 2 m h (0, 0, b, β) ∧ 0 < t ∧
      (0 < b → t < H.duration 2 (m, h, 0, 0, b, β)) ∧
      Pass m h (H.shore 2 .future m h (0, 0, b, β)) (H.split.ord m (Probe.pt 2 v)) t
  remote : ∀ {u}, H.safe 2 m h u → ∀ t ≥ 0,
    (0 < u.2.2.1 → t ≤ H.duration 2 (m, h, u)) →
    ∀ y, Pass m h (H.shore 2 .future m h u) y t → Remote H.split m y

/-- Outgoing detection property near positive speed. -/
structure WaveProbe (m : M) (h w : ℝ) : Prop where
  detect : ∀ᶠ v in Probe.filter 2 H.split m h w,
    ∃ L β t : ℝ, H.safe 2 m h (0, 0, L, β) ∧ 0 < t ∧
      Pass m h (H.shore 2 .future m h (0, 0, L, β)) (H.split.ord m (Probe.pt 2 v)) t
  remote : ∀ {u}, H.safe 2 m h u → ∀ t ≥ 0,
    ∀ y, Pass m h (H.shore 2 .future m h u) y t → Remote H.split m y

/-! ## Relabeling to infinity

In smooth winding labels, the center coordinate is right for the clean wind
formula and at the threshold it refers directly to the ray data at infinity.
To refer directly to those data also at small positive speeds we have to relabel.
The actual section as a function of these new labels satisfies sectorial
quasi-analyticity. The relabel itself (in terms of which the smooth labeling is
recovered) need not be quasi-analytic, but at fixed actions is simply a
transformation of the center and a shift of the phase (likewise of yaw).
-/

/-- Smooth relabeling data. Input `(t, j, z)` with endpoint center z
and signed square-root of negative binding. -/
structure Relabel where
  center : ℝ × ℝ × Center 2 → Center 2
  shift : ℝ × ℝ × Center 2 → ℝ
  yaw : ℝ × ℝ × Center 2 → ℝ

/-- Label `(t, j, z, β)` from infinity. -/
abbrev EndLabel := ℝ × ℝ × Center 2 × ℝ

namespace Relabel

def args (p : EndLabel) := (p.1, p.2.1, p.2.2.1)

/-- Shore label `(j, z', b, β')`. -/
def label (r : Relabel) (p : EndLabel) : ℝ × Port 2 :=
  (p.2.1, r.center (args p), -(p.1^2), p.2.2.2 + r.shift (args p))

end Relabel

/-- Section specified by an infinity label via a relabeling. -/
def fromEnd (m : M) (h : ℝ) (dir : Side) (r : Relabel) (p : EndLabel) : RPt 2 :=
  mapR (azimuth 2 (r.yaw (Relabel.args p))) (H.shore 2 dir m h (r.label p))

/-- Escaping relabeling properties. -/
structure FromEnd (m : M) (h : ℝ) (dir : Side) (r : Relabel) : Prop where
  center : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ r.center q
  shift : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ r.shift q
  yaw : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ r.yaw q
  zero : ∀ᶠ q in 𝓝 0, q.1 = 0 → r.center q = q.2.2 ∧ r.shift q = 0 ∧ r.yaw q = 0
  refl : ∀ᶠ q in 𝓝 0, r.center (q.1, -q.2) = -r.center q ∧
    r.shift (q.1, -q.2) = r.shift q ∧ r.yaw (q.1, -q.2) = -r.yaw q
  safe (β : ℝ) : ∀ᶠ p : EndLabel in 𝓝 (0, 0, 0, β), H.safe 2 m h (r.label p)
  escape (β : ℝ) : ∀ᶠ p : EndLabel in qaNhds (0, 0, β), ∃ w,
    Escape H.split m h (H.fromEnd m h dir r p) dir w
      (Geographic.reduced 0 p.2.1 p.2.2.1) ∧
    binaryAction H.split m h w = binaryAction H.split m h 0 - p.1^2
  qa (β : ℝ) : QA 3 (H.fromEnd m h dir r) (0, 0, β)

/-- All our requirements on a port at zero speed. -/
structure ParaAt (m : M) (h : ℝ) : Prop extends H.IsPara where
  cartanic : H.Cartanic
  safe_zero : H.safe 2 m h (0, 0)
  probe : H.ParaProbe m h
  relabel : ∀ dir, ∃ r : Relabel, H.FromEnd m h dir r

/-- All our requirements on a port at positive speed. -/
structure WaveAt (m : M) (h w : ℝ) : Prop extends H.IsWave where
  cartanic : H.Cartanic
  safe_ref : H.safe 2 m h (0, 0, binaryAction H.split m h w, 0)
  probe : H.WaveProbe m h w

end Harbor

/-- Exterior port existence theorem. -/
structure Base.Spec : Prop where
  qa : QALaws
  para (s : Split) {m : M} {h : ℝ} :
    m.Pos → h < 0 → ∃ H : Harbor, H.split = s ∧ H.ParaAt m h
  wave (s : Split) {m : M} {h w : ℝ} :
    m.Pos → 0 < w → 0 < w^2 - 2*h →
    ∃ H : Harbor, H.split = s ∧ H.WaveAt m h w

end OAI.MathematicalPhysics.NewtonianGravity.Two
