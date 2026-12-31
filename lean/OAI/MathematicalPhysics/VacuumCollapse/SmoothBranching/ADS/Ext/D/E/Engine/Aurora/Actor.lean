module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Fireworks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Proscenium
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineArrayGlaze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Screen

/-!
# Acting on slots by hops

When the EH kernels are split into elementary operations on slots, we
can characterize them very precisely, e.g. matching tests through the
weather, matching mixed multipliers across G blocks during idle, and
restricting motion to rails.

For ADS dann, F.D.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b}

open G.Head Axis

variable {m : Menu}

/-- Two playing G scores with the same knots and, in the soft
case, the same anchor. -/
structure Same (g g' : G.Head.Score m K) : Prop where
  thread (h) : (g.hard h).knot = (g'.hard h).knot
  anchor : g.pegs = ∅ → g.anchor = g'.anchor
  play : g'.play

def mden (i : Option (G.Hue m)) (g : G.Head.Score m K) : KC :=
  i.elim 1 (fun h => (g.mask h : KC))

/-- Role in mixed slots. No backwards motion there; glazed multiplier
through the whole G block. On soft entries a mask denominator
is allowed. -/
structure Mixed (s : Show j) (h : Hop b.page) : Prop where
  local' {d l} : CartInt l → h.mul d l ≠ 0 →
    (s.Admits (h.back d l) l ∨ s.Admits d l) →
    l.2 ≠ 0 → h.back d l = d
  glaze {d l} : CartInt l → l.2 ≠ 0 → l.2.play → s.Admits d l →
    ∃ i z, b.Glaze d.2.2 z ∧ (i = none ∨ (l.2.pegs = ∅ ∧ i = some l.2.anchor)) ∧
      ∀ g, CartInt g → Same l.2 g → ∀ d', j.beat d' = j.beat d →
        b.Boxlet d.2.2 d'.2.2 → s.Admits d' (l.1,g) →
          h.mul d' (l.1,g) = (mden i g)⁻¹ * z (d'.1, d'.2.2)

/-- Role in slots: preserves admission, restricts motion,
and allows transport of tests in days and a range of broader scopes
(covering preparation and activation). -/
structure Role (s : Show j) (r : Ret) (h : Hop b.page) : Prop where
  carries {d l} : CartInt l → h.mul d l ≠ 0 → s.Admits (h.back d l) l →
    s.Admits d l ∧ (d = h.back d l ∨ ∃ k, l = k.word ∧ Ride s r d (h.back d l) k)
  safe {p} : p ∈ s.canvas.scans → h.Safe s.Admits p s.canvas.scans
  broad (w : Widths) : w.Moderate b s.x → b.blank ≤ w.x → b.blank ≤ w.time →
    ∀ {p}, p ∈ s.motions {w.scope b} → h.Safe s.Admits p (s.motions {w.scope b})
  mixed : s.program.stage = .idle → Mixed s h

def Fuse.party (f : Fuse b.page) (s : Show j) : Ceremony b.page :=
  ⟨.car f.rail, Set.range (f.scan s)⟩

/-- Also allows transport of fuse scans. -/
structure Actor (s : Show j) (r : Ret) (h : Hop b.page) : Prop extends Role s r h where
  party (f : Fuse b.page) : f.Ready s →
    ∀ {p}, p ∈ (f.party s).scans → h.Safe s.Admits p (f.party s).scans

variable [Size] [Socket]

/-- A single hop issued by a path, from one matrix component to another.
It is required to act at fixed sky and clock, with kernel independent
of the pulse harmonic (reading the path at harmonic zero). -/
def hop (p : G.Lyre.Path (Fin (G.dim m)))
    (i j i' j' : Fin 4) (t : K) : Hop m where
  back d l := (d.1, d.2.1, p.move (enc l.1 l.2 0) d.2.2 t)
  mul d l := p.b (enc l.1 l.2 0) d.2.2 t (Matrix.single i' j' 1) i j

/-- Path common across harmonics; only EH acts. -/
structure Travels (p : G.Lyre.Path (Fin (G.dim m))) : Prop where
  level (e g η) :
    p.move (enc e g η) = p.move (enc e g 0) ∧ p.b (enc e g η) = p.b (enc e g 0)
  zero (g) : p.b (enc 0 g 0) = 0

/-- Presentation of a kernel by actors. -/
def Touring (s : Show j) (r : Ret) (u : Kernel (Loft b)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → G.Lyre.Path (Loft b)),
    (∀ i, Travels (p i) ∧ ∀ a c a' c' t, Actor s r (hop (p i) a c a' c' t)) ∧
    ∀ k, CartInt k → ∀ y, Lifts y → u k y = ∑ i, (p i).op k y

structure Troupe (s : Show j) (d : Dock (Loft b)) : Prop where
  buzz (r) : Touring s (.mac none) (d.buzz r)
  C (r) : Touring s r (cutback d d.horn.C r)
  T (r) : Touring s r (cutback d d.horn.T r)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
