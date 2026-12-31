module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldWFBrackets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeBasis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Lexicon

/-!
# Scalar sectors in the angular lemma

Two ingredients of angular suppression (ADS janchor, "Angular rates
of balanced products"): algebra of low angular bandwidth sectors up
to **one** costly leaf, and interaction classes with **two** costly
leaves. Duality will treat larger balanced products.

* A `Cellar` has chambers (potential interaction sites) and families
  of closely related high waves.
* `Plaque` indexes the sector of an expression of degree 0,1 or 2,
  counting costly leaves. It records the signed families, after
  opposing signs cancel. `Addr` relates this to the toric label and
  pitch.
* `Safety` are auxiliary sectors. For degree 0 or 1 this is a complete
  invariant. For degree 2 we use in addition generators on WKB sheets
  (`ExtraTheory` gives their existence).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Dairy

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate

section
variable [Zoom]

abbrev Scalar := K4 → KC

structure Cellar where
  chamber : K → Prop
  family : Trio → Prop

abbrev Stamp := ℤˣ × Trio

def Stamp.opp (i : Stamp) : Stamp := (-i.1, i.2)
def Stamp.q (i : Stamp) : K := (i.1.val : K) * i.2.q

inductive Plaque where
  | base
  | one (i : Stamp)
  | two
  | twin (i : Stamp)
  | mix (i j : Stamp)

namespace Plaque

def opp : Plaque → Plaque
  | base => base
  | one i => one i.opp
  | two => two
  | twin i => twin i.opp
  | mix i j => mix i.opp j.opp

def IsMix : Plaque → Prop
  | mix _ _ => True
  | _ => False

def HasExtra (a : Plaque) : Prop := a = two ∨ a.IsMix

/-- Level center for the safety sector (unused on `mix`). -/
def center : Plaque → K
  | one i => i.2.h
  | twin i => 2 * i.2.h
  | _ => 0

/-- Angular key center (unused on `mix`). -/
def key (p : Plane) (l : Label) (a : Plaque) : K :=
  -(p.c * l.b ^ 2 / l.q + |l.q| / l.q * p.Φ * a.center)

/-- Cost of the level radius (unused on `mix`). -/
def levelCost (N w : ℝ) : Plaque → ℝ
  | two => 2 * w
  | twin _ => N
  | _ => 0

def trailCost (w : ℝ) : Plaque → ℝ
  | two => w
  | _ => 0

end Plaque

def Near (l : Label) (y : K) : Prop := l = 0 ∨ Price 0 (l.pitch - y)

def Meet (l l' : Label) : Prop :=
  ∃ y, Near l y ∧ Near l' y ∧ Near (l + l') y

def retime (l l' : Label) (f : Scalar) : Scalar :=
  fun X => KC.phase ((l'.b - l.b) * X 0 + (l'.ell - l.ell) * X 3) * f X

def moment (f : Scalar) (u : K) : KC :=
  ∫ᶻ x, f (section4 x u)

def Narrow (w : ℝ) (f : Scalar) : Prop :=
  UniformZ w (moment f)

def Off (f : Scalar) : Prop :=
  ∀ X : K4, Price 0 (X 2) → f X = 0

def Small (c : Cellar) (l : Label) : Prop :=
  ExactPrice 0 l.q ∧ c.chamber l.pitch

def Tiny (c : Cellar) (l : Label) : Prop :=
  l = 0 ∨ Small c l

variable [Request] [Design] [Forecast]

/-- Environment: station parameters, chosen angular rate, and chamber
and nesting assumptions. -/
structure Env (s : Stage) (w : ℝ) (c : Cellar) : Prop where
  valid : s.Valid
  pos : 0 < w
  upper : w ≤ s.fy s.b'
  plane : s.toPlane.Valid w
  reach {y} : c.chamber y → Price (-s.pitchR) y
  far {y} : c.chamber y → ¬Price (-s.bandN) y
  gap {y z} : c.chamber y → c.chamber z → Price (-s.bandN) (y-z) → Price 0 (y-z)
  nearby {y z} : c.chamber y → Price 0 (y-z) → c.chamber z
  large {i} : c.family i → Trio.Large s.bandN i
  chamber {i} : c.family i → c.chamber i.y
  nest {i j} : c.family i → c.family j → i ≠ j → Price 0 (i.y - j.y) →
    Trio.Nest s.toPlane s.bandN i j ∨ Trio.Nest s.toPlane s.bandN j i

/-- Atom and repeated atom address criterion, at signed multiplicity. -/
structure Like (s : Stage) (c : Cellar) (l : Label) (i : Stamp) (m : K) : Prop where
  family : c.family i.2
  chamber : c.chamber l.pitch
  charge : ExactPrice (-s.bandN) l.q
  close : Price 0 (l.q - m * i.q)
  pitch : Price s.bandN (l.pitch - i.2.y)

structure Mix (s : Stage) (c : Cellar) (l : Label) (i j : Stamp) : Prop where
  first : c.family i.2
  second : c.family j.2
  chamber : c.chamber l.pitch
  nest : Trio.Nest s.toPlane s.bandN i.2 j.2
  pitch₁ : Price 0 (l.pitch - i.2.y)
  pitch₂ : Price 0 (l.pitch - j.2.y)
  charge : ExactPrice (-s.bandN) l.q
  close : Price 0 (l.q - (i.q + j.q))
  torque : Price 0 ((i.2.y - l.pitch) * i.q + (j.2.y - l.pitch) * j.q)

def Addr (s : Stage) (c : Cellar) (l : Label) : Plaque → Prop
  | .base => Tiny c l
  | .one i => Like s c l i 1
  | .two => Tiny c l
  | .twin i => Like s c l i 2
  | .mix i j => Mix s c l i j

structure Shift (s : Stage) (l l' : Label) : Prop where
  ne : l.q ≠ 0
  charge : l'.q = l.q
  transverse : Price (s.fy 0.09) (l'.b - l.b)
  twist : Price 0 (l'.ell - l.ell)

/-- Support in a belt compactly inside the soft collar. -/
def Sealed (s : Stage) (f : Scalar) : Prop :=
  ∃ r, r < Soft.collar s ∧ ∀ X, f X ≠ 0 → Price (-r) (X 2)

structure Jar (s : Stage) (l : Label) (f : Scalar) : Prop extends Profile l f where
  sealed : Sealed s f

/-- Slice at `(lane, angle)`. -/
def lane (s : Stage) (f : Scalar) (z : K × K) : KC :=
  onSlice f (z.1 * s.ξ z.2, z.2)

/-- Slice relative to the orbit of pitch y, at
`(oscillator coordinate, angle)`. -/
def chamberSlice (s : Stage) (y : K) (f : Scalar) (z : K × K) : KC :=
  onSlice f (s.ρ z.2 * z.1 + y * s.ξ z.2, z.2)

/-- Soft sector of narrow angular width in orbit coordinates. We use
this with `b = 0` or `b = w`. -/
structure Trail (s : Stage) (w b : ℝ) (f : Scalar) : Prop extends Jar s 0 f where
  hol (x t : K) : Hol (lane s f) (disc w x ×ˢ disc w t)
  far {x : K} : ¬Price 0 x → ∀ t, Hol (lane s f) (disc b x ×ˢ disc w t)

open Classical in
/-- The part modeled directly by spectral windows or slow soft fields. -/
def Safety (s : Stage) (w : ℝ) (l : Label) (a : Plaque) (f : Scalar) : Prop :=
  if l = 0 then Trail s w (a.trailCost w) f
  else if a.IsMix then f = 0
  else Profile l f ∧
    s.Sector l a.center (a.key s.toPlane l) (a.levelCost s.bandN w) w f

/-! ## Elementary geometry and soft tools -/

structure EnvLaws (s : Stage) (w : ℝ) (c : Cellar) : Prop where
  tiny_soft : Tiny c 0
  small_hard {l} : Small c l → l.q ≠ 0
  addr_hard {l a} : Addr s c l a → l ≠ 0 → l.q ≠ 0
  addr_chamber {l a} : Addr s c l a → l ≠ 0 → c.chamber l.pitch
  addr_opp {l a} : Addr s c l a → Addr s c (-l) a.opp
  addr_audible {l a} : Addr s c l a → l ≠ 0 → s.Audible l
  addr_shift {l l' a} : Addr s c l a → Shift s l l' → Addr s c l' a
  shift_pitch {l l' a} :
    Addr s c l a → Shift s l l' → Price (s.fy 0.09) (l'.pitch - l.pitch)

  trail_moment {f b} : Trail s w b f → Narrow w f
  trail_chamber {f b y x} (hf : Trail s w b f)
      (hb : 0 ≤ b) (hb' : b ≤ w) (hy : c.chamber y) (hx : Price (b-w) x) (t) :
    Hol (chamberSlice s y f) (disc b x ×ˢ disc w t)
  trail_of_chamber {f b y} (hf : Profile 0 f)
      (hb : 0 ≤ b) (hb' : b ≤ w) (hy : c.chamber y)
      (hol : ∀ x t, Hol (chamberSlice s y f) (disc b x ×ˢ disc w t))
      (supp : ∀ x t, chamberSlice s y f (x, t) ≠ 0 → Price 0 x) :
    Trail s w b f
  safe_zero {l a} : Addr s c l a → Safety s w l a 0
  safe_jar {l a f} : Addr s c l a → Safety s w l a f → Jar s l f
  safe_wide {l a f} : Addr s c l a → l ≠ 0 → Safety s w l a f → Wide s.bandR l f
  safe_add {l a f g} :
    Addr s c l a → Safety s w l a f → Safety s w l a g → Safety s w l a (f + g)

/-! ## Hard products -/

structure SafetyLaws (s : Stage) (w : ℝ) (c : Cellar) : Prop where
  off {l a f} : Addr s c l a → l ≠ 0 → Safety s w l a f → Off f
  shift {l l' a f} : Addr s c l a → Addr s c l' a → Shift s l l' →
    Safety s w l a f → Safety s w l' a (retime l l' f)
  moment {l a f g} : Addr s c l a → l ≠ 0 →
    Safety s w l a f → Safety s w (-l) a.opp g → Narrow w (f * g)
  mul {k l a f g} : Addr s c k .base → Addr s c l a → Addr s c (k+l) a →
    Meet k l → (k ≠ 0 ∨ l ≠ 0) →
    Safety s w k .base f → Safety s w l a g → Safety s w (k+l) a (f * g)
  mul_twin {k l i f g} :
    Addr s c k (.one i) → Addr s c l (.one i) → Addr s c (k+l) (.twin i) → Meet k l →
    Safety s w k (.one i) f → Safety s w l (.one i) g → Safety s w (k+l) (.twin i) (f * g)

/-! ## Sheet generators -/

/-- Sums of elements of the two classes (with coefficients). -/
def blend (A B : Scalar → Prop) (f : Scalar) : Prop :=
  f ∈ Submodule.span KC {g | A g ∨ B g}

structure SheetLaws (s : Stage) (w : ℝ) (c : Cellar)
    (Extra : Label → Plaque → Scalar → Prop)
    (l : Label) (a : Plaque) : Prop where
  jar {f} : Extra l a f → Jar s l f
  wide {f} : l ≠ 0 → Extra l a f → Wide s.bandR l f
  soft {f} : l = 0 → Extra l a f → UniformZ (s.fy 0.2) f
  off {f} : Extra l a f → Off f
  radial {f} : Extra l a f → Extra l a (fun X => X 2 • f X)
  angular {f} : Extra l a f → ∀ {u : K → KC}, UniformZ w u → CircuitPeriodic u →
    Extra l a (fun X => u (X 3) * f X)
  deriv {f} : Extra l a f → ∀ i, Extra l a (Cal.D i f)
  shift {f} : Extra l a f → ∀ {l'}, Addr s c l' a → Shift s l l' →
    Extra l' a (retime l l' f)
  mul {k f g} : Addr s c k .base → Addr s c (k+l) a → Meet k l →
    Safety s w k .base f → Extra l a g → Extra (k+l) a (f * g)
  moment_safe {f g} :
    Extra l a f → Safety s w (-l) a.opp g → Narrow w (f * g)
  moment {f g} :
    Extra l a f → Extra (-l) a.opp g → Narrow w (f * g)
  primitive {f} : l = 0 → Extra l a f →
    ∃ u, Extra l a u ∧ Trail s w w (f - Cal.D 2 u)
  osc_step {σ f p} : (σ = 1 ∨ σ = -1) → l ≠ 0 → Extra l a f → Price p f →
    ∃ u e, Extra l a u ∧ Extra l a e ∧ Price (p + w / 2) e ∧
      Safety s w l a (s.osc l σ u - (f + e))

structure ExtraLaws (s : Stage) (w : ℝ) (c : Cellar)
    (Extra : Label → Plaque → Scalar → Prop) : Prop where
  sheets {l a} : Addr s c l a → a.HasExtra → SheetLaws s w c Extra l a
  two {k l i f g} :
    Addr s c k (.one i) → Addr s c l (.one i.opp) → Addr s c (k+l) .two → Meet k l →
    Safety s w k (.one i) f → Safety s w l (.one i.opp) g →
      blend (Safety s w (k+l) .two) (Extra (k+l) .two) (f * g)
  mix {k l i j f g} :
    Addr s c k (.one i) → Addr s c l (.one j) → Addr s c (k+l) (.mix i j) → Meet k l →
    Safety s w k (.one i) f → Safety s w l (.one j) g →
      blend (Safety s w (k+l) (.mix i j)) (Extra (k+l) (.mix i j)) (f * g)
end

class EnvTheory : Prop where
  laws [Zoom] [Request] [Design] [Forecast] {s w c} :
    Env s w c → EnvLaws s w c

class SafetyTheory : Prop where
  laws [Zoom] [Request] [Design] [Forecast] {s w c} :
    Env s w c → SafetyLaws s w c

class ExtraTheory : Prop where
  laws [Zoom] [Request] [Design] [Forecast] {s w c} :
    Env s w c → ∃ E, ExtraLaws s w c E

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Dairy
