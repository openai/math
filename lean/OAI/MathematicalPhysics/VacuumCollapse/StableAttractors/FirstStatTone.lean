module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Matrix
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic

/-!
# Tone: deterministic and white estimates for packets (V D1–5)

Fields carry parameters P and finite labels A,B.
In white modes, think of Gaussian noise inputs A, outputs B.
A positive orientation has space as an additional output, negative as an input.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Torus

/-- Continuous and periodic. -/
def CPer {d : ℕ} {E : Type*} [TopologicalSpace E] (f : X d → E) : Prop :=
  Continuous f ∧ Per f

/-- Torus L² norm. -/
def mass {d : ℕ} {E : Type*} [Norm E] (f : X d → E) : ℝ :=
  Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ d)

end Torus

namespace First.Stat
open Torus

/-- Estimate modes: sup, slice L², slab (spacetime) L², and white ±. -/
inductive Mode
  | sup | slice | slab | pos | neg
deriving DecidableEq

/-- For multiplication followed by spatial Fourier projection.
Allowed modes (two inputs then result); fee at input upper frequencies
`p,q`, output spatial projection to a set charged at frequency `r`
(i.e. cardinality exponent ≤ `3r`). Contraction (of a label)
goes from second field to first. -/
inductive Vertex (p q r : ℝ) : Mode → Mode → Mode → ℝ → Prop
  | slice : Vertex p q r .sup .slice .slice 0
  | slab : Vertex p q r .sup .slab .slab 0
  | ppp : Vertex p q r .pos .pos .pos (1.5 * min p q)
  | nnn : Vertex p q r .neg .neg .neg (1.5 * min p q)
  | npp : Vertex p q r .neg .pos .pos (1.5 * min p r)
  | npn : Vertex p q r .neg .pos .neg (1.5 * min q r)

/-- Unprojected vertex: same convention as `Vertex`, with `r` as large
as necessary for the output band; also allows sup × sup. -/
inductive RawV (p q : ℝ) : Mode → Mode → Mode → ℝ → Prop
  | sup : RawV p q .sup .sup .sup 0
  | slice : RawV p q .sup .slice .slice 0
  | slab : RawV p q .sup .slab .slab 0
  | ppp : RawV p q .pos .pos .pos (1.5 * min p q)
  | nnn : RawV p q .neg .neg .neg (1.5 * min p q)
  | npp : RawV p q .neg .pos .pos (1.5 * p)
  | npn : RawV p q .neg .pos .neg (1.5 * q)

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An L²-bounded extraction with finite target. -/
structure Sample {J : Type} [Fintype J] (s : (X d → E) → J → ℂ) : Prop where
  add {f g} : CPer f → CPer g → s (f + g) = s f + s g
  smul {f} (c : ℝ) : CPer f → s (c • f) = c • s f
  bound {f} : CPer f → rss (s f) ≤ mass f

/-- An operator on continuous periodic fields, for a tone mode. -/
structure ToneMap (m : Mode) (c : ℝ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (X d → E) → X d → F) : Prop where
  nonneg : 0 ≤ c
  cper {f} : CPer f → CPer (L f)
  add {f g} : CPer f → CPer g → L (f + g) = L f + L g
  smul {f} (a : ℝ) : CPer f → L (a • f) = a • L f
  mass {f} : m ≠ .sup → CPer f → mass (L f) ≤ c * mass f
  sup {f r} : m = .sup → CPer f → (∀ x, ‖f x‖ ≤ r) → ∀ x, ‖L f x‖ ≤ c * r

variable {P A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]

/-- Spatial estimate, including continuity/periodicity. Slice/slab both mean L².
Use with nonempty parameter sets P. -/
structure ToneS (N : Scale) (m : Mode) (e : ℝ) (f : ℋ (P → A → B → X d → E)) : Prop where
  cper : Ev (∀ p a b, CPer (f p a b))
  sup : m = .sup → ∀ (p : ℋ P) (x : ℋ (X d)),
    N.Bd e (rss fun i : A × B => f p i.1 i.2 x)
  mass : m = .slice ∨ m = .slab → ∀ p : ℋ P,
    N.Bd e (rss fun i : A × B => mass (f p i.1 i.2))
  pos : m = .pos → ∀ {J : ℋ Type} [∀ [Cur], Fintype J], Few N J →
    ∀ s : ℋ ((X d → E) → J → ℂ), Ev (Sample s) →
    White N e (fun p a (i : B × J) => s (f p a i.1) i.2)
  neg : m = .neg → ∀ {J : ℋ Type} [∀ [Cur], Fintype J], Few N J →
    ∀ s : ℋ ((X d → E) → J → ℂ), Ev (Sample s) →
    White N e (fun p (i : A × J) b => s (f p i.1 b) i.2)

/-- Spacetime torus estimate, including continuity/periodicity. -/
structure ToneT (N : Scale) (m : Mode) (e : ℝ) (f : ℋ (P → A → B → X 4 → E)) : Prop where
  cper : Ev (∀ p a b, CPer (f p a b))
  slice : m ≠ .slab → ∀ t : ℋ ℝ, ToneS N m e (fun p a b y => f p a b (X.cons t y))
  slab : m = .slab → ToneS N m e f

end First.Stat

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
