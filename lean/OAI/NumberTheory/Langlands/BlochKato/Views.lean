module

public import OAI.NumberTheory.Langlands.BlochKato.Kit
public import OAI.NumberTheory.Langlands.BlochKato.Read
public import OAI.NumberTheory.Langlands.BlochKato.OpticsDefs

/-!
# Stage observations in the P9 workshop

Ordinary and exceptional solar distances and thermal readings on
register states. Definitions totalized. Bad axis slots (not used for
actual observations) just read the original distances; thus the same
optics laws apply there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section ArithmeticIntersections.Packet Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]

namespace Cart

variable (C : Cart F) {Ω W : Type} [Lattice W]

/-- Distances between solar images, read on placement. -/
def shade (R : Scope F.Generic W) : Shade C.X where
  D {A} x y := Classical.epsilon fun d => ∀ p : Place A,
    dist (R.sun (C.draw p x)) (R.sun (C.draw p y)) = d

/-- Register eye induced by a family of scopes. -/
def eye (R : Ω → Scope F.Generic W) : Eye C.X Ω :=
  Eye.ofShade (C.shade ∘ R)

/-- Formulas realizing eye readings in rooms. -/
structure Sees (e : Eye C.X Ω) (R : Ω → Scope F.Generic W) : Prop where
  dist {A : Lab finiteKit} (p : Place A) (x y z) :
    dist ((R z).sun (C.draw p x)) ((R z).sun (C.draw p y)) = (e.shade z).D x y
  j {A : Lab finiteKit} (p : Place A) (x y z) :
    (R z).J (C.draw p x) ((R z).sun (C.draw p y)) = (e.shade z).j x y
  δ {A : Lab finiteKit} (p : Place A) (x y a z) :
    Dist.dist ((R z).sun (dilate a (C.draw p x))) ((R z).sun (dilate a (C.draw p y))) =
      e.δ x y a z
  J {A : Lab finiteKit} (p : Place A) (x) (t : Tone A) (z) :
    (R z).J (C.draw p x) ((R z).sun (C.draw p (t.state C.X))) = e.J x t z

end Cart

namespace Kit

open scoped Classical
open TimeGroup

variable (K : Kit F)

/-- Relative-phase eye. -/
def rel : Eye K.X (TimeGroup G) := K.eye (fun z => (K.radar.rel z).scope)

/-- Axis-phase eye. -/
def axis (i : Bool) (p : Nat.Primes) : Eye K.X (Phase G p) :=
  if p ∈ B.good then K.eye (fun z => (K.radar.axis i p z).scope)
  else Eye.ofShade (fun _ => ⟨dist⟩)

/-- Exceptional-ray eye. -/
def ray (p : Nat.Primes) (s : ℝ) : Eye K.X (PhasePair G p) :=
  K.eye (K.radar.ray p s)

/-- Laws and scope formulas for stage observations. -/
structure Eyes : Prop where
  rel : K.rel.Law (kappa G)
  axis (i p) : (K.axis i p).Law (phaseMeasure G p)
  ray {p} (hp : p ∈ B.good) {s} (hs : 0 < s) : (K.ray p s).Law (legMeasure G p)
  prism_rel : K.rel.Prismatic
  prism_axis (i p) : (K.axis i p).Prismatic
  sees_rel : K.Sees K.rel (fun z => (K.radar.rel z).scope)
  sees_axis (i) {p} (hp : p ∈ B.good) :
    K.Sees (K.axis i p) (fun z => (K.radar.axis i p z).scope)
  sees_ray {p} (hp : p ∈ B.good) {s} (hs : 0 < s) : K.Sees (K.ray p s) (K.radar.ray p s)

end Kit

end OAI.NumberTheory.Langlands.BlochKato
