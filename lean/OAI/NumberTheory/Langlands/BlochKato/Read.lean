module

public import OAI.NumberTheory.Langlands.BlochKato.Radar
public import OAI.NumberTheory.Langlands.BlochKato.Surface.Foot
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Regular
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Ordinary
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Sun

/-!
# Transverse readings

Shorthand for the scopes used with a radar, and some readings in their
rooms. All scopes use the free reference.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

namespace Gauge

/-- Scope of a gauge: free-reference and global. -/
def scope (g : Gauge F) : Scope F.Generic F.Model :=
  F.totalScope g.unit F.free g.ht

/-- Reading an indicator against a model. -/
def J (g : Gauge F) (x : F.Generic) (M : F.Model) : ℝ :=
  g.scope.J (.ind x) (g.scope.pt M)

end Gauge

namespace Radar

variable (R : Radar F)

/-- Ray scope: bounded tracks, regular specializations. -/
def ray (p : Nat.Primes) (s : ℝ) (z : PhasePair G p) :
    Scope F.Generic (ℝ → F) where
  base := F.rail p s
  slide := roll
  strip a b := F.rider (F.rail p s a) (F.rail p s b)
  Good := F.Regular
  Sees := F.Track p s
  height := R.rayHt p s z

/-- Pull of ordinary readings to a ray. Used with boxed models. -/
def pull (p : Nat.Primes) (s : ℝ) (z : PhasePair G p) (x : F.Generic) (M : F.Model) : ℝ :=
  B.rayPull z s (fun w => (R.axis false p w).J x M)
    (fun w => (R.axis true p w).J x M) (fun y => (R.rel y).J x M)

/-- Exceptional degree with ray target. -/
def shade (p : Nat.Primes) (s : ℝ) (z : PhasePair G p) (x : F.Generic)
    (q : (R.ray p s z).Room) : ℝ :=
  R.dark p s x z + (R.ray p s z).J (.ind x) q

/-- Anchored point in the ray room. Used for tame models containing free. -/
def moor (p : Nat.Primes) (s : ℝ) (z : PhasePair G p) (M : F.Model) :
    (R.ray p s z).Room :=
  (R.ray p s z).pt (R.anchor p s M)

/-- Exceptional degree anchored at a model. -/
def depth (p : Nat.Primes) (s : ℝ) (z : PhasePair G p) (x : F.Generic) (M : F.Model) : ℝ :=
  R.shade p s z x (R.moor p s z M) - R.pull p s z x M

end Radar
end OAI.NumberTheory.Langlands.BlochKato
