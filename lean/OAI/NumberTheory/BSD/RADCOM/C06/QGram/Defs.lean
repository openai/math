module

public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Edge
public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Shell
public import OAI.NumberTheory.BSD.RADCOM.ST.QScalar

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Eul
open scoped Quaternion

/-- Polynomial system with extension by quaternionic tests. -/
abbrev PSys := Finset Edge → Poly (HMat ℕ)

/-- Tensorial with respect to a test system `J`, with base support `s`.
All extensions here are indexed by fresh batches of edges. -/
structure Tensorial (J : PSys) (s : Finset ℕ) (P : PSys) : Prop where
  shell {S} (h : Fresh s S) : (P S).Shell (s ∪ footprint S)
  split {S T} {W U : HMat ℕ} :
    Fresh s S → Fresh (s ∪ footprint S) T →
    W.On (s ∪ footprint S) → U.On (footprint T) →
    P (S ∪ T) (W+U) = P S W * J T U

/-- Numerics of a quaternionic test system, not yet assuming tensoriality. -/
structure Moments (J : PSys) : Prop where
  diag (e : Edge) (r t : ℝ) :
    J {e} (r • HMat.diagId {e.a} + t • HMat.diagId {e.b}) = r+t
  one {e E : Edge} :
    e.Reads E → color E.b = color E.a →
    (br E.b E.a • J {e}) 0 = -2 * E.q.re
  two {e f E F : Edge} :
    Disjoint e.supp f.supp →
    e.Reads E → f.Reads F →
    color E.b = color F.a → color F.b = color E.a →
    ((br E.b F.a * br F.b E.a) • J {e,f}) 0 = -2 * (F.q * E.q).re
  three {e f g E F G : Edge} :
    Disjoint e.supp f.supp → Disjoint e.supp g.supp → Disjoint f.supp g.supp →
    e.Reads E → f.Reads F → g.Reads G →
    color E.b = color F.a → color F.b = color G.a → color G.b = color E.a →
    ((br E.b F.a * br F.b G.a * br G.b E.a) • J {e,f,g}) 0 =
      -2 * (G.q * F.q * E.q).re

/-- Quaternionic test system. -/
structure Test (J : PSys) : Prop extends Tensorial J ∅ J, Moments J where
  emp : J ∅ = 1

/-- Positivity on extension at width W supported on old markers. -/
structure PositiveAt (s : Finset ℕ) (P : PSys) (W : HMat ℕ) : Prop where
  «on» : W.On s
  sunny {S} (h : Fresh s S) : (P S).Sunny W

namespace GramAux

/-- Arbitrary probe edge of specified colors and basis label. -/
def edge (s : Finset ℕ) (c d : Color) (k : Fin 4) : Edge :=
  (exists_edge s c d (qb.orthonormal.1 k)).choose

/-- Gram before symmetrization. -/
def raw (s : Finset ℕ) (P : PSys) (W : HMat ℕ) : QMat ℕ ℕ :=
  ∑ i ∈ s, ∑ j ∈ s, QMat.single i j
    ((-(1/2 : ℝ)) • ∑ k : Fin 4,
      let e := edge s (color i) (color j) k
      ((br i e.a * br j e.b) • P {e}) W • star (qb k))

end GramAux

/-- Quaternionic Gram of a polynomial system on base support s,
at width W. Use at W supported on s. -/
def gram (s : Finset ℕ) (P : PSys) (W : HMat ℕ) : HMat ℕ :=
  (GramAux.raw s P W).herm

end OAI.NumberTheory.BSD.RADCOM.Eul
