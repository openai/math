module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Propel
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Crossing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Radiant.Pride

/-!
# Unary crossings in a common basin
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

open LatticeModifications Pair Illum Emission Supply DG Aero _root_.CategoryTheory PIT

variable [Serre.Available.{0}] [Db.Law]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {A : Air g K} {e : A.Spool} {M : Type} {w : Coord g}
    {Y X : Galaxy g K} {q p : Pole g K}
    {b : Spark g} {a : Pilot q p} {s : Droit}

set_option backward.isDefEq.lazyProjDelta false


variable {r r' : Rig A.gov} {G H : Face}

/-- Unary crossing context. -/
structure Lift (A : Air g K) (r r' : Rig A.gov) (G H : Face) : Prop where
  sub : G ⊆ H
  slots : G.slots = H.slots
  old : A.gov.Age mainU r.d G r.m
  new : A.gov.Age mainU r'.d H r'.m
  aug : Theme.Records.Augment mainU G r.m H r'.m 1
  admits : ((A.f.years MainIdx).stage mainU).Admits A.mode G H r'.m

namespace Lift

@[instance_reducible]
def crossing (h : A.Lift r r' G H) : Crossing A.f mainU where
  F := G
  m := r.m
  G := H
  n := r'.m
  p := A.gov.coupon _
  s := g.dimensions
  c := A.mode
  d := r.d
  d' := r'.d
  old := h.old
  new := h.new
  aug := h.aug
  admits := h.admits

lemma opens [CoreLaw] (h : A.Lift r r' G H) (l : A.f.W.Inert)
    (X₁ : Port A r.m G) (X₂ : Port A r'.m H) (pin : Col) (c : ℚ) :
    X₁.Opens (aperture G pin c) ∧ X₂.Opens (aperture G pin c) := by
  constructor
  · intro z a
    obtain ⟨_,i,_⟩ := ((CoreLaw.day l h.old A.mode).movie X₁.star).wide
      (a := (A.baseObj r.m G).all) (w := z) (c := 0) ⟨a.1,trivial⟩
    exact ⟨_,i⟩
  · intro z a
    have b : H.White z := ⟨a.1.supports.mono h.sub,a.1.nonneg,h.slots ▸ a.1.positive⟩
    obtain ⟨_,i,_⟩ := ((CoreLaw.day l h.new A.mode).movie X₂.star).wide
      (a := (A.baseObj r'.m H).all) (w := z) (c := 0) ⟨b,trivial⟩
    exact ⟨_,i⟩

end Lift

omit [Db.Law]

variable {z w' : Coord g} {f : Fuel}
    (h : A.gov.Crosswind A.D f a.v)
    (hw : lot b a w) (hw' : lot b a w') (hz : lot b a z)
    (le : w ≤ w') (top : w' ≤ z)
    (left : Cruise a.v z w r) (right : Cruise a.v z w' r') (step : Raise r r')

include h hz top left right step

open Gov in
private lemma lift {x x' : Swatch g} {slot}
    (l : (day a.v).Pal slot (x.palette mainU))
    (l' : (day a.v).Pal slot (x'.palette mainU))
    (m : x ≤ w.xy) (m' : x' ≤ w'.xy) (sub : x ≤ x') :
    A.Lift r r' x.shape x'.shape := by
  have s := l.slots.trans l'.slots.symm
  have j := h.rad.admits h.basic h.noon hz.joint right.under right.ok l'
      (Swatch.mono (m'.trans (Coord.xy_mono top)) _)
      (right.covers m'.1) l (Swatch.mono sub _)
  exact ⟨sub.1,s,left.age h hz l.eligible.nonempty m.1,
    right.age h hz l'.eligible.nonempty m'.1, left.augment h hz right step sub.1 s,j⟩

include hw hw' le

lemma lifts :
    A.Lift r r' w.lhs w'.lhs ∧ A.Lift r r' w.rhs w'.rhs :=
  ⟨lift h hz top left right step hw.front hw'.front w.left w'.left le.1,
   lift h hz top left right step hw.back hw'.back w.right w'.right le.2⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air
