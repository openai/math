module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Payload
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Divisor

/-!
# Relative cutter theory interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

open Filter
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S : Space}
variable {ι : Type}

/-- Square geometry conclusions. -/
structure Geometry (A : Slots G ι S) (M : Age.Score G) : Prop where
  triAge_has (P : Post G ι) (f) : (P.box A).Has (P.triAge A f)
  triAge_smul (g : Sym) (P : Post G ι) (f) :
    g • P.triAge A f = (g • P).triAge A f
  triAge_compact (P : Post G ι) {f : Age G} (hc : f.Compact) :
    P.triAge A f = P.tri A f.toProfile
  tri_le_triAge (P : Post G ι) {f : Age G} {r : Profile G} (hr : ∀ z, r z ≤ f z) :
    P.tri A r ≤ P.triAge A f
  triAge_swap (P : Post G ι) (f) : P.swap.triAge A f = P.triAge A f.check
  triAge_zero (P : Post G ι) : P.triAge A 0 = (P.box A).lo
  triAge_sup (P : Post G ι) (f g) :
    P.triAge A (f ⊔ g) = P.triAge A f ⊔ P.triAge A g
  triAge_cut (P : Post G ι) (X f) :
    (P.cut X).triAge A f = P.triAge A f ⊔ P.kernel A X
  triAge_lower (P : Post G ι) {f : Age G} (hf : 0 ≤ f) :
    vol P.w - vol (P.w - Surface.moment f) ≤ (P.box A).size (P.triAge A f)
  triAge_upper (P : Post G ι) {f : Age G} (hf : 0 ≤ f) :
    (P.box A).size (P.triAge A f) ≤ vol P.w - vol (P.w - Surface.moment f) + M.Q f
  arrow_triAge {P Q a} (ha : Arrow A P Q a) (f) :
    a.image (P.triAge A f) ≤ Q.triAge A f
  exists_twin {P Q : Post G ι} (hw : P.w = Q.w) :
    ∃ a, Twin A P Q a
  exists_cutter {f} (hf : 0 ≤ f) (hn : M.Null f)
      {P Q : Post G ι} (hw : Q.w = P.w - Surface.moment f) (hq : Q.Pos) :
    ∃ a, Cutter A f P Q a
  cutter_add {f} (hf : 0 ≤ f) (hn : M.Null f)
      {P Q a} (ha : Cutter A f P Q a) {g} (hg : 0 ≤ g) :
    a.rev.image (Q.triAge A g) = P.triAge A (f + g)
  cutter_restrict {f} (hf : 0 ≤ f) (hn : M.Null f)
      {P Q a} (ha : Cutter A f P Q a) {X} (hq : (Q.cut X).Pos) :
    Cutter A f (P.cut X) (Q.cut X) (restrict A Q a X)
  cutter_slot {f} (hf : 0 ≤ f) (hn : M.Null f)
      {P Q a} (ha : Cutter A f P Q a) (i X) :
    a.image (P.slot A i X) = Q.slot A i X
  cutter_divisor {f} (hf : 0 ≤ f) (hn : M.Null f)
      {P Q a} (ha : Cutter A f P Q a) (i) (d : A.Divisor) :
    a.image (P.cyl A i (d (P.get i))) = Q.cyl A i (d (Q.get i))

class GeometryTheory : Prop where
  geometry {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
    {S : Space}
    {ι : Type} [Uncountable ι] {A : Slots G ι S} {M : Age.Score G}
    (h : Payload A M) : Geometry A M

namespace Payload
export GeometryTheory (geometry)
end Payload

end OAI.NumberTheory.Langlands.BlochKato.Square
