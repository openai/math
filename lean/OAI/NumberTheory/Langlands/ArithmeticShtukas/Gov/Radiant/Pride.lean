module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Radiant.Radiance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Day
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Proud
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet

/-!
# Era pride
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology Supply Emission

variable {F : Type} [Field F] [NumberField F]
variable {L : Ac.{0}} [Tensor L]
variable {g : Config F}
variable [Serre.Available.{0}]

namespace Gov.Radiant

variable {D : Depot L}
variable {I W : Type} {H : Gov g W L} {d : District g W I}
variable {U : UFrame I} {q : Fuel}

variable (rad : H.Radiant D U d)
include rad

/-- Even over a many-slot deck, nominality brings admission at the unary
visible palette for any smaller visible palette. -/
lemma admits (l : D.BasicLaw) (n : H.Noon U q d) {x} {e : Deck U} {m} {i} {p b : Palette g.clock U}
    (hx : d.Eligible U x) (he : e.Under x.shape) (hok : (H.bureau.patch d x).OK e m)
    (hp : d.Pal i p) (le : Ramp.LE U.f p.toRamp x) (hc : e.Covers p.shape)
    (hb : d.Pal i b) (sub : b ≤ p) :
    (D.Venue U (H.years I) p.shape m).P.Admits (orth b.shape) (b.shape.route p.shape) := by
  obtain ⟨_,pa⟩ := rad.hasPaint hp.eligible
  exact (rad.nominal hx he hok hp le hc pa).admits_of_spans
    (l.base.bench ((n.dawn hx).age he hok hp.eligible.nonempty hc).grown)
    (Face.safe_route ..)
    ((pa.mono sub).spans hb.stars (Ramp.LE.sub sub))

lemma proud (l : D.BasicLaw) (plus : D.Plus) (n : H.Noon U q d)
    (i : ℕ) (β : TempoBand U) :
    D.Proud (H.years I) β (H.coupon I) g.dimensions (H.bureau.farm U d i) id where
  toEraBy := (n.era i).byBand β
  sub _ := le_rfl
  ne hp := (District.Pal.eligible (i := i) hp).nonempty
  mono _ _ le := Ramp.LE.sub le
  slots {z w} hz hw _ :=
    (show d.Pal i z from hz).slots.trans (show d.Pal i w from hw).slots.symm
  plus := .inl plus
  admit t u v le :=
    rad.admits l n (District.Pal.eligible (i := i) t.pal)
      (((n.era i).byBand β).under t.toLayout).toUnder
      t.works (i := i) v.pal v.le v.covers u.pal le

end Gov.Radiant

end OAI.NumberTheory.Langlands.ArithmeticShtukas
