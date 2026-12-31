module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Court
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Threshold

/-!
# Opening the gates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable {H : Gov g W L} {q : Fuel} {d e : District g W I}
variable {x y z : Palette g.clock U} {n : ℕ} {A : Face} {i j : H.Pad U}

variable [Serre.Available.{0}] {D : Depot L}

namespace Gov

open _root_.CategoryTheory

abbrev Threshold (H : Gov g W L) (D : Depot L) (U : UFrame I) :=
  D.Threshold (H.years I) (⊤ : TempoBand U) (H.coupon I) g.dimensions

structure Matinee (H : Gov g W L) (D : Depot L) (U : UFrame I)
    (q : Fuel) (d : District g W I) : Prop extends H.Noon U q d where
  welcome {n : ℕ} {x y z : Palette g.clock U} :
    d.Pal n x → d.Pal n y → d.Pal n z → x ≤ y → y ≤ z →
    H.Threshold D U (H.bureau.patch d z.toRamp) x.shape y.shape z.shape

lemma Matinee.pair (h : H.Matinee D U q d)
    (hx : d.Pal n x) (hy : d.Pal n y) (le : x ≤ y) :
    H.Threshold D U (H.bureau.patch d y.toRamp) x.shape y.shape y.shape :=
  h.welcome hx hy hy le le_rfl

lemma Matinee.proud (h : H.Matinee D U q d) (p : D.Plus) (n) :
    D.Proud (H.years I) (⊤ : TempoBand U) (H.coupon I) g.dimensions
      (H.bureau.farm U d n) id where
  toEraBy := (h.era n).byBand ⊤
  sub _ := by rfl
  ne hx := (District.Pal.eligible (i := n) hx).nonempty
  mono _ _ le := Ramp.LE.sub le
  slots hx hy _ := hx.slots.trans hy.slots.symm
  plus := Or.inl p
  admit hz hx hy le := ((h.welcome (n := n) hx.pal hy.pal hz.pal le hy.le).licenses
    (((h.era n).byBand ⊤).under hz.toLayout) hy.covers hz.works).admits

end Gov

end OAI.NumberTheory.Langlands.ArithmeticShtukas
