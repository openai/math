module

import OAI.NumberTheory.Langlands.PriceCuts
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sail
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Swatch.Beam.Chroma
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Radiant.Radiance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Court
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Radiant.Doors
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ThresholdIso
import OAI.NumberTheory.Langlands.BenchFare

/-!
# Repricing sleeve payments at a beam

Use a salary budget at the test spark to price the receipt
at the wider chamber in the same slot. We are changing from a
strict price to a strict price with the same nominal length,
while also moving this charge across various payroll exercises.
We also need the slot-climb operation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory LatticeModifications Supply Emission

open DG in
private lemma push_rate {ι κ : Type} {L : Lab ι} {M : Lab κ}
    {A : L.Venue} {B : M.Venue} {F : A.C ⟶ B.C} [IsIso F] {z w q k}
    (h : A.Funds z k (F.pull q)) (qc : IsCharge (C := B.C.triCat) q)
    (p : A.P.Quotes B.P F.h.obj z w 1) :
    B.Funds w k q := by
  intro X
  let Y := (inv F).obj X
  let e := DMap.objComp (inv F) F X
  have ee : Nonempty (X ≅ F.h.obj Y) := by
    refine ⟨?_ ≪≫ e⟩
    rw [IsIso.inv_hom_id]
    exact (DMap.objId ..).symm
  rw [qc.iso ee.some, B.P.fare_iso w ee.some,p.mass, one_mul]
  exact h Y

variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {L : Ac.{0}} [Tensor L] {R : RGov g K L}
    [Serre.Available.{0}] {D : Depot L} {Ξ : Galaxy g K}

namespace Gov

abbrev day (v : Vista g K) := ((County.absolute v.plain).district (I := MainIdx))

structure Crosswind (R : RGov g K L) (D : Depot L) (q : Fuel) (v : Vista g K) : Prop where
  time : mainTempo.Valid
  vista : v.OK
  basic : D.BasicLaw
  plus : D.Plus
  noon : R.Noon mainU q (day v)
  rad : R.Radiant D mainU (day v)

namespace Crosswind

variable {q : Fuel} {v : Vista g K} {slot : ℕ}
    (h : R.Crosswind D q v)
include h

lemma breeze : R.Breezy v where
  wind := fun {_ _} hz hv le {_} ne sub => h.noon.stretch hz hv le ne sub

lemma stairs {x y z : Palette g.clock mainU}
    (xx : (day v).Pal slot x) (yy : (day v).Pal slot y)
    (zz : (day v).Eligible mainU z.toRamp)
    (le : x ≤ y) (lt : y ≤ z) :
    R.stairsOpen D v x y z :=
  h.rad.threshold h.basic h.noon xx yy zz le lt

lemma nominal {x : Swatch g} {z : Palette g.clock mainU}
    (xx : (day v).Pal slot (x.palette mainU)) (zz : (day v).Eligible mainU z.toRamp)
    (le : x.palette mainU ≤ z) {i : R.Pad mainU}
    (a : (R.plainPatch v z).Apt x.shape z.shape i) :
    (R.hub D x.shape i).P.Nominal x.polar := by
  refine Swatch.Beam.nominal_shifted (x := x) (-v.r) ?_
  have plane := h.noon.ground zz xx.eligible.nonempty le.1
  exact h.rad.nominal (col := fun j => g.clock.shift (-v.r) (x.color j)) zz
    (plane.over a).toUnder a.works xx le
    (fun _ b => a.pal.1.trans (a.active.covers _ b))
    (fun _ _ => tendsto_const_nhds)

variable [Theme.GrowLaw]

lemma wages (x : Palette g.clock mainU) (xx : (day v).Pal slot x) :
    ∃ i, R.PaidAt v slot x i := by
  have full := h.noon.full xx.eligible
  obtain ⟨_,a⟩ := full.era.valid.has_stop
    (b := x.shape) (t := mainTempo) ⟨le_rfl, le_rfl⟩ h.time 0
  exact ⟨_,⟨xx,a⟩,h.vista.plain,rfl⟩

lemma exercise {x z : Palette g.clock mainU}
    (xx : (day v).Pal slot x) (zz : (day v).Eligible mainU z.toRamp)
    (le : x ≤ z) {i} (a : (R.plainPatch v z).Apt x.shape z.shape i)
    (t : i.tempo = mainTempo) :
    ∃ j, R.Exercise v slot x z i j :=
  let ⟨_,m⟩ := h.wages x xx
  ⟨_,m,le,zz,a,t⟩

lemma climb {x y z st : Palette g.clock mainU} {i j k l}
    (m : R.Exercise v slot x z i j) (n : R.Exercise v slot y st k l)
    (le : x ≤ y) (lt : z ≤ st) :
    IsIso (R.ascent D v x y st i k) :=
  (h.stairs m.paid.pal n.paid.pal n.eligible le n.le).entry_iso
    h.basic h.plus (m.extend h.breeze n.eligible lt).apt n.apt
    (m.tempo.trans n.tempo.symm)

lemma climb_wage {o : Payroll D R Ξ} (fair : o.Fair) {x y z st : Palette g.clock mainU} {i j k l}
    (m : R.Exercise v slot x z i j) (n : R.Exercise v slot y st k l)
    (le : x ≤ y) (lt : z ≤ st) (c d hd Y) :
    (R.ascent D v x y st i k).pull (o.wide v c y st k l d hd Y) =
      o.wide v c x z i j d hd Y :=
  (Payroll.wide_climb h.breeze h.basic fair m n lt le
    (h.stairs m.paid.pal n.paid.pal n.eligible le n.le) c d hd Y).symm

open Swatch.Beam

/-- Honor a budget stated at u (width n). -/
lemma cross {o : Payroll D R Ξ} (fair : o.Fair)
    {x : Swatch g} {u : Spark g} {z i j}
    (e : R.Exercise v slot (x.palette mainU) z i j)
    (le : u.swatch ≤ x)
    (up : (day v).Pal slot (u.swatch.palette mainU)) {c d hd Y}
    (r : Swatch.Beam u x) {a n} (pos : 0 < a) (np : 0 < n) {K}
    (funds : ∀ k, R.PaidAt v slot (u.swatch.palette mainU) k →
      (R.hub D u.face k).Funds ((unit u).rate a n) K
        (o.pay v c (u.swatch.palette mainU) k d hd Y)) :
    (R.hub D x.shape i).Funds (r.rate a n) K
      (o.wide v c (x.palette mainU) z i j d hd Y) := by
  obtain ⟨k,hk⟩ := h.wages _ up
  have l := Swatch.mono le mainU
  have m := h.rad.matinee h.basic h.noon
  have t := hk.tempo.trans e.paid.tempo.symm
  have f := funds k hk
  rw [← fair.inc hk e.paid l c d hd Y] at f
  have : IsIso (R.absInc D v.plain (u.swatch.palette mainU) (x.palette mainU) k j) :=
    m.inc_iso h.basic h.plus hk.toAt e.paid.toAt l t
  have raw := push_rate f (fair.charge e.paid c d hd Y)
    ((m.inc_passport h.basic hk.toAt e.paid.toAt l t.le).open_quotes ((unit u).ready pos np))
  refine Payroll.funds_wide h.breeze h.basic o e (Lab.tube_subset_ctube _ (r.ready pos np)) ?_
  have nominal := h.nominal (x := x) e.paid.pal e.outer le_rfl e.paid.apt
  have bench := h.basic.base.bench ((h.noon.full e.outer).grown e.paid.apt)
  intro Z
  rw [← r.fare le bench nominal pos np]
  exact raw Z

end Crosswind
end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
