module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Up

/-!
# Horizontal days: deployment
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

variable {q : Fuel}

namespace Gov

variable {H : Gov g W L} {d : District g W I}

abbrev Dawn (H : Gov g W L) (U : UFrame I) :=
  (H.years I).Dawn U (H.coupon I) g.dimensions

lemma Noon.dawn (h : H.Noon U q d) {x} (hx : d.Eligible U x) :
    H.Dawn U (H.bureau.patch d x) x.shape where
  nonempty := hx.nonempty
  flux := (h.scale x).flux x.shape
  can := h.settled.can hx
  age hu _ ho _ he hc := h.mature hx hu ho hc he

lemma Noon.era (h : H.Noon U q d) (i) :
    (H.years I).Era U (H.coupon I) g.dimensions (H.bureau.farm U d i) where
  dawn hx := h.dawn (District.Pal.eligible (i := i) hx)
  shape_mono := (h.settled.ready i).shape_mono
  up hx hy le _ hu _ := (h.settled.ext
    (District.Pal.eligible (i := i) hx) (District.Pal.eligible (i := i) hy) le hu).mp
  joined := (h.settled.ready i).joined

end Gov

variable {R : RGov g K L} {G : GGov g L}
variable {c : County g K I} {s : Stage g.d.N}

lemma RUp.scale (h : RUp R q) (U : UFrame I) (c : County g K I) (x) :
    (R.rPatch c x).Fueled U q (settlementSchedule c.r x) :=
  Eventually.of_forall fun i => h.exact (c.acre i) x.shape (x.colors i)

lemma GUp.scale (h : GUp G q s) (U : UFrame I) (x) :
    (G.gPatch x).Fueled U q (settlementSchedule 0 x) :=
  Eventually.of_forall fun i => h.exact () x.shape (x.colors i)

lemma RUp.noon (h : RUp R q) (hc : c.OK U) : R.Noon U q c.district where
  settled := h.charter.settled U c hc
  mature := h.mature U c hc
  scale := h.scale U c

lemma GUp.noon (h : GUp G q s) (U : UFrame I) : G.Noon U q (g.district s I) where
  settled := h.charter.settled U
  mature := h.mature U
  scale := h.scale U

lemma RUp.dawn (h : RUp R q) {x} (hx : c.Eligible U x) :
    R.Dawn U (R.rPatch c x) x.shape :=
  (h.noon hx.ok).dawn hx.toVariegated

lemma GUp.dawn (h : GUp G q s) {x} (hx : g.Variegated s U x) :
    G.Dawn U (G.gPatch x) x.shape :=
  (h.noon U).dawn hx

end OAI.NumberTheory.Langlands.ArithmeticShtukas
