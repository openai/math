module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Pilot.Billet
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SparkPlan

/-!
# Unary palette geometry at a paired campaign
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission

variable {q p : Pole g K} {a : Pilot q p} {b : Spark g}


namespace Pilot

variable (a b)

abbrev xPal := (a.box b).palette mainU
abbrev yPal := (a.box b).twin.palette mainU
abbrev xy := (a.both b).palette mainU

/-- Two eligible unary pallets under one campaign. -/
structure TwoSeats (z : AbsPlan g K) : Prop where
  ok : z.OK
  left : (County.absolute z).district.Pal b.slot (a.xPal b)
  right : (County.absolute z).district.Pal b.twin.slot (a.yPal b)

variable {a b}

lemma x_le : a.xPal b ≤ a.xy b := (a.box b).le_both
lemma y_le : a.yPal b ≤ a.xy b := (a.box b).twin_le_both

lemma TwoSeats.eligible {z : AbsPlan g K} (h : a.TwoSeats b z) :
    (County.absolute z).Eligible mainU (a.both b) :=
  ⟨⟨(a.box b).union_nonempty, fun c hc =>
    (Finset.mem_union.mp hc).elim (h.left.all c) (h.right.all c)⟩, h.ok⟩

lemma two {z : AbsPlan g K} (ok : z.OK) (fits : (a.box b).All z.Fits) :
    a.TwoSeats b z :=
  ⟨ok, fits.abs_pal, Spark.All.abs_pal (b := (a.box b).twin) fits⟩

lemma Valid.twoHost (h : a.Valid b) : a.TwoSeats b a.host := two h.host h.fits
lemma Valid.twoPlain (h : a.Valid b) : a.TwoSeats b a.v.plain := two h.vista.plain h.plain

end Pilot
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
