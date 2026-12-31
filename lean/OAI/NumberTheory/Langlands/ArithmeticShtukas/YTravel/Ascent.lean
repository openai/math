module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Burning.Walk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Crosswind

/-!
# Y-slot payroll gaps, two readings

At the wider palette we have a larger campaign with an exercised payroll;
want its root gap computed at a smaller, short palette. Use a torch on both
faces, backed at the large campaign for all eras. No control required at
intervening faces.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
open LatticeModifications Pair Supply Oriel PIT Emission XP _root_.CategoryTheory DG Filter
open scoped Ac


variable [Serre.Available.{0}]
    {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {L : Ac.{0}} [Tensor L] {R : RGov g K L}
    {Ξ : Galaxy g K}

abbrev glint (c : Seal.Mode) (t : Narrow (R.years MainIdx)) (F : Face) (i : R.Pad mainU) :=
  rootGap mainU (R.coupon _) g.dimensions c t F i.data

abbrev Warm (v : Vista g K) (t : Narrow (R.years MainIdx))
    (x z : Palette g.clock mainU) :=
  Burning mainU (R.coupon _) g.dimensions (R.plainPatch v z) t x.shape z.shape

variable [Theme.GrowLaw] [WhAPI] [BureauAPI] [TileAPI] [RootAPI]
    {c : Seal.Mode} {v : Vista g K} {f : Fuel} {n : ℕ}
    {o : Payroll (bareDepot L c) R Ξ}
    {x w z : Palette g.clock mainU} {i j l : R.Pad mainU}
    {t : Narrow (R.years MainIdx)} {y : ℚ}

lemma two_readings (h : R.Crosswind (bareDepot L c) f v) (hc : c.up) (fair : o.Fair)
    (hx : R.PaidAt v n x i) (hw : R.Exercise v n w z j l) (le : x ≤ w)
    (ax : Warm v t x z) (aw : Warm v t w z) (y0 : 0 ≤ y)
    (m d hd u) :
    glint c t w.shape j y (o.wide v m w z j l d hd u) =
      glint c t x.shape i y (o.pay v m x i d hd u) := by
  have st := h.stairs hx.pal hw.paid.pal hw.eligible le hw.le
  have ex : R.Exercise v n x x i i :=
    ⟨hx,le_rfl,hx.pal.eligible,hx.apt,hx.tempo⟩
  have lt := le.trans hw.le
  have ei := (ex.extend h.breeze hw.eligible lt).apt
  have ej : (R.plainPatch v z).Fits (⊤ : TempoBand mainU) x.shape z.shape j := fits_narrow st.le hw.apt
  have walk := ax.walk st.small h.basic hc y0 ei ej (hx.tempo.trans hw.tempo.symm).le
  have enter := carries_enter hc y0 (st.gate_fits hw.apt)
    (ax.station st.small ej) (aw.station st.large hw.apt)
  have carries : Carries (glint c t x.shape i y) (glint c t w.shape j y)
      (R.ascent (bareDepot L c) v x w z i j) :=
    walk.comp enter
  rw [← carries (Payroll.wide_charge fair hw m d hd u), h.climb_wage fair ex hw le lt]
  congr 1
  change (R.line _ v x x i i).pull _ = _
  unfold Gov.line
  rw [((ex.ground h.breeze).tracks h.basic).id ex.apt]
  exact (fair.charge hx m d hd u).pull_id

end OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
