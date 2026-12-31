module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Ascent
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Loyal

/-!
# Short trip gives the requested Exchange input

Loyalty on the big appointment follows from a glint quotation on
the small one.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
open LatticeModifications Pair Supply Oriel PIT Emission XP _root_.CategoryTheory DG Filter
open scoped Ac
open Exchange.Glacier

variable [Serre.Available.{0}]
    {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {L : Ac.{0}} [Tensor L] {R : RGov g K L}
    {Ξ : Galaxy g K}

variable [Theme.GrowLaw] [WhAPI] [BureauAPI] [TileAPI] [RootAPI]
    {c : Seal.Mode} {v : Vista g K} {f : Fuel} {n : ℕ}
    {o : Payroll (bareDepot L c) R Ξ}
    {x w z : Palette g.clock mainU} {i j l : R.Pad mainU}
    {t : Narrow (R.years MainIdx)} {a : ℚ} {k : ℕ}

lemma value (h : R.Crosswind (bareDepot L c) f v) (hc : c.up) (fair : o.Fair)
    (hx : R.PaidAt v n x i) (hw : R.Exercise v n w z j l) (le : x ≤ w)
    (ax : Warm v t x z) (aw : Warm v t w z)
    (hb : t.Backed mainU w.shape a j.data (R.coupon _) g.dimensions)
    {m d hd u} {e : ℂ}
    (quote₀ : ∀ y : ℚ, 0 < y →
      glint c t x.shape i y (o.pay v m x i d hd u) = (y:ℂ)^k * e) :
    Loyal t mainU w.shape a j.data c
      (Illum.Objective.bare (R.years _) mainU w.shape j.data c).root
      k (o.wide v m w z j l d hd u) e := by
  apply loyal_of_exact
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0:ℚ)] with y hy
  obtain ⟨_,_,q⟩ := WhAPI.exists_record hb hc c
    (Illum.Objective.bare (R.years _) mainU w.shape j.data c).root y hy.le
  refine ⟨_,_,q,?_⟩
  have r := (q.carve hb).gap_eq (Payroll.wide_charge fair hw m d hd u)
  exact r.symm.trans ((two_readings h hc fair hx hw le ax aw hy.le m d hd u).trans (quote₀ y hy))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
