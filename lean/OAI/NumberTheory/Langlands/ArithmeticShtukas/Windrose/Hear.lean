module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Budget
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Loud
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Airfield
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Stage.Headset

/-!
# Calibrating a pilot's antenna

Tune at the auction shutter (minimum permitted thermometer reading).
Wages here use the actual mast pad in the appointment/deck.
The normalization of the salary against that era happens elsewhere.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Pair Supply Aero Emission

variable {F : Type} [Field F] [NumberField F]
    {g : Config F}

lemma tune_price (b : Spark g) (n : ℕ) (s : Droit) :
    (Swatch.Beam.unit b).rate s.fee n = Aero.fare b.face s.fee n :=
  Swatch.Beam.rate_one ..

namespace Air

variable [Serre.Available.{0}]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {A : Air g K} {Y X : Galaxy g K} {q p : Pole g K}

lemma Feed.dues (w : A.Feed X) (s : Droit) :
    w.budget s = Aero.budget w.wages w.c s.fee := by
  funext p v u z n L
  rw [budget]
  simp_rw [tune_price]
  rfl

variable [DG.Db.Law]
    {s : Droit} {e : A.Spool} {b : Spark g} {a : Pilot q p}
    {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}
    {c : Cabin e M (base b a)} {n : ℕ}

set_option backward.isDefEq.lazyProjDelta false

lemma Fitment.unit_quotes
    {w : A.Feed X} {v : Vista g K} {fuel : Fuel} {i j} {z}
    (h : A.gov.Crosswind A.D fuel v)
    (paid : Trial A.gov v b.slot b.swatch z i j)
    {f : Fitment e b.swatch i}
    (heat : f.Heated s w p v z j b.slot)
    {c} (area : b.All (porch v)) (wish : s.blade.Wishes c n)
    (m : Mantle s c f (Shot.main b n))
    {u L} (pos : 0 < L)
    (money : (A.hub b.swatch i).Funds (Aero.fare b.face s.fee n) L (w.wide p v b.swatch z i j u)) :
    m.caliper.Quotes A.bank (w.wide p v b.swatch z i j u) (100 * L) := by
  have ready := Shot.main_ready (s := s) area wish
  have funds := (Fitment.cap_iff (f := f) (w := w) (p := p) h paid ready u L).mpr
  rw [← tune_price] at money
  exact (heat c ready m).1 u pos (funds money)

namespace Cabin

variable (wx : A.Feed X) (wy : A.Feed Y)

abbrev rx (b : Spark g) (a : Pilot q p) := (base b a).x
abbrev ry (b : Spark g) (a : Pilot q p) := (base b a).y
abbrev xy (b : Spark g) (a : Pilot q p) := (base b a).xy

abbrev frontPay (b : Spark g) (a : Pilot q p) (i j) :=
  wx.wide p a.v (rx b a) (xy b a) i j

abbrev backPay (b : Spark g) (a : Pilot q p) (i j) :=
  wy.wide q a.v (ry b a) (xy b a) i j

variable {wx wy} [Theme.GrowLaw] [PlotAPI.{1,1,1}] [ValueAPI.{1,1}]

lemma tune {f : Fieldbook e M}
    (h : f.Ready wy wx b a s Ω) (k : f.booked c)
    (wish : s.blade.Wishes c.lo n)
    (r : Reading b a c s c.lo n)
    {L} (pos : 0 < L)
    {u z} (sigl : Signal (Aero.budget wy.wages wy.c s.fee)
      (Aero.budget wx.wages wx.c s.fee) b s.dial a u z)
    {j₁ j₂}
    (xx : Trial A.gov a.v b.slot (rx b a) (xy b a) c.i j₁)
    (yy : Trial A.gov a.v b.twin.slot (ry b a) (xy b a) c.i j₂)
    (fx : (A.hub (rx b a) c.i).Funds (Aero.fare b.face s.fee n) L (frontPay wx b a c.i j₁ z))
    (fy : (A.hub (ry b a) c.i).Funds (Aero.fare b.twin.face s.fee n) L (backPay wy b a c.i j₂ u)) :
    Tune A.bank c.minDeal.swap r.mx.caliper r.my.caliper
      (frontPay wx b a c.i j₁ z) (backPay wy b a c.i j₂ u) Ω (100*L) (s.threshold b) := by
  have e := (h.sounds k).echo le_rfl wish r
  have lx := (h.hot k).license.front
  have ly := (h.hot k).license.back
  obtain ⟨_,wind⟩ := h.wind
  have x : frontPay wx b a c.i j₁ z = frontPay wx b a c.i c.jx z :=
    Payroll.wide_eq_of_exercises wind.breeze wind.basic h.fairX xx lx le_rfl _ _ _ _
  have y : backPay wy b a c.i j₂ u = backPay wy b a c.i c.jy u :=
    Payroll.wide_eq_of_exercises wind.breeze wind.basic h.fairY yy ly le_rfl _ _ _ _
  rw [x] at fx ⊢; rw [y] at fy ⊢
  rw [← wx.dues,← wy.dues] at sigl
  exact ⟨e.plays,Stage.natural _ _,
    Fitment.unit_quotes (b := a.box b) wind lx (h.hot k).heatX (porch_box h.valid) wish _ pos fx,
    Fitment.unit_quotes (b := (a.box b).twin) wind ly (h.hot k).heatY (porch_box h.valid) wish _ pos fy,
    e.detected sigl⟩

end Cabin

omit [GeneralizedBooleanAlgebra M] in
lemma Cabin.listening (r : Cabin.Reading b a c s c.lo n) :
    r.mx.caliper.price =
      (A.hub (Cabin.rx b a) c.i).P.price (Aero.fare b.face s.fee n) := by
  change (A.hub (Cabin.rx b a) c.i).P.price
    ((Swatch.Beam.unit (a.box b)).rate s.fee n) = _
  rw [tune_price]
  rfl

end Air
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
