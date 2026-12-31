module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Endowment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wide
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Swatch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Purse.Reserves
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sail

/-!
# Liquidity of wide pay
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission Lab

/-- Bench and fund on all positive integer dilations of some price. -/
def Liquid {A : Face} (v : A.cone.Venue) (d : ℕ) (χ : v.C.Obj → ℂ) : Prop :=
  v.P.Bench d ∧
    ∃ z ∈ A.cone.tube, ∃ L : ℝ, 0 < L ∧
      ∀ n : ℕ, 0 < n → v.Funds ((n:ℝ) • z) (L / (n:ℝ) ^ (d / 2)) χ

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {s : Street g K L}

variable {y : Estate s} {o : y.Payroll}

open scoped MotionKit
variable [MotionKit]

theorem liquid (law : y.PayrollLaw)
    (h : s.Sunny) (cy : y.Comfort) (ny : y.NearAccounts o) (c : Multiplier)
    {q : Pole g K} {v : Vista g K}
    (fresh : v.Fresh q.d) (full : q.Full y.galaxy v)
    {b : Spark g} (ok : b.All v.plain.Fits) (aux : ∃ a, Fresh b a)
    {x : Swatch g} (le : b.swatch ≤ x)
    {z i j} (a : s.R.Exercise v b.slot (x.palette mainU) z i j)
    (u) :
    Liquid (s.R.hub s.D x.shape i) g.clock.totalDim
      (o.wide v c (x.palette mainU) z i j q.d q.good u) := by
  have m := openMarket h
  have wind : s.R.Breezy v :=
    ⟨fun hx hy l _ ne sub =>
      (m.market.rush _ fresh.vista.plain).stretch hx hy l ne sub⟩
  have purse := (currency m.market.tempo m.market.rush m.unary).valid o c b.slot
    ny.fair (fun _ => law.velocity h cy ny _ _)
  obtain ⟨price,hp,E,epos,hE⟩ :=
    Purse.reserve purse fresh full ok aux a.paid.pal le u
  refine ⟨?_,price,hp,E,epos,fun n hn => ?_⟩
  · have sl : x.shape.slots = {b.slot} := a.paid.pal.slots
    rw [show g.clock.totalDim = x.shape.light g.dimensions by
      rw [Face.light,sl,Finset.sum_singleton]]
    exact h.law.base.bench ((a.ground wind).grown a.apt)
  · exact Payroll.funds_wide wind h.law.toBasicLaw _ a
      ((orth _).tube_subset_ctube (scale_in hp (by positivity))) (hE n hn j a.paid)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
