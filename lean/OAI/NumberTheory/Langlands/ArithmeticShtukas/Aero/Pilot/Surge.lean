module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Pilot.Securities
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.ROvation.LagShelf
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vocal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.RShelf.RShelfWalk

/-!
# Wide wages pay moving tolls
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {D : Depot L} {R : RGov g K L}
variable {q p : Pole g K} {a : Pilot q p} {b : Spark g}

namespace Pilot

variable {Q : Service g.setup L p.d.p}
variable {r : Q.RHitch R} {d : Q.film.Tariff D}

/-- Slot-rate of moving payment at the paired campaign. -/
abbrev tide (a : Pilot q p) :=
  slotScale (g.clock.vol (a.v.r - g.d.highLag p.d.p a.s.k))

/-- Moving payment supported by the paired shelf. -/
lemma shelf (h : a.Valid b) (t : a.Trim b)
    (ρ : Q.ROvation p.d r) (θ : Q.scope.theta = g.frob p.d.F) (l : Q.LagLodge d)
    (μ : MainIdx → Multiplier) :
    Q.RShelf ρ.guide d (.absolute a.host) mainU μ (a.both b) b.face
      (Q.landing a.y (a.both b)) a.tide := by
  have berth := h.shows.lit h.twoHost.eligible (a.viewXY b)
    (fun z _ => t.harbor z)
  exact ρ.lagShelf θ l berth rfl (((a.box b).spot mainU).mono x_le) μ

private lemma shelf_lo (h : a.Valid b) (t : a.Trim b)
    (ρ : Q.ROvation p.d r) (θ : Q.scope.theta = g.frob p.d.F) (l : Q.LagLodge d)
    (μ : MainIdx → Multiplier) :
    Q.RShelf ρ.guide d (.absolute a.host) mainU μ (a.xPal b).toRamp b.face
      (Q.landing a.y (a.both b)) a.tide := by
  have berth := h.shows.lit
    ⟨h.twoHost.left.eligible,h.host⟩ (a.view b) (fun z _ => t.harbor z)
  exact ρ.lagShelf θ l berth rfl ((a.box b).spot mainU) μ

open Lab

variable [Theme.GrowLaw] [CableKit] [BookLaw] [Price.InitialAPI]

private lemma through (law : D.Law) (h : a.Valid b) (t : a.Trim b)
    {i j} (st : a.Left b D R i j)
    (ρ : Q.ROvation p.d r) (θ : Q.scope.theta = g.frob p.d.F) (l : Q.LagLodge d)
    (c : Multiplier) :
    (R.line D a.v (a.xPal b) (a.xy b) i j).pull (a.low b r d c j) =
      a.toll b r d c i := by
  have both := shelf h t ρ θ l (fun _ => c)
  have low := shelf_lo h t ρ θ l (fun _ => c)
  have pair := both.expand law rfl low st.there st.pay.apt
  have pay := both.walk law st.here st.there
    (st.plain.tempo.trans st.pay.tempo.symm).le
  have e : a.low b r d c j = a.toll b r d c j := pair
  rw [e, st.line]
  exact pay

lemma surge (law : D.Law) (h : a.Valid b) (t : a.Trim b)
    {i j} (st : a.Left b D R i j)
    (ρ : Q.ROvation p.d r) (θ : Q.scope.theta = g.frob p.d.F) (l : Q.LagLodge d)
    {X : Galaxy g K} {o : Payroll D R X} (mr : Q.MatchesRange p.d r d o)
    (c : Multiplier) :
    o.wide a.v c (a.xPal b) (a.xy b) i j p.d p.good (p.z X a.s.k) =
      a.gain • a.toll b r d c i := by
  change (R.line D a.v (a.xPal b) (a.xy b) i j).pull
      (o.pay a.v c (a.xPal b) j p.d p.good _) = _
  rw [pay_eq h t mr c st.pay, ← through law h t st ρ θ l c]
  rfl

end Pilot
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
