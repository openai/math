module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Glint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Aim.Star
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.IncomeFunds

/-!
# Reading invariant on horizontal stations
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}


namespace Alidade

open FieldSetup Wall Paygrade
open AG AG.Space Cyclic
open Film.Fountain

variable [Serre.Available.{0}] {D : Depot L}
variable [BM (Space Q.scope.ground.k)] [Biv (Space Q.scope.ground.k)]
variable [Good (pt Q.scope.ground.k)]
variable [MarkActionLaws d.p Q.scope.ground.k g.n g.setup.Emb]
variable [Crossing d.p Q.scope.ground.k g.n g.setup.Emb]
variable [WTProgram (Q.scope.roster Unit)]
variable {s : Sunset Q.scope} {roots : g.setup.Emb → Fin g.n → ℂˣ}

variable {p : AbsPlan g K} {x y : Palette g.clock mainU} {i j : R.Pad mainU}
    {X Y : Col → g.clock.Color} {l u : Fold g.d.Leg}
variable [WTBasicAPI (Q.scope.roster Unit)]
variable {b : s.Tables} {border : Legend.Patch Q.scope}
    {r : Q.RHitch R} {f : Q.film.Fountain D} {m : Multiplier} {n : ℕ}
    {a : Ticket Q.scope → Q.film.Tariff D}


namespace Glint
variable (h : Glint b border r f a m n) (turns : States Q.scope roots)
include h

theorem charge (w : Aim d l l X p R n x i) (z) :
    IsCharge (C := (R.hub D x.shape i).C.triCat)
      (fun M => beam b r f turns p.vista l m X x.shape i M z) := by
  obtain ⟨_,pay⟩ := h.dawn.pays _ w.aims (h.face w)
  have inc := pay.income_isCharge ((h.eligible w).state h.subscribe) (clew turns l z) (h.staff w)
  intro M N P t
  exact (congrArg ((scale d.p p.vista.r l : ℂ) * ·) (inc t)).trans (mul_add ..)

theorem off (w : Aim d l l X p R n x i) (w' : Aim d l l Y p R n x i) (M) :
    beam b r f turns p.vista l m X x.shape i M =
    beam b r f turns p.vista l m Y x.shape i M :=
  salary_include turns _ h.subscribe (h.eligible w) (h.eligible w')
    (fun _ hz => hz) (w.same w') (h.trusted w M) (h.trusted w' M)
    (h.dawn.still w.aims w'.aims (h.face w) (h.face w')
      (Paygrade.still _ _ _ (w.same w') n) M)

open _root_.CategoryTheory

theorem rise (w : Aim d l l X p R n x i) (w' : Aim d l l X p R n y j) (le : x ≤ y) (M) :
    beam b r f turns p.vista l m X x.shape i M =
    beam b r f turns p.vista l m X y.shape j ((R.absInc D p x y i j).h.obj M) :=
  salary_include turns _ h.subscribe (h.eligible w) (h.eligible w')
    le.1 (fun _ _ => rfl) (h.trusted w M) (h.trusted w' _)
    (h.dawn.high w.aims w'.aims le (h.face w) (h.face w') ⟨Iso.refl _⟩)

end Glint

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
