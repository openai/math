module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WispyFlood
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Payor
public import OAI.NumberTheory.Langlands.Credited
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Bank.Payout

/-!
# Promotion of full-state wages
-/

public section

namespace OAI.NumberTheory.Langlands.BUP

open _root_.CategoryTheory DG

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} {X : Type*} {image : X → K.cat.Obj}
  {r : ℝ} {E : Type*}

lemma RecallsAt.finsetSum (reach : ∀ x : X, ∃ l : K.pre.Obj, Nonempty (K.ob l ≅ image x))
    {μ : E → ∀ i, (C i).Obj → ℂ} {χ : E → X → ℂ}
    (s : Finset E) (h : ∀ e, K.RecallsAt image r (μ e) (χ e)) :
    K.RecallsAt image r (fun i => ∑ e ∈ s, μ e i) (∑ e ∈ s, χ e) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .zero reach
  | insert _ _ ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _).add ih

end OAI.NumberTheory.Langlands.BUP

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open AG AG.Space _root_.CategoryTheory DG _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab WTProgram

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)] [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
  [ChowPointAPI R.k] [ProperCancel (Space R.k)] [WTProgram R]
  {A : Ordnance S} {σ : Type} [Finite σ] {d : Dial S σ}
  {V : Lab.Venue (orthant σ)}
  {I : Type} {U : UFrame I} {W : I → Lab.Venue (orthant σ)}
  {F : V.C ⟶ (Venue.mix U W).C}
  {p : ∀ k, (A.alcove d).Bounty (W k)} {r : ℝ} {T : Tariff}
  [Price.InitialAPI] [BookLaw]

lemma Fleet.recall_wide (h : Fleet U p T)
    (v : V.Staffed) (f : V.Passport (Venue.mix U W) (.id _) r F)
    {i : R.I} {j : ℕ}
    (st : ∀ e, State A d i j e) (ib : ∀ e, InjectBound A d i j e)
    (C : Canvas A.D) (s : Finset ((S.profile i).Aux → ℕ))
    (α : ((S.profile i).Aux → ℕ) → MarkCH C.rep (S.profile i).word) :
    (Catalog.family U W).bup.RecallsAt F.h.obj r⁻¹
      (fun k => ∑ e ∈ s, (p k).wide i j e C (α e))
      (∑ e ∈ s, ((group U p).back F r).wide i j e C (α e)) := by
  have reach X := h.crew.stock.inPrint.valid.exists_rep (F.h.obj X)
  refine BUP.RecallsAt.finsetSum reach (μ := fun e k => (p k).wide i j e C (α e)) s fun e => ?_
  refine ⟨reach, (group U p).wide i j e C (α e),
    (ib e).charge (st e) h.group_pays h.crew.mix C _,
    fun l => h.tendsto_wide (st e) (ib e) C l _, fun X => ?_⟩
  exact congrFun ((carries_back ..).wide (st e) (ib e) C _ v h.crew.mix
    (h.group_pays.back f) h.group_pays) X

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush Wall AG AG.Space _root_.Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} [W.Installed] [Payroll W] [Desk W]
  {D : Daylight S} {r : Reservoir} {c : Census}
  {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
  {k : Crown d} {G : Face} {j : ℕ}
  [BookLaw] [Price.InitialAPI]
  [Theme.GrowLaw] [CableKit] [BareLaw]

open WTProgram

variable [ChowBM (P.l.roster Unit).k] [Biv (Space (P.l.roster Unit).k)]
  [MarkProper (P.l.roster Unit).p (P.l.roster Unit).k (P.l.roster Unit).n (P.l.roster Unit).E]
  [Good (pt (P.l.roster Unit).k)]
  [ChowPointAPI (P.l.roster Unit).k] [ProperCancel (Space (P.l.roster Unit).k)] [WTProgram (P.l.roster Unit)]
  {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {w : J → ℝ} {i : P.SeatPad U}

theorem WidthPayor.credit (pay : WidthPayor W D r c)
    (E : P.Brief z G j k c) (mode)
    (far : b.Far w) (hi : (P.patch I).Fits ⊤ G P.face i)
    {x n} (st : ∀ e, State d.A (P.gauge z G) x n e) (ib : ∀ e, InjectBound d.A (P.gauge z G) x n e)
    (C : Canvas d.A.D) (s : Finset (((g.shape g.base).profile x).Aux → ℕ))
    (α : (((g.shape g.base).profile x).Aux → ℕ) → MarkCH C.rep ((g.shape g.base).profile x).word) :
    P.Credited P.pol G mode b w i
      (fun H => ∑ e ∈ s, ((P.till z G j k mode).localWidth H).wide x n e C (α e))
      (∑ e ∈ s, (P.rankWage z G j k mode b w i).wide x n e C (α e)) := by
  have h := (E.viable.duty.finale far).shot E.ne hi
  have pays : ∀ᶠ H in atTop,
      ((P.till z G j k mode).localWidth H).Pays (tariff S.clock.totalDim) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with H h
    rw [Pulp.localWage mode h]
    exact pay.paysWidth E h (E.viable.duty.actDeck_terminal E.sub E.ne h) mode
  unfold Pulp.Credited
  rw [← E.toll]
  exact (h.ink_fleet (bareLaw ..) (far.lim.eventually pays)).recall_wide
    (h.ink_src (bareLaw ..)) (h.direct_passport (bareLaw ..)) st ib C s α

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
