module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Till.Warrant
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Till.Consensus
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Arc.Arch.Prize
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Luster
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid.API
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Extract.Smooth

/-!
# Till pin comparison

For the MS detec:pinEq method.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Till

set_option autoImplicit false

open _root_.CategoryTheory DG Filter _root_.Topology MeasureTheory
open LatticeModifications Supply Emission Cache Replay
open Galley Mountain Clearance Stitch Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {S : Store} {r : S.Routes} {a o : Room K r}
variable {Z : Type} [Group Z] [TopologicalSpace Z] [MeasurableSpace Z] {μ : Measure Z}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

abbrev Wage (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (o : Room K r) (x : Panel) :=
  W →ₗ[ℝ] ((o.dock x.F (big r)).D.Obj → ℝ)

variable {e : Link a o} {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {Λ : Type} {p : SSP.Prize Λ g e.b.base (core r)}
    {σ : ℕ → ℕ} {x y : Panel} {d : ℕ}

variable [Db.Law] [Probe.PricingAPI] [MintLaw] [RoofLaw]

structure Enrolled
    (ax : u.Arch σ d x) (wx : u.Crew x.F) (cx : Win e p σ d x)
    (sc : Laureate.Stroke S) (G : Sweep.Grid)
    (feeX : Wage W o x) : Prop where
  paso : ax.Paso
  prize : ax.Prize wx cx
  glows : ∀ h, ∃ b, Glyph.Glows cx (ax.leg wx) sc h b
  degree : (∑ i : x.F, σ i.val.1) ≤ G.d
  paid : Bill.Sound ((o.dock x.F (big r)).price (fun _ => Complex.I)) feeX

variable (W)

/-- Slot pair proposition given the securities in both orientations.
Conclusion asks for asymptotic pin consensus on both sides, with
their respective wages. In particular this implies the gap
exclusion of `Consensus.refuses`. -/
def Successful (μ : Measure Z) (e : Link a o) (x y : Panel) (d : ℕ)
    (sc : Laureate.Stroke S) (α β : Security μ e) : Prop :=
  ∀ [IsTopologicalGroup Z] [T2Space Z] [LocallyCompactSpace Z] [BorelSpace Z]
    [μ.IsHaarMeasure] [CompleteSpace W]
    {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {Λ : Type} {p : SSP.Prize Λ g e.b.base (core r)}
    {σ : ℕ → ℕ}
    {ax : u.Arch σ d x} {wx : u.Crew x.F} {cx : Win e p σ d x}
    {ay : u.Arch σ d y} {wy : u.Crew y.F} {cy : Win e p σ d y}
    {G : Sweep.Grid} {s : Climate Z W} {l : Z → ℝ} {k : Set W}
    {feeX : Wage W o x} {feeY : Wage W o y},
    Detect.Extract.Gauge μ l → Plaid.Texture l μ →
    d ≤ G.d → e.Beside σ d x y →
    Arch.Quarry a.br → Glyph.Turnkey p sc →
    Enrolled ax wx cx sc G feeX → Enrolled ay wy cy sc G feeY →
    Warrant e x y d G s μ k feeX feeY α →
    Warrant e y x d G s μ k feeY feeX β →
    Consensus cx.cup s k feeX ∧ Consensus cy.cup s k feeY

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Till
