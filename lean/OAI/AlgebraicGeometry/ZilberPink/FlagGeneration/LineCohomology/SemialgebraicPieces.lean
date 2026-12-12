module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.LoopPeriodBounds
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ConnectionBounds

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Semialgebraic party

UniformCost placements on a ride family.
Addresses cost from BoundedLoops.
-/
open scoped unitInterval
open _root_.Topology Filter Matrix
open OAI.NumberTheory.Transcendence Geo PeriodBounds MarkedSystems
open Transport
open OAI.NumberTheory.Transcendence.Groups (FI)
open HodgeMetric GrowthBounds

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B}

def tip {C : Cart G} (r : C.MarkedLoop) := charge B r.v.1

structure LoopFamily (C : Cart G) where
  X : Type
  [coord : SACoord X]
  [top : TopologicalSpace X]
  [space : SASpace Set.univ X]
  [pc : PathConnectedSpace X]
  r : X → C.MarkedLoop
  controlledGateLaws (x) : C.AdmissibleLoops (r x).v
  travels : Cart.ContinuousLifts r
  sa : SA Set.univ (fun x => (r x).v)
  N : ℕ
  modest (x) : C.BoundedLoops (r x).v (tip (r x)^N)

attribute [instance] LoopFamily.coord LoopFamily.top LoopFamily.space LoopFamily.pc

namespace LoopFamily

variable {C : Cart G} (P : LoopFamily C)

def loopScale (x : P.X) : Scale := ⟨tip (P.r x), charge_bound _ _⟩

def pocket (m : ℕ) (x : P.X) : ThermalInput := ⟨m,P.loopScale x⟩

lemma raise {m : ℕ} {Y : Type} [HeightBound Y] {y : Y} {t}
    (x : P.X) (a : WithinBound (bank m) y t) : WithinBound (P.pocket m x) y t :=
  a.rescale _ (P.loopScale x).two_le

def growth : Coefficients.Growth (P.X × I) where
  base x := P.loopScale x.1
  two x := (P.loopScale x.1).prop

-- Like Metric.EvalCost, adapting induction
lemma here (a : G.U.A) : BoundExists fun u => ∀ m x i t,
    WithinBound (P.pocket m x) (G.U.loc ((P.r x).ride i t) a) u := by
  induction a using G.open.total.induction with
  | base =>
    start_ticket; intro m x i t
    rw [Sol.commutes]
    exact .fixed
  | add _ _ f g =>
    start_ticket; intro m x i t
    rw [_root_.map_add]
    exact (f.pay m x i t).add (g.pay m x i t)
  | mul _ _ f g =>
    start_ticket; intro m x i t
    rw [_root_.map_mul]
    exact (f.pay m x i t).mul (g.pay m x i t)
  | X j =>
    refine ⟨.const P.N, fun m x i t => ?_⟩
    change ‖G.open.total.coord (G.U.loc _) j‖ ≤ _ ^ (GrowthTerm.const P.N).eval _
    rw [GrowthTerm.eval,(P.r x).map]
    exact (norm_le_pi_norm _ _).trans (((P.modest x i).1 t).1.le)
  | inv =>
    refine ⟨.const P.N, fun m x i t => ?_⟩
    rw [G.open.total.apply_inv,(P.r x).map]
    change ‖_‖ ≤ _ ^ (GrowthTerm.const P.N).eval _
    rw [norm_inv,GrowthTerm.eval]
    exact (inv_lt_iff_one_lt_mul₀ (norm_pos_iff.mpr ((P.controlledGateLaws x).lot i t))).mpr
      ((P.modest x i).1 t).2 |>.le

variable (M : G.Choice)

def visit (M : G.Choice) (x i t) := M.lift.lift ((P.r x).ride i t)

def placeAt (M : G.Choice) (i : G.Tag) : Placement G.H where
  X := P.X × I
  f y := P.visit M y.1 i y.2
  cont := M.lift.lift.continuous.comp (P.travels i)
  sa := by
    have a : Coefficients.SemialgebraicMark (fun y : P.X × I => (P.r y.1).ride i y.2) := by
      apply (mark_coord G.open.total _).mpr
      simp_rw [Cart.MarkedLoop.map]
      exact (C.sa_address i).comp
        (show SA Set.univ (fun y : P.X × I => ((P.r y.1).v,y.2)) from by
          have k : SA Set.univ (fun y : P.X × I => (P.r y.1).v) := P.sa.comp (by sadef)
          sadef)
    intro b
    change SA _ (fun y : P.X × I => G.H.loc (P.visit M y.1 i y.2) b)
    simp_rw [visit, Pass.loc_lift]
    exact a (M.lift.ψ b)

lemma there (a : G.H.A) : BoundExists fun u => ∀ m x i t,
    WithinBound (P.pocket m x) (G.H.eval (P.visit M x i t) a) u := by
  start_ticket; intro m x i t
  change WithinBound _ (G.H.loc (P.visit M x i t) a) _
  rw [visit,Pass.loc_lift]; exact (P.here (M.lift.ψ a)).pay m x i t

lemma marks (i) : P.growth.marks (P.placeAt M i).f :=
  fun a => ⟨(P.there M a).bill.eval 0,fun y => ((P.there M a).pay 0 y.1 i y.2).norm_le⟩
