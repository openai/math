module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Issue
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Diorama.Bazaar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Stamp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SpaceLimit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.PortAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Cabinet

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Spindle ED Var Mirror ArithmeticIntersections Arith
open scoped Analysis.Langlands.Frobenius
set_option autoImplicit false

class Depot [Division] [TorsionData] [Code.Phases]
    [Serre.Available.{0}] : Prop where
  issue
    {I : Type} {U : UFrame I} [U.CI]
    {R T L : Arith} [R.Full] [T.Full] [L.Compatible] [L.Complete]
    {m : Map T L} (l : ALim U (fun _ => R) m)
    -- Scalar source and agreement
    [Space R.G] [SpaceTensor R.G] {s₀ : Scalar R} (hs₀ : Mint s₀)
    {s : Scalar T} (hs : s.Valid)
    (across : ∀ a, l.pass.unit.mor l.pass.unit (fun _ => s₀ a) = s a)
    -- Ports
    {H : Type} [Group H] [TopologicalSpace H]
    {J : PrimePlaces R} {n : PrimeMotion J H}
    (law : Law U n.D) (idle : IdleLaw U n.D)
    {v : Place R} {p : House l n.D v} (hp : p.Valid)
    -- Diorama
    {M : ModeAlg} {X : Spindle.Clear U R}
    {Λ : Type} [Fintype Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
    {τ : BaseToll Λ}
    {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
    [LengthComplete C] [Space C] [SpaceTensor C]
    {I' : Type} {V : UFrame I'} [V.CI] {x : I' → C}
    {a : Diorama M Λ x (amber U R X)} (ha : a.Valid V τ)
    -- Marker geometry
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
    [LengthComplete N] [Space N] [SpaceTensor N]
    (stamped : (a.show τ).Stamped N)
    -- Mode and cabinet
    {q : TimeMode H}
    (π : q.Mat →ₗ[ℝ] M.Mat)
    (hπ : π 1 = 1)
    (unitary : ∀ z, π (q.ρ z) ∈ unitary M.Mat)
    {k : Cabinet n.D M X}
    (cabinet : k.Valid a.s (π ∘ q.S))
    {d : ℕ} [NeZero d] (dim : 4 * M.a = d) :
    Issue l s n v q d

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
