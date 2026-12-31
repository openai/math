module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Loom
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Issue
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.DisplayAPI

/-!
From loom to Packet. The pigment of the horizontal scalar has to agree
with that used on rows.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Spindle ED Var ArithmeticIntersections Arith
open scoped Analysis.Langlands.Frobenius
set_option autoImplicit false

/-- Viewing arithmetic scalar actions with the given pigment. -/
def Harmonious {T : Arith} {D : Ac.{0}} [Tensor D] (g : TFun T.G D)
    (p : Pigment D) (s : Scalar T) : Prop :=
  ∀ {X} (b : Cam g X) a, b.send b (s.target.scalar a _) = p a X

class VistaAPI [Division] [TorsionData] [Code.Phases]
    [Serre.Available.{0}] : Prop where
  issue
    {I : Type} {U : UFrame I} [U.CI]
    {R T L : Arith} [R.Full] [T.Full] [L.Compatible] [L.Complete]
    {m : Map T L} {l : ALim U (fun _ => R) m} (r : Track l)
    {p : Pigment (Raw U R)}
    {s : Scalar T} (hs : s.Valid) (harmony : Harmonious r.g p s)
    -- Ports
    {H : Type} [Group H] [TopologicalSpace H]
    {J : PrimePlaces R} {n : PrimeMotion J H}
    (law : Law U n.D) (still : Still U n.D)
    {v : Place R} {h : House l n.D v} (hh : h.Valid)
    -- Loom
    {M : ModeAlg} {X : Spindle.Clear U R}
    {Λ : Type} [Fintype Λ] [MeasurableSpace Λ]
    {z : Studio M (amber U R X)} (hz : z.Valid)
    {c : Compass (amber U R X)} {y : Yaw (amber U R X)}
    {b : Atlas M Λ X} (loom : Loom z p c y b)
    -- Mode and cabinet
    {q : TimeMode H}
    (π : q.Mat →ₗ[ℝ] M.Mat)
    (hπ : π 1 = 1)
    (unitary : ∀ z, π (q.ρ z) ∈ unitary M.Mat)
    {k : Cabinet n.D M X}
    (cabinet : k.Valid z (π ∘ q.S))
    {d : ℕ} [NeZero d] (dim : 4 * M.a = d) :
    Issue l s n v q d

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
