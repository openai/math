module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Packet
public import OAI.NumberTheory.Langlands.Under

/-! Issue a Packet (to be fed to PacketAPI). -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Vistas Spindle ArithmeticIntersections Arith
open scoped Analysis.Langlands.Frobenius Ac
set_option autoImplicit false

variable [Division] [Serre.Available.{0}]
    {I : Type} {U : UFrame I} {R T L : Arith} [R.NeutralTensor] [T.Coherent]
    {H : Type} [Group H] [TopologicalSpace H] {J : PrimePlaces R}
    {m : Map T L}

def Issue (l : ALim U (fun _ => R) m)
    (s : Scalar T) (n : PrimeMotion J H) (v : Place R)
    (q : TimeMode H) (d : ℕ) [NeZero d] : Prop :=
  ∃ (P : I → R.N) (Q : T.B)
    (u : Bridge l.pass (fun i => R.ofN (P i)) Q)
    (D : Gram.Data q.Mat) (B C : Spindle.Clear U R)
    (g : Cube d D B)
    (h : Spec.Trace T.G (Raw U R)) (i : Mor C B), ∃ b f r F c, Packet (q := q) g s h i b f r F c u n.D n v

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
