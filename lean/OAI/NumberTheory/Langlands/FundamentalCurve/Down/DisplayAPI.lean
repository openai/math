module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Display

/-! Contract for horizontal realization. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ArithmeticIntersections Arith Spindle Var
open scoped Ac

section
variable {I : Type} (U : UFrame I) {R : Arith} [R.NeutralTensor]
variable [Serre.Available.{0}] {H : Type} [Group H] (D : R.wires.SubRightAct (TimeGroup H))

/-- Idles are neutral,
compositional and give zero degrees on clear cuts. -/
structure Still : Prop where
  tensor (X Y : Clear U R) : ((Port.idle D X).tensor (.idle D Y)).Alike (.idle D _)
  plus (X Y : Clear U R) : ((Port.idle D X).plus (.idle D Y)).Alike (.idle D _)
  degree (X : Clear U R) (K) : (Port.idle D X).d ((amber U R).sub K) = 0
end

class DisplayAPI [Serre.Available.{0}] : Prop where
  track {I : Type} {U : UFrame I} {R T L : Arith} {m : Map T L}
    (l : ALim U (fun _ => R) m) : Nonempty (Track l)
  venue {I : Type} {U : UFrame I} [U.CI] {R T L : Arith} [R.Full] [T.Full]
    [L.Compatible] [L.Complete]
    {m : Map T L} {l : ALim U (fun _ => R) m} (r : Track l)
    {H : Type} [Group H] {D : R.wires.SubRightAct (TimeGroup H)} {v : Place R}
    (p : House l D v) (hp : p.Valid) (law : Law U D) : r.Venue p
  display {I : Type} {U : UFrame I} [U.CI] {R T L : Arith} [R.Full] [T.Full]
    [L.Compatible] [L.Complete]
    {m : Map T L} {l : ALim U (fun _ => R) m} (r : Track l)
    {H : Type} [Group H] {D : R.wires.SubRightAct (TimeGroup H)} {v : Place R}
    (p : House l D v) (hp : p.Valid) (law : Law U D) (idle : Still U D)
    [TopologicalSpace H] {M : ModeAlg} {w : Tree} {X : Clear U R}
    (s : Studio M (amber U R X)) (hs : s.Valid)
    (k : Cabinet D M X) (ρ : TimeGroup H → M.Mat) (hk : k.Valid s ρ)
    {G : Ac.{0}} [Abel G] [Measured G] (S : Atelier G (Ticket M w))
    {Z : G} (z : S.M Z)
    {g : AF G (Clear U R)} (o : Lens g Z (w.eval X)) (tight : TightAF g)
    (ill : S.Illustration z s (o.seq (amberLens X w))) :
    ∃ d : Display r S D X g, d.Working p z o k ρ

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
