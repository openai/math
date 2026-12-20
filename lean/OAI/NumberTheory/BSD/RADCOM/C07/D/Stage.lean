module
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Primed
public import OAI.NumberTheory.BSD.RADCOM.C06.Tagged
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Rotation
public import OAI.NumberTheory.BSD.RADCOM.ST.Full
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Bridge
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.N

public section
namespace OAI.NumberTheory.BSD.RADCOM.C07

structure Input {T : Tower} {W : Coh} [W.Coords]
    (P : GoodSet) [W.RRegular P] (Y : Tests T W.N) (K : ℝ) : Prop where
  primes : ∀ h : Color, ∀ p ∈ P, (h.curve T.E).Good p
  good : Y.Good
  tagged : Y.Tagged
  nonneg : 0 ≤ K
  supply (s : Finset ℕ) : s.Nonempty → (∀ i ∈ s, color i = .E) →
    ∃ (q : PacketRF W P T.E) (m : MarkMap T (W.R P)), q.Full s 1 K ∧ q.Marked s m

class Stage [EvalTheory] : Prop where
  build {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.Dense] [W.Trimmed] [W.Monster] [W.TorComplete] [W.Scaled]
    {P : GoodSet} [W.RRegular P] {Y : Tests T W.N} {K : ℝ}
    (h : Input P Y K) :
    ∃ (G : QGroup) (R : Rotation (W.evalBase P) G) (F : PhaseRF W P G),
      G.Full ∧ R.Haar ∧ R.Trace T.E.tr ∧ F.Ready R ∧ F.fam.ρ = 1 ∧
      PhaseV.PrimedAll Y K R
  push {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {P : GoodSet}
    {W : Coh} [W.Coords] [W.RRegular P] [W.Scaled] [W.TorComplete]
    {V : Coh} [V.Coords] [V.RRegular P] [V.Scaled] [V.TorComplete]
    {G : QGroup} {Y : Tests T W.N} {R : Rotation (W.evalBase P) G} {K : ℝ}
    (h : PhaseV.PrimedAll Y K R) (primes : ∀ p ∈ P, T.E.Good p)
    (f : W.Strong V) [f.Coords] :
    PhaseV.PrimedAll (Y.push f.n) K (R.push f)

end OAI.NumberTheory.BSD.RADCOM.C07
