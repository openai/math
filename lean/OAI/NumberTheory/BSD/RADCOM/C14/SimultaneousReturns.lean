module
public import OAI.NumberTheory.BSD.RADCOM.C15.Stage
public import OAI.NumberTheory.BSD.RADCOM.Mix.Restore
public import OAI.NumberTheory.BSD.RADCOM.C14.Returns

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix

class ReturnsThm : Prop where
  simultaneous {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] [W.Scaled]
    {Ps : GoodSet} [W.RRegular Ps]
    {a : ℕ} (M : Mix T W a)
    [M.Core] [M.Energy] [M.Transfer] [M.Translates Ps] [M.Restores]
    (cfg : C15.Final T W Ps a)
    {p : Nat.Primes} (hp : p ∈ Ps) (C : ℝ)
    (post : Fin a → Post a) (dir : ∀ i, (post i).lane.1 = i) :
    ∃ R > C, ∃ c : Fin a → ℤ, ∀ i,
      C * R < (c i : ℝ)^2 ∧ M.Returns (W.place p) R (c i) (post i)

end OAI.NumberTheory.BSD.RADCOM.Mix
