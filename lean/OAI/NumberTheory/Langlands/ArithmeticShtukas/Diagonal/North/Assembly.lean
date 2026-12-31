module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North.Germ
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North.Polar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North.Station
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireAttain

/-! Closure bridge from a labeled arithmetic-sampling assumption. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North

open CategoryTheory.Langlands
open FundamentalCurve ArithmeticIntersections Arith LatticeModifications

/-- Each prime evaluation can be realized with an active width system and input label amp. -/
class RealSky : Prop where
  slope (A : Base) [A.Valid] [A.R.NeutralTensor] : SlopeTensor A.R
  good (A : Base) [A.Valid] [A.R.NeutralTensor] (p : Nat.Primes) : (A.prime p).canSpec.Good
  fly [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
      {K : Ac.{0}} [Tensor K] {κ : Type} (A : Base) [A.Valid] [A.R.NeutralTensor]
      (J : TFun K A.R.N) (M : PackOn (Slots.book κ) K)
      (hm : M.Small (fun X => len _ (J X)))
      [SlopeTensor A.R] (p : Nat.Primes) (e : (A.prime p).Eval) :
    ∃ (_ : (A.prime p).Central) (C : Ac.{0}) (_ : Abel C) (_ : TauDepth C) (_ : Measured C) (_ : LengthComplete C)
      (_ : LocalCore C) (_ : SemTensor C) (_ : TailTensor C) (_ : Subsingleton (Eval C))
      (s : SkySample (A.prime p) C), s.e = e ∧ Nonempty (Lantern M (J.seq s.projection))


theorem north [EvalRank] [LevelSampleAPI]
    [HaveDiagActual] [ActiveAPI] [RealSky] : NorthKit where
  polar := by
    intro _ _ B _ _ T _ _ _ κ M L J J' _ _ hm x y hx i hi
    obtain ⟨e, _⟩ := T.exists_active x
    have := RealSky.slope e.base
    have small : M.Small (fun X => len _ (e.neutral X)) := by
      suffices (fun X => len _ (e.neutral X)) = (L.prod J).mass from this.symm ▸ hm
      funext X
      symm
      exact ((L.prodSub J).incl.mass_eq X).trans
        ((e.neutralEmb.mass_eq X).trans (neutral_mass _))
    have stations (q) (f) : ∃ z : Site M (T.prod J), Watches e q f z := by
      obtain ⟨p, u⟩ := q
      obtain ⟨_, C, _, _, _, _, _, _, _, _, s, rfl, ⟨l⟩⟩ := RealSky.fly _ _ _ small p u
      have := RealSky.good e.base p
      exact station e p s l f
    obtain ⟨b, hb⟩ := germ hx e stations
    exact polar hx i hi hb L

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North
