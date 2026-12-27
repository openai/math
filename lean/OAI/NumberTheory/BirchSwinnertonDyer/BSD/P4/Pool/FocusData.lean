module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns

/-!
# Horizontal finite coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Log _root_.CategoryTheory CategoryTheory

structure Jets {C : Context} (P : Pool C) (p : Nat.Primes) where
  cD (V : Primary) :
    Columns ℚ_[p] (V.dR p) ((Raw.unit C.R.A).finite p) ((P.D V).finite p)
  cF (V : Primary) :
    Columns ℚ_[p] (V.fil p) ((Raw.unit C.R.A).finite p) ((P.F V).finite p)
  cJ (V : Primary) :
    Columns ℚ_[p] (V.tangent p) ((Raw.unit C.R.A).finite p) ((P.J V).finite p)
  cN (V : Primary) :
    Columns ℚ_[p] (Module.Dual ℚ_[p] (V.dR p)) ((Raw.unit C.R.A).finite p) ((P.N V).finite p)
  inc (V : Primary) (x : V.fil p) : (cF V).col x ≫ (P.incF V).finite p = (cD V).col x
  quot V x : (cD V).col x ≫ (P.projJ V).finite p = (cJ V).col (V.tan p x)
  natural {V W} (f : V ⟶ W) x :
    (cD V).col x ≫ (P.mapD f).finite p = (cD W).col (Primary.dRMap p f x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
