module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Coords
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.AtFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Naturality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TestF

/-!
Lie coordinate naturality over ℚ.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Log _root_.CategoryTheory CategoryTheory Module Common

variable {C : Context} (P : Pool C)
variable {Y Z : GS ℚ} [Y.IsSplitSemiAV] [Z.IsSplitSemiAV] (u : Y ⟶ Z)

section
variable {a b : Shape} {M : OneMotive Y a} {N : OneMotive Z b}

@[reassoc] theorem lie_col_map {d : Matrix b a ℤ} (h : M.IsMap N u d) (x) :
    (P.lie M).col x ≫ (P.jmap M.primary N.primary (M.map N u d h).geo).rational =
      (P.lie N).col (u.lie x) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  apply Proj.Hom.toFinite_inj p
  rw [Proj.Hom.toFinite_comp, lie_col_toFinite, lie_col_toFinite,
    ← u.lieOver_lieExtend, ← M.cofLieChart_map_symm p h]
  exact P.jetJ_mapJ p (⟨M.map N u d h⟩ : M.primary ⟶ N.primary) _

@[reassoc] theorem lie_col_ι (M : OneMotive Y a) (x) :
    (P.lie Y.emptyMotive).col x ≫ (P.jmap Y.primary M.primary M.ι.geo).rational =
      (P.lie M).col x := by
  exact P.lie_col_map (𝟙 Y) (OneMotive.isMap_empty _ _ _ _) x

end

@[reassoc] theorem lie_col_cof (x) :
    (P.lie Y.emptyMotive).col x ≫ (P.jmap Y.primary Z.primary u.cof.geo).rational =
      (P.lie Z.emptyMotive).col (u.lie x) :=
  P.lie_col_map u (OneMotive.isMap_empty _ _ _ _) x

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
variable (b : Basis ι ℚ Y.Lie) (b' : Basis κ ℚ Z.Lie)

theorem c_cof :
    P.c Z b' * (P.jmap Y.primary Z.primary u.cof.geo).rational.matrix =
      (u.lie.toMatrix b b').map (algebraMap ℚ C.R.AQ) * P.c Y b :=
  Columns.naturality (P.lie Y.emptyMotive) b () _ b' _ u.lie (P.lie_col_cof u)

theorem cof_cInv :
    (P.jmap Y.primary Z.primary u.cof.geo).rational.matrix * P.cInv Y b =
      P.cInv Z b' * (u.lie.toMatrix b b').map (algebraMap ℚ C.R.AQ) :=
  Columns.naturality_inv (P.lie Y.emptyMotive) b () _ b' _ u.lie (P.lie_col_cof u)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
