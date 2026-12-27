module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.AtReal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.AtFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AbsoluteIce
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TestF

/-!
# Geometric naturality of Lie coordinates

Geometric maps act arithmetically on the horizontal.
In Lie coordinates this is their ordinary differential,
via scalar action alpha.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Log _root_.CategoryTheory CategoryTheory Module Common

variable {C : Context} (P : Pool C)

local notation "Ω" => AlgebraicClosure ℚ
variable {Y Z : GS ℚ} [Y.IsSplitSemiAV] [Z.IsSplitSemiAV]
variable (u : Y.HomOver Z Ω)

/-- Geometric naturality in column form. -/
theorem lie_geo {a b : Shape} {M : OneMotive Y a} {N : OneMotive Z b}
    {d : Matrix b a ℤ} (h : M.IsMapOver N u d) (x l) :
    (P.lie M).col x ≫
        (P.jmap M.primary N.primary (M.geoCof N u d h)).rational ≫ (P.lie N).row l =
      P.alphaHom (Z.lieDualOver Ω l (u.lie (Y.lieExtend Ω x))) := by
  have := Raw.faithful_baseChange C.R.W.archAQ C.R.W.archAQ_injective
  apply (Raw.baseChange C.R.W.archAQ).map_injective
  rw [Functor.map_comp,Functor.map_comp]
  change ((P.lie M).col x).toReal ≫ _ ≫ ((P.lie N).row l).toReal = _
  rw [lie_col_toReal,lie_row_toReal]
  exact P.archLie_geo h x l

theorem lie_geo_empty (x l) :
    (P.lie Y.emptyMotive).col x ≫
        (P.jmap Y.primary Z.primary u.geoCof).rational ≫ (P.lie Z.emptyMotive).row l =
      P.alphaHom (Z.lieDualOver Ω l (u.lie (Y.lieExtend Ω x))) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  apply Proj.Hom.toFinite_inj p
  rw [Proj.Hom.toFinite_comp, Proj.Hom.toFinite_comp]
  have g := P.finLie_geo p u x l
  rw [← lie_toFinite, ← lie_toFinite] at g
  exact g

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  (b : Basis ι ℚ Y.Lie) (b' : Basis κ ℚ Z.Lie)

local notation "L" =>
  Matrix.map (u.lie.toMatrix (Y.lieBasisOver Ω b) (Z.lieBasisOver Ω b')) P.alpha

local notation "J₀" => Proj.Hom.rational (P.jmap Y.primary Z.primary u.geoCof)

theorem c_geo :
    P.c Z b' * (J₀).matrix * P.cInv Y b = L := by
  ext j i
  rw [c,cInv,Columns.coord_matrix_embed_apply,lie_geo_empty,alphaHom_matrix,
    Matrix.map_apply,LinearMap.toMatrix_apply,Y.lieBasisOver_apply,
    GS.lieDualOver, ← Z.lieBasisBC_coord]
  rfl

/-- Matrix naturality. -/
theorem c_naturality :
    P.c Z b' * (J₀).matrix = L * P.c Y b := by
  rw [← P.c_geo,Matrix.mul_assoc,P.cInv_c,Matrix.mul_assoc,(J₀).right_matrix]

theorem cInv_naturality :
    (J₀).matrix * P.cInv Y b = P.cInv Z b' * L := by
  rw [← P.c_geo,← Matrix.mul_assoc,← Matrix.mul_assoc,P.cInv_c,(J₀).left_matrix]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
