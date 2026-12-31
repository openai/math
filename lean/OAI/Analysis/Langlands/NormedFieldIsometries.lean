module

public import OAI.NumberTheory.Langlands.LocalFieldBasic

/-! Some lemmas on isometries of normed fields. -/

@[expose] public section

namespace OAI.Analysis.Langlands

open NumberTheory.Langlands

variable {K L : Type} [NormedField K] [NormedField L]

/-- Each isometric embedding gives a normed algebra structure. -/
abbrev normedAlgebraOfIsometry (f : K →+* L) (hf : Isometry f) : NormedAlgebra K L :=
  letI := f.toAlgebra
  letI : NormSMulClass K L :=
    normSMulClass_of_norm_algebraMap (hf.norm_map_of_map_zero (map_zero f))
  toNormedAlgebra K L

theorem ringHom_eq_of_rat_dense [CharZero K] [CharZero L]
    (h : DenseRange (Rat.cast : ℚ → K))
    (f g : K →+* L) (hf : Continuous f) (hg : Continuous g) :
    f = g :=
  DFunLike.coe_injective (h.equalizer hf hg (by ext; simp))

end OAI.Analysis.Langlands
