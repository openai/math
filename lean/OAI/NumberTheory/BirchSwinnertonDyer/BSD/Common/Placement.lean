module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GroupModel.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FiniteHeightTate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension

/-!
# Enough small points

On any good model, all bounded points are small after scaling.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open Hodge GS CategoryTheory

variable {p : Nat.Primes} {K L : Base p}

lemma Hodge.Base.norm_p (K : Base p) : ‖(p : K)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K),norm_algebraMap']
  exact Padic.norm_p_lt_one

local instance (E : IntermediateField K (PadicAlgCl p)) :
    IsScalarTower ℚ_[p] E (PadicAlgCl p) := .of_algebraMap_eq (fun _ => rfl)
local instance (E : IntermediateField K (PadicAlgCl p)) :
    NormedAlgebra ℚ_[p] E where
  norm_smul_le x y := (norm_smul_le x y.val)

open scoped LocalNorm in
lemma GS.with_split (Y : GS K) [Y.IsSemiAV] {P : Prop}
    (h : ∀ (L : Base p) [NormedAlgebra K L] [IsScalarTower K L (PadicAlgCl p)],
      (Y.bc (algebraMap K L)).IsSplitSemiAV → P) : P := by
  obtain ⟨E,hE,hf,hs⟩ := Y.potential_split (PadicAlgCl p)
  exact h (Embedded.of p E).toBase hs

open scoped LocalNorm in
lemma GS.with_model (Y : GS K) [Y.IsSemiAV] {P : Prop}
    (h : ∀ (L : Base p) [NormedAlgebra K L] [IsScalarTower K L (PadicAlgCl p)]
      (M : GroupModel (LocalInt L) (Y.bc (algebraMap K L))) [IsIso M.generic]
      [M.scheme.IsSmooth] [M.scheme.Separated] [M.scheme.FiniteType],
      M.scheme.IntTateResults L → P) : P := by
  suffices hh : ∀ (L : Base p) [NormedAlgebra K L] [IsScalarTower K L (PadicAlgCl p)],
      (Y.bc (algebraMap K L)).HasFiniteHeightModel → P by
    obtain ⟨E,hE,hf,hm⟩ := Y.potential_finiteHeight (PadicAlgCl p)
    exact hh (Embedded.of p E).toBase hm
  rintro L _ _ ⟨M,hs,hf,hsep,hi,hsp⟩
  exact h L M (M.scheme.intTateResults L
    (FiniteHeight.of_iso (asIso M.generic).symm FiniteHeight.charZero) hsp)

namespace GroupModel
variable {Y : GS K} [Y.IsSemiAV] (M : GroupModel (LocalInt K) Y)
  [hs : M.scheme.IsSmooth] [hsep : M.scheme.Separated]

lemma exp_log (x : M.scheme.Lie) :
    ∃ y : Y.bounded, y.val = M.points (M.scheme.formalExp p le_rfl x) ∧
      Y.padicLog y = p.val^2 • M.lie x := by
  obtain ⟨hb,he⟩ := Y.isPadicLog M hs hsep p K.norm_p 2 le_rfl _
    (M.scheme.reducePow_formalExp p le_rfl x) x (M.scheme.isFormalLog_formalExp p _ _)
  exact ⟨_,rfl,he⟩

variable [IsIso M.generic]

lemma placed_multiple (y : Y.bounded) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ x, M.points (M.scheme.formalExp p le_rfl x) = n • y.val := by
  obtain ⟨n,hn,b,hb,e⟩ := M.exists_nsmul_in_formal p K.norm_p 2 y
  obtain ⟨x,rfl⟩ : b ∈ (M.scheme.formalExp p le_rfl).range := by
    rw [formalExp_range]; exact hb
  exact ⟨n,hn,x,e⟩

lemma placed_log (v : Y.Lie) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ x, p.val^2 • M.lie x = n • v := by
  obtain ⟨k,y,hy⟩ := (Y.eventually_exists_padicLog p K.norm_p v).exists
  obtain ⟨n,hn,x,hx⟩ := M.placed_multiple y
  obtain ⟨z,hz,he⟩ := M.exp_log x
  exact ⟨_, mul_ne_zero hn (pow_ne_zero k p.prop.ne_zero),x,by
    rw [← he,show z = n • y from Subtype.ext (hz.trans hx), map_nsmul,hy,mul_smul]⟩

end GroupModel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
