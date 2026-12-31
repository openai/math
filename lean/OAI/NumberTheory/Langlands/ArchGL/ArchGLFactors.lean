module

public import OAI.NumberTheory.Langlands.ArchGL.Compare
public import OAI.NumberTheory.Langlands.LocalTateAPI
import OAI.NumberTheory.Langlands.LocalChar.ArchTate
import OAI.NumberTheory.Langlands.ArchLines
import OAI.NumberTheory.Langlands.Param.GammaLines
import OAI.NumberTheory.Langlands.LocalChar.ZigzagGamma
import OAI.NumberTheory.Langlands.Param.ArchUniqueness

/-!
# Discharging the gamma combinatorics in the comparison
-/

namespace OAI.NumberTheory.Langlands.ArchGL

open Arch ArchRS

private lemma prod_contents {α β : Type} [CommMonoid β] {n : ℕ}
    (x : Fin n → α) (f : α → β) :
    ((contents x).map f).prod = ∏ i, f (x i) := by
  rw [contents, Multiset.map_map]; rfl

public theorem factors [LocalTate] : Factors where
  props K _ _ _ := by
    have := LocalTate.atField K
    refine {
      singleton := fun χ => ?_
      det := ?_
      gamma := ?_
      zigzag := ?_
      separates := fun hu hv _ => hu.eq_of_ord_archGamma hv
    }
    · change _ = χ.toParam.archLines
      simp [contents_sum]
    · intro n x P hx
      change _ = P.archLines at hx
      rw [P.detUnit_eq_archLines, ← hx]
      rfl
    · intro n m x y P Q hx hy
      change _ = P.archLines at hx
      change _ = Q.archLines at hy
      rw [P.archGamma_mul_lines, ← hx, ← hy]
      simp only [prod_contents, LocalChar.archGamma_toParam, rawGamma]
    · intro n x y h
      apply LocalChar.zigzag_of_ord_archGamma
      simpa only [twistGamma, LocalChar.archGamma_toParam] using h

end OAI.NumberTheory.Langlands.ArchGL
