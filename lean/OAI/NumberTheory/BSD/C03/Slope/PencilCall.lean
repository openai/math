module

public import OAI.NumberTheory.BSD.C03.Ops
public import OAI.NumberTheory.BSD.C03.Slope.Defs
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
import OAI.NumberTheory.BSD.C03.Slope.HNBetween
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.Prob.Degree.Limits

/-!
# Call and price convexity from a pencil sequence

For BSD. Uses left exactness over the arithmetic stage.
-/

public section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter

namespace OAI.NumberTheory.BSD.AC.Bundle

variable {A : AC} {B C D' : A.Bundle} {X : B.Cut} {Y : C.Cut} {Z : D'.Cut}

private lemma callOn_sq (Y : C.Cut) (s : ℝ) :
    2 * C.D.callOn Y s ≤ (C ×ᵦ C).D.callOn (Y.prod Y) s := by
  rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
  refine C.D.callOn_le fun U gu hu => ?_
  rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
  rw [two_mul, sub_add_sub_comm, ← mul_add, C.d_D,
    ← C.price_prod C gu gu, ← Obj.Cut.len_prod]
  exact (C ×ᵦ C).D.le_callOn (Good.prod gu gu)
    (show U.prod U ≤ Y.prod Y from fun _ hx => ⟨hu hx.1, hu hx.2⟩) s

lemma callOn_pencil (a b : B ⟶ᵦ C) (c d : C ⟶ᵦ D')
    (he : (a.obj.prod b.obj).LExact (c.obj.desc d.obj))
    (hx : ∀ x, a.fiber x ∈ Y → b.fiber x ∈ Y → x ∈ X)
    (hc : c.fiber.map Y ≤ Z) (hd : d.fiber.map Y ≤ Z)
    (s : ℝ) :
    2 * C.D.callOn Y s ≤ B.D.callOn X s + D'.D.callOn Z s := by
  refine (callOn_sq Y s).trans ?_
  refine callOn_le_add (a.prod b) (c ∘ᵦ C.fst C + d ∘ᵦ C.snd C) he ?_ ?_ s
  · exact fun x hmem => hx x hmem.1 hmem.2
  · exact Obj.Hom.map_le.mpr fun _ h =>
      Z.add_mem (Obj.Hom.map_le.mp hc h.1) (Obj.Hom.map_le.mp hd h.2)

lemma price_pencil_of_callOn
    (gx : B.Good X) (gz : D'.Good Z) (gy : C.Good Y)
    (hl : 2 * len Y = len X + len Z)
    (hc : ∀ s, 2 * C.D.callOn Y s ≤ B.D.callOn X s + D'.D.callOn Z s) :
    2 * C.price Y ≤ B.price X + D'.price Z := by
  rw [← sub_nonpos]
  have hx := B.closed_D.tendsto_putOn gx
  have hz := D'.closed_D.tendsto_putOn gz
  rw [← add_zero (0 : ℝ)]
  refine ge_of_tendsto (hx.add hz) (.of_forall fun s => ?_)
  have hy := C.D.le_callOn gy le_rfl s
  rw [C.d_D] at hy
  rw [Degree.putOn_eq, Degree.putOn_eq, B.d_D, D'.d_D]
  linarith only [congrArg (s * ·) hl, hc s, hy]

end OAI.NumberTheory.BSD.AC.Bundle
