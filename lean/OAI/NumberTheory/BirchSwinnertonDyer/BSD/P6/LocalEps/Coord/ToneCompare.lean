module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio.Arrow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Exp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.ET
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Tone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BKTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Rings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Finish

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common
open scoped TensorProduct BSD.ModuleTop

namespace Coord

variable {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]
  (c : Coord V) (n : ℕ)
  {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R]

lemma tone_arrow [IsDomain R] [NormOneClass R] (w : R) (hw : ‖w‖ < 1)
    (hV : IsDR (base p) V)
    {ι : Type} [Fintype ι] {d : Module.Basis ι ℚ_[p] (DR (base p) V)} {wt : ι → ℤ}
    (hd : DR.Adapted (K := base p) (V := V) d wt)
    (hf : ∀ (i : ι) (k : Fin n), ell p w + ((wt i : R) + k.val) ≠ 0) :
    Trio.Arrow (c.tone n w)
      (fun ik : ι × Fin n => ell p w + ((wt ik.1 : R) + ik.2.val)) := by
  exact c.tone_arrow_impl n w hw hV hd hf

lemma tone_exp (r : R) (x) :
    (c.tone n 0).h1 ((c.twist n).exp _ (r ⊗ₜ DR.twist (base p) V n x)) =
      c.exp 1 (r ⊗ₜ x) := by
  exact c.tone_exp_impl n r x

variable (R) in
lemma et_exp (x) :
    c.etEquiv (0 : R) (by simp) (c.exp 1 (1 ⊗ₜ x)) =
      c.etLift R (bkExp (base p) V (Tangent.mk (base p) V x)) := by
  exact c.et_exp_impl R x

/-- Bockstein rule: after division on a column, specialization agrees
mod the image with the BK lift divided by `gammaLog`. -/
lemma tone_div {K : Base p} {b : K} (D : ColumnDisc K b)
    (hV : IsDR (base p) V)
    (h0 : Subsingleton (c.cube (1:K) 0).H0)
    (z : V.H1)
    (x : ((c.twist n).cube ((p.val:D.R)^n) D.w).H1)
    (y : (c.cube 1 D.w).H1)
    (hx : ((c.twist n).cubeMap D.bot.toAlgHom D.bot.continuous (by simp) D.bot_w).h1 x =
      (c.twist n).exp ((p.val:K)^n)
        (1 ⊗ₜ DR.twist (base p) V n (bkDual (base p) V z).val))
    (hy : (c.tone n D.w).h1 x = D.w • y) :
    (c.cubeMap D.bot.toAlgHom D.bot.continuous (map_one _) D.bot_w).h1 y -
      algebraMap ℚ_[p] K (gammaLog p)⁻¹ •
        (c.etEquiv 0 (by simp)).symm (c.etLift K z) ∈
      LinearMap.range (c.tone n (0:K)).h1 := by
  exact c.tone_div_impl n D hV h0 z x y hx hy

end Coord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
