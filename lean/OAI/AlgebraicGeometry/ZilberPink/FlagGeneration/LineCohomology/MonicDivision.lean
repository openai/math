module

public import Mathlib.Algebra.Ring.GeomSum
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ArithmeticBounds

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Back-solving costs through monic multiplication

Geometric series at infinity (as SectorMonodromy).
-/
open LaurentPolynomial GrowthBounds
variable {R : Type} [CommRing R]
variable {g : LP R} {d : ℤ}

lemma up_of_product (u : Up g d) (m : cf d g = 1)
    {x k} (h : Up (g*x) (d+k)) : Up x k := by
  have a : Wt (fun _ : Unit => 0) (fun _ => x) k := by
    refine' wt_reflect fun l s b => b.wt_down fun i => ?_
    rw [← one_mul (cf _ x),← m,← u.top_mul (b i)]
    exact h _ (by dsimp only; omega)
  exact (a ()).mono (by dsimp only; omega)

lemma trim_solution (u : Up g d) (m : cf d g = 1) (p : 0 ≤ d)
    {x} (h : Lo x 0) :
    trim (Set.Ici 0) ((∑ i ∈ Finset.range (width (g*x)+1), (1-T (-d)*g)^i)
      * T (-d) * (g*x)) = x := by
  have e : Up (1-T (-d)*g) (-1) := by
    rw [mul_comm]
    exact (Bound.one.sub ((u.mul (Bound.T (-d))).mono (by omega))).down
      (by rw [map_sub,cf_one,ite_eq_left rfl,cf_mul_T,zero_sub,neg_neg,m,sub_self])
  have a : Up x (width (g*x)) :=
    up_of_product u m ((up_width _).mono (by omega))
  have b : Up ((1-T (-d)*g)^(width (g*x)+1)*x) (-1) :=
    ((e.pow _).mul a).mono (by omega)
  have q := geom_sum_mul_neg (1-T (-d)*g) (width (g*x)+1)
  rw [sub_sub_cancel] at q
  rw [← mul_assoc _ g x, mul_assoc _ _ g,q,sub_mul,one_mul]
  apply cf_ext; intro i
  by_cases r : 0 ≤ i
  · rw [cf_trim_mem (show i ∈ Set.Ici 0 from r), map_sub, b _ (by omega), sub_zero]
  · rw [cf_trim_notMem (show i ∉ Set.Ici 0 from r), h i (by omega)]

lemma tariff [HeightBound R] [BoundedArithmetic R] {t : GrowthTerm}
    (u : Up g d) (m : cf d g = 1) (p : 0 ≤ d) :
    BoundExists fun s => ∀ {r} {x}, Lo x 0 → WithinBound r (g*x) t → WithinBound r x s := by
  start_ticket
  intro r x h c
  rw [← trim_solution u m p h]
  have n := (width_fee c).add (WithinBound.fixed (x := (1:ℕ)))
  apply trim_fee.pay
  refine' (WithinBound.mul ?_ .fixed).mul c
  apply WithinBound.sum
  · rw [Finset.card_range]; exact n
  intro i e
  exact WithinBound.pow .fixed (n.smaller (Finset.mem_range.mp e).le)
