module

public import OAI.NumberTheory.Beal.Gauss.TensorTrials
public import OAI.NumberTheory.Beal.Gauss.PolynomialFormula
import OAI.NumberTheory.Beal.Gauss.Mirror
import OAI.NumberTheory.Beal.Cone.Convexity

/-!
## Stages of the trials

Dominance, homogeneity and convergence in mean.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone Filter Topology

variable {A B K ν X : Type} [Field A] [Field B] [Field K] [NumberField K]
    {i : K →+* A} [Finite ν] [Finite X] (T : Trial A ν X)

def Trial.stage (a : Arena A B) (R : Rows X) (r : ℝ) (p : PriceAt B) (w : ν → ℝ) :=
  ((T.body a p w).backed R r).ord - r * R.base

variable [Costs] [Nonempty X]

theorem Trial.tendsto_stage (a : Arena A B) {R : Rows X} (hR : T.env = R.env)
    (p : PriceAt B) (w : ν → ℝ) :
    Tendsto (fun r => T.stage a R r p w) atTop (𝓝 (T.price a p w)) := by
  rw [price, hR]
  exact Costs.tendsto_cost R (T.body_sep ..)

theorem Dominates.price_le {a b : Arena A B} {p q : PriceAt B} (h : Dominates a p b q)
    (hp : Good a p) (hq : Good b q) (w : ν → ℝ) :
    T.price b q w ≤ T.price a p w := by
  obtain ⟨R,hR⟩ := T.env.rows_exists
  refine le_of_tendsto_of_tendsto' (T.tendsto_stage _ hR.symm ..)
    (T.tendsto_stage _ hR.symm ..) fun r => ?_
  rw [Trial.stage, Trial.stage, T.tape_ord, T.tape_ord]
  exact sub_le_sub_right (h.poly_le hp hq _ (T.tape_ne R r) (T.tape_int R r) _) _

namespace Core
variable {S : System i} (hs : Core S)
include hs

theorem cold_hom (w : ν → ℝ) {g : ℝ} (hg : 0 < g) :
    S.coldPrice (T.scale g) (g • w) = g * S.coldPrice T w := by
  have hd : Dominates S.arena S.cold (S.arena.scale g) (S.cold.scale hg) := by
    intro _ _ L T hi
    exact (hs.hom L hi hg).le
  have hd' : Dominates (S.arena.scale g) (S.cold.scale hg) S.arena S.cold := by
    intro _ _ L T hi
    exact (hs.hom L hi hg).ge
  unfold System.coldPrice
  rw [le_antisymm (hd'.price_le T (hs.cold_good.scale hg) hs.cold_good w)
    (hd.price_le T hs.cold_good (hs.cold_good.scale hg) w)]
  rw [Trial.price_scale, mul_inv_cancel_left₀ hg.ne']

theorem price_le (w : ν → ℝ) {v t} (s : S.Ω v t) :
    T.price S.arena (S.lab s) w ≤ S.coldPrice T w :=
  Dominates.price_le T (hs.dom s) hs.cold_good (hs.good s) w

theorem bounded_price : Bounded S (T.price S.arena) := fun _ _ w =>
  Mean.Bdd.of_interval (fun s =>
    (neg_le_neg (hs.price_le (T.scale (-1)) w s)).trans (T.mirror ..)) (hs.price_le T w)

omit [Nonempty X] in
theorem bounded_stage (R : Rows X) (r : ℝ) : Bounded S (T.stage S.arena R r) := by
  intro v t w
  simp only [Trial.stage, T.tape_ord]
  exact (hs.bdd_real _ _ _ _).sub (.const _)

theorem tendsto_stage {R : Rows X} (hR : T.env = R.env) (w : ν → ℝ) (v t) :
    Tendsto (fun r => S.mean v t (fun s => T.stage S.arena R r (S.lab s) w))
      atTop (𝓝 (S.mean v t (fun s => T.price S.arena (S.lab s) w))) := by
  obtain ⟨_,_,hr,hc⟩ := hs.regular v t
  refine hr _ ?_ ?_ _ (hs.bounded_price T v t w) (fun _ => T.tendsto_stage _ hR _ _)
  · intro r
    simp only [Trial.stage, T.tape_ord]
    exact (hc _ _).sub continuous_const
  · exact fun _ _ h _ => Costs.stage_antitone R (T.body_sep ..) h

end Core
end OAI.NumberTheory.Beal.Gauss
