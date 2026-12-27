module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RaysPrism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays.BitTransfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.NestTariff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.GuardAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Assembly

/-!
# Pressure on digit cuts, for use on all terms

For the bits of a clock, the stripe pressure bound uses
a displacement h given by geometry. This file also packages
its growth estimate.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Rays Time
variable {I : Type} {C : Context} {u v A : I → ℝ} {X : I → Ribbon}

lemma tick_urge (hx : Speed C u v X)
    {s : I → Times} {j : I → ℝ} {g : I → Ticks}
    (hs : ∀ i, IsSector (X i).star.face (s i))
    (hj : ∀ i, j i ∈ (X i).leaves)
    (mg : Moderate u (fun i => (g i).loss))
    (hd : ∀ i, ∀ t ∈ (X i).times,
      t ∈ s i ↔ t (j i) - t (X i).star.root ∈ (g i).stripe) :
    Pressure u v (fun i => displacement (X i) (j i) (g i))
      (fun i => (hx.valid i).prism.cut (s i)) := by
  exact hx.quick_urge hs (fun i => (hx.valid i).prism_pure (hs i))
      (hx.quick_stripe hs hj mg hd) (moderate_displacement hx hj mg)
      (fun i => displacement_nonneg (hx.valid i) (hj i) (g i))

/-- Stripe of log-inverse-mesh at most exp-linear times n+1. -/
lemma stripe_urge (hx : Speed C u v X)
    {s : I → Times} {j : I → ℝ} {g : I → Ticks}
    (hs : ∀ i, IsSector (X i).star.face (s i))
    (hj : ∀ i, j i ∈ (X i).leaves)
    {n : I → ℕ} (hn : Moderate u (fun i => n i))
    (ha : ExpLin v A) (hg : ∀ i, -Real.log (g i).h ≤ A i * (1 + n i))
    (hd : ∀ i, ∀ t ∈ (X i).times,
      t ∈ s i ↔ t (j i) - t (X i).star.root ∈ (g i).stripe) :
    ∃ h D : I → ℝ, Moderate u h ∧ ExpLin v D ∧
      (∀ i, h i ≤ D i * (1 + n i)) ∧
      Pressure u v h (fun i => (hx.valid i).prism.cut (s i)) := by
  have le (i) : (g i).loss ≤ |A i| * (1 + n i) :=
    max_le ((hg i).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) (by positivity)
  have mg : Moderate u (fun i => (g i).loss) :=
    ((ha.abs.moderate.mono hx.poly).mul ((Moderate.const _ 1).add hn)).of_le' fun i => by
      rw [abs_of_nonneg (le_max_right ..)]
      exact le i
  have sp := hx.toGeo.spoke hj
  refine ⟨_,_,moderate_displacement hx hj mg, (ha.abs.mul sp.rootmax), fun i => ?_,
    hx.tick_urge hs hj mg hd⟩
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le i) (sp.valid i).rootmax_nonneg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed
