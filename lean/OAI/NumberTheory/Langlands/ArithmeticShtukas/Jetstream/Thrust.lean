module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Temper
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Hull
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Pod
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import Mathlib.Algebra.BigOperators.Field

/-!
# Reading cabin scores at absolute scale

The wage is earned at fog rates, ignoring thick parts, but absolute
clearance requires actual lengths. A uniform depth cutoff for
the lower cut, modulo small absolute error, suffices.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open LatticeModifications PIT Supply Cube Filter
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I} {n : ℕ}


namespace Arena
variable {B : Bench} (p : Lamp B)

def ballast {X : p.C} (T : Sb X) (r : ℕ) :=
  p.film.value ((p.film.foot X r).defect T)

theorem ballast_nonneg {X : p.C} (T : Sb X) (r : ℕ) :
    0 ≤ ballast p T r :=
  p.film.value_nonneg _

lemma ballast_bound {X : p.C} (S T : Sb X) {L : Sb X} (le : L ≤ T) (r : ℕ) :
    p.film.value (S.defect T) ≤ (r:ℝ) * p.ν (S.defect T) + ballast p L r := by
  let F := p.film.foot X r
  have d : len p.C (S.defect T) ≤
      len p.C (S.defect (F ⊔ T)) + len p.C (F.defect L) := by
    apply (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg ((len _).nonneg _) ((len _).nonneg _))).mp
    rw [ENNReal.ofReal_add ((len _).nonneg _) ((len _).nonneg _)]
    change (len p.C).en _ ≤ (len p.C).en _ + (len p.C).en _
    simp only [length_defect]
    refine ((len p.C).en.eGap_triangle S (F ⊔ T) T).trans (add_le_add le_rfl ?_)
    rw [Length.eGap_sup_left _ _ le_rfl]
    exact Length.eGap_anti_right _ _ le
  have c := mul_le_mul_of_nonneg_left d p.pos.le
  rw [mul_add] at c
  exact c.trans (add_le_add
    ((p.film.value_le r (p.film.void_defect S _ r le_sup_left)).trans
      (mul_le_mul_of_nonneg_left (p.gap_anti S le_sup_right) (Nat.cast_nonneg r)))
    le_rfl)

theorem ballast_prodPi {J : Type} [Fintype J] {X : J → p.C}
    (T : ∀ j, Sb (X j)) (r : ℕ) :
    ballast p (Sb.prodPi T) r = ∑ j, ballast p (T j) r := by
  have pow : p.film.force (bipro X) r = bipro.map (fun j => p.film.force (X j) r) := by
    apply bipro.ext_in
    intro j
    rw [bipro.map_proj,p.film.force_natural]
  have ft : p.film.foot (bipro X) r = Sb.prodPi (fun j => p.film.foot (X j) r) := by
    rw [Film.foot,pow,bipro.range_map]
  unfold ballast
  rw [ft]
  unfold Film.value
  change p.factor * len p.C _ = ∑ _, p.factor * len p.C _
  simp only [Lamp.len_defect p, ← Sb.prodPi_inf, Length.sb_prodPi, ← Finset.mul_sum,
    Finset.sum_sub_distrib]

theorem charge_bound (x : Arena p.C n) (k r : ℕ) :
    p.factor * x.cost (len _) k ≤
    (r:ℝ) * p.ν (x.hole k) + ∑ v : Layer n k, ballast p (x.lo v) r := by
  rw [← ballast_prodPi p (fun v : Layer n k => x.lo v)]
  refine (mul_le_mul_of_nonneg_left (x.cost_bound k _) p.pos.le).trans
    (ballast_bound p _ _ ?_ _)
  cases k
  · exact le_rfl
  · exact le_sup_left

end Arena

/-- Charge at a single badge. Gives an absolute score bound despite
the pod wage only paying clipped gaps. -/
theorem Fare.charge {s : Station I} {o : Office M D}
    {width : Vtx n → Qty} {yaw : Vtx n → D} {q : Motion M n}
    {k} (h : Fare o s width yaw q k)
    {base m A} (badge : BadgeCube s width q base m A)
    (foot : ∀ v : Layer n k, ∀ᶠ r in atTop,
       Tendsto (fun i =>
         Arena.ballast (o.lamp i) ((pod o (q i) (base i) yaw).lo v) r / s.unit m i)
         s.U.f (𝓝 0)) :
    Tendsto (fun i =>
      (o.lamp i).factor * (pod o (q i) (base i) yaw).cost (len _) k / s.unit m i)
      s.U.f (𝓝 0) := by
  obtain ⟨r,fr⟩ := (eventually_all.mpr foot).exists
  let x i := pod o (q i) (base i) yaw

  have a : Tendsto (fun i => (o.lamp i).ν ((x i).hole k) / s.unit m i) s.U.f (𝓝 0) :=
    h _ _ _ badge
  have b := (a.const_mul (r:ℝ)).add
    (tendsto_finsetSum Finset.univ fun v _ => fr v)
  rw [mul_zero,Finset.sum_const_zero,add_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
    (.of_forall fun i => div_nonneg (mul_nonneg (o.lamp i).pos.le
      ((x i).cost_nonneg ..)) (s.unit_pos m i).le) (.of_forall fun i => ?_)
  rw [← Finset.sum_div, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (Arena.charge_bound _ _ k r) (s.unit_pos m i).le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
