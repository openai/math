module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Lens
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Lens.Step
import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Lens.Quad

/-!
# Barycentric walk and the sharp upper bound
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

open Filter
open scoped Topology

namespace Lens

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} (l : Lens f)

private def pair {α : Type} (m : Multiset α) (x y : α → E) : Profile E :=
  m.map fun i => (x i, y i)

private theorem chain {α : Type} (m : Multiset α) (v : α → E)
    (n : ℕ) (a c : α → E) (t : Profile E)
    (h : ∀ i, c i - a i = (n : ℝ) • v i) :
    l.d (pair m a c + t) ≤
      n * √(mass f (pair m (fun _ => 0) v)) +
        l.C * √(energy t + n * energy (pair m (fun _ => 0) v)) := by
  induction n generalizing a t with
  | zero =>
    have eq : c = a := by funext i; simpa [sub_eq_zero] using h i
    rw [eq, pair, l.idle_first _ _ (energy_diagonal _ _)]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    exact l.lip _
  | succ n ih =>
    let b i := a i + v i
    have hc i : c i - b i = (n:ℝ) • v i := by
      rw [show b i = a i + v i from rfl, ← sub_sub, h,
        Nat.cast_succ, add_smul, one_smul, add_sub_cancel_right]
    have mf (g : E → ℝ) : mass g (pair m a b) = mass g (pair m (fun _ => 0) v) := by
      simp [mass, pair, b]
    refine (l.step m a b c t).trans ?_
    refine (add_le_add (le_refl (√(mass f (pair m a b)))) (ih b (t + pair m a b) hc)).trans ?_
    unfold energy
    rw [mass_add, mf, mf, Nat.cast_succ, add_assoc (mass _ t),
      add_mul (_:ℝ) _ (mass _ _), one_mul, add_comm (mass _ _) (_ * _)]
    exact le_of_eq (by ring)

private theorem scaled_mass (g : E → ℝ) (t : ℝ)
    (hg : ∀ x, g (t • x) = t^2 * g x) (m : Profile E) :
    mass g (pair m (fun _ => 0) (fun p => t • (p.2 - p.1))) = t^2 * mass g m := by
  induction m using Multiset.induction with
  | empty => simp [pair]
  | cons p m ih =>
    simp only [mass, pair, Multiset.map_cons, Multiset.sum_cons, sub_zero, hg, mul_add]
    exact congrArg (_ + ·) ih

private theorem walk (m : Profile E) (n : ℕ) (hn : 0 < (n:ℝ)) :
    l.d m ≤ √(mass f m) + l.C * √((n:ℝ)⁻¹ * energy m) := by
  have pos := inv_pos.mpr hn
  have h := l.chain m (fun p => (n:ℝ)⁻¹ • (p.2-p.1)) n Prod.fst Prod.snd 0
    (fun p => by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul])
  have nh (x : E) : ‖(n:ℝ)⁻¹ • x‖^2 = ((n:ℝ)⁻¹)^2 * ‖x‖^2 := by
    rw [norm_smul, Real.norm_of_nonneg pos.le, mul_pow]
  have e : pair m Prod.fst Prod.snd = m := by simp [pair]
  unfold energy at h
  rw [add_zero, e, mass_zero, zero_add, scaled_mass f _ (fun x => l.scale _ _ pos),
      scaled_mass _ _ nh, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq pos.le,
      mul_inv_cancel_left₀ hn.ne', sq, mul_assoc _ _ (mass _ _),
      mul_inv_cancel_left₀ hn.ne'] at h
  exact h

theorem upper (m : Profile E) : l.d m ^ 2 ≤ mass f m := by
  apply (Real.le_sqrt (l.nn m) (mass_nonneg l.positive m)).mp
  have h : Tendsto (fun n : ℕ => √(mass f m) + l.C * √((n:ℝ)⁻¹ * energy m))
      atTop (𝓝 (√(mass f m))) := by
    simpa using tendsto_const_nhds (x := √(mass f m)) |>.add
      ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.mul_const
        (energy m) |>.sqrt |>.const_mul l.C)
  exact ge_of_tendsto h ((eventually_gt_atTop 0).mono fun n hn => l.walk m n (by exact_mod_cast hn))

end Lens
end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
