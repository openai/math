module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire.Tape
import OAI.NumberTheory.Langlands.Tensor.Price.Translation

/-!
# Translations and convexity of prices
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.Langlands.Tensor
open scoped Classical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire

variable {K X α : Type} [Field K] [Finite α] [Nonempty α]

namespace Fare

variable (p : Fare K)

lemma cost_translate (T : Tape ℂ α) (v : ℂ) :
    p.cost (T.map (v + ·)) = p.cost T := by
  have fm (ι : Type) [Finite ι] :
      (Format.pi fun _ : ι => T.fmt.map (v + ·)) =
        (Format.pi fun _ : ι => T.fmt).map (v + ·) := by
    ext
    exact ⟨fun h x e i => h i x e, fun h i x e => h x e i⟩
  have := p.placement
  have idm : T.fmt.map id = T.fmt := by ext; simp
  apply WithBot.coe_eq_coe.mp
  refine eq_of_forall_ge_iff fun c => ?_
  rw [coe_cost, coe_cost]
  have hs := p.sc.sector id (fun _ => 1) T.valid c
  simp only [idm] at hs
  change (p.price.score (T.fmt.map _) _ T.score ≤ _) ↔ _
  rw [hs, p.sc.sector _ _ T.valid]
  simp only [fm, p.law.toLaw.eval_shift rfl (Price.flatGap_dist p.law.gap_eq)]

lemma dist_linear (x y : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b = 1) :
    dist x (a • x + b • y) = b * dist x y ∧
    dist (a • x + b • y) y = a * dist x y := by
  obtain rfl : a = 1-b := by linarith
  simp only [dist_eq_norm]
  rw [show x - _ = b • (x-y) by module, show (1-b) • x + b • y - y = (1-b) • (x-y) by module]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, and_self]

lemma toll_joint (T U V : Tape X α) (t : α → Kˣ) (x y z : X → ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1)
    (hf : U.fmt = T.fmt) (hg : V.fmt = T.fmt)
    (hz : ∀ i, z i = a • x i + b • y i)
    (hs : ∀ j, V.score j = a * T.score j + b * U.score j) :
    p.toll (V.map z) t ≤ a * p.toll (T.map x) t + b * p.toll (U.map y) t := by
  have := p.placement
  have := p.scores
  rw [← WithBot.coe_le_coe, WithBot.coe_add, WithBot.coe_mul, WithBot.coe_mul]
  simp only [coe_toll, Tape.map, hf, hg, funext hs]
  refine p.law.toLaw.score_convex rfl _ T.valid (hf ▸ U.valid) x y z ha hb h ?_ ?_
  · intro i
    rw [p.law.gap_eq, p.law.gap_eq, hz]
    exact (dist_linear _ _ ha hb h).1
  · intro i
    rw [p.law.gap_eq, p.law.gap_eq, hz]
    exact (dist_linear _ _ ha hb h).2

lemma toll_convex (T : Tape X α) (t : α → Kˣ) (x y z : X → ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1)
    (hz : ∀ i, z i = a • x i + b • y i) :
    p.toll (T.map z) t ≤ a * p.toll (T.map x) t + b * p.toll (T.map y) t :=
  p.toll_joint T T T t x y z ha hb h rfl rfl hz (fun i => by rw [← add_mul, h, one_mul])

lemma cost_convex (T : Tape X α) (x y z : X → ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1)
    (hz : ∀ i, z i = a • x i + b • y i) :
    p.cost (T.map z) ≤ a * p.cost (T.map x) + b * p.cost (T.map y) :=
  p.toll_convex T _ x y z ha hb h hz

end Fare
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire
