module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.ApiFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.decay.Decay

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.PeelImpl

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Tail peeling on a finite band

Estimates uniform in dimension (wire count). Test costs peel a
whole layer by swap. Rates decay exponentially with depth;
thus remote tails removed by restriction cost exponentially little
after cancelling length counterterms. Width ≤ 1 used throughout.
-/

open Labels

namespace World.Sky

variable {S : World} {I : Span} {α : Type} [Finite α]
    {b c d : α → Band} {x : S.Sky (Labels b)}
    {K h p : ℝ}

lemma Cool.peel : x.Cool I.lo K h → x.BoundedBy I →
    ∀ (g : Split b c d), 0 ≤ p → (∀ j ∈ positions c, p ≤ h - j) →
    dist x (stack g (S.beacon _ I.lo) (x.restrict d)) ≤
      4 * decay (decay.total K) p * √(Nat.card α) ∧
    |(x.restrict c).len - I.lo * Real.log (Nat.card (Labels c))| ≤
      2 * decay (decay.total K) p * Nat.card α := by
  exact Cool.peel_impl

lemma Warm.peel : x.Warm I.hi K h → x.BoundedBy I →
    ∀ (g : Split b c d), 0 ≤ p → (∀ j ∈ positions d, p ≤ j - h) →
    dist x (stack g (x.restrict c) (S.beacon _ I.hi)) ≤
      4 * decay (decay.total K) p * √(Nat.card α) ∧
    |(x.restrict d).len - I.hi * Real.log (Nat.card (Labels d))| ≤
      2 * decay (decay.total K) p * Nat.card α := by
  exact Warm.peel_impl

lemma peel_window : ∀ {a : ℝ} {n : ℕ}, x.BoundedBy I →
    x.Cool I.lo K (-a) → x.Warm I.hi K a →
    a ≤ n → window α n ≤ c → c ≤ b →
    dist x ((x.restrict c).expand I b) ≤
      8 * decay (decay.total K) (n - a) * √(Nat.card α) ∧
    |x.netLen I - (x.restrict c).netLen I| ≤
      4 * decay (decay.total K) (n - a) * Nat.card α := by
  exact peel_window_impl

variable {k : ℤ}

lemma Cool.len_step : x.Cool I.lo K k → x.BoundedBy I →
    nil (fun _ => k) ≤ b →
    x.netLen I ≤ I.stepLen α k + 2 * max 1 (decay.total K) * Nat.card α := by
  exact Cool.len_step_impl

lemma Warm.len_step : x.Warm I.hi K k → x.BoundedBy I →
    nil (fun _ => k) ≤ b →
    I.stepLen α k ≤ x.netLen I + 2 * max 1 (decay.total K) * Nat.card α := by
  exact Warm.len_step_impl

lemma Warm.dist_step : x.Warm I.hi K k → x.BoundedBy I →
    nil (fun _ => k) ≤ b →
    dist x (S.stepBand I b k) ≤
      6 * max 1 (decay.total K) * √(Nat.card α) +
        √(x.netLen I - I.stepLen α k) := by
  exact Warm.dist_step_impl

lemma dist_step : x.BoundedBy I → x.Cool I.lo K k → x.Warm I.hi K k →
    dist x (S.stepBand I b k) ≤
      8 * max 1 (decay.total K) * √(Nat.card α) := by
  exact dist_step_impl

/-! ## One-sided estimates through a comparator -/

variable {l u : ℝ} {y : S.Sky (Labels b)}

lemma cool_low_left : x.Capped → y.Capped →
    x.Cool l K h → (x.low y).Cool l K h := by
  exact cool_low_left_impl

lemma cool_low_right : x.Capped → y.Capped →
    y.Cool l K h → (x.low y).Cool l K h := by
  exact cool_low_right_impl

lemma warm_high_left : x.Capped → y.Capped →
    x.Warm u K h → (x.high y).Warm u K h := by
  exact warm_high_left_impl

lemma warm_high_right : x.Capped → y.Capped →
    y.Warm u K h → (x.high y).Warm u K h := by
  exact warm_high_right_impl

end World.Sky
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
