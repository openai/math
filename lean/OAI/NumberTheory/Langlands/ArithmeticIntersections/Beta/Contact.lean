module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Pad
public import OAI.NumberTheory.Langlands.AG.Power

/-!
# Contact and frozen returns

The numerical contact `Hit` at a jump is a norm test in the corresponding
actual untilt. We only use its elementary outer-disk and center cases here;
for inner vertices the fan construction will use the sharp pole formula.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open ArithmeticGeometry.Langlands
open AG Real

variable (p : ℕ) [Fact p.Prime]

lemma theta_tag (k) (z : unitBall (C p)) :
    (Ainf.thetaIterate p (Cp p) k (tag p z) : Cp p) =
      p - (F p k z).sharp := by
  unfold tag
  rw [map_sub, map_natCast, Ainf.thetaIterate_teichmuller]
  have h := map_pfrobPow p k (unitBall (C p)).subtype z
  change (↑((pfrobEquiv (unitBall (C p)) p ^ k) z) : C p) = F p k z at h
  rw [← h]; simp

lemma hit_iff (k) (d) (z) :
    Hit p k d z ↔ ‖z‖ ≤ 1 ∧
      ‖(p : Cp p) - (F p (-k) z).sharp‖ ≤ pRad p (d / (p : ℝ)^k) := by
  constructor
  · rintro ⟨h,he⟩
    refine ⟨h,?_⟩
    rw [← theta_tag p (-k) ⟨z,h⟩]
    exact he
  · rintro ⟨h,he⟩
    refine ⟨h, ?_⟩
    rw [← theta_tag p (-k) ⟨z,h⟩] at he
    exact he

lemma hit_beta (k d) : Hit p k d (beta p k) := by
  refine (hit_iff ..).mpr ⟨beta_mem .., ?_⟩
  rw [← F_beta_zero, F_neg, sharp_beta_zero, sub_self, norm_zero]
  exact pRad_nonneg ..

lemma Stone.fleck_hit {p : ℕ} [Fact p.Prime] (s : Stone p) (k d) :
    Hit p k d (s.fleck k) := by
  refine (hit_iff ..).mpr ⟨(s.fleck_lt k).le, ?_⟩
  rw [Stone.fleck, F_neg, s.2, sub_self, norm_zero]
  exact pRad_nonneg ..

lemma Params.hit_center {p : ℕ} [Fact p.Prime] (a : Params p) (d) :
    Hit p a.j d a.center := a.stone.fleck_hit ..

/-- Tiny common contact. -/
lemma hit_tiny (k d) (hd : (0 : ℚ) ≤ d) (hlt : (d : ℝ) ≤ (p : ℝ)^k)
    (z : C p) (hz : ‖z‖ ≤ pRad p d) :
    Hit p k d z := by
  refine (hit_iff ..).mpr ⟨hz.trans ?_, ?_⟩
  · exact ((pRad_strictAnti p).antitone (by exact_mod_cast hd)).trans_eq (pRad_zero p)
  · rw [← dist_eq_norm]
    refine (IsUltrametricDist.dist_triangle_max _ 0 _).trans (max_le ?_ ?_)
    · rw [dist_zero_right, ← sharp_beta_zero, Tilt.norm_sharp, norm_beta, rad, zpow_zero]
      exact (pRad_strictAnti p).antitone ((div_le_one (zpow_pos (p_pos p) _)).mpr hlt)
    · rw [dist_zero_left, Tilt.norm_sharp, norm_F, zpow_neg]
      refine (Real.rpow_le_rpow (norm_nonneg _) hz
        (inv_nonneg.mpr (zpow_pos (p_pos p) _).le)).trans_eq ?_
      rw [pRad, pRad, ← Real.rpow_mul (p_pos p).le, neg_mul, div_eq_mul_inv]

namespace Chamber
open BLine

variable {p} {a : Params p} (D : Chamber a)
variable {c : ℝ} (hc : 100 * a.b * log p ≤ c)

include hc

lemma contact_center (t : ℝ) :
    ∃ d : ℚ, 0 < d ∧ Hit p a.j d a.center ∧ t < c * d := by
  have hc' : 0 < c := (mul_pos (mul_pos (by norm_num) a.b_pos) (p_log_pos _)).trans_le hc
  obtain ⟨d, hd⟩ := exists_rat_gt (max 0 (t/c))
  refine ⟨d, by exact_mod_cast (le_max_left ..).trans_lt hd, a.hit_center .., ?_⟩
  rw [mul_comm]
  exact (div_lt_iff₀ hc').mp ((le_max_right ..).trans_lt hd)

lemma contact_collar {v z} (hv : v ∈ D.box.bd) (hn : D.Near v z) :
    ∃ d : ℚ, 0 < d ∧ Hit p (D.k v) d z ∧ extend D.H v + 2 * a.margin < c * d := by
  by_cases hi : v = D.box.outer.g
  · rw [hi, D.outer_H, D.k_outer]
    have he : ((a.d/2 : ℚ) : ℝ) ≤ (p : ℝ)^a.j := by
      push_cast; linarith [a.d_lt', zpow_pos (p_pos p) a.j]
    refine ⟨_, half_pos a.d_pos, hit_tiny _ _ _ (half_pos a.d_pos).le he z ?_, ?_⟩
    · push_cast; exact hn.norm.le
    · push_cast
      have m : 100 * a.b * log p * ((a.d : ℝ)/2) = 50 * a.margin := by
        unfold Params.margin Params.dval; ring
      refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hc
        (half_pos (by exact_mod_cast a.d_pos)).le)
      rw [m]; linarith only [a.margin_pos]
  · have m := a.margin_lt.trans (a.level_mono (a.jump _ (D.k_mem v hv hi)))
    refine ⟨_, a.depth_pos _, D.hit v hv hi z (hn.disk hi), ?_⟩
    calc
      _ < 100 * a.level (D.k v) := by linarith only [(D.levels v hv hi).2, m, a.margin_pos]
      _ = 100 * a.b * log p * (a.depth (D.k v) : ℝ) := by rw [a.level_eq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by exact_mod_cast (a.depth_pos _).le)

/-- The exact returns demanded for moving ramps follow from a contact rule. -/
theorem returns_of_contact {X : Type*} {y : C p → ℝ → X} {r : ℤ → ℝ → X}
    (hy : ∀ z : C p, ‖z‖ < a.loose → ∀ k, a.Allowed k →
      ∀ d : ℚ, 0 < d → Hit p k d z → ∀ t ∈ Set.Ico 0 (c * d), y z t = r k t) :
    D.Returns y r where
  center t ht := by
    obtain ⟨d,hd,h,hu⟩ := contact_center hc t
    have hn : ‖a.center‖ < a.loose := by
      rw [a.norm_center]; exact a.center_inner.trans a.loose_gt
    exact hy _ hn _ (.inl rfl) d hd h t ⟨ht,hu⟩
  near hv hn t ht := by
    obtain ⟨d,hd,h,hu⟩ := D.contact_collar hc hv hn
    exact hy _ hn.norm _ (D.k_allowed hv) d hd h t ⟨ht.1,ht.2.trans_lt hu⟩

end Chamber
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
