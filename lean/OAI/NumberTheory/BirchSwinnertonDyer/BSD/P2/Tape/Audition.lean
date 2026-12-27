module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Booth.Curtain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Gap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Gamma


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

variable {T : Tape A}

lemma bleed_value {a} {W : Cut (T.obj a ⊗ X)} {p : Profile} (d : Depth A) (M : Subobject X)
    {e : ℝ} :
    T.Bleed W (M ⊔ d.down X) p e ↔
      d.gap ((sat W).push (T.eval a p ▷ X)) (Subobject.tensor ⊤ M) ≤ e := by
  rw [Bleed, Subobject.tensor_sup, tensor_down, Depth.gapLE_sup_down]

variable [Shifts A] [H.Good A] [T.Good] [Neutral X]

namespace Booth

variable (i : Booth A F) {x : Cut X}

def value (x : Cut X) := sat x ⊔ i.d.down X

private lemma bleed_section (c : T.Core F x) (r : Rational x)
    (J : Concert F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a, T.Bleed (T.Γ a x) (i.value x) (J.beat n) (ε * J.m n) := by
  have pos := add_pos_of_nonneg_of_pos i.d.cost_nonneg zero_lt_one
  filter_upwards [balcony_Γ c J (div_pos hε pos)] with n h a
  rw [value, bleed_value, ← r.sat_top_tensor, Depth.gap]
  refine (Hgap _ ((rational_top _).tensor r)).trans ?_
  rw [liftCut_push, (c.clear_Γ a).rational.liftCut_sat]
  refine (mul_le_mul_of_nonneg_right (h a le_rfl) i.d.cost_nonneg).trans ?_
  rw [mul_right_comm]
  gcongr
  · exact (J.pos n).le
  rw [div_mul_eq_mul_div, div_le_iff₀ pos]
  linarith
where
  Hgap {Z : A.C} [Bundle Z] (S : Subobject Z) {V : Cut Z} (hv : Rational V) :
      dirDist (S.push (i.d.π Z)) ((sat V).push (i.d.π Z)) ≤
        dirDist (liftCut S) V * i.d.cost :=
    le_trans (dirDist_mono (Subobject.push_mono _ (le_sat_liftCut S)) le_rfl)
      (i.d.dirDist_spec_le (rational_liftCut S) hv)

variable [T.Detection]

lemma bleed_act (c : T.Core F x) (r : Rational x)
    (J : Concert F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a, J.m n < a →
      T.Bleed (i.act T x a) (i.value x) (J.beat n) (ε * J.m n) := by
  have pos := add_pos_of_nonneg_of_pos (mass_nonneg X) zero_lt_one
  filter_upwards [i.bleed_section c r J (half_pos hε), T.noise_uniform i.v i.hs J
    (div_pos (half_pos hε) pos)] with n h k a ha
  have g : T.Bleed (i.base T X a) (i.d.down X) (J.beat n) (ε/2 * J.m n) := by
    rw [base, bleed_cyl_iff (T.clear_mute _ i.hs _)]
    refine (mul_le_mul_of_nonneg_right (k a ha) (mass_nonneg X)).trans ?_
    rw [mul_right_comm]
    gcongr
    · exact (J.pos n).le
    rw [div_mul_eq_mul_div, div_le_iff₀ pos]
    linarith
  have b := (h a).sup g (c.clear_Γ a)
    ((T.clear_mute _ i.hs _).tensor (clear_top X))
  rwa [show i.value x ⊔ i.d.down X = i.value x from sup_eq_left.mpr le_sup_right,
    ← add_mul, add_halves] at b

variable {i} {U : T.ChoirLine X}

lemma OnStage.cast (h : i.OnStage T x U) (c : T.Core F x) (r : Rational x) :
    i.Cast U (i.value x) where
  lower ha := le_sup_right.trans (h.core ha)
  move hp _ _ ha e := h.move hp ha e
  local_le := le_sup_right
  passes {a} ha := by
    refine ⟨h.clear ha, fun J ε he => ?_⟩
    obtain ⟨p,hp⟩ := i.allowed.exists
    filter_upwards [i.bleed_act c r J he] with n hn
    have t := (h.error.mul_const i.d.cost).add_const (ε * J.m n)
    rw [zero_mul, zero_add] at t
    rw [value, bleed_value]
    apply ge_of_tendsto t
    filter_upwards [eventually_ge_atTop a, eventually_gt_atTop (J.m n)] with b hab hb
    rw [← bleed_value, ← h.move hp ha hab]
    refine Bleed.pull_radix ?_ (h.clear (ha.trans hab)) (J.spoken T n) p hab (i.off hp)
      le_sup_right
    rw [bleed_value]
    specialize hn b hb
    rw [value, bleed_value] at hn
    refine (Depth.gap_triangle _ _ _ _).trans (add_le_add ?_ hn)
    exact (Depth.gap_push_le ..).trans (i.d.dirDist_spec_le
      (h.clear (ha.trans hab)).rational (i.clear_act c b).rational)

end Booth

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
