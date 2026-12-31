module

public import OAI.NumberTheory.Langlands.ToProfile
public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Overlap
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas

/-!
# The crossing pattern

Cost of a pair of profiles as a profile in its own right.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Filter TimeGroup _root_.MeasureTheory TopologicalSpace

theorem Pattern.IsCutoff.ext {Z : Type*} [TopologicalSpace Z] {a b : Pattern Z}
    (ha : a.IsCutoff) (hb : b.IsCutoff) (e : ∀ z, a z = b z) : a = b :=
  Pattern.ext' (by rw [← ha.tsupport_eq, ← hb.tsupport_eq, funext e]) e

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K]

namespace Pattern
variable [CompactSpace K] [SecondCountableTopology K]
  (A B : Profile K)

/-- Crossing pattern. -/
def crossing : Pattern (TimeGroup K) :=
  (A.crossing B).pattern ((A.continuous_crossing B).upperSemicontinuous)

@[simp] theorem crossing_apply (z) : crossing A B z = A.interaction B z := rfl

@[simp] theorem toProfile_crossing [T2Space K] :
    (crossing A B).toProfile = A.crossing B := rfl

theorem isCutoff_crossing : (crossing A B).IsCutoff :=
  Profile.isCutoff_pattern _ (A.continuous_crossing B)

theorem crossing_flip : (crossing A B).flip = crossing B A := by
  apply (isCutoff_crossing _ _).flip.ext (isCutoff_crossing _ _)
  intro z
  rw [flip_apply, crossing_apply, crossing_apply, Profile.interaction_inv, scale_inv,
    inv_mul_cancel_left₀ (scale_pos z).ne']

theorem crossing_shift (x y) :
    (crossing A B).shift x y = crossing (A.right x) (B.right y) := by
  apply ((isCutoff_crossing _ _).shift _ _).ext (isCutoff_crossing _ _)
  intro z
  rw [shift_apply, crossing_apply, crossing_apply]
  symm
  rw [Profile.interaction, ← integral_mul_right_eq_self _ x, Profile.interaction,
    ← integral_const_mul]
  congr 1
  funext a
  simp [scale_mul, div_eq_mul_inv, mul_assoc]
  ring

theorem crossing_at_one
    (h : Disjoint (Function.support A) (Function.support B)) :
    crossing A B 1 = 0 := by
  rw [crossing_apply]
  apply Profile.interaction_eq_zero
  exact .of_forall fun a => or_iff_not_imp_left.mpr fun ha => by
    rw [mul_one]
    by_contra hb
    exact Set.disjoint_left.mp h ha hb

end Pattern

namespace Contact

variable {A B : Profile K}

omit [IsTopologicalGroup K] [BorelSpace K] in
theorem Erodes.le_of_one_pos {U} (h : Erodes A U B) (p : 0 < U 1) :
    A ≤ B := by
  intro z
  rcases (A.nonneg z).eq_or_lt with hz | hz
  · exact hz ▸ B.nonneg z
  · have e := h z 1 hz p
    rw [mul_one] at e
    exact (le_add_of_nonneg_right (div_nonneg p.le (scale_pos z).le)).trans e

omit [IsTopologicalGroup K] [BorelSpace K] in
theorem Caps.disjoint_of_one {U} (h : Caps A B U) (p : U 1 = 0) :
    Disjoint (Function.support A) (Function.support B) := by
  rw [Set.disjoint_left]
  intro z haz hbz
  have ha := lt_of_le_of_ne (A.nonneg z) (Ne.symm haz)
  have hb := lt_of_le_of_ne (B.nonneg z) (Ne.symm hbz)
  have e := h z 1 ha (by simpa)
  rw [mul_one, p] at e
  exact not_lt_of_ge e (mul_pos (scale_pos z) (add_pos ha hb))

variable [T2Space K] {a : Pattern (TimeGroup K)}

theorem Erodes.shift_pattern (h : Erodes A a.toProfile B) (x y) :
    Erodes (A.right x) (a.shift x y).toProfile (B.right y) := by
  intro u z hu hz
  rw [Profile.right_apply, Profile.right_apply]
  rw [Pattern.toProfile_apply, Pattern.shift_apply] at hz ⊢
  have e := h (u * x⁻¹) _ hu ((mul_pos_iff_of_pos_left (scale_pos x)).mp hz)
  rw [show u * x⁻¹ * (x * z / y) = u * z * y⁻¹ by simp [div_eq_mul_inv, mul_assoc], scale_mul, scale_inv,
      Pattern.toProfile_apply, ← div_eq_mul_inv (scale u), div_div_eq_mul_div] at e
  simpa only [mul_comm (scale x)] using e

theorem Caps.shift_pattern (h : Caps A B a.toProfile) (x y) :
    Caps (A.right x) (B.right y) (a.shift x y).toProfile := by
  intro u z hu hz
  rw [Pattern.toProfile_apply, Pattern.shift_apply, Profile.right_apply, Profile.right_apply,
    ← inv_mul_le_iff₀ (scale_pos x), ← mul_assoc, mul_comm _ (scale u),
    ← scale_inv, ← scale_mul]
  rw [Profile.right_apply] at hz
  rw [show u * z * y⁻¹ = u * x⁻¹ * (x * z / y) by simp [div_eq_mul_inv, mul_assoc]] at hz ⊢
  exact h _ _ hu hz

end Contact

end OAI.NumberTheory.Langlands.FundamentalCurve
