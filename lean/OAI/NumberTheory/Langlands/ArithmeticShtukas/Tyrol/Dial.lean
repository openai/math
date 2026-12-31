module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Angles
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Winter

/-! # The four ruler trajectories, ratios, and the splice hinge -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open Filter _root_.Topology Alps LatticeModifications Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Ruler
variable (r : Ruler) {z : Island l y} (s : z.Span)

include s
lemma raw_pos : 0 < r.raw z := by
  cases r <;> unfold raw <;> linarith only [s.pos,s.lt32,s.lt21]

lemma span_val : (r.span z).val = r.raw z := by
  unfold span thickness
  exact congrArg Subtype.val (dite_eq_left (r.raw_pos s))

lemma span_bound : (r.span z).val ≤ z.h₁ := by
  rw [span_val r s]
  cases r <;> unfold raw <;> linarith only [s.pos,s.lt32,s.lt21]
omit s

variable (x : Rise l y I)
abbrev qualified := {α // x.Adept α}

def long : qualified x :=
  ⟨r.full x, fun _ _ => rfl, fun _ h => r.span_bound h⟩

def ice : qualified x :=
  ⟨r.thin x, fun _ _ => rfl, fun _ h => r.span_bound h⟩

def wide : qualified x :=
  ⟨r.thick x, fun _ _ => rfl, fun _ h => r.span_bound h⟩

end Ruler
namespace Ratios
open Ruler

variable {x : Channel l y U V} {f : Face} (s : x.Alpine f)

include s

lemma ae : ∀ᶠ j in V.f, (x.isle j).Span := s.open'.filled.mono s.open'.span

lemma left : Tendsto (shallow.scale ∘ x.isle) V.f (𝓝 1) := s.ratio

lemma right : Tendsto (second.scale ∘ x.isle) V.f (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (left s) tendsto_const_nhds
  · filter_upwards [ae s] with j h
    exact div_le_div_of_nonneg_right h.lt32.le (deep.raw_pos h).le
  · filter_upwards [ae s] with j h
    exact (div_le_one (deep.raw_pos h)).mpr h.lt21.le

lemma tail : Tendsto (extra.scale ∘ x.isle) V.f (𝓝 0) := by
  rw [← sub_self (1 : ℝ)]
  apply (tendsto_const_nhds.sub s.ratio).congr'
  filter_upwards [ae s] with j h
  have n : (x.isle j).h₁ ≠ 0 := (deep.raw_pos h).ne'
  change 1 - _ = (_ - _) / _
  rw [sub_div,div_self n]

end Ratios
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
