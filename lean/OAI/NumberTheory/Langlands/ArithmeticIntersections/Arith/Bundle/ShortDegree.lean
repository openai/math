module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
public import OAI.NumberTheory.Langlands.Mor.SatMono

/-!
# Degree in short exact sequences

The degree agrees exactly in a saturated subbundle and the quotient bundle.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} (A B : R.Bundle) {f : Mor A.obj B.obj}

lemma isSat_range (h : f.SatMono) : B.IsSat (A.map B f).range f.range :=
  ⟨A.fiber_range B _, h.bundle⟩

lemma satMono_of_short (C : R.Bundle) {g : Mor B.obj C.obj}
    (h : ShortExactA f g) : f.SatMono :=
  ⟨h.monic, by rw [h.exact.range]; exact (B.isSat_ker C g).2⟩

lemma d_range (h : f.SatMono) : B.d (A.map B f).range = A.deg := by
  rw [(A.isSat_range B h).d_eq, R.deg_range_of_monic h.monic]
  rfl

lemma rational_push_iff (h : f.Monic) (X : A.Cut) :
    B.Rational ((A.map B f).push X) ↔ A.Rational X := by
  refine ⟨fun hx => ?_, fun hx => hx.push _ _⟩
  have := hx.pull A f
  rwa [((A.monic_map_iff B f).mpr h).pull_push] at this

lemma rational_pull_iff (h : f.Epic) (Y : B.Cut) :
    A.Rational ((A.map B f).pull Y) ↔ B.Rational Y := by
  refine ⟨fun hy => ?_, fun hy => hy.pull _ _⟩
  have := hy.push B f
  rwa [(A.epic_map B h).push_pull] at this

lemma sat_push (h : f.SatMono) {X : A.Cut} (hx : A.Rational X) :
    B.sat ((A.map B f).push X) = f.push (A.sat X) := by
  have hy := hx.push B f
  have hr : B.sat ((A.map B f).push X) ≤ f.range := by
    rw [(A.isSat_range B h).le_iff, hy.fiber_sat]
    exact Mor.push_le_range ..
  rw [← inf_eq_left.mpr hr, ← Mor.push_pull, ← hy.sat_pull A f,
    ((A.monic_map_iff B f).mpr h.monic).pull_push]

lemma d_push (h : f.SatMono) (X : A.Cut) :
    B.d ((A.map B f).push X) = A.d X := by
  by_cases hx : A.Rational X
  · rw [(hx.push B f).d_eq, hx.d_eq, A.sat_push B h hx, R.deg_push_of_monic h.monic]
  · rw [d_eq_bot.mpr hx, d_eq_bot, A.rational_push_iff B h.monic]
    exact hx

lemma d_pull (h : f.Epic) (Y : B.Cut) :
    A.d ((A.map B f).pull Y) = A.d (A.map B f).ker + B.d Y := by
  by_cases hy : B.Rational Y
  · rw [(hy.isSat_pull A f).d_eq, R.deg_pull_of_epic h, (A.isSat_ker B f).d_eq, hy.d_eq,
      EReal.coe_add]
  · rw [d_eq_bot.mpr hy, EReal.add_bot, d_eq_bot, A.rational_pull_iff B h]
    exact hy

lemma satMono_of_isIso (h : f.IsIso) : f.SatMono := by
  refine ⟨h.monic, ?_⟩
  rw [h.epic.range, ← B.sat_top]
  exact B.rational_top.isSat.2

lemma d_pull_short (C : R.Bundle) {g : Mor B.obj C.obj}
    (h : ShortExactA f g) (Z : C.Cut) :
    B.d ((B.map C g).pull Z) = (A.deg : EReal) + C.d Z := by
  rw [B.d_pull C h.epic, (B.isSat_ker C g).d_eq, ← h.exact.range, R.deg_range_of_monic h.monic]
  rfl

namespace Rational

variable {A} {X : A.Cut} (h : A.Rational X)
include h

lemma satMono_incl : (A.sat X).incl.SatMono :=
  ⟨(A.sat X).incl_monic, by rw [Sb.range_incl]; exact h.isSat.2⟩

lemma d_eq_subbundle : A.d X = h.subbundle.deg := h.d_eq

lemma d_incl_push (U : Sb X.obj) :
    A.d (X.incl.push U) = h.subbundle.d U := by
  simpa only [h.subbundle_map] using h.subbundle.d_push A h.satMono_incl U

lemma d_proj_pull (V : Sb X.quot) :
    A.d (X.proj.pull V) = A.d X + h.quotBundle.d V := by
  simpa only [h.quotBundle_map, Sb.ker_proj] using A.d_pull h.quotBundle (A.sat X).proj_epic V

lemma quotBundle_deg : h.quotBundle.deg = A.deg - h.subbundle.deg :=
  R.deg_quot _

end Rational

/-- Liftable short exact sequence. -/
def SES (A B C : R.Bundle) (i : Mor A.gen B.gen) (p : Mor B.gen C.gen) : Prop :=
  ∃ f g, A.map B f = i ∧ B.map C g = p ∧ ShortExactA f g

lemma Rational.ses {A : R.Bundle} {X : A.Cut} (h : A.Rational X) :
    SES h.subbundle A h.quotBundle X.incl X.proj :=
  ⟨_, _, h.subbundle_map, h.quotBundle_map, (A.sat X).short⟩

namespace SES

variable {A B} {C : R.Bundle} {i : Mor A.gen B.gen} {p : Mor B.gen C.gen}
variable (h : SES A B C i p)
include h

lemma integral_in : A.Integral B i := let ⟨_, _, hi, _, _⟩ := h; ⟨_, hi⟩

lemma integral_out : B.Integral C p := let ⟨_, _, _, hp, _⟩ := h; ⟨_, hp⟩

lemma short : ShortExactA i p := by
  obtain ⟨f, g, rfl, rfl, h⟩ := h
  refine ⟨(A.monic_map_iff B _).mpr h.monic, ?_, B.epic_map C h.epic⟩
  rw [ExactA.iff_range, ← A.fiber_range, ← B.fiber_ker, h.exact.range]

lemma d_push (X : A.Cut) : B.d (i.push X) = A.d X := by
  obtain ⟨f, g, rfl, rfl, h⟩ := h
  exact A.d_push B (A.satMono_of_short B C h) X

lemma d_pull (Y : C.Cut) : B.d (p.pull Y) = (A.deg : EReal) + C.d Y := by
  obtain ⟨f, g, rfl, rfl, h⟩ := h
  exact A.d_pull_short B C h Y

lemma d_range : B.d i.range = A.deg := by
  obtain ⟨f, g, rfl, rfl, h⟩ := h
  exact A.d_range B (A.satMono_of_short B C h)

lemma rank : B.rank = A.rank + C.rank := R.rank_exact h.short

lemma deg : B.deg = A.deg + C.deg := let ⟨_, _, _, _, h⟩ := h; R.deg_exact h

lemma left (D : R.Bundle) :
    SES (D.tensor A) (D.tensor B) (D.tensor C) (D.gen ◁ₐ i) (D.gen ◁ₐ p) := by
  obtain ⟨f, g, rfl, rfl, h⟩ := h
  exact ⟨D.obj ◁ₐ f, D.obj ◁ₐ g, by rw [map_tensor, map_aid], by rw [map_tensor, map_aid],
    R.exact_left D.obj h⟩

lemma right (D : R.Bundle) :
    SES (A.tensor D) (B.tensor D) (C.tensor D) (i ▷ₐ D.gen) (p ▷ₐ D.gen) := by
  obtain ⟨f, g, rfl, rfl, h⟩ := h
  exact ⟨f ▷ₐ D.obj, g ▷ₐ D.obj, by rw [map_tensor, map_aid], by rw [map_tensor, map_aid],
    R.exact_right D.obj h⟩

end SES

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
