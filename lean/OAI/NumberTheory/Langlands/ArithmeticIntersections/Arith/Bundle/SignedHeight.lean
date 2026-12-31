module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.Score.SbScore
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompatibleOf
import OAI.NumberTheory.Langlands.TiltQuotePassive

/-!
# Signed heights on products

Formula and upper semicontinuity after neutral padding, for bounded
scores in any bundles. Degree sign throughout (negative of height),
in total units.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

variable {R : Arith} [Ambient R] (A B : R.Bundle)

private lemma quote_hn {F : Score A.Cut} {G : Score B.Cut}
    (hf : F.FiniteStep) (hg : G.FiniteStep) :
    ((A.tensor B).degree + (F.tensor G).degree).hn =
      (A.degree + F.degree).hn.tensor (B.degree + G.degree).hn := by
  have h := A.hn_tilt_tensor B (.cons (tensorScore F G) .nil) (by simpa) (by simpa)
  erw [tilt_cons, tilt_cons, tilt_cons, tilt_nil, tilt_nil, tilt_nil] at h
  exact h

lemma lovasz_tensor_bounded {F : Score A.Cut} {G : Score B.Cut}
    (hf : F.Bounded) (hg : G.Bounded) :
    (A.tensor B).degree.lovasz (F.tensor G) =
      A.degree.lovasz F * ↑B.rank + B.degree.lovasz G * ↑A.rank +
      ↑(A.degree.total * G.mean + B.degree.total * F.mean) := by
  have := (Sb.pair A.gen B.gen).lovasz_tensor_bounded (fun hx hy => A.quote_hn B hx hy) hf hg
  rw [Sb.rk_top, Sb.rk_top] at this
  exact this


lemma lovasz_tensor_zero_bounded {F : Score A.Cut} (hf : F.Bounded) (hb : B.Neutral) :
    (A.tensor B).degree.lovasz (F.tensor (0 : Score B.Cut)) =
      A.degree.lovasz F * ↑B.rank := by
  have bt : B.degree.total = 0 := by
    rw [← B.degree.mean_hn, show B.degree.hn = 0 by exact hn_eq_zero.mpr hb]
    exact Score.mean_zero
  rw [A.lovasz_tensor_bounded B hf Score.finiteStep_zero.bounded, Score.mean_zero, bt,
    Degree.lovasz_zero]
  simp

lemma lovasz_passive_bound {F : Score A.Cut}
    {M : ℝ} (hm : 0 ≤ M) (hf : F.InRange (-M) M)
    {s : ℝ} (hs : A.degree.lovasz F < ↑s) :
    ∃ C, 0 ≤ C ∧ ∀ B : R.Bundle, B.Neutral →
      ∀ Y : Score (A.tensor B).Cut, Y.InRange (-M) M →
        (A.tensor B).degree.lovasz Y ≤
          ↑(B.rank * s + C * Y.d1 (F.tensor (0 : Score B.Cut))) := by
  obtain ⟨C,hc,h⟩ := Degree.lovasz_passive_bound.{0} A.degree hm hf hs
  refine ⟨C,hc, fun B hb Y hy => ?_⟩
  let P := Sb.pair A.gen B.gen
  rw [Score.tensor, P.tensor_zero]
  have be : B.rank = P.leftHom.scale := by rw [P.leftHom_scale, Sb.rk_top]; rfl
  rw [be]
  refine h P.leftHom (A.tensor B).degree (fun X hx => ?_) hy
  have r := A.quote_hn B hx Score.finiteStep_zero
  rw [Score.degree_zero, add_zero, show B.degree.hn = 0 by exact hn_eq_zero.mpr hb,
    Score.tensor, P.tensor_zero, Score.tensor, P.tensor_zero] at r
  exact r

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
