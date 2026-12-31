module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.Score2.SbScore2
public import OAI.NumberTheory.Langlands.ProxDefs
import OAI.NumberTheory.Langlands.Degree.Prox
import OAI.NumberTheory.Langlands.ProxTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTensor

/-!
# Proximal points in arithmetic

In total units; tensor product formula from finite tilted HN, and
convergence when finite cuts are dense.
-/

public section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

variable {R : Arith}

section Dense
variable [Coherent R] [IsDense R] (A : R.Bundle)

theorem dense_cost (hA : A.hn.L2) : Dense {x | A.degree.cost x ≠ ⊤} :=
  A.degree.dense_cost hA (A.dense.mono (fun _ ↦ d_ne_bot.mpr))

theorem tendsto_proxAt (hA : A.hn.L2) (x : Score2 A.Cut) :
    Tendsto (fun t ↦ A.degree.proxAt t x) (𝓝[>] 0) (𝓝 x) :=
  A.degree.tendsto_proxAt hA (A.dense.mono (fun _ ↦ d_ne_bot.mpr)) x

end Dense

theorem hn_l2_tensor [Compatible R] (A B : R.Bundle)
    (hA : A.hn.L2) (hB : B.hn.L2) : (A.tensor B).hn.L2 := by
  rw [A.hn_tensor B]
  exact Score.L2.tensor (Sb.pair A.gen B.gen) hA hB

variable [Ambient R] (A B : R.Bundle)

theorem proxAt_tensor (hA : A.hn.L2) (hB : B.hn.L2)
    {t : ℝ} (ht : 0 < t) (x : Score2 A.Cut) (y : Score2 B.Cut) :
    (A.tensor B).degree.proxAt t (x.tensor y) =
      (A.degree.proxAt t x).tensor (B.degree.proxAt t y) := by
  refine (Sb.pair A.gen B.gen).proxAt_tensor_of_dense hA hB
    (A.hn_l2_tensor B hA hB) (Score2.dense_finiteStep.prod Score2.dense_finiteStep) ?_ ht x y
  intro x y hxy
  have h := A.hn_tilt_tensor B (.cons (tensorScore x y) .nil)
    (by simpa using hxy.1) (by simpa using hxy.2)
  rw [tilt_cons, tilt_cons, tilt_cons, tilt_nil, tilt_nil, tilt_nil] at h
  exact h

theorem cost_tensor (hA : A.hn.L2) (hB : B.hn.L2)
    (x : Score2 A.Cut) (y : Score2 B.Cut) :
    (A.tensor B).degree.cost (x.tensor y) =
      ↑B.rank * A.degree.cost x + ↑A.rank * B.degree.cost y -
        ↑(A.deg * y.mean + B.deg * x.mean : ℝ) := by
  have h := (Sb.pair A.gen B.gen).cost_tensor_of_proxAt hA hB
    (A.hn_l2_tensor B hA hB) x y fun _ ht ↦ A.proxAt_tensor B hA hB ht x y
  have he (C : R.Bundle) : C.degree.total = C.deg := by
    rw [← EReal.coe_eq_coe_iff, Degree.coe_total, degree_apply, d_top]
  rw [Sb.rk_top, Sb.rk_top, he, he] at h
  exact h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
