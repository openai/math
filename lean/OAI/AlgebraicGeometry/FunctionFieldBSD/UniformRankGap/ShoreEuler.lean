module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Shore
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassFrame
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutEuler
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# Euler comparison on a thickened curve

When A admits a subframe by r copies of B on the reduced curve, we compare
Euler characteristics at arbitrary thickness via the layers formula.
-/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open Scheme Scheme.TC

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d}
    {A B : P.X.TC}

private lemma layers (ha : P.Calm A) {n : ℕ} (hn : 0 < n) :
    P.eulerD n A = ∑ z ∈ Finset.range n,
      (P.tcD 1 A * tag (P.HD 1) (-z : ℤ)).euler (P.ι 1 ≫ P.π) := by
  obtain ⟨u,hu⟩ := ha.isBC_thin hn hn
  refine ((ha hn).vb.euler_thick P.reg_x_H P.surface.x_regular hu P.π).trans ?_
  exact Finset.sum_congr rfl (fun z _ => ((ha Nat.zero_lt_one).twist _).symm.euler_eq _)

private lemma eulerD_le [IsIntegral (P.D 1)] {r : ℕ}
    (ha : P.Calm A) (hb : P.Calm B) (h : (P.tcD 1 A).Subframe (P.tcD 1 B) r)
    {n : ℕ} (hn : 0 < n) :
    P.eulerD n A ≤ r * P.eulerD n B := by
  rw [layers ha hn, layers hb hn, Finset.mul_sum]
  have := IsProjective.comp_isClosedImmersion (P.ι 1) P.π
  exact Finset.sum_le_sum fun _ _ =>
    (h.mul (neutral_tag ..)).euler_le _ P.surface.dim_D.le

public lemma eulerD_ready {t : ℤ} (ha : P.Calm A)
    (h : (P.tcD 1 A).Ready (P.HD 1) t) (s : ℤ) {n : ℕ} (hn : 0 < n) :
    P.eulerD n (A * tag P.F.H s) ≤ A.rank * P.eulerD n (tag P.F.H (s+t)) := by
  have := P.integral_D
  refine eulerD_le (ha.tag s) (P.calm_of_neutral (neutral_tag ..)) ?_ hn
  rw [map_mul,tcD_tag,tcD_tag,add_comm,tag_add, ← rank_tcMap (P.ι 1) A]
  exact h.subframe.mul (neutral_tag ..)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
