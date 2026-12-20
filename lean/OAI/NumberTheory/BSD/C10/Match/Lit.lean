module

public import OAI.NumberTheory.BSD.C10.Match.CapsTransport
public import OAI.NumberTheory.BSD.C10.Project.Sound
public import OAI.NumberTheory.BSD.C10.Variation.GoodRank
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

/-!
# Capped endpoints through a vertical realization

Single-target penalty agreement is enough to read the degree at
the endpoints and see their rank derivatives are sharp.
-/

public section
namespace OAI.NumberTheory.BSD.C10.XStage

open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage QHerm
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

variable {e : Engine} {M : Stage} [M.Tensor] [M.Full] {c : Carrier e.L M}
    {I : Idx} [Nonempty I] {Ω : Sample} {E : e.External} {A : e.L.Obj}

structure Lit (s : XStage I Ω) (π : c.Profile)
    (i : Formula e s.cfg E → (c.cube I A).Cut) : Prop where
  sound : π.Sound
  reg (V) : (π.D I A).reg (i V)
  cost (x V t u) : π.F I A x (i V) t u = s.F 0 x V t u

namespace Caps
variable {s : XStage I Ω} {π : c.Profile}
    {m : QHerm I → ℝ} {K T : Formula e s.cfg E}
    (h : s.Caps m K T)
    {i : Formula e s.cfg E → (c.cube I A).Cut}
    (l : s.Lit π i)
include h l

theorem ends (x : QCol I) :
    CapEnds len (π.W I A x) (i K) (i T) (fderiv ℝ m 0 (rankOne x)) (e.a * ‖x‖^2) :=
  (h.cap_zero x).transport i (l.cost x)

theorem d_lo : -(fderiv ℝ m 0) = innerSL ℝ ((π.D I A).d (i K)) := by
  apply ContinuousLinearMap.ext_on (s := Set.range rankOne) (by
    rw [span_range_rankOne]; exact dense_univ)
  rintro _ ⟨x, rfl⟩
  change -(fderiv ℝ m 0 (rankOne x)) = ⟪(π.D I A).d (i K), rankOne x⟫
  rw [inner_rankOne, neg_eq_iff_eq_neg]
  exact tendsto_nhds_unique (h.ends l x).lo (l.sound.cap I A x (l.reg K))

theorem d_hi : (π.D I A).d (i T) = 0 := by
  apply QHerm.ext_eval
  intro x
  rw [eval_zero, ← neg_eq_zero]
  exact tendsto_nhds_unique (l.sound.cap I A x (l.reg T)) (h.ends l x).hi

theorem deriv (X : QHerm I) :
    fderiv ℝ m 0 X = ⟪(π.D I A).d (i T) - (π.D I A).d (i K), X⟫ := by
  rw [h.d_hi l, zero_sub, inner_neg_left, ← neg_eq_iff_eq_neg]
  exact DFunLike.congr_fun (h.d_lo l) X

theorem line_lo (hm : GoodRank m) (X : QHerm I) :
    HasLineDerivAt ℝ (fun Z => s.rho Z K) ⟪(π.D I A).d (i K), X⟫ 0 X := by
  have hd := h.hasFDerivAt_lo hm.eventually_diff.self_of_nhds
  rw [h.d_lo l] at hd
  exact hd.hasLineDerivAt X

theorem line_hi (X : QHerm I) :
    HasLineDerivAt ℝ (fun Z => s.rho Z T) ⟪(π.D I A).d (i T), X⟫ 0 X := by
  rw [h.d_hi l, inner_zero_left]
  exact h.hasFDerivAt_hi.hasLineDerivAt X

end Caps
end OAI.NumberTheory.BSD.C10.XStage
