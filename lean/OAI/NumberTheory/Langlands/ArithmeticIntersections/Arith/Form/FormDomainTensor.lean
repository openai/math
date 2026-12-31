module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDomain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormOperations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Tensor products preserve pole domains

Consequently exact scaling of pole and edistance in the finite case.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

open scoped Ac

variable {R : Arith} {P Q S : R.G} {L I : Form P} {M : Form Q} {f : Mor P Q}

namespace IsDomain

theorem wr (h : L.IsDomain M f I) (N : Form S) :
    (L.tensor N).IsDomain (M.tensor N) (f ▷ₐ S) (I.tensor N) := by
  rw [← L.form_rep, ← M.form_rep] at h
  rw [← L.form_rep, ← M.form_rep, ← N.form_rep,
    Bundle.tensor_form, Bundle.tensor_form]
  apply ((h.rat.wr N.rep).isDomain_iff (by
    rw [← Bundle.tensor_form]
    exact tensor_mono h.le le_rfl)).mpr
  rw [Bundle.shadow_tensor _ _ h.le le_rfl, h.shadow_eq, Bundle.shadow_self, Sb.tensor_top,
    h.rat.domain_wr]

theorem wl (h : L.IsDomain M f I) (N : Form S) :
    (N.tensor L).IsDomain (N.tensor M) (S ◁ₐ f) (N.tensor I) := by
  rw [← L.form_rep, ← M.form_rep] at h
  rw [← L.form_rep, ← M.form_rep, ← N.form_rep,
    Bundle.tensor_form, Bundle.tensor_form]
  apply ((h.rat.wl N.rep).isDomain_iff (by
    rw [← Bundle.tensor_form]
    exact tensor_mono le_rfl h.le)).mpr
  rw [Bundle.shadow_tensor _ _ le_rfl h.le, h.shadow_eq, Bundle.shadow_self, Sb.top_tensor,
    h.rat.domain_wl]

end IsDomain

theorem pole_wr (hf : L.pole M f < ⊤) (N : Form S) :
    (L.tensor N).pole (M.tensor N) (f ▷ₐ S) =
      ENNReal.ofReal (R.rank S) * L.pole M f := by
  obtain ⟨I, hi⟩ := exists_domain hf
  rw [(hi.wr N).pole_eq, hi.pole_eq, deg_tensor, deg_tensor, add_sub_add_left_eq_sub,
    ← sub_mul, mul_comm, ENNReal.ofReal_mul (R.rank_nonneg _)]

theorem pole_wl (hf : L.pole M f < ⊤) (N : Form S) :
    (N.tensor L).pole (N.tensor M) (S ◁ₐ f) =
      ENNReal.ofReal (R.rank S) * L.pole M f := by
  obtain ⟨I, hi⟩ := exists_domain hf
  rw [(hi.wl N).pole_eq, hi.pole_eq, deg_tensor, deg_tensor, add_sub_add_right_eq_sub,
    ← mul_sub, ENNReal.ofReal_mul (R.rank_nonneg _)]

theorem pole_zero_rank (h : R.rank P = 0) : L.pole M f = 0 := by
  rw [(R.rank_eq_zero.mp h).eq_from f]
  exact pole_eq_zero.mpr (integral_zero ..)

theorem pole_wr_le (L : Form P) (M : Form Q) (N : Form S) (f : Mor P Q) :
    (L.tensor N).pole (M.tensor N) (f ▷ₐ S) ≤
      ENNReal.ofReal (R.rank S) * L.pole M f := by
  rcases (R.rank_nonneg S).eq_or_lt with h | h
  · rw [pole_zero_rank (by rw [R.rank_tensor, ← h, mul_zero])]
    exact zero_le
  rcases (le_top (a := L.pole M f)).eq_or_lt with e | lt
  · rw [e, ENNReal.mul_top (ENNReal.ofReal_pos.mpr h).ne']
    exact le_top
  · exact (pole_wr lt N).le

theorem pole_wl_le (L : Form P) (M : Form Q) (N : Form S) (f : Mor P Q) :
    (N.tensor L).pole (N.tensor M) (S ◁ₐ f) ≤
      ENNReal.ofReal (R.rank S) * L.pole M f := by
  rcases (R.rank_nonneg S).eq_or_lt with h | h
  · rw [pole_zero_rank (by rw [R.rank_tensor, ← h, zero_mul])]
    exact zero_le
  rcases (le_top (a := L.pole M f)).eq_or_lt with e | lt
  · rw [e, ENNReal.mul_top (ENNReal.ofReal_pos.mpr h).ne']
    exact le_top
  · exact (pole_wl lt N).le

theorem edist_tensor_right (h : edist L I < ⊤) (N : Form S) :
    edist (L.tensor N) (I.tensor N) = ENNReal.ofReal (R.rank S) * edist L I := by
  rw [edist_eq, edist_eq, mul_add]
  simpa only [tMap_aid] using congrArg₂ (· + ·)
    (pole_wr (edist_lt_top.mp h) N)
    (pole_wr (edist_lt_top.mp ((edist_comm I L).trans_lt h)) N)

theorem edist_tensor_left (h : edist L I < ⊤) (N : Form S) :
    edist (N.tensor L) (N.tensor I) = ENNReal.ofReal (R.rank S) * edist L I := by
  rw [edist_eq, edist_eq, mul_add]
  simpa only [tMap_aid] using congrArg₂ (· + ·)
    (pole_wl (edist_lt_top.mp h) N)
    (pole_wl (edist_lt_top.mp ((edist_comm I L).trans_lt h)) N)

theorem edist_tensor_right_le (L I : Form P) (N : Form S) :
    edist (L.tensor N) (I.tensor N) ≤ ENNReal.ofReal (R.rank S) * edist L I := by
  rw [edist_eq, edist_eq, mul_add]
  simpa only [tMap_aid] using add_le_add (pole_wr_le L I N (aid _)) (pole_wr_le I L N (aid _))

theorem edist_tensor_left_le (L I : Form P) (N : Form S) :
    edist (N.tensor L) (N.tensor I) ≤ ENNReal.ofReal (R.rank S) * edist L I := by
  rw [edist_eq, edist_eq, mul_add]
  simpa only [tMap_aid] using add_le_add (pole_wl_le L I N (aid _)) (pole_wl_le I L N (aid _))

theorem glb_tensor {T} (h : IsGLB {L, I} T) (N : Form S) :
    IsGLB {L.tensor N, I.tensor N} (T.tensor N) := by
  rw [← domain_aid_iff] at h ⊢
  simpa only [tMap_aid] using h.wr N

theorem tensor_glb {T} (h : IsGLB {L, I} T) (N : Form S) :
    IsGLB {N.tensor L, N.tensor I} (N.tensor T) := by
  rw [← domain_aid_iff] at h ⊢
  simpa only [tMap_aid] using h.wl N

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form
