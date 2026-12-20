module

public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.RatMul
import OAI.NumberTheory.BSD.RADCOM.C12.GraphMul
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation

/-!
# Rational and integral arrow descent

Like `Coh.RatMul`, but without assuming prior rationality on
the smaller system.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr Ob

variable [TensorPressureTheory] (W : Coh) [W.Strict] [W.Metric] [W.TiltCompat]
  {A B C : W.C.Ob} {f : W.G.Arr}

theorem rational_mul_id_iff (a : W.Bundle A) (b : W.Bundle B) (c : W.Bundle C)
    (pos : 0 < W.r C) (hf : f :ₒ W.η.ob A ⟶ W.η.ob B) :
    W.Rational (A * C) (B * C) (f * (W.η.ob C).id) ↔ W.Rational A B f := by
  refine ⟨fun h => ⟨a,b,hf,?_⟩, fun h => h.mul (W.integral_id c).rational⟩
  have eq : W.η.arr (plusMul A B C) = plusMul (W.η.ob A) (W.η.ob B) (W.η.ob C) := by
    unfold plusMul
    rwₒ [W.η.arr_pairT, W.η.arr_mul, W.η.arr_mul, W.η.arr_fstT, W.η.arr_sndT, W.η.arr_idT]
  have := h.graph.comap ((a.plus b).mul c) (plusMul_on A B C)
  rw [eq, comap_plusMul_graph hf] at this
  exact (((a.plus b).facts_mul_full c (by wt)).reg_iff pos).mp this

theorem rational_id_mul_iff (a : W.Bundle A) (b : W.Bundle B) (c : W.Bundle C)
    (pos : 0 < W.r C) (hf : f :ₒ W.η.ob A ⟶ W.η.ob B) :
    W.Rational (C * A) (C * B) ((W.η.ob C).id * f) ↔ W.Rational A B f := by
  refine ⟨fun h => ⟨a,b,hf,?_⟩, fun h => (W.integral_id c).rational.mul h⟩
  have eq : W.η.arr (mulPlus C A B) = mulPlus (W.η.ob C) (W.η.ob A) (W.η.ob B) := by
    unfold mulPlus
    rwₒ [W.η.arr_pairT, W.η.arr_mul, W.η.arr_mul, W.η.arr_fstT, W.η.arr_sndT, W.η.arr_idT]
  have := h.graph.comap (c.mul (a.plus b)) (mulPlus_on C A B)
  rw [eq, comap_mulPlus_graph _ hf] at this
  exact ((c.facts_full_mul (a.plus b) (by wt)).reg_iff pos).mp this

theorem integral_mul_id_iff (a : W.Bundle A) (b : W.Bundle B) (c : W.Bundle C)
    (pos : 0 < W.r C) (hf : f :ₒ W.η.ob A ⟶ W.η.ob B) :
    W.Integral (A * C) (B * C) (f * (W.η.ob C).id) ↔ W.Integral A B f := by
  refine ⟨fun h => ?_, fun h => h.mul (W.integral_id c)⟩
  exact (((W.rational_mul_id_iff a b c pos hf).mp h.rational).integral_mul_id c pos.ne').mp h

theorem integral_id_mul_iff (a : W.Bundle A) (b : W.Bundle B) (c : W.Bundle C)
    (pos : 0 < W.r C) (hf : f :ₒ W.η.ob A ⟶ W.η.ob B) :
    W.Integral (C * A) (C * B) ((W.η.ob C).id * f) ↔ W.Integral A B f := by
  refine ⟨fun h => ?_, fun h => (W.integral_id c).mul h⟩
  exact (((W.rational_id_mul_iff a b c pos hf).mp h.rational).integral_id_mul c pos.ne').mp h

end OAI.NumberTheory.BSD.RADCOM.Coh
