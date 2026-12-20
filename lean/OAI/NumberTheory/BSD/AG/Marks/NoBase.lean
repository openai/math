module
public import OAI.NumberTheory.BSD.AG.Marks.Core

/-!
# Basepoint-free raw pairs
-/

namespace OAI.NumberTheory.BSD

public section

variable {s t u : MarkVal}

theorem NoBase.symm (h : NoBase s t) : NoBase t s :=
  fun p => (h p).symm

theorem NoBase.one_left (t : MarkVal) : NoBase 1 t :=
  fun _ => .inl one_ne_zero

theorem NoBase.one_right (s : MarkVal) : NoBase s 1 :=
  (NoBase.one_left s).symm

theorem NoBase.pow (h : NoBase s t) (m n : ℕ) : NoBase (s^m) (t^n) :=
  fun p => (h p).imp (pow_ne_zero m) (pow_ne_zero n)

theorem NoBase.pow_left (h : NoBase s t) (m : ℕ) : NoBase (s^m) t := by
  simpa only [pow_one] using h.pow m 1

theorem NoBase.pow_right (h : NoBase s t) (n : ℕ) : NoBase s (t^n) :=
  (h.symm.pow_left n).symm

theorem NoBase.mul_left (h : NoBase s u) (h' : NoBase t u) : NoBase (s*t) u := by
  intro p
  by_cases hu : u p ≠ 0
  · exact .inr hu
  · exact .inl (mul_ne_zero ((h p).resolve_right hu) ((h' p).resolve_right hu))

theorem NoBase.mul_right (h : NoBase s t) (h' : NoBase s u) : NoBase s (t*u) :=
  (h.symm.mul_left h'.symm).symm

theorem NoBase.eq {a b : MarkVal} (h : NoBase s t)
    (hs : s*a = s*b) (ht : t*a = t*b) : a = b := by
  funext p
  rcases h p with hsp | htp
  · exact mul_left_cancel₀ hsp (congrFun hs p)
  · exact mul_left_cancel₀ htp (congrFun ht p)

theorem NoBase.isCoprime (h : NoBase s t) : IsCoprime s t := by
  classical
  refine ⟨fun p => (s p)⁻¹, fun p => if s p = 0 then (t p)⁻¹ else 0, ?_⟩
  funext p
  by_cases hp : s p = 0
  · simp [hp, (h p).resolve_left (not_not.mpr hp)]
  · simp [hp]

theorem NoBase.of_isCoprime (h : IsCoprime s t) : NoBase s t := by
  obtain ⟨a,b,hab⟩ := h
  intro p
  by_contra! hp
  have := congrFun hab p
  simp [hp.1, hp.2] at this

theorem noBase_iff_isCoprime : NoBase s t ↔ IsCoprime s t :=
  ⟨NoBase.isCoprime, NoBase.of_isCoprime⟩

end
end OAI.NumberTheory.BSD
