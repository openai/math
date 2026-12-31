module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.RampHit

/-!
# Switch targets at a fee via common majorant
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Target.Good

open Arith

variable {R : Arith} {X : R.Bundle} {F : GField} {u v w : Target F X}

def Fits (u v : Target F X) : Prop :=
  ∀ k g, ∀ i ∈ Set.Ioc (0:ℝ) 1, u.level k g i ≤ v.level k g i

theorem mass (hu : u.Good) :
    u.mass = rk (u.level 0 1 (1/2)) := by
  obtain ⟨b,h⟩ := hu.affine
  have he := h 0 1 (1/2) (by constructor <;> norm_num)
  simp only [sub_self, zero_mul, add_zero] at he
  exact he.symm

theorem mass_le (hu : u.Good) (hv : v.Good) (h : Fits u v) : u.mass ≤ v.mass := by
  rw [hu.mass, hv.mass]
  exact rk_mono (h _ _ _ (by constructor <;> norm_num))

variable [LMS.RevalueAPI.{0}] [Full R] [HaveCanSpec] [EvalRank]
  {p : Nat.Primes} {ι : F →+* Cp p} {r : Request F}
  {o : R.Place} {s : Stream p o X} {e : o.Eval} {a : Scope}

theorem switch (hu : u.Good) (hv : v.Good) (hw : w.Good)
    (huw : Fits u w) (hvw : Fits v w)
    {hx} (hc : s.Meets e hx ι r u a 0) :
    s.Meets e hx ι r v a (w.mass - u.mass + (w.mass - v.mass)) := by
  have a₁ := hu.mass_le hw huw
  have a₂ := hv.mass_le hw hvw
  refine ⟨hc.close, ?_, ?_⟩
  · intro y t hy ht
    rw [hc.rk_eq hy ht, ← mul_sub, abs_mul, abs_of_nonneg ht.1]
    apply mul_le_mul_of_nonneg_left _ ht.1
    change |u.mass - v.mass| ≤ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro y k g d t hy hk hi ht hd i hpi
    have hu' := hu.ramp k g
    have hw' := hw.ramp k g
    let z : Screen e X hx := ⟨(w.ramp k g).pt e hx t⟩
    have rz : rk z = t * w.mass := by
      change X.rank * rk ((w.ramp k g).pt e hx t) = _
      rw [hw'.rank e hx ht.1, mul_div_cancel₀ _ hx.ne']
      rfl
    have b {v : Target F X} (h : Fits v w) (j) (hj : j ∈ Set.Ioc (0:ℝ) 1) :
        (v.schedule e hx).strip k g j (j*t) ≤ z :=
      (e.pt_mono (o.canSpec.monotone_strip 0 (j*t) X (h k g j hj))).trans
        ((hw'.pt_le_iff e hx ht.1).mp le_rfl j hj)
    have le : s.display e hx y t ≤ z := by
      have h : a.Touch r ι k g y t := ⟨hy,hk,ht,d,hi,hd⟩
      change s.act e hx y t ≤ z.val
      rw [Stream.Meets.hit hc hu h]
      exact (hu'.pt_le_iff e hx ht.1).mpr (b huw)
    apply (gap_mono_left (b hvw i hpi) _).trans
    rw [gap_eq, sup_eq_left.mpr le, rz, hc.rk_eq hy ht, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sub_nonneg.mpr a₂)) ht.1

end Target.Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
