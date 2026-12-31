module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderBook

/-!
# Bright charges

Single primaries and sibling gaps, from glider geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

namespace Bright
variable {x y : K}

theorem shadow (h : Bright x) : ∃ r, Shadows x r ∧ r ≠ 0 :=
  let ⟨⟨_,hx⟩, hx'⟩ := h
  ⟨_,hx,fun e => hx' (e ▸ hx)⟩

theorem of_shadow {r : ℝ} (h : Shadows x r) (ne : r ≠ 0) : Bright x :=
  ⟨h.limited, fun g => ne (h.uniq g)⟩

theorem mul (h : Bright x) (g : Bright y) : Bright (x*y) :=
  let ⟨_,hx,n⟩ := h.shadow
  let ⟨_,hy,m⟩ := g.shadow
  of_shadow (hx.mul hy) (mul_ne_zero n m)

theorem exactPrice (h : Bright x) : ExactPrice 0 x :=
  let ⟨_,hx,n⟩ := h.shadow
  hx.exactPrice n

end Bright

variable [Request] [Design] [Forecast] {f : Gateway}

namespace Geometry
open J

theorem clear_single (g : Geometry f) (j : f.Glider) :
    Bright (f.charge j) ∧ ExactPrice 0 ((f.g j).freq / (f.c.G * f.c.mz)) := by
  have l : LocalWord f.toKiosk j.1 (Finsupp.single j 1) :=
    fun i hi => by
      by_cases e : i = j
      · exact congrArg _ e
      · exact (hi (Finsupp.single_eq_of_ne e)).elim
  have len : Word.len (Finsupp.single j 1) ≤ f.c.m.v 242.1 := by
    rw [Word.len_single]
    exact f.c.m.pos (by decide +kernel)
  simpa only [Word.single_dot, one_smul] using g.clear l len (by simp)

theorem charge_gap (g : Geometry f) {j k : f.Glider} (ne : j ≠ k) (same : j.1 = k.1) :
    Bright (f.charge j - f.charge k) := by
  have l : LocalWord f.toKiosk j.1 (Finsupp.single j 1 - Finsupp.single k 1) := by
    intro i hi
    by_cases e : i = j
    · exact congrArg _ e
    by_cases d : i = k
    · exact (congrArg _ d).trans same.symm
    exfalso
    exact hi (by rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne e, Finsupp.single_eq_of_ne d, sub_self])
  have len : Word.len (Finsupp.single j 1 - Finsupp.single k 1) ≤ f.c.m.v 242.1 := by
    refine (Word.len_sub_le ..).trans ?_
    rw [Word.len_single, Word.len_single]
    exact f.c.m.one_lt (by decide +kernel)
  have nz : Finsupp.single j (1 : ℤ) - Finsupp.single k 1 ≠ 0 := by
    intro e
    have h := DFunLike.congr_fun (sub_eq_zero.mp e) j
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne ne] at h
    contradiction
  simpa only [Word.sub_dot, Word.single_dot, one_smul] using (g.clear l len nz).1

end Geometry

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider
