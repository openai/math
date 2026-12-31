module

public import OAI.NumberTheory.Langlands.CForm.COperations

/-! Violation gap and integral arrows for completed forms. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac ENNReal
open Filter Topology

universe u
variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C} {A B D : FB C}

namespace CForm
open Geometry.Langlands.Finish EBT

variable {S : FG C} {x x' : CForm P} {y y' : CForm Q} {z : CForm R}

def violation (f : Mor P Q) (x : CForm P) (y : CForm Q) :=
  egap (push f x y) y

def Integral (x : CForm P) (y : CForm Q) (f : Mor P Q) :=
  violation f x y = 0

@[fun_prop] theorem continuous_violation {W : Type*} [TopologicalSpace W]
    (f : Mor P Q) {u : W → CForm P} {v : W → CForm Q}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t ↦ violation f (u t) (v t)) := by unfold violation; fun_prop

theorem closed_integral {W : Type*} [TopologicalSpace W]
    {f : Mor P Q} {u : W → CForm P} {v : W → CForm Q}
    (hu : Continuous u) (hv : Continuous v) :
    IsClosed {t | Integral (u t) (v t) f} :=
  isClosed_eq (continuous_violation f hu hv) continuous_const

@[simp] theorem integral_mk (L : LForm P) (M : LForm Q) (f : Mor P Q) :
    Integral (mk L) (mk M) f ↔ L.Integral M f := by
  simp [Integral, violation, LForm.push_le, LForm.egap_eq_zero]

section
variable (f : Mor P Q) (x : CForm P) (y : CForm Q)

theorem violation_pull : violation f x y = egap x (pull f x y) := by
  refine ind₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp [violation, LForm.egap_pull_eq_push]

theorem le_push : y ≤ push f x y := by
  refine ind₂ x y (isClosed_le (by fun_prop) (by fun_prop)) ?_
  simp [LForm.le_push]

theorem pull_le : pull f x y ≤ x := by
  refine ind₂ x y (isClosed_le (by fun_prop) (by fun_prop)) ?_
  simp [LForm.pull_le]

theorem integral_push : Integral x (push f x y) f := by
  refine ind₂ x y (closed_integral (by fun_prop) (by fun_prop)) ?_
  simp [LForm.integral_push]

theorem integral_pull : Integral (pull f x y) y f := by
  refine ind₂ x y (closed_integral (by fun_prop) (by fun_prop)) ?_
  simp [LForm.integral_pull]

theorem push_seq_le (g : Mor Q R) (z : CForm R) :
    push (f ≫ₐ g) x z ≤ push g (push f x y) z := by
  refine ind₃ x y z (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro L M N
  simp only [push_mk, mk_le]
  exact (LForm.push_le ..).mpr ⟨(LForm.integral_push f L M).seq (LForm.integral_push ..),
    LForm.le_push _ _ _⟩

theorem violation_seq (g : Mor Q R) (z : CForm R) :
    violation (f ≫ₐ g) x z ≤ violation f x y + violation g y z := by
  refine (egap_mono (push_seq_le f x y g z) le_rfl).trans
    ((egap_triangle _ (push g y z) _).trans (add_le_add ?_ le_rfl))
  simpa [violation] using egap_push g (push f x y) y z z

theorem violation_aid (x' : CForm P) : violation (aid P) x x' = egap x x' := by
  refine ind₂ x x' (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro L M
  have : LForm.push (aid P) L M = L ⊔ M :=
    eq_of_forall_ge_iff fun _ ↦ by rw [LForm.push_le, ← LForm.le_iff, sup_le_iff]
  simp [violation, this]

theorem integral_aid (x' : CForm P) : Integral x x' (aid P) ↔ x ≤ x' := by
  rw [Integral, violation_aid, egap_zero]

theorem integral_zero : Integral x y 0 := by
  refine ind₂ x y (closed_integral (by fun_prop) (by fun_prop)) ?_
  simp [LForm.integral_zero]

theorem violation_sub (g : Mor P Q) :
    violation (f - g) x y ≤ violation f x y + violation g x y := by
  have h : push (f - g) x y ≤ push f x y ⊔ push g x y := by
    refine ind₂ x y (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro L M
    simp only [push_mk, sup_mk, mk_le]
    exact (LForm.push_le ..).mpr ⟨((LForm.integral_push f L M).mono le_rfl le_sup_left).sub
      ((LForm.integral_push g L M).mono le_rfl le_sup_right),
      (LForm.le_push _ _ _).trans le_sup_left⟩
  refine (egap_mono h le_rfl).trans ?_
  simpa [violation] using egap_sup₂ (push f x y) (push g x y) y y

end

variable {f : Mor P Q}

theorem Integral.seq {g : Mor Q R} (h : Integral x y f) (k : Integral y z g) :
    Integral x z (f ≫ₐ g) :=
  le_zero_iff.mp ((violation_seq f x y g z).trans_eq (by rw [h, k, add_zero]))

theorem Integral.mono (h : Integral x y f) (hx : x' ≤ x) (hy : y ≤ y') : Integral x' y' f := by
  simpa using (((integral_aid ..).mpr hx).seq h).seq ((integral_aid ..).mpr hy)

theorem Integral.sub {g : Mor P Q} (h : Integral x y f) (k : Integral x y g) :
    Integral x y (f - g) :=
  le_zero_iff.mp ((violation_sub f x y g).trans_eq (by rw [h, k, add_zero]))

theorem Integral.neg (h : Integral x y f) : Integral x y (-f) := by
  simpa using (integral_zero x y).sub h

theorem Integral.add {g : Mor P Q} (h : Integral x y f) (k : Integral x y g) :
    Integral x y (f + g) := by simpa using h.sub k.neg

theorem Integral.push_eq (h : Integral x y f) : push f x y = y :=
  le_antisymm (egap_zero.mp h) (le_push ..)

theorem Integral.pull_eq (h : Integral x y f) : pull f x y = x :=
  le_antisymm (pull_le ..) (egap_zero.mp ((violation_pull ..).symm.trans h))

theorem push_le : push f x y ≤ y' ↔ Integral x y' f ∧ y ≤ y' :=
  ⟨fun h ↦ ⟨(integral_push ..).mono le_rfl h, (le_push ..).trans h⟩,
   fun ⟨h,k⟩ ↦ (mono_push f le_rfl k).trans_eq h.push_eq⟩

theorem le_pull : x' ≤ pull f x y ↔ x' ≤ x ∧ Integral x' y f :=
  ⟨fun h ↦ ⟨h.trans (pull_le ..), (integral_pull ..).mono h le_rfl⟩,
   fun ⟨h,k⟩ ↦ k.pull_eq.symm.le.trans (mono_pull f h le_rfl)⟩

theorem integral_sup : Integral (x ⊔ x') y f ↔ Integral x y f ∧ Integral x' y f := by
  refine (and_iff_right (le_refl (x ⊔ x'))).symm.trans ?_
  rw [← le_pull, sup_le_iff, le_pull, le_pull,
    and_iff_right le_sup_left, and_iff_right le_sup_right]

theorem integral_inf : Integral x (y ⊓ y') f ↔ Integral x y f ∧ Integral x y' f := by
  refine (and_iff_left (le_refl (y ⊓ y'))).symm.trans ?_
  rw [← push_le, le_inf_iff, push_le, push_le,
    and_iff_left inf_le_left, and_iff_left inf_le_right]

@[simp] theorem violation_eshift (f : Mor P Q) (x : CForm P) (y : CForm Q) (t : ℝ) :
    violation f (eshift x t) (eshift y t) = violation f x y := by simp [violation, push_eshift]

@[simp] theorem integral_eshift (t : ℝ) : Integral (eshift x t) (eshift y t) f ↔ Integral x y f := by
  simp [Integral]

@[elab_as_elim] theorem ind_integral {p : CForm P → CForm Q → Prop}
    (h : Integral x y f)
    (cl : IsClosed {a : CForm P × CForm Q | p a.1 a.2})
    (ih : ∀ L M, LForm.Integral L M f → p (mk L) (mk M)) : p x y := by
  rw [← h.push_eq]
  refine ind₂ x y ?_ ?_
  · exact cl.preimage (continuous_fst.prodMk (continuous_push f continuous_fst continuous_snd))
  · intro L M
    rw [push_mk]
    exact ih _ _ (LForm.integral_push _ _ _)

end CForm
end OAI.NumberTheory.Langlands
