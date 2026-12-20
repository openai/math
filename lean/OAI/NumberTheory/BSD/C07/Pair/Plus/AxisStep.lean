module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Width

/-!
# Steps on the diagonal

`AxisStep i d e`: tuples can differ only on the given coordinate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07

variable {κ ι : Type}

def AxisStep (i : κ) (d e : κ → ℚ) : Prop :=
  ∀ j ≠ i, d j = e j

namespace AxisStep

variable {d e g : κ → ℚ} {i : κ}

theorem refl : AxisStep i d d := fun _ _ => rfl
theorem symm (h : AxisStep i d e) : AxisStep i e d := fun j hj => (h j hj).symm
theorem trans (h : AxisStep i d e) (h' : AxisStep i e g) : AxisStep i d g :=
  fun j hj => (h j hj).trans (h' j hj)

theorem eq_of_eq (h : AxisStep i d e) (he : d i = e i) : d = e := by
  funext j
  by_cases hj : j = i
  · rwa [hj]
  · exact h j hj

theorem le_of_le (h : AxisStep i d e) (he : d i ≤ e i) : d ≤ e := by
  intro j
  by_cases hj : j = i
  · rwa [hj]
  · exact (h j hj).le

theorem comp {k : ι} {f : ι → κ} (h : AxisStep (f k) d e) (hf : Function.Injective f) :
    AxisStep k (d ∘ f) (e ∘ f) :=
  fun j hj => h (f j) (hf.ne hj)

theorem comp_eq {f : ι → κ} (h : AxisStep i d e) (hi : i ∉ Set.range f) :
    d ∘ f = e ∘ f :=
  funext fun j => h (f j) (fun g => hi ⟨_,g⟩)

theorem comp_symm (h : AxisStep i d e) (f : κ ≃ ι) :
    AxisStep (f i) (d ∘ f.symm) (e ∘ f.symm) := by
  apply comp _ f.symm.injective
  rwa [f.symm_apply_apply]

section
variable [DecidableEq κ]

theorem update {q} : AxisStep i d (Function.update d i q) :=
  fun _ hj => (Function.update_of_ne hj ..).symm

theorem eq_update (h : AxisStep i d e) : e = Function.update d i (e i) :=
  (h.symm.trans update).eq_of_eq (by rw [Function.update_self])

theorem update_at (h : AxisStep i d e) (k : κ) (q : ℚ) :
    AxisStep i (Function.update d k q) (Function.update e k q) := by
  intro j hj
  simp [Function.update_apply, h j hj]

theorem sub (h : AxisStep i d e) :
    e-d = Pi.single i (e i - d i) := by
  funext j
  by_cases hj : j = i
  · simp [hj]
  · simp [hj, h j hj]

end

theorem diagW_sub {J : Scope} {i : J} {d e : J → ℚ} (h : AxisStep i d e) :
    diagW e - diagW d = i.val.w (e i - d i) := by
  rw [← BSD.diagW_sub, h.sub, diagW_single]

end AxisStep
end OAI.NumberTheory.BSD.C07
