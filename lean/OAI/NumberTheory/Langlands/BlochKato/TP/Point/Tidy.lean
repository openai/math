module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Size
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.ENNReal.Operations

/-!
# Tidy subgroup calculus

In a Stone module, compact subgroups of finite length (tidy subgroups)
form a sublattice; length is a strict valuation there. We provide real-valued
length and loss inequalities.
-/

@[expose] public section
noncomputable section
open scoped ENNReal
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable {A B C D : AddSubgroup X}

section
variable (E)

theorem size_submodule (S : Submodule E.R X) :
    E.size S.toAddSubgroup = E.length S :=
  (E.length_submodule S).symm

theorem size_mono (h : A ≤ B) : E.size A ≤ E.size B :=
  E.h_mono h Set.Subset.rfl

theorem h_le_size (A B : AddSubgroup X) :
    E.h (A : Set X) (B : Set X) ≤ E.size A :=
  E.h_mono Set.Subset.rfl (Set.singleton_subset_iff.mpr B.zero_mem)

theorem dime_nonneg (A : AddSubgroup X) : 0 ≤ E.dime A := ENNReal.toReal_nonneg

theorem loss_nonneg (A B : AddSubgroup X) : 0 ≤ E.loss A B := ENNReal.toReal_nonneg

@[simp] theorem size_bot : E.size (⊥ : AddSubgroup X) = 0 :=
  (E.size_submodule (⊥ : Submodule E.R X)).trans E.length_bot

@[simp] theorem dime_bot : E.dime (⊥ : AddSubgroup X) = 0 := by simp [dime]

end

theorem Stone.compact_iInf_add {ι : Sort*} {A : ι → AddSubgroup X}
    (x : E.Stone X) (h : ∀ i, E.Compact (A i : Set X)) :
    E.Compact ((⨅ i, A i : AddSubgroup X) : Set X) := by
  rw [AddSubgroup.coe_iInf]
  exact x.iInter h

def Compact.asSubmodule (a : E.Compact (A : Set X)) : Submodule E.R X :=
  a.stable.submodule A.zero_mem (fun _ hx _ hy => A.sub_mem hx hy)

private theorem sup_carrier (a : E.Compact (A : Set X)) (b : E.Compact (B : Set X)) :
    ((A ⊔ B : AddSubgroup X) : Set X) =
      (fun z : X × X => z.1 + z.2) '' ((A : Set X) ×ˢ B) := by
  rw [show A ⊔ B = (a.asSubmodule ⊔ b.asSubmodule).toAddSubgroup from
    (Submodule.sup_toAddSubgroup a.asSubmodule b.asSubmodule).symm]
  ext z
  change z ∈ (a.asSubmodule ⊔ b.asSubmodule) ↔ _
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨u,hu,v,hv,e⟩
    exact ⟨(u,v),⟨hu,hv⟩,e⟩
  · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,e⟩
    exact ⟨u,hu,v,hv,e⟩

theorem Stone.compact_sup_add (x : E.Stone X) (a : E.Compact (A : Set X))
    (b : E.Compact (B : Set X)) :
    E.Compact ((A ⊔ B : AddSubgroup X) : Set X) := by
  rw [sup_carrier a b]
  exact (x.compact_prod x a b).image equivar_add

theorem Stone.tidy_bot (x : E.Stone X) : E.Tidy (⊥ : AddSubgroup X) :=
  ⟨x, compact_singleton (fun m => smul_zero m), by simp⟩

namespace Tidy
variable (a : E.Tidy A)
include a

theorem stable : E.Stable (A : Set X) := a.compact.stable

theorem finite_of_le (h : B ≤ A) : E.size B ≠ ⊤ :=
  ne_top_of_le_ne_top a.finite (E.size_mono h)

theorem of_le (h : B ≤ A) (hc : E.Compact (B : Set X)) : E.Tidy B :=
  ⟨a.stone, hc, a.finite_of_le h⟩

theorem inf (b : E.Tidy B) : E.Tidy (A ⊓ B) :=
  a.of_le inf_le_left (a.stone.inter a.compact b.compact)

theorem h_finite (B : AddSubgroup X) : E.h (A : Set X) (B : Set X) ≠ ⊤ :=
  ne_top_of_le_ne_top a.finite (E.h_le_size ..)

theorem size_sup (b : E.Tidy B) :
    E.size (A ⊔ B) = E.h (A : Set X) B + E.size B := by
  rw [show A ⊔ B = (a.compact.asSubmodule ⊔ b.compact.asSubmodule).toAddSubgroup from
    (Submodule.sup_toAddSubgroup a.compact.asSubmodule b.compact.asSubmodule).symm,
    size_submodule, E.length_sup, E.length_submodule]
  rfl

theorem sup (b : E.Tidy B) : E.Tidy (A ⊔ B) :=
  ⟨a.stone, a.stone.compact_sup_add a.compact b.compact,
    by rw [a.size_sup b]; exact ENNReal.add_ne_top.mpr ⟨a.h_finite B, b.finite⟩⟩

theorem dime_le (h : B ≤ A) : E.dime B ≤ E.dime A :=
  ENNReal.toReal_mono a.finite (E.size_mono h)

theorem size_ofReal : E.size A = ENNReal.ofReal (E.dime A) :=
  (ENNReal.ofReal_toReal a.finite).symm

theorem loss_mono (h : B ≤ A) (k : D ≤ C) : E.loss B C ≤ E.loss A D :=
  ENNReal.toReal_mono (a.h_finite _) (E.h_mono h k)

theorem loss_zero (h : A ≤ B) : E.loss A B = 0 := by rw [loss, a.stable.h_subset h]; rfl

theorem loss_iff (b : E.Tidy B) : E.loss A B = 0 ↔ A ≤ B := by
  rw [loss, ENNReal.toReal_eq_zero_iff, or_iff_left (a.h_finite B)]
  exact a.stone.h_eq_zero_iff b.compact

theorem of_loss_le (b : E.Tidy B) (h : E.loss A B ≤ 0) : A ≤ B :=
  (a.loss_iff b).mp (le_antisymm h (E.loss_nonneg ..))

theorem triangle (b : E.Tidy B) (C : AddSubgroup X) :
    E.loss A C ≤ E.loss A B + E.loss B C := by
  rw [loss, loss, loss, ← ENNReal.toReal_add (a.h_finite B) (b.h_finite C)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨a.h_finite B, b.h_finite C⟩)
    (a.stable.h_triangle ..)

theorem dime_sup (b : E.Tidy B) :
    E.dime (A ⊔ B) = E.loss A B + E.dime B := by
  rw [dime, a.size_sup b]
  exact ENNReal.toReal_add (a.h_finite B) b.finite

theorem loss_inf_right (B : AddSubgroup X) : E.loss A (A ⊓ B) = E.loss A B :=
  congrArg ENNReal.toReal (a.stable.h_local _)

theorem dime_eq (b : E.Tidy B) (h : B ≤ A) :
    E.dime A = E.loss A B + E.dime B := by
  simpa [sup_eq_left.mpr h] using a.dime_sup b

theorem dime_inf (b : E.Tidy B) :
    E.dime A = E.loss A B + E.dime (A ⊓ B) := by
  rw [← a.loss_inf_right]
  exact a.dime_eq (a.inf b) inf_le_left

theorem valuation (b : E.Tidy B) :
    E.dime (A ⊓ B) + E.dime (A ⊔ B) = E.dime A + E.dime B := by
  rw [a.dime_sup b, a.dime_inf b, ← add_assoc, add_comm (E.dime _)]

theorem eq_of_le (b : E.Tidy B) (h : A ≤ B) (hl : E.dime B ≤ E.dime A) :
    A = B := by
  apply le_antisymm h
  apply b.of_loss_le a
  rwa [← add_le_add_iff_right (E.dime A), ← b.dime_eq a h, zero_add]

theorem loss_two (b : E.Tidy B) :
    E.loss A B - E.loss B A = E.dime A - E.dime B := by
  rw [a.dime_inf b, b.dime_inf a, inf_comm B, add_sub_add_right_eq_sub]

theorem loss_sup_left (b : E.Tidy B) : E.loss (A ⊔ B) B = E.loss A B := by
  rw [← add_left_inj (E.dime B), ← (a.sup b).dime_eq b le_sup_right, a.dime_sup b]

theorem stretch_inf (C : AddSubgroup X) (c : E.Tidy C) (B : AddSubgroup X) :
    E.loss (A ⊓ C) (B ⊓ C) ≤ E.loss A B := by
  have g : (A ⊓ C) ⊓ (B ⊓ C) = (A ⊓ C) ⊓ B := by
    rw [← inf_assoc, inf_eq_left.mpr (inf_le_left.trans inf_le_right)]
  rw [← (a.inf c).loss_inf_right, g, (a.inf c).loss_inf_right]
  exact a.loss_mono inf_le_left le_rfl

theorem stretch_sup (c : E.Tidy C) (b : E.Tidy B) :
    E.loss (A ⊔ C) (B ⊔ C) ≤ E.loss A B := by
  have g : (A ⊔ C) ⊔ (B ⊔ C) = A ⊔ (B ⊔ C) := by
    rw [sup_assoc, sup_eq_right.mpr le_sup_right]
  rw [← (a.sup c).loss_sup_left (b.sup c), g, a.loss_sup_left (b.sup c)]
  exact a.loss_mono le_rfl le_sup_left

theorem loss_inf_le (b : E.Tidy B) (c : E.Tidy C) (D : AddSubgroup X) :
    E.loss (A ⊓ B) (C ⊓ D) ≤ E.loss A C + E.loss B D := by
  refine ((a.inf b).triangle (c.inf b) _).trans (add_le_add (a.stretch_inf _ b C) ?_)
  rw [inf_comm C B, inf_comm C D]
  exact b.stretch_inf _ c _

theorem loss_sup_le (b : E.Tidy B) (c : E.Tidy C) (d : E.Tidy D) :
    E.loss (A ⊔ B) (C ⊔ D) ≤ E.loss A C + E.loss B D := by
  refine ((a.sup b).triangle (c.sup b) _).trans (add_le_add (a.stretch_sup b c) ?_)
  rw [sup_comm C B, sup_comm C D]
  exact b.stretch_sup c d

end Tidy
end OAI.NumberTheory.Langlands.BlochKato.TP.Point
