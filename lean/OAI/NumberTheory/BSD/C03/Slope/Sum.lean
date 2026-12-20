module
public import OAI.NumberTheory.BSD.C03.Slope.HN
import OAI.NumberTheory.BSD.Cat.CutPi

/-!
# Slopes of biproducts

Functoriality implies prefixes (both arithmetic and generic) are sums.
In particular calls and puts also add.
-/

public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.Bundle
variable {A : AC}

section Pi
variable {ι : Type}

section
variable [Finite ι] (B : ι → A.Bundle)

theorem strict_pi (s : ℝ) :
    (pi B).strict s = Obj.Cut.pi (fun i => (B i).strict s) := by
  classical
  exact le_antisymm
    (Obj.Cut.le_pi.mpr fun i => (eval B i).map_strict_le s)
    (Obj.Cut.pi_le.mpr fun i => (single B i).map_strict_le s)

theorem weak_pi (s : ℝ) :
    (pi B).weak s = Obj.Cut.pi (fun i => (B i).weak s) := by
  classical
  exact le_antisymm
    (Obj.Cut.le_pi.mpr fun i => (eval B i).map_weak_le s)
    (Obj.Cut.pi_le.mpr fun i => (single B i).map_weak_le s)

theorem objStrict_pi (s : ℝ) :
    (pi B).objStrict s = Obj.Cut.pi (fun i => (B i).objStrict s) := by
  classical
  exact le_antisymm
    (Obj.Cut.le_pi.mpr fun i => (pi B).map_objStrict_le (B i) _ s)
    (Obj.Cut.pi_le.mpr fun i => (B i).map_objStrict_le (pi B) _ s)

theorem objWeak_pi (s : ℝ) :
    (pi B).objWeak s = Obj.Cut.pi (fun i => (B i).objWeak s) := by
  classical
  exact le_antisymm
    (Obj.Cut.le_pi.mpr fun i => (pi B).map_objWeak_le (B i) _ s)
    (Obj.Cut.pi_le.mpr fun i => (B i).map_objWeak_le (pi B) _ s)

end

section
variable [Fintype ι] (B : ι → A.Bundle)

theorem len_strict_pi (s : ℝ) :
    len ((pi B).strict s) = ∑ i, len ((B i).strict s) := by
  rw [strict_pi, Obj.Cut.len_pi]

theorem len_weak_pi (s : ℝ) :
    len ((pi B).weak s) = ∑ i, len ((B i).weak s) := by
  rw [weak_pi, Obj.Cut.len_pi]

theorem call_pi (s : ℝ) : (pi B).call s = ∑ i, (B i).call s := by
  rw [← ((pi B).objOpt_strict s).eq, objStrict_pi, Obj.Cut.len_pi, A.dlen_pi,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => ((B i).objOpt_strict s).eq

theorem put_pi (s : ℝ) : (pi B).put s = ∑ i, (B i).put s := by
  simp only [put_eq, call_pi, mass_pi, rank_pi, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum]

end

variable [Finite ι] (B : ι → A.Bundle)

theorem slopesLE_pi (s : ℝ) : (pi B).SlopesLE s ↔ ∀ i, (B i).SlopesLE s := by
  let := Fintype.ofFinite ι
  unfold SlopesLE
  rw [call_pi, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (B i).call_nonneg s)]
  simp

theorem slopesGE_pi (s : ℝ) : (pi B).SlopesGE s ↔ ∀ i, (B i).SlopesGE s := by
  let := Fintype.ofFinite ι
  unfold SlopesGE
  rw [put_pi, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (B i).put_nonneg s)]
  simp

end Pi

section Prod
variable (B C : A.Bundle)

private theorem eq_prod {T : Stage} {X Y : T.Obj} {Z : (X ×ₒ Y).Cut}
    {U : X.Cut} {V : Y.Cut}
    (hl : (X.fst Y).map Z ≤ U) (hr : (X.snd Y).map Z ≤ V)
    (kl : (X.inl Y).map U ≤ Z) (kr : (X.inr Y).map V ≤ Z) :
    Z = U.prod V := by
  ext ⟨x,y⟩
  rw [Obj.Cut.mem_prod]
  refine ⟨fun h => ⟨hl ((X.fst Y).map_mem h), hr ((X.snd Y).map_mem h)⟩,
    fun ⟨hx,hy⟩ => ?_⟩
  have e : X.inl Y x + X.inr Y y = (x,y) := Prod.ext (add_zero x) (zero_add y)
  rw [← e]
  exact Z.add_mem (kl ((X.inl Y).map_mem hx)) (kr ((X.inr Y).map_mem hy))

theorem strict_prod (s : ℝ) :
    (B ×ᵦ C).strict s = (B.strict s).prod (C.strict s) :=
  eq_prod ((B.fst C).map_strict_le s) ((B.snd C).map_strict_le s)
    ((B.inl C).map_strict_le s) ((B.inr C).map_strict_le s)

theorem len_strict_prod (s : ℝ) :
    len ((B ×ᵦ C).strict s) = len (B.strict s) + len (C.strict s) := by
  rw [strict_prod, Obj.Cut.len_prod]

theorem objStrict_prod (s : ℝ) :
    (B ×ᵦ C).objStrict s = (B.objStrict s).prod (C.objStrict s) :=
  eq_prod ((B ×ᵦ C).map_objStrict_le B _ s) ((B ×ᵦ C).map_objStrict_le C _ s)
    (B.map_objStrict_le (B ×ᵦ C) _ s) (C.map_objStrict_le (B ×ᵦ C) _ s)

theorem weak_prod (s : ℝ) :
    (B ×ᵦ C).weak s = (B.weak s).prod (C.weak s) :=
  eq_prod ((B.fst C).map_weak_le s) ((B.snd C).map_weak_le s)
    ((B.inl C).map_weak_le s) ((B.inr C).map_weak_le s)

theorem len_weak_prod (s : ℝ) :
    len ((B ×ᵦ C).weak s) = len (B.weak s) + len (C.weak s) := by
  rw [weak_prod, Obj.Cut.len_prod]

theorem objWeak_prod (s : ℝ) :
    (B ×ᵦ C).objWeak s = (B.objWeak s).prod (C.objWeak s) :=
  eq_prod ((B ×ᵦ C).map_objWeak_le B _ s) ((B ×ᵦ C).map_objWeak_le C _ s)
    (B.map_objWeak_le (B ×ᵦ C) _ s) (C.map_objWeak_le (B ×ᵦ C) _ s)

theorem call_prod (s : ℝ) : (B ×ᵦ C).call s = B.call s + C.call s := by
  rw [← ((B ×ᵦ C).objOpt_strict s).eq, objStrict_prod, Obj.Cut.len_prod, A.dlen_prod,
    mul_add, add_sub_add_comm, (B.objOpt_strict s).eq, (C.objOpt_strict s).eq]

theorem put_prod (s : ℝ) : (B ×ᵦ C).put s = B.put s + C.put s := by
  rw [put_eq, put_eq, put_eq, call_prod, mass_prod, rank_prod]
  ring

theorem slopesLE_prod (s : ℝ) : (B ×ᵦ C).SlopesLE s ↔ B.SlopesLE s ∧ C.SlopesLE s := by
  unfold SlopesLE
  rw [call_prod, add_eq_zero_iff_of_nonneg (B.call_nonneg s) (C.call_nonneg s)]

theorem slopesGE_prod (s : ℝ) : (B ×ᵦ C).SlopesGE s ↔ B.SlopesGE s ∧ C.SlopesGE s := by
  unfold SlopesGE
  rw [put_prod, add_eq_zero_iff_of_nonneg (B.put_nonneg s) (C.put_nonneg s)]

end Prod
end OAI.NumberTheory.BSD.AC.Bundle
