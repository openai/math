module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Budget
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length

/-!
# Finite volumes
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
open ED ED.Torsion

namespace Has

variable {x y : ENNReal} {v w : ℝ}

theorem finite (h : Has v x) : x ≠ ⊤ := by rw [h.2]; exact ENNReal.ofReal_ne_top

theorem real (h : Has v x) : x.toReal = v := by rw [h.2, ENNReal.toReal_ofReal h.1]

theorem of_finite (h : x ≠ ⊤) : Has x.toReal x :=
  ⟨ENNReal.toReal_nonneg,(ENNReal.ofReal_toReal h).symm⟩

theorem eq (h : Has v x) (k : Has v y) : x = y := h.2.trans k.2.symm

theorem zero : Has 0 0 := ⟨le_rfl, ENNReal.ofReal_zero.symm⟩

theorem add (h : Has v x) (k : Has w y) : Has (v+w) (x+y) :=
  ⟨add_nonneg h.1 k.1, by rw [h.2,k.2,ENNReal.ofReal_add h.1 k.1]⟩

theorem sub (h : Has v (x+y)) (k : Has w x) : Has (v-w) y := by
  have f := (ENNReal.add_ne_top.mp h.finite).2
  rw [← h.real, ENNReal.toReal_add k.finite f, k.real, add_sub_cancel_left]
  exact of_finite f

end Has

variable {E : Point} {R Γ : Type} [CommRing R] [Algebra K0 R] [Module E.R R]
  [AddCommGroup Γ] [Module ℝ Γ] [Lattice Γ] [Division] [TorsionData]
variable {b : Box E R Γ} {S : Slot E R Γ} {C : I → Γ}

namespace Valid
variable (h : b.Valid)
include h

theorem w_length (C) : Has (b.volume C) (E.length (b.W C)) :=
  ⟨mul_nonneg (mul_nonneg (mul_nonneg h.rate_nn (le_max_right ..))
    (le_max_right ..)) (le_max_right ..),
   (E.length_submodule _).trans (h.volume C)⟩

theorem z_finite (t : b.Track S) (C) : E.length (S.Z C) ≠ ⊤ :=
  ne_top_of_le_ne_top (h.w_length C).finite (E.length_mono (t.le C))

theorem z_length (s : b.SlotValid S) (g : b.Wide S C) :
    Has (b.volume C - b.slotVolume S C) (E.length (S.Z C)) := by
  apply Has.sub _ (s.volume C g)
  rw [E.h_add_length ((show b.Track S from .inr s).le C)]
  exact h.w_length C

end Valid

omit [Lattice Γ] [Division] [TorsionData] in
theorem vol_wide (g : b.Wide rect C) :
    b.volume C = b.rate * b.x C * b.y C * b.z C := by
  change 0 < b.x C ∧ 0 < b.y C ∧ 0 < b.z C at g
  rw [volume, max_eq_left g.1.le, max_eq_left g.2.1.le, max_eq_left g.2.2.le]

end OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
