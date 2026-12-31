module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI

/-!
# Nonpositive Euler residual on axis changes of the free model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section

open Fam

variable {D : DivSys} {F : Fam D} [F.Sound] [BasicAPI] [AxisAPI]
lemma chi_nonpos_axis {d : D} {m : F.Model} (hd : d ∈ D.pr)
    (i) (zero : D.deg d i = 0) (h : Near d F.free m) : m.chi ≤ 0 := by
  obtain ⟨⟨a,_,l⟩,b,_,u⟩ := h
  rw [le_twist_iff, Fam.free,F.basic.twist_line,add_zero] at l
  rw [Fam.free,F.basic.twist_line,add_zero] at u
  have c : m.charges i = 0 := by
    have x := F.ax.charges_mono l i
    have y := F.ax.charges_mono u i
    simp [F.ax.charges_line,zero] at x y
    exact le_antisymm y x
  let w := -D.deg (-(a • d))
  have e : w i = 0 := by simp [w,zero]
  have z : F.ell w m.val ⊥ = 0 := by
    have v : F.ell w m.val ⊥ ≤ _ :=
      (F.ell w).mono (show m.val ≤ F.scalar (-(b • d)) from u) le_rfl
    have j := F.ell_pr w ⟨_, D.pr.neg_mem (D.pr.smul_mem b hd)⟩
    simp [vol_eq i,e,zero] at j
    exact nonpos_iff_eq_zero.mp (v.trans_eq j)
  refine (F.ax.chi_le l (le_refl w)).trans ?_
  rw [F.ax.resid_all,z]
  cases i <;> simp [quad,polar,c,e]

end Section
end OAI.NumberTheory.Langlands.BlochKato
