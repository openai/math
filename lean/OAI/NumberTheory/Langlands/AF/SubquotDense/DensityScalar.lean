module

public import OAI.NumberTheory.Langlands.DensityLength

/-!
# Length identities tested on wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac


variable {C D : Ac} [Abel D] {F : AF C D}

theorem AF.SubquotDense.length_scalar (d : F.SubquotDense) (l m : Length D ℝ) (c : ℝ)
    (h : ∀ {X} (p : Sb (F X)), l.sb p = c * m.sb p) (Y : D) : l Y = c * m Y := by
  obtain ⟨X,U,i,p,hi,hp⟩ := d Y
  exact add_left_cancel (a := l.sb (i.push p.ker)) (by
    rw [l.presentation hi hp, h, h, ← mul_add, m.presentation hi hp])

end OAI.NumberTheory.Langlands
