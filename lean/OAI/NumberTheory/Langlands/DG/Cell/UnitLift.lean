module

public import OAI.NumberTheory.Langlands.DG.Cell.Test
public import OAI.NumberTheory.Langlands.DG.Cell.Lift
public import OAI.NumberTheory.Langlands.DG.Cell.Task.TaskRange

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open CategoryTheory

variable {C : DGCat} {D : DGCat} (F : Strict C D)
  (x : K.Obj → C.Obj) (g : Diag K D)

variable (v : ∀ i, D.Z (g.ob i) (F.obj (x i)))

def unitTask : Task x g.ob (push F x) where
  src := .fixed x g
  tgt := .map F x
  vert := v
  test i j := unitTest F (v i) (x j)
  formula i j u := by
    change D.comp (F.map u) (v i).1 =
      D.comp (F.map u) (v i).1 - D.comp (v j).1 0
    rw [map_zero,sub_zero]

theorem lift_unit {p} (r : Horizon K p) (hp : p 0)
    (good : ∀ i j n, p n →
      Function.Bijective ((unitTest F (v i) (x j)).homology n)) :
    ∃ (b : MCData K C x) (η : g ⟶ (F.post K).obj b.out), ∀ i, atV η i = D.π (v i) := by
  obtain ⟨t,l,h⟩ := (unitTask F x g v).exists_range r hp good
  have d := (Side.map F x).red h.reduced
  have e : twist g.tau ((Side.map F x).app t) 0 l = 0 := h.closed
  have pt : ∀ i, val l (K.point i) = (v i).1 := h.pt
  have w i j := (unit_zero _ _ _).mp (good i j 0 hp)
  obtain ⟨b,rfl⟩ := mk_data t h.deg h.reduced h.eqn (by
    intro i j a ha u eu
    let ah := K.arrow ha
    have hz : val g.tau a = (g.armZ ah).1 := rfl

    have s := arrow_square ah g.deg g.point d h.deg₂ e v pt hz (map_z F eu)
    rw [← F.h_map_π] at s
    exact iso_unit s (g.arm_isIso ha) (w i i) (w j i) (w j j))
  exact ⟨b, exists_hom g ((F.post K).obj b.out) l v h.deg₂ e pt⟩

end Cell
end OAI.NumberTheory.Langlands.DG
