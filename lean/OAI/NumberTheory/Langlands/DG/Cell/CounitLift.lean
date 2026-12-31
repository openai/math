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

theorem twist_neg {D : DGCat} {w z : K.Obj → D.Obj}
    (p : K.Co D w w) (q : K.Co D z z) (n) (l : K.Co D w z) :
    twist p q n (-l) = -twist p q n l := by
  simp only [twist,map_neg,LinearMap.neg_apply,smul_neg]
  abel

variable {C : DGCat} {D : DGCat} (F : Strict C D)
  (x : K.Obj → C.Obj) (g : Diag K D)
  (v : ∀ i, D.Z (F.obj (x i)) (g.ob i))

def counitTask : Task x (push F x) g.ob where
  src := .map F x
  tgt := .fixed x g
  vert i := -v i
  test i j := counitTest F (v j) (x i)
  formula i j u := by
    change D.comp (v j).1 (F.map u) =
      D.comp 0 (-(v i).1) - D.comp (-(v j).1) (F.map u)
    rw [map_zero,LinearMap.zero_apply,map_neg,LinearMap.neg_apply,sub_neg_eq_add,zero_add]

theorem lift_counit {p} (r : Horizon K p) (hp : p 0)
    (good : ∀ i j n, p n →
      Function.Bijective ((counitTest F (v j) (x i)).homology n)) :
    ∃ (b : MCData K C x) (η : (F.post K).obj b.out ⟶ g), ∀ i, atV η i = D.π (v i) := by
  obtain ⟨t,l,h⟩ := (counitTask F x g v).exists_range r hp good
  have d := (Side.map F x).red h.reduced
  have dt := (Side.map F x).deg h.deg

  have e : twist ((Side.map F x).app t) g.tau 0 (-l) = 0 := by
    rw [twist_neg,neg_eq_zero]; exact h.closed
  have pt (i) : val (-l) (K.point i) = (v i).1 := by
    rw [map_neg,LinearMap.neg_apply,h.pt]; exact neg_neg (v i).1
  have w i j := (counit_zero _ _ _).mp (good i j 0 hp)
  obtain ⟨b,rfl⟩ := mk_data t h.deg h.reduced h.eqn (by
    intro i j a ha u eu
    let ah := K.arrow ha
    have hz : val g.tau a = (g.armZ ah).1 := rfl
    have s := arrow_square ah dt d g.point h.deg₂.neg e v pt (map_z F eu) hz
    rw [← F.h_map_π] at s
    exact iso_counit s (g.arm_isIso ha) (w i i) (w j i) (w j j))
  exact ⟨b, exists_hom ((F.post K).obj b.out) g (-l) v h.deg₂.neg e pt⟩

end Cell
end OAI.NumberTheory.Langlands.DG
