module

public import OAI.NumberTheory.Langlands.DG.Cell.Problem.Engine

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


variable {C : DGCat} {x y : K.Obj → C.Obj}

private def coeff : Coeff x y x y :=
  fun _ _ => ((C.hom _ _).d ∘ₗ LinearMap.fst _ _ _).prod 0

theorem single {B : Base K} {m : ℤ} {o : K.Co C x y}
    (R : K.Co C x y → K.Co C x y) (ho : Deg m o)
    (cont : ∀ {p p'}, Arrives m p p' → Arrives (m+1) (fun i => R (p i)) (R p'))
    (fixed : ∀ {p}, Holds B ⊤ m o p → B.In (Van (R p)))
    (fill : ∀ {p}, Holds B ⊤ m o p →
      ∀ {S}, Null S (R p) → ∀ {i j t} {a : K.edge i j}, Ready S t a →
      ∃ u, Deg (m+t) u ∧ (C.hom _ _).d u = val (R p) a)
    (variation : ∀ {p u}, Holds B ⊤ m o p → Deg m u →
      ∀ {S}, Null S u → ∀ {i j t} {a : K.edge i j}, Ready S t a →
      val (R p) a - val (R (p-u)) a = (C.hom _ _).d (val u a)) :
    ∃ p, Holds B ⊤ m o p ∧ R p = 0 := by
  suffices Problem B ⊤ ⊤ m m o o (fun p _ => R p) (fun _ _ => 0) coeff by
    obtain ⟨p,_,hp,_,r,_⟩ := this.solve ho ho
    exact ⟨p,hp,r⟩
  constructor
  · exact fun hp _ => ⟨cont hp,.const (.zero ..)⟩

  · intro p _ hp _ i j a h
    refine ⟨fixed hp h, ?_⟩
    change val (0 : K.Co C x y) a = _
    rw [map_zero,LinearMap.zero_apply]
  · intro p _ hp _ i j t a H
    obtain ⟨u,hu,d⟩ := fill hp (both₁ _ _) H
    refine ⟨u,0,hu,.zero ..,trivial,trivial,?_⟩
    rw [map_zero,LinearMap.zero_apply,← d]; rfl
  · intro p _ u _ hp _ du _ S nu _ i j t a H
    rw [variation hp du nu H, sub_self]
    rfl

end Cell
end OAI.NumberTheory.Langlands.DG
