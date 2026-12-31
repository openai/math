module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Image
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Ladder

/-! # Leray dévissage -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory

variable {S : Site} {X Y Z : Spc}

namespace Sh

/-! To unify the ordinary and adic proofs, we apply the ladder of
`Ladder` to a constant tower. -/

private def system (A : Sh S X) : Adic 0 S X where
  obj _ := A
  step _ := A.id
  killed n := by intro p x; simp

/-- Closure under taking the center term of an exact sequence of length 5. -/
def FiveClosed (P : Sh S X → Prop) : Prop :=
  ∀ ⦃A B C D E : Sh S X⦄
    ⦃a : A.Hom B⦄ ⦃b : B.Hom C⦄ ⦃c : C.Hom D⦄ ⦃d : D.Hom E⦄,
    Exact a b → Exact b c → Exact c d → P A → P B → P D → P E → P C

variable (A : Sh S X) (f : X ⟶ Y) (g : Y ⟶ Z)

theorem FiveClosed.leray {P : Sh S Z → Prop} (h : FiveClosed P)
    (p : ∀ i j, P ((A.image f i).image g j)) (n) :
    P (A.image (f ≫ g) n) := by
  have h' : Adic.FiveClosed (fun F : Adic 0 S Z => P (F.obj 0)) :=
    fun _ _ _ _ _ _ _ _ _ r s t => h (r 0) (s 0) (t 0)
  obtain ⟨t⟩ := A.system.exists_ladder f g
  exact t.five_total h' p n

theorem leray_diagonal (n) (P : Sh S Z → Prop)
    (step : ∀ ⦃F G H : Sh S Z⦄ ⦃a : F.Hom G⦄ ⦃b : G.Hom H⦄, Exact a b → P F → P H → P G)
    (p : ∀ i j, i+j=n → P ((A.image f i).image g j)) :
    P (A.image (f ≫ g) n) := by
  obtain ⟨t⟩ := A.system.exists_ladder f g
  exact t.diagonal n (fun F => P (F.obj 0)) (fun _ _ _ _ _ s => step (s 0)) p

theorem leray_zero (q : S.Pt Z) (n)
    (p : ∀ i j, i+j=n → Subsingleton (((A.image f i).image g j).pt q)) :
    Subsingleton ((A.image (f ≫ g) n).pt q) := by
  refine A.leray_diagonal f g n (fun F => Subsingleton (F.pt q)) ?_ p
  intro F G H a b s h k
  refine ⟨fun x y => sub_eq_zero.mp ?_⟩
  obtain ⟨z,hz⟩ := (s q (x-y)).mp (k.allEq _ _)
  rw [← hz, h.allEq z 0, map_zero]

end Sh

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
