module

public import OAI.NumberTheory.BSD.C11.D.Grid.Obj
public import OAI.NumberTheory.BSD.Cat.Tensor

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.Grid
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {k I J K T : Type} [Field k] {C : Stage} [C.Tensor] {X Y : C.Obj}

/-- The third grid induces the first two through the two projections. -/
structure Product (g : Grid k I X) (h : Grid k J Y) (j : Grid k K (X ⊗ₒ Y))
    (π : K → I) (ρ : K → J) : Prop where
  left a : j.act (a ∘ π) = g.act a ⊗ₕ Y.id
  right b : j.act (b ∘ ρ) = X.id ⊗ₕ h.act b

namespace Product
variable {g : Grid k I X} {h : Grid k J Y} {j : Grid k K (X ⊗ₒ Y)}
variable {π : K → I} {ρ : K → J}
variable {L : Code k I T} {M : Code k J T} {N : Code k K T}

theorem act_mul (c : Product g h j π ρ) (a : I → k) (b : J → k) :
    j.act ((a ∘ π) * (b ∘ ρ)) = g.act a ⊗ₕ h.act b := by
  rw [map_mul, c.left, c.right]
  exact (Hom.tens_comp _ _ _ _).symm

private lemma sum_tens_sum {X' Y' : C.Obj} {A B : Type} [Fintype A] [Fintype B]
    (f : A → (X ⟶ₒ X')) (g : B → (Y ⟶ₒ Y')) :
    (∑ i, f i) ⊗ₕ (∑ j, g j) = ∑ i, ∑ j, f i ⊗ₕ g j := by
  let L : (Y ⟶ₒ Y') → (X ⟶ₒ X') →+ (_ ⟶ₒ _) :=
    fun h => AddMonoidHom.mk' (· ⊗ₕ h) (fun _ _ => Hom.add_tens _ _ _)
  let R : (X ⟶ₒ X') → (Y ⟶ₒ Y') →+ (_ ⟶ₒ _) :=
    fun h => AddMonoidHom.mk' (h ⊗ₕ ·) (fun _ _ => Hom.tens_add _ _ _)
  change L _ (∑ i, f i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact map_sum (R (f i)) g _

/-- If products land in the scalar code fiberwise, they land in the vector
code. The tensor product needn't be the abstract tensor product of the
underlying groups; it suffices to move through finite presentations. -/
theorem sections (c : Product g h j π ρ)
    (hm : ∀ i, ∀ x ∈ L (π i), ∀ y ∈ M (ρ i), x * y ∈ N i) :
    ∃ f : g.obj L ⊗ₒ h.obj M ⟶ₒ j.obj N,
      ∀ t, j.eval N t ∘ₒ f = g.eval L t ⊗ₕ h.eval M t := by
  obtain ⟨A, ⟨u⟩⟩ := L.interp
  obtain ⟨B, ⟨v⟩⟩ := M.interp

  let z (a : A) (b : B) : N.Sec := fun i =>
    ⟨_, hm i _ (u.col a (π i)).property _ (v.col b (ρ i)).property⟩
  refine ⟨∑ a, ∑ b, j.col N (z a b) ∘ₒ g.eval L a ⊗ₕ h.eval M b, fun t => ?_⟩
  symm
  conv_lhs =>
    rw [← Hom.comp_id (g.eval L t), ← Hom.comp_id (h.eval M t),
      ← g.interp_id L u, ← h.interp_id M v, Hom.comp_sum, Hom.comp_sum, sum_tens_sum]
  rw [Hom.comp_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Hom.comp_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change ((g.act (L.coeff (u.col a) t)) ∘ₒ _) ⊗ₕ ((h.act (M.coeff (v.col b) t)) ∘ₒ _) = _
  rw [Hom.tens_comp, ← c.act_mul]
  rfl

end Product
end OAI.NumberTheory.BSD.C11.Grid
