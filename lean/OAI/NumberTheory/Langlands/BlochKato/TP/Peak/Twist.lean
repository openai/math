module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Active
public import OAI.NumberTheory.Langlands.Tensor.Branching.Twist

/-!
# Compatibility of activation and twisting

A twist with both endpoint slots stationary on the first page.
The activation is amplified over the pre-permutation positions.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Branching

variable {D : Club} {X Y I U V ι A : Type} [Finite I] [Fintype U] [Fintype V]
  [Ring A] [Algebra ℚ A] {b : U → A} {a : V → A} {r : I × U × V → ℚ}
  {p : Price Y ℚ} {x y : X} {x' y' : Y} (d : Deck ι) (g : Fold ι X Y)
  (hg : g.page x = false ∧ g.page y = false)
  (hs : ∀ i, g.atSite i x = x' ∧ g.atSite i y = y')

include hg hs

private theorem twist_slot (F : Format X I) :
    d.twist g (Test.mk (slot x y F) r) =
      Test.mk (slot x' y' (d.twistFormat g F))
        (fun z : d.Row I × (d.P → U) × (d.P → V) =>
          ∏ j, r (z.1.2 j,z.2.1 j,z.2.2 j)) := by
  let e : d.Row I × (d.P → U) × (d.P → V) ≃ d.Row (I × U × V) := {
    toFun z := (z.1.1, fun j => (z.1.2 j,z.2.1 j,z.2.2 j))
    invFun i := ((i.1,fun j => (i.2 j).1), (fun j => (i.2 j).2.1), fun j => (i.2 j).2.2)
    left_inv _ := rfl
    right_inv _ := rfl
  }
  rw [d.twist_mk]
  refine (Test.mk_equiv e ?_ (fun _ => rfl)).symm
  intro z i k
  simp only [Deck.twist_eqAt, slot, Format.prod_eqAt, Format.single_eqAt, e, Equiv.coe_fn_mk]
  have hx j : d.site g j x = x' := (hs _).1
  have hy j : d.site g j y = y' := (hs _).2
  constructor
  · rintro ⟨h, t⟩
    refine ⟨⟨h, fun j z hz => (t j z hz).1⟩, ?_, ?_⟩
    · rintro rfl
      funext j
      simpa [hg.1, Deck.pre] using (t j x (hx j)).2.1 rfl
    · rintro rfl
      funext j
      simpa [hg.2, Deck.pre] using (t j y (hy j)).2.2 rfl
  · rintro ⟨⟨h,t⟩, a,b⟩
    refine ⟨h, fun j w hw => ⟨t j w hw, ?_, ?_⟩⟩
    · intro h; subst w
      rw [a (hw.symm.trans (hx j)), hg.1]
      rfl
    · intro h; subst w
      rw [b (hw.symm.trans (hy j)), hg.2]
      rfl

variable {q : I → ℚ} (hD : D.Stable) (hp : Activates D p x' y') (hA : D.ok A)
  (F : Format X I) (h : Plays b a r (fun i => q i • 1))

include hD hp hA h

private theorem bare :
    p (d.twist g (Test.mk F q)) ≤ p (d.twist g (Test.mk (slot x y F) r)) := by
  classical
  rw [d.twist_mk, twist_slot d g hg hs]
  obtain ⟨amp⟩ := hD hA d.P
  exact hp amp.ok _ _ _ (fun i => h.amp_rat amp i.2)

public theorem twist_active (z : Test X ℚ) :
    p (d.twist g (Test.mk F q * z)) ≤ p (d.twist g (Test.mk (slot x y F) r * z)) := by
  rw [mul_comm _ z, mul_comm (Test.mk _ r) z]
  induction z using Test.ind with | _ G t =>
  rw [Test.mk_mul, Test.mk_mul, show Test.mk (G.prod (slot x y F)) (outer t r) =
      Test.mk (slot x y (G.prod F)) (fun j => t j.1.1 * r (j.1.2,j.2))
    from Test.mk_equiv (Equiv.prodAssoc ..).symm (by simp [slot,and_assoc]) (fun _ => rfl)]
  apply bare (b := b) (a := a) d g hg hs hD hp hA
  simpa only [outer, mul_smul] using h.mul_scalar Prod.snd (fun i => t i.1)

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
