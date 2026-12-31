module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Fit

/-!
# Saturating a commuting set of actors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script MPoly

variable {C : Ac.{0}} [Abel C]  {A : Anch} {μ : Type}
  {g : Grid C (Context A μ)} {mass : ℝ}

open Grid

structure House (g : Grid C (Context A μ)) where
  r : Subring g.Actor
  comm : ∀ x ∈ r, ∀ y ∈ r, Commute x y
  bound : r ≤ bounded g
  saturated : ∀ {x y : g.Actor}, Function.Injective x → x ∈ r → x * y ∈ r →
    y ∈ bounded g → y ∈ r

namespace House

variable (H : House g)

instance : CommRing H.r :=
  { (inferInstance : Ring H.r) with
    mul_comm := fun x y => Subtype.ext (H.comm _ x.property _ y.property) }

theorem exists_with {ι : Type} (p : ι → g.Actor)
    (b : ∀ i, p i ∈ bounded g) (c : ∀ i j, Commute (p i) (p j)) :
    ∃ H : House g, ∀ i, p i ∈ H.r := by
  let U := Subring.centralizer (Set.range p)
  have pu (i) : p i ∈ U := by rintro _ ⟨j, rfl⟩; exact c j i
  let r := bounded g ⊓ Subring.centralizer (U : Set g.Actor)
  have le : r ≤ U := by
    rintro x ⟨-, h⟩ _ ⟨j, rfl⟩
    exact h _ (pu j)
  refine ⟨⟨r, fun x hx y hy => hy.2 x (le hx), inf_le_left, ?_⟩, fun i =>
    ⟨b i, fun y hy => (hy (p i) ⟨i, rfl⟩).symm⟩⟩
  exact fun inj h k e =>
    ⟨e, fun z hz => commute_div inj (h.2 z hz) (k.2 z hz)⟩

variable [Measured C] {F : Frame g mass} {x y : H.r} {m n : Mark μ}

lemma div_fit (hx : Witness F m (x : g.Actor))
    (hy : Fit F (y : g.Actor) (m + n)) :
    ∃ z : H.r, x * z = y ∧ Fit F (z : g.Actor) n := by
  obtain ⟨z, e, k, f⟩ := hx.div_le (v' := n) hy.keeps fun u => by
    rw [add_assoc, add_comm n]
    exact hy.maps u
  have p : Fit F z n := ⟨k, f⟩
  exact ⟨⟨z, H.saturated hx.inj x.property (e.symm ▸ y.property) p.bounded⟩, Subtype.ext e, p⟩

lemma div (hx : Witness F m (x : g.Actor)) (hy : Witness F (m + n) (y : g.Actor)) :
    ∃ z : H.r, x * z = y ∧ Witness F n (z : g.Actor) := by
  rw [add_comm m] at hy
  obtain ⟨z, e, k⟩ := hx.div hy
  exact ⟨⟨z, H.saturated hx.inj x.property (e.symm ▸ y.property) k.fit.bounded⟩, Subtype.ext e, k⟩

lemma inv {p} (hx : Witness F (tag p) (x : g.Actor)) :
    ∃ z : H.r, x * z = 1 ∧ Witness F (tag (-p)) (z : g.Actor) := by
  apply H.div hx
  rw [← map_add, add_neg_cancel, map_zero]
  exact Witness.one F

end House
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
