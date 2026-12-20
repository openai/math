module
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Fields

/-!
# Galois action and fields of definition
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

variable (E : Curve) {F : NF} {P : E.Point KB}

lemma gal_congr_of_eqOn {g h : Gal(KB/ℚ)} (hp : P ∈ E.rational F)
    (eq : Set.EqOn g h F) : E.gal g P = E.gal h P := by
  obtain ⟨hx,hy⟩ := E.mem_rational.mp hp
  exact Point.ext (by simp)
    (by simpa only [x_gal] using eq hx) (by simpa only [y_gal] using eq hy)

lemma gal_inv_gal (g : Gal(KB/ℚ)) (Q : E.Point KB) :
    E.gal g⁻¹ (E.gal g Q) = Q := by rw [← gal_mul, inv_mul_cancel, gal_one]

lemma gal_gal_inv (g : Gal(KB/ℚ)) (Q : E.Point KB) :
    E.gal g (E.gal g⁻¹ Q) = Q := by rw [← gal_mul, mul_inv_cancel, gal_one]

variable [Normal ℚ F]

lemma gal_congr {g h : Gal(KB/ℚ)} (hp : P ∈ E.rational F)
    (eq : g.restrictNormal F = h.restrictNormal F) : E.gal g P = E.gal h P :=
  E.gal_congr_of_eqOn hp (fun x hx => by
    calc
      g x = ((g.restrictNormal F ⟨x,hx⟩) : KB) :=
        (g.restrictNormal_commutes F ⟨x,hx⟩).symm
      _ = h x := by rw [eq]; exact h.restrictNormal_commutes F ⟨x,hx⟩)

end OAI.NumberTheory.BSD.RADCOM.Curve
