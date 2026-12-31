module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDHSum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra

-- internal

/-!
# View estimates on hyperfinite sums

Reindex for sums over varying types.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View

set_option autoImplicit false
public section
noncomputable section

variable {I : ℋ Type*} [∀ [Cur], Nonempty I] {s : ℋ (Finset I)}

variable {K : Scale} {E F : Type} [NormedAddCommGroup F]
  {d : View K E} {n : ℕ} {b c x : ℝ} {f : ℋ (I → E → F)}

theorem Bd.hsum {J : Type*} {t : ℋ (Finset J)} {g : ℋ (J → E → F)}
    (hs : K.Bd c (t.card : ℋ ℝ))
    (h : ∀ j : ℋ J, Ev (j ∈ t) → d.Bd b (g j)) :
    d.Bd (b+c) (fun y => ∑ j ∈ t, g j y) := /-impl-/ by
  intro y hy
  refine (Gauge.Dom.hsum_card (w := d.w y * K.val ^ b) fun j hj => h j hj y hy).trans ?_
  apply (hs.dom.mul_right _).mono
  evt []
  rw [Real.rpow_add K.pos, ← mul_assoc (d.w y), mul_comm]

theorem Bd.dhsum (hs : K.Bd c (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → d.Bd b (f i)) :
    d.Bd (b+c) (fun y => ∑ i ∈ s, f i y) := /-impl-/ by
  conv => rhs; enter [cur, y]; rw [sum_enumFin]
  exact Bd.hsum (by simpa) fun _ hn => h _ (hn.mono enumFin_mem)

variable [NormedSpace ℝ F] {ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]

theorem Band.dhsum (hs : K.Bd c (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → d.Band n x b (f i)) :
    d.Band n x (b+c) (fun y => ∑ i ∈ s, f i y) := /-impl-/ by
  conv => rhs; enter [cur, y]; rw [sum_enumFin]
  exact Band.hsum (by simpa) fun _ hn => h _ (hn.mono enumFin_mem)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View
