module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Sun
import OAI.NumberTheory.Langlands.PrismSandwich

/-!
# Raw window sandwich criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Scope.Valid

variable {L W : Type} [CompleteLattice L] [Ranked L] [Lattice W]
  [RoomAPI] {R : Scope L W} (h : R.Valid)

theorem prism_strip {a b : ℝ} (hab : a ≤ b) {x} (hx : R.Good x) :
    h.prism.strip a b x = R.pt (R.strip a b x) := by
  rcases hab.eq_or_lt with rfl|hab
  · have e := h.strip_clip (a := a) le_rfl le_rfl le_rfl hx
    rw [sup_eq_left.mpr inf_le_right] at e
    rw [h.prism.strip_le_case le_rfl, ← h.fm.pt_base]
    exact (h.pt_eq_iff (h.sees_base a) (h.sees_strip le_rfl hx)).mpr e
  · rw [Prism.strip, dite_eq_left (sub_pos.mpr hab), rect_prism, ← h.fm.pt_strip _ _ hx]
    simp

include h in
/-- A lattice input represents a solar image if clipped between the
corresponding strips on all windows. -/
theorem pt_eq_sun {v} (hv : R.Sees v) {X : Score2 L}
    (hg : ∀ s, R.Good (X.ge s)) (ht : ∀ s, R.Good (X.gt s))
    (lo : ∀ {a b}, a < b → R.strip a b (X.ge b) ≤ v ⊔ R.base a)
    (hi : ∀ {a b}, a < b → (v ⊔ R.base a) ⊓ R.base b ≤ R.strip a b (X.gt a)) :
    R.pt v = R.sun X := by
  rw [← h.send_prism]
  symm
  apply Prism.Sends.send_eq
  apply Prism.Sandwich.sends
  constructor
  · intro a b w
    rw [h.prism_strip w.le (hg _), ← h.fm.pt_base, ← h.fm.pt_sup hv (h.sees_base _)]
    exact h.pt_mono (h.sees_strip w.le (hg _)) (h.sees_sup hv (h.sees_base _)) (lo w)
  · intro a b w
    have k := h.sees_sup hv (h.sees_base a)
    rw [h.prism_strip w.le (ht _), ← h.fm.pt_base, ← h.fm.pt_base,
      ← h.fm.pt_sup hv (h.sees_base _), ← h.fm.pt_inf k (h.sees_base _)]
    exact h.pt_mono (h.sees_inf k (h.sees_base _)) (h.sees_strip w.le (ht _)) (hi w)

end Scope.Valid

end OAI.NumberTheory.Langlands.BlochKato.Section
