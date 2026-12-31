module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Discount.DiscountLemmas
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rewind

/-!
# Cash out a discount after actor cancellation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Discount

open ED Cap

variable {R : Type} [CommRing R] [Algebra K0 R]
variable {U : Type} [AddCommGroup U] [Lattice U] [Module ℝ U]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U] {B : Budget R U}
variable [B.Scalar]
variable [Quartic] [Package] {M : ℕ} [NeZero M]

variable {T : Shape B ℝ} {d L a : U} {f : ℝ} {x : Pulse B (J M)}

lemma cash (h : T.Discount d L a f x 0) (hr : T.Regular) (ha : 0 ≤ a)
    (hL : 0 ≤ L) (hf : 0 < f) (hx : x ∈ B.pulse (J M) d) :
    ∃ s : ℝ, 0 ≤ s ∧ ∃ ℓ, Color.of B.quiet ℓ = x ∧
      Under (T.route (d + (4 : ℝ) • L + s • a) 0 (10 * f)) (J.tor M _ ℓ) := by
  obtain ⟨t, ht, ℓ, hℓ, u⟩ := h.neg hr ha hL hf.le
  let s := t + t / f
  have hst : t ≤ s := le_add_of_nonneg_right (by positivity)
  let v := d + L + t • a
  have hv : d ≤ v := le_add_of_le_of_nonneg (le_add_of_nonneg_right hL) (smul_nonneg ht ha)
  have e : Color.of B.quiet (-ℓ) = x := by rw [map_neg, hℓ, neg_neg]
  rw [neg_zero, zero_sub, ← map_neg] at u
  refine ⟨s, ht.trans hst, -ℓ, e, ?_⟩
  apply Under.mono _ (hr.route_mono le_rfl le_rfl (show 3 * (3 * f) ≤ _ by linarith))
  refine hr.release_route ?_ (by positivity) ?_ u ?_ ?_
  · exact add_nonneg (smul_nonneg (by positivity) hL) (smul_nonneg ht ha)
  · rw [e]
    exact Budget.pulse_mono hr.costs_closed hv hx
  · exact add_le_add (add_le_add le_rfl (le_smul_of_one_le_left hL (by norm_num)))
      (smul_le_smul_of_nonneg_right hst ha)
  · apply le_of_eq
    dsimp [s]
    match_scalars <;> field_simp <;> ring

end OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Discount
