module

public import OAI.NumberTheory.HeckeWeil.Prism.Kit.Bell
public import OAI.NumberTheory.HeckeWeil.Prism.ForgeAPI

/-!
# Integral row operations on prices

Fee invariance under row changes split over the integral
subring with row scores respected in both directions. One-sided
inequality more generally if the scores pass through a matrix
non-increasingly after accounting for coefficient valuations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Prism

open T

variable {K R S : Type} [Field K] {T : Tariff K}

lemma shade_nonneg {x} (h : T.abv x ≤ 1) : 0 ≤ shade T x :=
  mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr T.pos.le)
    (Real.log_nonpos (T.abv.nonneg x) h)

variable [Quiet T] [SaleAPI]

lemma Bell.empty_le {P : Price Site T} {A : Type} [CommRing A] [Algebra K A]
    {F G : Feat A} (h : F.X → False) : bell P F ≤ bell P G := by
  intro L
  change sale P (L.onF F) ≤ sale P (L.onF G)
  exact le_trans (le_of_eq ((sale_bot _).mpr (funext fun x => (h x.2).elim))) bot_le

namespace Feature

variable (P : Price Site T) [Fintype R]

/-- Matrix as a row gate at the hub. -/
lemma run_left_le (F : Packet K R) (J) (M : Matrix S R K) {u : R → ℝ} {v : S → ℝ}
    (w : ∀ i j, M i j ≠ 0 → v i ≤ u j + shade T (M i j)) :
    (F.left M).run P (podium K J v) ≤ F.run P (podium K J u) := by
  apply Bell.scalar_le.mp
  cases isEmpty_or_nonempty S
  · exact Bell.empty_le (fun x => (show S → False from fun i => isEmptyElim i) x.1)
  refine Bell.gate_zero (hub J) (Equiv.prodComm F.X R) (Equiv.prodComm F.X S)
    (fun i j => M j i) (fun _ _ _ _ _ _ _ r s => ⟨s, r.2⟩)
    (fun _ _ _ _ r => r.1 rfl) (fun _ _ => Set.toFinite _) ?_ ?_
  · intro x i
    rw [finsum_eq_sum_of_fintype]
    rfl
  · intro x i j h _
    change v j + F.s x ≤ u i + F.s x + _
    rw [add_right_comm]
    exact add_le_add_left (w j i h) _

variable [DecidableEq R] [Fintype S]

variable
    {M : Matrix S R K} {N : Matrix R S K} (h : N * M = 1)
    (m : ∀ i j, T.abv (M i j) ≤ 1) (n : ∀ i j, T.abv (N i j) ≤ 1)
    {u : R → ℝ} {v : S → ℝ}
    (p : ∀ i j, M i j ≠ 0 → v i = u j) (q : ∀ i j, N i j ≠ 0 → u i = v j)

include h m n p q

lemma fee_left (F : Packet K R) (J) :
    (F.left M).fee P J v = F.fee P J u := by
  have H := run_left_le P (F.left M) J N (u := v) (v := u) fun i j nz =>
    (q i j nz).le.trans (le_add_of_nonneg_right (shade_nonneg (n i j)))
  rw [left_left, h, left_one] at H
  exact congrArg EReal.toReal <| le_antisymm
    (run_left_le P F J M fun i j nz =>
      (p i j nz).le.trans (le_add_of_nonneg_right (shade_nonneg (m i j)))) H

lemma normFee_left (F : Packet K R) (J) :
    (F.left M).normFee P v J = F.normFee P u J := by
  unfold normFee
  apply fee_left P h m n
  · intro i j nz
    rw [p i j nz]
  · intro i j nz
    rw [q i j nz]

lemma book_left (F : Packet K R) :
    (F.left M).book P v = F.book P u := by
  unfold book
  rw [funext (normFee_left P h m n p q F)]

lemma blend_left (F G : Packet K R) (r) :
    (F.left M).blend (G.left M) P v r = F.blend G P u r :=
  iSup_congr fun _ => by rw [← left_mux, book_left P h m n p q]

end Feature
end OAI.NumberTheory.HeckeWeil.Prism
