module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Basic
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Rescaling
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Jacobian
import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Taylor
import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Weight
import OAI.RingTheory.Frobenius.ExtendBasis
import Mathlib.Algebra.BigOperators.WithTop

/-!
# Contraction of formal motions on a Cartier frame

To test a formal motion for contraction, it suffices to test it on an
orthogonal p-basis. More generally, if each Cartier term exceeds the input
value by at most `C`, a margin of `2C` in the positive Taylor orders on
the basis gives a margin of `C` throughout the field.

In particular, a bound on the gain in logarithmic volume gives a criterion
for contraction of the elementary shifts. Conversely, contracting shifts
give an upper bound on that gain. We construct the shifts using the
common denominator of a frame.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius OAI.RingTheory.Dimension

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame

open FormalMotion

variable {k K ι Γ : Type*} [Field k] [Field K] [Algebra k K]
variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {A : Subalgebra k K} {σ : FormalMotion A} {v : LogValuation K Γ} {c b : Γ}
variable {x : ι → K} {i : ι} {d : K} {p : ℕ}

private lemma margin_iff {x y : WithBot Γ} {a : Γ} :
    x + ↑a ≤ y ↔ x ≤ y + ↑(-a) := by
  have h : (a : WithBot Γ) ≠ ⊥ := WithBot.coe_ne_bot
  rw [← WithBot.add_le_add_iff_right (x := x) h, add_assoc, ← WithBot.coe_add,
    neg_add_cancel, WithBot.coe_zero, add_zero]

private def Margin (σ : FormalMotion A) (v : LogValuation K Γ) (c b : Γ) (f : K) : Prop :=
  ∀ j, 0 < j → σ.weight v c j f + ↑b ≤ v f

private lemma Margin.le {f : K} (hf : Margin σ v c b f) (hb : 0 ≤ b) (j : ℕ) :
    σ.weight v c j f ≤ v f := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  exact (le_add_of_nonneg_right (WithBot.coe_nonneg.mpr hb)).trans (hf j hj)

private lemma Margin.mul {f g : K} (hf : Margin σ v c b f) (hg : Margin σ v c b g)
    (hb : 0 ≤ b) : Margin σ v c b (f * g) := by
  intro j hj
  rw [margin_iff, v.map_mul]
  refine σ.weight_mul_le v c fun r s hrs => margin_iff.mp ?_
  by_cases hr : 0 < r
  · rw [add_right_comm]
    exact add_le_add (hf r hr) (hg.le hb s)
  rw [add_assoc]
  exact add_le_add (hf.le hb r) (hg s (by omega))

public section

variable [Fact p.Prime] [CharP K p]

section
variable [Finite ι]

/-- A margin twice the Cartier loss on the basis suffices for contraction on the field. -/
lemma contracts_of_cartierTerm_le (C : Γ) (hC : 0 ≤ C) (hx : IsPBasis p x)
    (loss : ∀ f e, v (hx.coeff f e ^ p * pMonomial x e) ≤ v f + ↑C)
    (bound : ∀ i (j : ℕ), 0 < j → v (σ.taylor j (x i)) + ↑(j • c + (C + C)) ≤ v (x i)) :
    σ.Contracts v c := by
  let := Fintype.ofFinite ι
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have nn := add_nonneg hC hC
  have one : Margin σ v c (C + C) 1 :=
    fun j hj => by simp [FormalMotion.weight_one, hj.ne']
  have vars (i) : Margin σ v c (C + C) (x i) := fun j hj => by
    rw [FormalMotion.weight, add_assoc, ← WithBot.coe_add]
    exact bound i j hj
  have mon (e : ι → Fin p) : Margin σ v c (C + C) (pMonomial x e) := by
    obtain ⟨_, _, he⟩ := monomial_induction (fun _ => Margin σ v c (C + C)) x
      one vars (fun hf hg => hf.mul hg nn) e
    exact he
  -- Stronger claim with a margin: giving back C suffices due to the
  -- Frobenius multiplication by p ≥ 2 at each recursive step.
  suffices ∀ f, Margin σ v c C f from fun j f => (this f).le hC j
  intro f j
  induction j using Nat.strong_induction_on generalizing f with | h j ih =>
  intro hj
  rw [margin_iff]
  refine σ.weight_le_of_coeff v c hx fun e r s hrs => margin_iff.mp ?_
  apply (WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := C))).mp
  rw [add_assoc, ← WithBot.coe_add]
  refine le_trans ?_ (loss f e)
  rw [v.map_mul, v.map_pow]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [σ.weight_zero_apply, add_assoc]
    exact add_le_add le_rfl (mon e s (by simpa [← hrs] using hj))
  · rw [add_right_comm]
    refine add_le_add ?_ ((mon e).le nn s)
    have hlt : r < j := by
      have := Nat.mul_le_mul_right r hp
      omega
    have hmargin : C + C ≤ p • C := by
      simpa [two_smul] using nsmul_le_nsmul_left hC hp
    refine le_trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr hmargin)) ?_
    rw [WithBot.coe_nsmul, ← smul_add]
    exact nsmul_le_nsmul_right (ih r hlt _ hr) p

lemma contracts_of_orthogonalPMonomials (hx : IsPBasis p x) (h : v.OrthogonalPMonomials p x)
    (bound : ∀ i (j : ℕ), 0 < j → v (σ.taylor j (x i)) + ↑(j • c) ≤ v (x i)) :
    σ.Contracts v c := by
  refine contracts_of_cartierTerm_le 0 le_rfl hx ?_ ?_
  · simpa only [WithBot.coe_zero, add_zero] using h.coeff hx
  simpa only [add_zero] using bound

lemma contracts_shift_of_orthogonalPMonomials (hx : IsPBasis p x) (h : v.OrthogonalPMonomials p x)
    (shift : σ.IsShift x i d) (bound : v d + ↑c ≤ v (x i)) :
    σ.Contracts v c := by
  apply contracts_of_orthogonalPMonomials hx h
  simpa only [add_zero] using shift.taylor_le (c := c) (b := 0) (v := v) (by rwa [add_zero])

end

variable [Fintype ι] [DecidableEq ι] {hx : IsPBasis p x}

lemma LogVolumeBound.contracts (h : LogVolumeBound v hx b)
    (bound : ∀ i (j : ℕ), 0 < j → v (σ.taylor j (x i)) +
      ↑(j • c + (2 * (Fintype.card ι * (p - 1))) • b) ≤ v (x i)) :
    σ.Contracts v c := by
  refine contracts_of_cartierTerm_le _ (nsmul_nonneg h.nonneg _) hx h.cartierTerm_le ?_
  simpa only [two_mul, add_nsmul] using bound

lemma LogVolumeBound.contracts_shift (h : LogVolumeBound v hx b) (shift : σ.IsShift x i d)
    (bound : v d + ↑(c + (2 * (Fintype.card ι * (p - 1))) • b) ≤ v (x i)) :
    σ.Contracts v c :=
  h.contracts (shift.taylor_le bound)

/-- Contracting each coordinate shift bounds the volume gain of any basis change. -/
lemma logVolumeBound_of_shift {σ : ι → FormalMotion A} {d : ι → K} {c : ι → Γ}
    (hx : IsPBasis p x) (shift : ∀ i, (σ i).IsShift x i (d i))
    (contract : ∀ i, (σ i).Contracts v (c i))
    (lb : ∀ i, v (x i) ≤ v (d i) + ↑(c i + b)) :
    LogVolumeBound v hx (Fintype.card ι • b) := by
  refine logVolumeBound_of_jacobianDet hx (fun i => v.le_value (x i)) (fun i => (contract i).deriv_le) ?_
  -- Diagonal Jacobian: bound for each column individually.
  have diag : (Matrix.of fun i j => (σ j).deriv (x i)) = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · simp [hij, (shift j).deriv_move]
    · simp [hij, (shift j).deriv_fix hij]
  have sub : (∑ i, v.value (x i)) - (∑ i, c i) - Fintype.card ι • b =
      ∑ i, (v.value (x i) + -(c i + b)) := by
    simp only [← sub_eq_add_neg, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, sub_sub]
  rw [jacobianDet, diag, Matrix.det_diagonal, v.map_prod, sub, WithBot.coe_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [WithBot.coe_add, ← v.eq_value (hx.ne_zero i), margin_iff, neg_neg]
  exact lb i

end

/-! ## Coordinate shifts in a frame -/

public section

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
variable [Fact (ringChar k).Prime] [CharP K (ringChar k)] [PerfectField k]

variable (F : CartierFrame A)

/-- Translate one frame coordinate by the parameter times the denominator to the power `2p`. -/
@[expose]
noncomputable def shift (i : Fin (enatTrdeg k K).toNat) : FormalMotion A :=
  (FormalMotion.exists_shift_of_denominator F.isDenominator F.denominator_mem F.coord_mem i).choose

lemma isShift (i) : (F.shift i).IsShift F.coord i (F.denominator ^ (2 * ringChar k)) :=
  (FormalMotion.exists_shift_of_denominator F.isDenominator F.denominator_mem F.coord_mem i).choose_spec

end

end OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame
