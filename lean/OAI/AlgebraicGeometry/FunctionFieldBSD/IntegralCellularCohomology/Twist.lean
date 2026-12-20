module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.TwistTheory
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Top
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.CellTrace
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Spec
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCellularCohomology.Moment
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCellularCohomology.Square
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCellularCohomology.Compact
import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Padic

/-!
# Twisted length test away from p

Using the same cellular coordinates for the moment and length
computations.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCell

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
open Elle La Sel Index Filter

section

variable {ℓ : ℕ} [Fact ℓ.Prime]

-- evaluation valuation growing slower than any fraction of m².
private lemma estimate (P : Polynomial ℚ_[ℓ]) (hp : P ≠ 0) :
    ∀ᶠ m in atTop, P.eval (probe ℓ m : ℚ_[ℓ]) ≠ 0 ∧
      (P.eval (probe ℓ m : ℚ_[ℓ])).valuation ≤ ((m^2 / 2 : ℕ) : ℤ) := by
  obtain ⟨K, h⟩ := PolyFrac.padic_poly P hp 1 one_ne_zero
  filter_upwards [h, eventually_ge_atTop (K*2)] with m hm ge
  rw [one_mul] at hm
  rw [probe, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  refine ⟨hm.1, hm.2.trans ?_⟩
  rw [← Nat.cast_mul, Int.ofNat_le, Nat.le_div_iff_mul_le (by decide), sq, mul_right_comm]
  exact Nat.mul_le_mul_right _ ge

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private lemma cost {n : ℕ} (M : Matrix ι ι ℤ_[ℓ]) (h : (M.det : ℚ_[ℓ]) ≠ 0 ∧
    (M.det : ℚ_[ℓ]).valuation ≤ (n : ℤ)) : InvCost M n :=
  invCost_of_det (PadicInt.coe_eq_zero.not.mp h.1)
    (Int.ofNat_le.mp (PadicInt.valuation_coe M.det ▸ h.2))

private lemma ratio_value (F : Matrix ι ι ℤ_[ℓ]) (G : Matrix κ κ ℤ_[ℓ])
    (L : PolyFrac ℚ) (h : (L.map (Rat.castHom ℚ_[ℓ])).Cross (ratio F G)) :
    ∀ᶠ m in atTop,
      InvCost (pencil (probe ℓ m) F) (m^2/2) ∧
      InvCost (pencil (probe ℓ m) G) (m^2/2) ∧
      ((pencil (probe ℓ m) F).det.valuation : ℤ) - (pencil (probe ℓ m) G).det.valuation =
        padicValRat ℓ (L.eval (probe ℓ m)) := by
  let R := ratio F G
  let i := Rat.castHom ℚ_[ℓ]
  filter_upwards [estimate _ R.num_ne_zero, estimate _ R.den_ne_zero,
    estimate _ (L.map i).den_ne_zero] with m hf hg hd
  let z := probe ℓ m
  let j := algebraMap ℤ_[ℓ] ℚ_[ℓ]
  have num : R.num.eval (z : ℚ_[ℓ]) = ((pencil z F).det : ℚ_[ℓ]) := by
    change ((F.charpolyRev * 1).map j).eval _ = _
    rw [mul_one, ← map_natCast j z, Polynomial.eval_map_apply, PolyFrac.eval_det,
      Nat.cast_smul_eq_nsmul]
    rfl
  have den : R.den.eval (z : ℚ_[ℓ]) = ((pencil z G).det : ℚ_[ℓ]) := by
    change ((1 * G.charpolyRev).map j).eval _ = _
    rw [one_mul, ← map_natCast j z, Polynomial.eval_map_apply, PolyFrac.eval_det,
      Nat.cast_smul_eq_nsmul]
    rfl
  have eval : i (L.eval z) = R.eval z := by
    rw [← PolyFrac.eval_map_apply, map_natCast]
    exact h.eval_eq _ hd.1 hg.1
  rw [num] at hf
  rw [den] at hg
  refine ⟨cost _ hf, cost _ hg, ?_⟩
  rw [← Padic.valuation_ratCast]
  change _ = (i (L.eval z)).valuation
  rw [eval, PolyFrac.eval, num, den, div_eq_mul_inv,
    Padic.valuation_mul hf.1 (inv_ne_zero hg.1), Padic.valuation_inv,
    PadicInt.valuation_coe, PadicInt.valuation_coe, sub_eq_add_neg]

end

public instance instTwistTheory [TameTheory] [CellTheory] [FFPoly.Available] : TwistTheory where
  tame p ℓ _ _ ne A hA D bij := by
    have h := ready ne hA
    obtain ⟨C⟩ := CellTheory.cells ne
    constructor
    · intro n _ i
      have := C.finite n (h.lattice.lisse n) (h.compact n) i
      obtain ⟨e, _⟩ := h.compare D bij n i
      exact Finite.of_equiv _ e.toEquiv
    · intro n _ i h₁ h₂
      have := C.vanish n (h.lattice.lisse n) (h.compact n) i h₁ h₂
      obtain ⟨e, _⟩ := h.compare D bij n i
      exact e.surjective.subsingleton
  length p ℓ _ _ ne A hA L hL := by
    have h := ready ne hA
    obtain ⟨C⟩ := CellTheory.cells ne
    obtain ⟨c₁⟩ := coordinates h.lattice C.good1
    obtain ⟨c₂⟩ := coordinates h.lattice C.good2
    have cross : (L.map (Rat.castHom ℚ_[ℓ])).Cross (ratio c₁.F c₂.F) := by
      apply PolyFrac.cross_of_ghost
      intro r hr
      rw [moment ne hA.toGood C c₁ c₂ r hr, PolyFrac.ghost_map, hL r hr]
      rfl
    filter_upwards [ratio_value _ _ _ cross] with m ⟨f, g, val⟩ D bij
    let n := m^2
    let z := probe ℓ m
    have cmp i : len ℓ (twist D.frame (ℓ^n) z i).ker =
        len ℓ (fixator z ((A.pocketFrob.torsion (ℓ^n)).C.H i)).ker := by
      obtain ⟨e, eq⟩ := h.compare D bij n i
      exact (fixator_len z e eq).symm
    rw [pass, cmp, cmp, ← val]
    obtain ⟨i, q, inj, l, r, surj, ci, cq⟩ := C.present n (h.lattice.lisse n) (h.compact n)
    exact len_cells inj l r surj ci (C.d_phi _) cq
      (c₁.e n) (c₂.e n) c₁.F c₂.F (c₁.commute n) (c₂.commute n) f g

end OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCell
