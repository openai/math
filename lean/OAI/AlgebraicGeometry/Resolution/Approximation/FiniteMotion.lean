module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Weight
public import OAI.RingTheory.ValueField.Scale
public import OAI.RingTheory.LogValuation.Abhyankar
public import OAI.RingTheory.LogValuation.OrthogonalPMonomials
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.EssentialFiniteness
import OAI.AlgebraicGeometry.Resolution.Approximation.RankOne
import OAI.RingTheory.LogValuation.UnitLifts
import OAI.AlgebraicGeometry.Resolution.Approximation.Specialization
import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Contraction
import OAI.RingTheory.Frobenius.PowerSeries
import OAI.RingTheory.LogValuation.AbhyankarResidue
import OAI.RingTheory.LogValuation.OrthogonalPBasis

/-!
# From rank-one potency to finite motion approximation

At the first non-Abhyankar scale, the coarsening admits a toric basis. Adjoin unit
lifts of a residual p-basis to obtain an orthogonal p-basis for the coarsening.
The residual valuation fails the Abhyankar equality since residual orthogonality
would lift to the finer valuation. A distortion bound descends to the residue field.

Apply rank-one potency and specialization on the residue field. Lift the motion
coefficientwise on the lifted coordinates and fix the toric basis. Orthogonality
gives contraction for the coarsening, and equality on the residual p-basis identifies
the reduction of the lifted motion. Dividing tests by toric monomials reduces them
to units, where the estimates and the witness to noncontraction transfer directly.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius OAI.RingTheory.Dimension OAI.RingTheory.LogValuation

universe u

namespace OAI.AlgebraicGeometry.Resolution.Approximation

section

open PowerSeries Simultaneous

variable {K : Type u} [Field K] {m v : LogValuation K ValueField} {R : ValueField}
  {w : LogValuation m.Residue ℝ}

variable {k : Type u} [Field k] [Algebra k K]
local notation "Move" => FormalMotion (⊤ : Subalgebra k K)

/-- Reduction of a contracting motion to a motion on the residue field. -/
theorem exists_residue_motion {s : Move} (contract : ∀ j z, m (s.taylor j z) ≤ m z) :
    ∃ t : m.Residue →+* PowerSeries m.Residue, (∀ a, constantCoeff (t a) = a) ∧
      ∀ j z, m z ≤ 0 → m.residue (s.taylor j z) = coeff j (t (m.residue z)) := by
  have ineq {z : K} (hz : m z ≤ 0) (j) : m (s.taylor j z) ≤ 0 := (contract ..).trans hz
  choose l hl residue using m.exists_residue
  let t a := PowerSeries.mk fun j => m.residue (s.taylor j (l a))
  have val (j) (z) (hz : m z ≤ 0) : m.residue (s.taylor j z) = coeff j (t (m.residue z)) := by
    dsimp only [t]
    rw [coeff_mk, m.residue_eq_iff (ineq hz _) (ineq (hl _) _), ← map_sub]
    exact (contract ..).trans_lt ((m.residue_eq_iff hz (hl _)).mp (residue _).symm)
  refine ⟨{ toFun := t, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_, val⟩
  · ext j
    rw [← m.residue_one, ← val _ _ m.map_one.le, s.taylor_one, coeff_one]
    split <;> simp
  · intro a b
    obtain ⟨x, hx, rfl⟩ := m.exists_residue a
    obtain ⟨y, hy, rfl⟩ := m.exists_residue b
    have mul {z t : K} (hz : m z ≤ 0) (ht : m t ≤ 0) : m (z * t) ≤ 0 :=
      (m.map_mul ..).le.trans (add_nonpos hz ht)
    ext j
    rw [← m.residue_mul hx hy, ← val _ _ (mul hx hy), s.taylor_mul, coeff_mul, m.residue_sum]
    · refine Finset.sum_congr rfl fun _ _ => ?_
      rw [m.residue_mul (ineq hx _) (ineq hy _), val _ x hx, val _ y hy]
    · exact fun _ _ => mul (ineq hx _) (ineq hy _)
  · ext j
    rw [← m.residue_zero, ← val _ _ (by simp)]
    simp
  · intro a b
    obtain ⟨x, hx, rfl⟩ := m.exists_residue a
    obtain ⟨y, hy, rfl⟩ := m.exists_residue b
    ext j
    rw [← m.residue_add hx hy, ← val _ _ (m.map_add_le hx hy), map_add,
      m.residue_add (ineq hx _) (ineq hy _), val _ x hx, val _ y hy, map_add]
  · intro a
    change constantCoeff (t a) = a
    dsimp only [t]
    rw [← coeff_zero_eq_constantCoeff, coeff_mk, s.taylor_zero, residue]

variable {ι : Type} [Fintype ι] {n : ℕ} {t : ι → K} {x : Fin n → m.Residue} {Y : Fin n → K}

/-- Monomial normalizers are fixed if toric parameters are fixed. -/
theorem taylor_mul_monomial (T : ToricBasis m t) {s : Move}
    (fixed : ∀ i, s.series (t i) = C (t i)) (j : ℕ) (z f : K) :
    s.taylor j (z * T.monomial f) = s.taylor j z * T.monomial f := by
  have mm : s.series (T.monomial f) = C (T.monomial f) := by
    change T.monomial f ∈ s.series.toRingHom.eqLocusField C
    unfold ToricBasis.monomial
    exact prod_mem fun i _ => zpow_mem (fixed i) _
  rw [s.taylor_apply, map_mul, mm, coeff_mul_C, ← s.taylor_apply]

variable [Fact (ringChar k).Prime] [PerfectField k] [CharP K (ringChar k)]
local notation "p" => ringChar k

/-- Lift a residual motion, retaining the degree bound on coordinates. -/
theorem lift_motion
    (T : ToricBasis m t) (hx : IsPBasis p x) (L : UnitLifts m x Y)
    (hy : IsPBasis p (Sum.elim t Y))
    {a : m.Residue →+* PowerSeries m.Residue} (base : ∀ z, constantCoeff (a z) = z)
    {d : ℕ} (cut : ∀ i j, d < j → coeff j (a (x i)) = 0) :
    ∃ s : Move, (∀ i j, d < j → s.taylor j (Sum.elim t Y i) = 0) ∧
      (∀ i, s.series (t i) = C (t i)) ∧ (∀ j z, m (s.taylor j z) ≤ m z) ∧
      ∀ j z, m z ≤ 0 → m.residue (s.taylor j z) = coeff j (a (m.residue z)) := by
  -- Prescribe the coefficients of the lifted parameters, then extend.
  have pick (i) (j : ℕ) :
      ∃ z, (j = 0 → z = Y i) ∧ m z ≤ 0 ∧ m.residue z = coeff j (a (x i)) ∧ (d < j → z = 0) := by
    by_cases h : j = 0
    · subst j
      exact ⟨Y i, fun _ => rfl, (L.val_eq_zero i).le, by simp [L.residue_eq, base], by simp⟩
    by_cases hd : d < j
    · exact ⟨0, by simp [cut i j hd, h]⟩
    obtain ⟨z, hz, hr⟩ := m.exists_residue (coeff j (a (x i)))
    exact ⟨z, by simp [h], hz, hr, by simp [hd]⟩
  choose b initialForm bounded residue small using pick
  let u := Sum.elim (fun i => C (t i)) (fun i => PowerSeries.mk (b i))
  have bu (i) : constantCoeff (u i) = Sum.elim t Y i := by
    cases i with
    | inl i => exact constantCoeff_C _
    | inr i =>
      simp only [u, Sum.elim_inr, ← coeff_zero_eq_constantCoeff, coeff_mk]
      exact initialForm i 0 rfl
  obtain ⟨g, bg, move⟩ := (hy.existsUnique_powerSeriesLift (RingHom.id K) u bu).exists
  have comm (c : k) : g (algebraMap k K c) = algebraMap k (PowerSeries K) c := by
    rw [powerSeries_apply_of_perfect p, bg, PowerSeries.algebraMap_apply]
    rfl
  let s : Move := ⟨⟨g, comm⟩, bg, fun _ _ _ => trivial⟩
  have fixed (i) : s.series (t i) = C (t i) := move (.inl i)
  have D (i j) : s.taylor j (Y i) = b i j := by
    rw [s.taylor_apply, show s.series (Y i) = PowerSeries.mk (b i) from move (.inr i), coeff_mk]
  have zero (i j) (hj : 0 < j) : s.taylor j (t i) = 0 := by
    rw [s.taylor_apply, fixed, coeff_C, ite_eq_right hj.ne']
  -- Coarse contraction by orthogonality.
  have ct : s.Contracts m 0 := by
    refine CartierFrame.contracts_of_orthogonalPMonomials hy (L.orthogonalPMonomials T hx) ?_
    rintro (i | i) j hj
    · simp [zero i j hj]
    · simpa [D, L.val_eq_zero] using bounded i j
  have ct' (j z) : m (s.taylor j z) ≤ m z := by simpa using ct j z
  refine ⟨s, ?_, fixed, ct', ?_⟩
  · rintro (i | i) j hj
    · exact zero i j (Nat.zero_le _ |>.trans_lt hj)
    · rw [Sum.elim_inr, D, small i j hj]
  -- The induced motion agrees with a on a p-basis, hence is a.
  obtain ⟨q, bq, eq⟩ := exists_residue_motion ct'
  have : q = a := hx.spanning.powerSeries_ext (by simp [bq, base]) fun i => by
    ext j
    have e := eq j _ (L.val_eq_zero i).le
    rwa [D, residue, L.residue_eq, eq_comm] at e
  exact this ▸ eq

variable [Algebra.EssFiniteType k K]

/-- Choose a residual p-basis, so that if the residual valuation were
Abhyankar then the basis would be orthogonal. -/
theorem exists_residue_basis (u : LogValuation K ℝ) [u.Trivial k] :
    ∃ x : Fin (enatTrdeg k K).toNat → K, IsPBasis p x ∧
      (u.IsAbhyankar k → u.OrthogonalPMonomials p x) := by
  by_cases h : u.IsAbhyankar k
  · have : IsFractionRing (⊤ : Subalgebra k K) K := IsFractionRing.of_field _ _ fun z =>
      ⟨⟨z, trivial⟩, ⟨1, trivial⟩, (div_one z).symm⟩
    obtain ⟨x, hx, ho, -⟩ :=
      h.exists_orthogonal_pBasis_of_essFiniteType p ⊤
    exact ⟨x, hx, fun _ => ho⟩
  · obtain ⟨x, hx⟩ := exists_isPBasis ((pRank_eq_enatTrdeg p k K).trans
      (ENat.natCast_toNat (enatTrdeg_lt_top k _).ne).symm)
    exact ⟨x, hx, fun h' => (h h').elim⟩

/-- Bounded p-basis distortion for a real valuation of positive transcendence
defect gives a motion violating contraction but passing any finite tests. -/
theorem hasMotionForFiniteTests_of_not_isAbhyankar
    (u : LogValuation K ℝ) [u.Trivial k]
    {x : Fin (enatTrdeg k K).toNat → K} (hx : IsPBasis p x)
    (bad : ¬ u.IsAbhyankar k)
    {D : ℝ} (loss : ∀ f e, u (hx.coeff f e ^ p * pMonomial x e) ≤ u f + D) :
    Specialization.HasMotionForFiniteTests u x := by
  let := u.toNormedField
  let := u.ultrametric
  have : (logNorm K).Trivial k := u.logNorm_eq_self.symm ▸ inferInstanceAs (u.Trivial k)
  have bad' : ¬ (logNorm K).IsAbhyankar k := by
    -- dependent instance
    have aux (v : LogValuation K ℝ) [v.Trivial k] (h : v = u) : ¬ v.IsAbhyankar k := by
      subst v
      exact bad
    exact aux _ u.logNorm_eq_self
  have lt : enatTrdeg k (logNorm K).AssociatedGraded < (enatTrdeg k K).toNat := by
    rw [ENat.natCast_toNat (enatTrdeg_lt_top k K).ne]
    exact lt_of_le_of_ne ((logNorm K).enatTrdeg_graded_le k) bad'
  have bound : PMonomialBound p x (Real.exp D) := by
    intro c e
    have h := loss (pSum p x c) e
    rw [hx.coeff_pSum, ← u.logNorm_eq_self, logNorm_le, expBot_add, expBot_logNorm, expBot_coe] at h
    rwa [mul_comm (Real.exp D)]
  have arc := hasPotentExtension_of_graded_trdeg_lt k K hx ⟨_, bound⟩ lt
  rw [← u.logNorm_eq_self]
  exact Specialization.hasMotionForFiniteTests_of_hasPotentExtension hx bound arc

omit [Algebra.EssFiniteType k K] in
/-- Convert residual tests and violation into the required finite
tests and violation upstairs. -/
theorem lift_finiteMotion (hv : v.Refines m R w) (big : v.map (ValueField.aboveScale R) = m)
    (T : ToricBasis m t) (hx : IsPBasis p x) (L : UnitLifts m x Y)
    (hy : IsPBasis p (Sum.elim t Y))
    (approx : Specialization.HasMotionForFiniteTests w x)
    (S : Set K) (hs : S.Finite) (N : ℝ) (J : ℕ → ℕ) :
    ∃ (s : Move) (c : ValueField) (d : ℕ),
      (∀ i j, d < j → s.taylor j (Sum.elim t Y i) = 0) ∧
      ¬ s.Contracts v c ∧
      ∀ f ∈ S, ∀ j ≤ J d,
        s.weight v c j f ≤ v f ∧ (d < j → s.weight v c j f + ↑(N • R) ≤ v f) := by
  -- Apply residual approximation to normalized residues.
  let r (f : K) := m.residue (f / T.monomial f)
  obtain ⟨a, c, d, base, cut, fail, test⟩ := approx _ (hs.image r) N J
  obtain ⟨s, poly, fixed, ct, residue⟩ := lift_motion T hx L hy base cut
  have cmp {z : K} (hz : m z = 0) (j : ℕ) (M : ℝ) :
      s.weight v (c • R) j z + ↑(M • R) ≤ v z ↔
      w (coeff j (a (m.residue z))) + ↑(j • c) + ↑M ≤ w (m.residue z) := by
    rw [FormalMotion.weight, add_assoc, ← WithBot.coe_add, ← smul_assoc, ← add_smul,
      hv.add_le_iff_residue_add_le big ((ct j z).trans hz.le) hz, residue j z hz.le,
      WithBot.coe_add, add_assoc]
  refine ⟨s, c • R, d, poly, ?_, ?_⟩
  · -- Lift a witness to failure of contraction.
    intro hc
    obtain ⟨y, j, lt⟩ := fail
    have ny : y ≠ 0 := by rintro rfl; simp at lt
    obtain ⟨z, hz, rfl⟩ := m.exists_residue_ne ny
    have lower : s.weight v (c • R) j z ≤ v z := hc j z
    exact lt.not_ge (by simpa using (cmp hz j 0).mp (by simpa using lower))
  · intro f hf j hj
    by_cases nf : f = 0
    · simp [nf]
    have trans (M : ℝ)
        (bound : w (coeff j (a (r f))) + ↑(j • c) + ↑M ≤ w (r f)) :
        s.weight v (c • R) j f + ↑(M • R) ≤ v f := by
      rw [FormalMotion.weight, ← div_mul_cancel₀ f (T.monomial_ne_zero f),
        taylor_mul_monomial T fixed, v.map_mul, v.map_mul, add_right_comm _ (v (T.monomial f)),
        add_right_comm _ (v (T.monomial f))]
      exact add_le_add ((cmp (T.val_div_monomial nf) j M).mpr bound) le_rfl
    obtain ⟨b, tail⟩ := test _ (Set.mem_image_of_mem r hf) j hj
    exact ⟨by simpa using trans 0 (by simpa using b), fun h => trans N (tail h)⟩

end

/-- At the first scale where the Abhyankar equality fails, choose a p-basis
orthogonal for the coarsening. If the distortion is bounded at this scale,
a motion can pass any prescribed finite contraction tests while failing to contract globally.
On the basis the motion is polynomial, with degree bound `d`. The finite tests
up to order `J d` allow an extra margin `N` at orders greater than `d`. -/
public theorem exists_motion_of_not_isAbhyankar
    (k : Type u) [Field k] [PerfectField k] [Fact (ringChar k).Prime]
    (K : Type u) [Field K] [Algebra k K] [CharP K (ringChar k)] [Algebra.EssFiniteType k K]
    (v : LogValuation K ValueField) [v.Trivial k] (R : ValueField) (pos : 0 < R)
    (small : ∀ f, ValueField.atScale R (v.value f) = v.value f)
    (bad : ¬ v.IsAbhyankar k) (hm : (v.map (ValueField.aboveScale R)).IsAbhyankar k) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → K) (hx : IsPBasis (ringChar k) x),
      (v.map (ValueField.aboveScale R)).OrthogonalPMonomials (ringChar k) x ∧
      ∀ C : ℝ, (∀ f e, v (hx.coeff f e ^ ringChar k * pMonomial x e) ≤ v f + ↑(C • R)) →
      ∀ H : Set K, H.Finite → ∀ (N : ℝ) (J : ℕ → ℕ),
        ∃ (σ : Simultaneous.FormalMotion (⊤ : Subalgebra k K)) (c : ValueField) (d : ℕ),
          (∀ i j, d < j → σ.taylor j (x i) = 0) ∧
          ¬ σ.Contracts v c ∧
          ∀ f ∈ H, ∀ j ≤ J d,
            σ.weight v c j f ≤ v f ∧
            (d < j → σ.weight v c j f + ↑(N • R) ≤ v f) := by
  let m := v.map (ValueField.aboveScale R)
  change m.IsAbhyankar k at hm
  have := hm.essFiniteType_residue
  obtain ⟨w, hv⟩ : ∃ w, v.Refines m R w :=
    exists_residue_valuation pos (fun z => (v.map_value _ z).symm) small
  have : w.Trivial k := (hv.trivial_iff k).mp inferInstance
  -- Choose a toric tuple and lift a residual p-basis.
  obtain ⟨n, b, t, hn, ht⟩ := m.exists_basis_valueGroup_apply hm.fg_valueGroup
  have T := ToricBasis.of_basis b m.value_mem_valueGroup ht
  obtain ⟨x, hx, orth⟩ := exists_residue_basis (k := k) w
  choose Y val residue using fun i => m.exists_residue_ne (hx.ne_zero i)
  have L : UnitLifts m x Y := ⟨val, residue⟩
  have hy : IsPBasis (ringChar k) (Sum.elim t Y) := by
    refine (L.isPIndependent T hx).isPBasis ?_
    rw [pRank_eq_enatTrdeg _ k, Nat.card_sum, Nat.card_fin, Nat.card_fin, Nat.cast_add,
      ENat.natCast_toNat (enatTrdeg_lt_top k m.Residue).ne, ← hn,
      hm.rationalRank_add_enatTrdeg_residue]
  refine ⟨_, inferInstance, _, hy, L.orthogonalPMonomials T hx, fun D loss => ?_⟩
  -- The residual valuation is not Abhyankar.
  have bw : ¬ w.IsAbhyankar k := fun good =>
    bad ((L.orthogonalPMonomials_refinement T hx hv (orth good)).isAbhyankar k hy)
  have tests := hasMotionForFiniteTests_of_not_isAbhyankar w hx bw
    (L.residue_coeff_le T hx hv hy loss)
  exact lift_finiteMotion hv rfl T hx L hy tests

end OAI.AlgebraicGeometry.Resolution.Approximation
