module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.DyadicSpan
import Mathlib.RingTheory.LocalRing.Module

/-!
# Select translates with volume

Local-ring basis method as in PeriodBounds.ArithmeticOrbits.Tune.SingingProof
and ArithmeticOrbits.Resolution. Here directly in integral coordinates with
a given saturation multiplier, for the orbit-spacing conclusion
and for packing arrows. Credits throughout as project.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open Module Function

local notation "O" => ℤ_[2]
variable {I : Type} [Fintype I] [DecidableEq I]

lemma select {T : Type*} (v : T → I → O)
    {d : O} (ne : d ≠ 0)
    (h : ∀ x, d • x ∈ Submodule.span O (Set.range v)) :
    ∃ B : Matrix I I O, (∀ i, ∃ t, v t = B.col i) ∧
      (∀ t, ∃ x, B *ᵥ x = v t) ∧
      ‖d‖^Fintype.card I ≤ ‖B.det‖ := by
  let S := Submodule.span O (Set.range v)
  have dim : finrank O S = Fintype.card I := by
    let f : (I → O) →ₗ[O] S := ((d • LinearMap.id).codRestrict S h)
    have inj : Injective f := fun _ _ e =>
      smul_right_inj ne |>.mp (congrArg Subtype.val e)
    rw [← finrank_fintype_fun_eq_card (R:=O)]
    exact le_antisymm S.finrank_le (LinearMap.finrank_le_finrank_of_injective inj)
  let x (t) : S := ⟨v t, Submodule.subset_span ⟨_,rfl⟩⟩
  have := Module.finitePresentation_of_projective O S
  obtain ⟨K,a,b,eq⟩ := Module.exists_basis_of_span_of_flat x
    ((Submodule.span_range_subtype_eq_top_iff _ _).mpr rfl)
  let t := (b.indexEquiv (finBasisOfFinrankEq _ _ dim)).trans (Fintype.equivFin I).symm
  let B : Matrix I I O := Matrix.of fun i j => (b.reindex t j).val i
  have span : B.mulVecLin.range = S := by
    rw [range_mulVecLin]
    exact (Submodule.span_range_subtype_eq_top_iff _ (fun i => (b.reindex t i).property)).mp
      (b.reindex t).span_eq
  refine ⟨B,fun i => ⟨a (t.symm i),?_⟩,
    fun j => (show v j ∈ B.mulVecLin.range by rw [span]; exact (x j).property), ?_⟩
  · change _ = (b.reindex t i).val
    rw [Basis.reindex_apply, eq]
  obtain ⟨C,g⟩ := mat_range_lift (show (d • (1 : Matrix I I O)).mulVecLin.range ≤ B.mulVecLin.range by
    rw [span, mat_range_le]
    exact fun _ => h _)
  have vol : B.det * C.det = d^Fintype.card I := by rw [← det_mul, g, det_smul, det_one, mul_one]
  rw [← norm_pow, ← vol, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)

lemma minor {J} [Fintype J] (A : Matrix J I O) (C : Matrix I J O)
    (e : C * A = 1) :
    ∃ p : I ↪ J, ‖(A.submatrix p id).det‖ = 1 := by
  obtain ⟨B,hit,-,vol⟩ := select Aᵀ.col one_ne_zero (fun x => by
    rw [← range_mulVecLin]
    refine ⟨Cᵀ *ᵥ x, ?_⟩
    change Aᵀ *ᵥ _ = _
    rw [mulVec_mulVec, ← transpose_mul, e, transpose_one, one_mulVec, one_smul])
  rw [norm_one, one_pow] at vol
  choose p h using hit
  have inj : Injective p := by
    intro i j eq
    by_contra ne
    have z : B.det = 0 := det_zero_of_column_eq ne (by
      intro k
      change B.col i k = B.col j k
      rw [← h, ← h, eq])
    rw [z, norm_zero] at vol
    exact not_le_of_gt zero_lt_one vol
  have eq : A.submatrix p id = Bᵀ := Matrix.ext fun i j => congrFun (h i) j
  exact ⟨⟨p,inj⟩, show ‖(A.submatrix p id).det‖ = 1 by
    rw [eq, det_transpose]
    exact le_antisymm (PadicInt.norm_le_one _) vol⟩

-- cf Nonstandard.Dyadic.padic_inv_le (induction there); here via valuation.
public lemma d_floor (d : ℕ) (p : 0 < d) :
    1 ≤ (d : ℝ) * ‖(d : O)‖ := by
  have le : 2 ^ padicValNat 2 d ≤ d := Nat.le_of_dvd p pow_padicValNat_dvd
  rw [PadicInt.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr p.ne'),
    PadicInt.valuation, PadicInt.coe_natCast, Padic.valuation_natCast,
    Int.toNat_natCast, _root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv,
    one_le_div (by positivity)]
  exact_mod_cast le

public lemma OrbitSpan.bundle {T : Type*} {v : T → I → O} {S d}
    (h : OrbitSpan v S d) :
    ∃ B : Matrix S.s S.s O, (∀ i, ∃ t, read S O *ᵥ v t = B.col i) ∧
      (∀ t, ∃ x, B *ᵥ x = read S O *ᵥ v t) ∧
      1 ≤ (d : ℝ)^S.s.card * ‖B.det‖ := by
  obtain ⟨B,a,b,r⟩ := select _ (Nat.cast_ne_zero.mpr h.pos.ne') h.frame
  rw [Fintype.card_coe] at r
  refine ⟨_, a, b, le_trans ?_ (mul_le_mul_of_nonneg_left r (by positivity))⟩
  rw [← mul_pow]
  exact one_le_pow₀ (d_floor d h.pos)

public lemma OrbitSpan.rays {T : Type*} [Monoid T] {ρ : T →* GL I O} {v} {S d}
    (h : OrbitSpan (fun t => (ρ t).val *ᵥ v) S d) :
    ∃ B : Matrix I (Fin S.s.card) O, TranslateColumns ρ v B ∧ MinorBound B ((d:ℝ)^S.s.card) := by
  obtain ⟨B,hit,span,vol⟩ := h.bundle
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S.s)).symm
  refine ⟨(post S O * B).submatrix id e, ⟨fun i => ?_, fun t => ?_⟩, ?_⟩
  · obtain ⟨t,b⟩ := hit (e i)
    exact ⟨t, ((post_read S _).mpr (h.mem t)).symm.trans (congrArg (post S O *ᵥ ·) b)⟩
  · obtain ⟨x,b⟩ := span t
    refine ⟨x ∘ e, ?_⟩
    rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, comp_id,
        comp_id, ← mulVec_mulVec, b]
    exact (post_read S _).mpr (h.mem _)
  · obtain ⟨p,eq⟩ := minor _ _ (read_post S O)
    refine ⟨e.toEmbedding.trans p, ?_⟩
    change 1 ≤ _ * ‖(((post S O * B).submatrix p id).submatrix e e).det‖
    rw [det_submatrix_equiv_self, show (post S O * B).submatrix p id =
      (post S O).submatrix p id * B from rfl, det_mul, norm_mul, eq, one_mul]
    exact vol

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
