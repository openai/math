module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.FixedFlag
public import OAI.AlgebraicGeometry.ZilberPink.Period.OrbitRank
import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Dictionary

/-!
# Open rank test
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open Set Classical

open Period Groups PeriodBounds Matrix
open Filter _root_.Topology

variable {i : FI} (X : AffineSystem i)

abbrev Square := Matrix X.n X.n ℂ

variable (L : Submodule ℂ (Square X)) (d : ℕ) (g : GroupGL X)

lemma para (A : Square X) :
    A ∈ parabolic (flag X g) ↔ ShiftGE X.grade X.grade 0 (g⁻¹.val * A * g.val) := by
  have h : FlagInterpolation.Shows (flag X g) X.grade g.val := ⟨g.isUnit,rfl⟩
  rw [Matrix.coe_units_inv]
  exact h.maps_iff h

lemma rank_test :
    d ≤ orbitRank L (flag X g) ↔
      ∃ A : Fin d → Square X, (∀ k, A k ∈ L) ∧
        ∀ c : Fin d → ℂ, ShiftGE X.grade X.grade 0
          (g⁻¹.val * (∑ k, c k • A k) * g.val) → ∀ k, c k = 0 := by
  unfold orbitRank
  rw [← (L.map _).span_eq, Submodule.map_coe, CurvePeriods.le_span_iff]
  refine exists_congr (fun A => and_congr_right' ?_)
  rw [Fintype.linearIndependent_iff]
  refine forall_congr' (fun c => imp_congr_left ?_)
  simp only [Function.comp_apply, ← map_smul, ← map_sum]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, para]

lemma open_rank : IsOpen {g | d ≤ orbitRank L (flag X g)} := by
  simp only [rank_test,ofPred_exists,ofPred_and]
  refine isOpen_iUnion (fun A => IsOpen.inter isOpen_const ?_)
  let I := {p : X.n × X.n // X.grade p.1 - X.grade p.2 < 0}
  let f (g : GroupGL X) (k) (p : I) := (g⁻¹.val * A k * g.val) p.val.1 p.val.2
  have ct : Continuous f := continuous_pi (fun k => continuous_pi (fun p => by unfold f; fun_prop))
  have : IsOpen (f ⁻¹' {v | LinearIndependent ℂ v}) := isOpen_setOfPred_linearIndependent.preimage ct
  refine Eq.mp (congrArg IsOpen ?_) this
  ext g
  rw [mem_preimage, mem_ofPred, Fintype.linearIndependent_iff, mem_ofPred]
  simp only [funext_iff, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    Finset.sum_apply, Pi.smul_apply, f, I, Pi.zero_apply,
    Subtype.forall, Prod.forall, ShiftGE, Matrix.sum_apply, Matrix.smul_apply]

lemma can_rank [ERep X.n] [Easy X.n] : Can (
    INPUT d, ALL L, esa (fun a => a ∈ L) ⟶ₑ
      esa (fun g => d ≤ orbitRank L (flag X g))) := by
  have : Eff X.grade := Can.of_enumerate (by eff) _
  eff_intro d' L' _
  simp only [rank_test,ShiftGE]
  esa_eff

end OAI.AlgebraicGeometry.ZilberPink.Listing
