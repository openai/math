module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.Expressions
import OAI.AlgebraicGeometry.ZilberPink.Period.TensorEvaluation

/-!
# The covariant pen
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace PowerFrame
open Availability

open Op

section
variable {K W : Type} [Field K] [CharZero K] [Fintype W] {A : Coeff K W}

lemma curl (h : Balanced A) (D E : Dir K) (x : W → K) :
    covK A D (covK A E x) - covK A E (covK A D x) = covK A ⁅D,E⁆ x := by
  have dist (d : Dir K) (u v : W → K) : d ∘ (u + v) = d ∘ u + d ∘ v :=
    funext fun _ => _root_.map_add d _ _
  have ef : (⁅D,E⁆ : Dir K) ∘ x = D ∘ (E ∘ x) - E ∘ (D ∘ x) := rfl
  simp only [covK,cov_apply,dist,deriv_mulVec,mulVec_add,mulVec_mulVec,
    ef, ← h.curl, add_mulVec,sub_mulVec]
  abel

def nib (h : Balanced A) : JetAction K (W → K) where
  X := {
    toFun := fun D => (covK A D).restrictScalars ℤ
    map_add' D E := LinearMap.ext fun x => by
      change covK A _ x = covK A _ x + covK A _ x
      simp only [covK,cov_apply,h.add,add_mulVec]
      exact add_add_add_comm _ _ _ _
    map_smul' b D := LinearMap.ext fun x => by
      change covK A _ x = b • covK A _ x
      simp only [covK,cov_apply,h.smul,smul_mulVec,smul_add]; rfl }
  scalar b D := LinearMap.ext fun x => by
    change cov D (A D) (b • x) - b • cov D (A D) x = D b • x
    rw [cov_smul,add_sub_cancel_left]
  flat D E := LinearMap.ext (curl h D E)

end

theorem writing : ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {X : InternalSystem} {H : Hall'}
    {f : Pass' H X} {F k G y P}, FieldPoint F f k G y P →
      ∀ {e} [Finite (IxOf X e)], FinStock e →
        (∃ A, TensorConnection (inc F) X e y A) ∧ ∃ p, Reads F y e p := by
  eventually M =>
  intro _ _ X H f F k G y P s e _ stock
  have := ‡finite_index s.limited
  obtain ⟨A,a⟩ := ‡exists_tensorConnection s.limited s.good s.form s.place stock
  have b := ‡TensorConnection.balanced s.limited s.good s.place s.base stock a
  refine ⟨⟨A,a⟩,nib b,?_⟩
  intro B dot D z
  have eq := ‡TensorConnection.unique s.place a dot
  subst B
  rfl

end PowerFrame
end OAI.AlgebraicGeometry.ZilberPink.Jet
