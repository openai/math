module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.PoleClearance
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LoopAccuracy
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.LoopProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.DoubleProof

/-!
Accuracy and deck change; cf DoubleLoopEstimate.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

open LocalStep PeriodCalibration HodgeBounds ShearCalibration Arena OAI.NumberTheory.Transcendence.Schanuel Circuit Filter
open scoped _root_.Topology UpperHalfPlane

open CompositeHeights HodgeBounds.AnnularComparison HodgeBounds.AnnularComparison.Rect Presentation
open scoped Matrix.Norms.L2Operator

variable {L : TensorBand}

def dbl (r : Bool → MatrixFamily L) (l i d) : GL (L.box l i d) ℂ :=
  double (r false l i d) (r true l i d)

lemma accuracy (r : Bool → MatrixFamily L) (σ : Bool → Token L)
    (eq : σ true = (σ false)⁻¹) (h : ∀ b, Rapid (r b) (σ b)) :
    ∃ c : ℝ, 0 < c ∧ ∃ A : ℝ, ∀ l i d,
      ‖(dbl r l i d).val - (pm ℂ (AnnularComparison.pageSector l (Fin d) σ i)).val‖ ≤ exp (A - d/c) := by
  obtain ⟨n,hf⟩ := h false
  obtain ⟨m,ht⟩ := h true
  obtain ⟨K,f,t,k⟩ := (hf.and (ht.and (eventually_ge_atTop 0))).exists
  obtain ⟨C,c,g⟩ := Jet.loopError K k (max n m)
  refine ⟨1,zero_lt_one,log C,fun l i d => ?_⟩
  have a := f l i d 1
  have b := t l i d 1
  rw [mul_one] at a b
  rw [eq,map_inv] at b
  rw [show AnnularComparison.pageSector l (Fin d) σ i = Jet.bidir (Transit.stamp L l i d (σ false))
      from pageSector_eq_bidir (l:=l i) eq, div_one,sub_eq_add_neg (log C),exp_add, exp_log c]
  exact (g (Nat.cast_nonneg d) (a.mono (le_max_left ..)) (b.mono (le_max_right ..))).1

private def panel (X : Type) (p : Equiv.Perm X) (Y : Type)
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] :=
  (pm ℂ (p.prodCongr (.refl Y))).val

private lemma panel_stack (X : Type) (p : Equiv.Perm X) (Y : Type)
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] :
    panel X p (Bool × Y) = stack (panel X p Y) 0 0 (panel X p Y) := by
  change Equiv.pmat ℂ _ = stack (Equiv.pmat ℂ _) _ _ (Equiv.pmat ℂ _)
  simp only [Equiv.pmat_prodCongr,Equiv.pmat_refl]
  exact (stack_diag_tensor _).symm

lemma coat_deck (u : High L) {r s : Bool → MatrixFamily L}
    (h : ∀ rev, s rev = coat u u (r rev))
    (b : Bool) (l i d) :
    ∃ p : Equiv.Perm (L.row l i),
      (pm ℂ (Rect.turn p)).val * way b (dbl r l i d) =
        way b (dbl s l i d) * (pm ℂ (Rect.turn p)).val := by
  have a rev : token L (stripe L u) * r rev = s rev * token L (stripe L u) := by
    rw [h,coat,mul_assoc (_*_),
      ← token_mul, ← map_mul,inv_mul_cancel,map_one,token_one,mul_one]
  let p := rowMap l (paint L u) i
  let q : Equiv.Perm (L.area l i) := p.prodCongr (.refl _)
  refine ⟨p,?_⟩
  let P := token L (stripe L u) l i d
  have k : (pm ℂ (Rect.turn p)).val = stack P 0 0 P := panel_stack _ q _
  rw [k]
  exact double_move _ _ _ _ _ (congrFun (congrFun (congrFun (a false) l) i) d)
    (congrFun (congrFun (congrFun (a true) l) i) d) _

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
