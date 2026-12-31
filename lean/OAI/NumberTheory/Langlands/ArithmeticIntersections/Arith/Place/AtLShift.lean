module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.L
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.FormalShift

/-!
# Local bounded arrows and shifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R) [v.Central] {t : ℝ}

/-- The bounded identification of a bundle with its shift:
extends the transition to a larger lattice. -/
def atLShift (A : R.Bundle) (t : ℝ) :
    IsoA (v.atL A.inB) (v.atL (A.shift v t).inB) :=
  v.formalBd.imageIso <|
    (tauIso t (bd _ (v.formal A))).trans ((bd _).iso (v.formalTriv t A.obj).symm)

theorem atLShift_hom (A : R.Bundle) (ht : 0 ≤ t) :
    (v.atLShift A t).hom =
      v.atL.map (X := A.inB) (Y := (A.shift v t).inB) (v.raise t A.obj) := by
  change (tauIso _ (bd _ (v.formal A))).hom ≫ₐ (bd _).map (v.formalTriv _ _).inv =
    (bd _).map (v.formalMap (v.raise _ A.obj))
  rw [tauIso_hom ht, ← BF.bd_tau, ← AF.map_seq, ← v.formalTriv_raise ht]
  simp

theorem hasBound_atLShift_hom (A : R.Bundle) (t : ℝ) :
    v.HasBound (v.atLShift A t).hom (-t) := by
  refine ⟨(v.formalTriv t A.obj).inv, ?_⟩
  change (bd _).map _ =
    ((tauIso t (bd _ (v.formal A))).hom ≫ₐ (bd _).map _) ≫ₐ (tauIso (-t) _).hom
  rw [tauIso_nat, Mor.seq_assoc, tauIso_neg]
  simp

theorem hasBound_atLShift_inv (A : R.Bundle) (t : ℝ) :
    v.HasBound (v.atLShift A t).inv t := by
  refine ⟨(v.formalTriv t A.obj).hom, ?_⟩
  change (bd _).map _ =
    ((bd _).map _ ≫ₐ (tauIso t _).inv) ≫ₐ (tauIso t _).hom
  simp

/-- If an integral map is a windowwise iso, it has a bounded-local inverse
of cost zero. -/
theorem inv_of_tail {X Y : R.B} (f : Mor X Y)
    (hf : ∀ d, ((v.tail d).map (R.obj.map f)).IsIso) :
    ∃ g, v.atL.map f ≫ₐ g = aid _ ∧ g ≫ₐ v.atL.map f = aid _ ∧ v.HasBound g 0 := by
  let z : IsoA (v.formalF X) (v.formalF Y) :=
    FB.mkIso (fun d => v.torsSub.liftIso (hf d).iso)
      (fun h => down_nat (v.formalF.map f) h)
  let e : IsoA (v.atL X) (v.atL Y) := v.formalBd.imageIso ((bd _).iso z)
  exact ⟨e.inv, e.hom_inv, e.inv_hom, BF.bound_bd z.inv⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
