module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TheorySmooth

/-!
# Hypersections represented by global algebraic forms

If α is such a form, `enroll` it into algebraic de Rham theory;
the image in the smooth theory is given by slicing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Common
open scoped BSD.Common.Analytic

namespace BSD.Plate.QP

variable {R S : Type} [CommRing R] [CommRing S] (X : QP R)

/-- A global algebraic differential form. -/
abbrev Valid (α : X.Raw) : Prop :=
  ∀ x, (Boundary.none X).Valid .alg α x

/-- Image of a global section in the algebraic theory. -/
def enroll (α : X.Raw) (h : X.Valid α) : (Alg R).obj X :=
  ((Boundary.none X).forms .alg).η.Γ ((Boundary.none X).sec .alg α h)

variable {α β : X.Raw} (h : X.Valid α) (k : X.Valid β)

theorem enroll_congr (e : α = β) : X.enroll α h = X.enroll β k := by
  subst e; rfl

theorem enroll_one : X.enroll 1 (fun _ => .one) = Alg.one X := rfl

theorem enroll_zero : X.enroll 0 (fun _ => .zero) = 0 := by
  unfold enroll; rw [Boundary.sec_zero, map_zero]

theorem add_enroll :
    X.enroll α h + X.enroll β k = X.enroll (α + β) (fun x => (h x).add (k x)) := by
  unfold enroll; rw [← Boundary.sec_add _ _ h k, map_add]

theorem cup_enroll :
    (Alg.cup R).app X (X.enroll α h) (X.enroll β k) =
      X.enroll (α * β) (fun x => (h x).mul (k x)) := by
  unfold enroll
  erw [Alg.cup_app, Sheaf.Pair.RΓ_η, Boundary.mul_sec]

theorem smul_enroll (c : R) :
    c • X.enroll α h =
      X.enroll (View.alg.val X c • α) (fun x => (h x).smul (.val (v := .alg) c)) := by
  unfold enroll
  rw [← Boundary.smul_sec _ .alg h]
  exact ((((Boundary.none X).forms .alg).η_linear R).Γ c _).symm

theorem deg_enroll {i : ℤ} (hd : X.Deg i α) : ((Alg R).obj X).Deg i (X.enroll α h) :=
  DG.Hom.deg₀ _ ((Boundary.none X).deg_sec .alg h hd)

theorem d_enroll :
    ((Alg R).obj X).d (X.enroll α h) = X.enroll (X.d α) (fun x => (h x).d) :=
  (DG.Hom.d_apply₀ _ _).trans (congrArg _ ((Boundary.none X).d_sec .alg h))

theorem cycle_enroll (hd : X.d α = 0) : ((Alg R).obj X).Cycle (X.enroll α h) := by
  rw [DG.cycle_iff, d_enroll, ← enroll_zero]
  exact X.enroll_congr _ _ hd

variable {X} {Y : QP R}

include h in
theorem Valid.pull (u : Y ⟶ X) : Y.Valid (u.raw α) :=
  fun _ => (h _).pull u ((Boundary.mapsTo_none _ u).reaches _)

theorem pull_enroll (u : Y ⟶ X) :
    (Alg R).pull u (X.enroll α h) = Y.enroll (u.raw α) (h.pull u) := by
  unfold enroll
  erw [Alg.pull_eq, Sheaf.Map.RΓ_η]
  exact congrArg _ (((Boundary.none Y).actsPull _ .alg u (Boundary.mapsTo_none _ u)).sec h)

include h in
theorem Valid.bc (a : R →+* S) : (X.bc a).Valid (X.rawBC a α) :=
  fun _ => (h _).bc a

theorem bc_enroll (a : R →+* S) :
    (Alg.bc a).app X (X.enroll α h) = (X.bc a).enroll (X.rawBC a α) (h.bc a) := by
  unfold enroll
  erw [Alg.bc_app, Sheaf.Map.RΓ_η]
  exact congrArg _ (((Boundary.none X).actsBC a).sec h)

/-- Comparison representative. The smooth form here is `X.slice r α`,
written via base change to streamline scene defeq. -/
theorem toSmooth_enroll (r : R →+* ℂ) :
    (Alg.toSmooth r).app X (X.enroll α h) =
      Sm.fromGlob.app ((Alg.stage r).obj X)
        ⟨(X.bc r).slice (.id ℂ) (X.rawBC r α),
          fun x => (h.bc r ⟨_,x⟩).good_slice_alg⟩ := by
  change (HolDR.toSmooth.comp Alg.toHol).app (X.bc r) ((Alg.bc r).app X _) = _
  rw [bc_enroll]
  have e := Alg.toSmooth_sec (X.bc r) _ (h.bc r)
  rw [Alg.toSmooth_id] at e
  exact e

end BSD.Plate.QP

end OAI.NumberTheory.BirchSwinnertonDyer
