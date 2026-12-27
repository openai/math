module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Order
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.OpenSub
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentImpl

/-!
# Ramification and the tangent criterion for étaleness.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.Common

namespace Sch

variable {K : Type} [Field K]
variable {X Y : Sch K}

namespace NatHom

variable [SmoothOfRelativeDimension 1 X.scheme.hom]
  [SmoothOfRelativeDimension 1 Y.scheme.hom]

lemma exists_etale_open (f : X ⟶ Y) (x : X.pts K) (h : f.ramification x = 1) :
    ∃ U : X.OpenSub, U.contains x ∧ Etale (U.ι ≫ f).scheme.left := by
  exact exists_etale_open_impl f x h

lemma etale_of_ramification [IsAlgClosed K] (f : X ⟶ Y)
    (h : ∀ x, f.ramification x = 1) : Etale f.scheme.left := by
  exact etale_of_ramification_impl f h

/-- Parametric version: at a fiber where ramification is one the total
product map is étale. -/
lemma exists_etale_prod (f : X ⟶ Y) (x : X.pts K) (h : f.ramification x = 1)
    {V : Sch K} (n : ℕ) [SmoothOfRelativeDimension n V.scheme.hom]
    (v : V.pts K) (g : V.prod X ⟶ Y)
    (he : ∀ {A} [CommRing A] [Algebra K A] (y : X.pts A),
      g.onPts A (V.extend K A v, y) = f.onPts A y) :
    ∃ U : (V.prod X).OpenSub, U.contains (a := algebraMap K K) (v,x) ∧
      Etale (U.ι ≫ prodLift (V.prodFst X) g).scheme.left := by
  exact exists_etale_prod_impl f x h n v g he

theorem etale_iff_smooth [IsAlgClosed K] (f : X ⟶ Y) {V W : Sch K}
    (g : V ⟶ W) (i : V ⟶ X) (j : W ⟶ Y)
    (hi : IsOpenImmersion i.scheme.left) (hj : IsOpenImmersion j.scheme.left)
    (h : i ≫ f = g ≫ j) :
    Etale g.scheme.left ↔ ∀ x : V.pts K, f.ramification (i.onPts K x) = 1 := by
  have : SmoothOfRelativeDimension 1 V.scheme.hom := smooth_dim_etale i
  have : SmoothOfRelativeDimension 1 W.scheme.hom := smooth_dim_etale j
  have he (x : V.pts K) : f.ramification (i.onPts K x) = g.ramification x := by
    have e := congrArg (fun u : V ⟶ Y => u.ramification x) h
    rwa [ramification_comp_smooth, ramification_comp_smooth, i.ramification_of_etale,
      j.ramification_of_etale, one_mul, mul_one] at e
  simp_rw [he]
  exact ⟨fun _ => g.ramification_of_etale, etale_of_ramification g⟩

end NatHom
end Sch
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
