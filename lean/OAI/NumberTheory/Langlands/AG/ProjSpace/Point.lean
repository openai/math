module

public import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic

/-! # Equality on projective space -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y Z : Space k}
  {ι : Type} {A B : CommAlgCat.{0} k}

namespace ProjSpace
open QC

lemma point_ext {x y : ProjSpace X ι A} (hb : x.base = y.base)
    (e : (O1 X ι).sheaf.obj x ≃ₗ[A] (O1 X ι).sheaf.obj y)
    (hc : ∀ i : ι, e ((coord X i).eval x) = (coord X i).eval y) :
    x = y := by
  have h : x.pt.kernel = y.pt.kernel := by
    have he : e.toLinearMap.comp ((Grass.q _ _).appL x) =
        (Grass.q _ _).appL y :=
      (freeBasis ι x.base).ext fun i => hc i
    rw [← Grass.ker_q, ← Grass.ker_q, ← he]
    exact (LinearMap.ker_comp_of_ker_eq_bot _ e.ker).symm
  obtain ⟨b, p⟩ := x
  obtain ⟨b', p'⟩ := y
  change b = b' at hb
  subst b'
  exact congrArg (Grass.Point.mk b) (QuotientPoint.ext h)

/-- Two framed points with same coordinate values have the same base-class point. -/
lemma point_ext_frame {x y : ProjSpace X ι A} (hb : x.base = y.base)
    (u : (O1 X ι).Frame x) (v : (O1 X ι).Frame y)
    (hc : ∀ i : ι, u.coeff ((coord X i).eval x) = v.coeff ((coord X i).eval y)) :
    x = y :=
  point_ext hb (u.coeffL.trans v.coeffL.symm) (fun i =>
    v.coeffL.symm_apply_eq.mpr (hc i))

end ProjSpace
end OAI.NumberTheory.Langlands.AG
