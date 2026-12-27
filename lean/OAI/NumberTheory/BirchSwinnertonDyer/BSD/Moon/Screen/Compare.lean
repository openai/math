module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Screen.Large.Large
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Screen.Local.Little
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Pull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Gen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Etale.Etale

/-! # The two cohomologies -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.Moon.Screen

open BSDSpec.Abelian.Etale
open CategoryTheory.Abelian

/--
Big-site cohomology with a constant abelian coefficient group
is the same as Moon cohomology, compatibly with étale self-maps.
-/
theorem comparison (X : Land) (D : Ab.{0}) (n : ℕ) :
    ∃ e : Ext.{1} (free.obj X.scm) (constant.obj D) n ≃+
          ((Box.constant X ℤ).D (Box.constant X D)).slice n,
      ∀ {f : X ⟶ X}, Et f → ∀ x,
      (e ((Ext.mk₀ (free.map f.scm)).comp x (zero_add n))).val = Box.pb f (e x).val := by
  let c := Large.cpage X D
  let d := Local.cpage X D
  refine ⟨(c.iso d n).trans AddEquiv.ulift, ?_⟩
  intro f h x
  let a : Slide X := ⟨f,h⟩
  have r := c.iso_natural d n (Large.pres D a) (Local.pres D a) x
  rw [Large.transfer_eq] at r
  exact (congrArg (Local.constObj X D).take r).trans (Local.shift_eq ..)

end BSD.Moon.Screen

end OAI.NumberTheory.BirchSwinnertonDyer
