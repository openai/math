module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.Strict
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.KStep
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocalization

/-!
# Paths over a strictly local ring are unique
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

open CategoryTheory Site

open IsLocalRing

variable [Concrete] {R : Type} [CommRing R] [IsLocalRing R] [StrictLocal R]

lemma StrictLocal.radial : Radial etale (spec R) := by
  let K := AlgebraicClosure (ResidueField R)
  let p := (algebraMap (ResidueField R) K).comp (residue R)
  refine ⟨⟨GeoFld.of K,sp p⟩,?_⟩
  intro U u hu q e
  obtain ⟨q,x⟩ := q
  obtain ⟨rfl,e⟩ := Pt.mk.inj e
  obtain ⟨g,_,h⟩ := StrictLocal.split p (Concrete.et hu) x (eq_of_heq e)
  exact ⟨g,h⟩

lemma StrictLocal.journeys (p q : etale.Pt (spec R)) :
    Nonempty (Journey p q) ∧ Subsingleton (Journey p q) :=
  StrictLocal.radial.journeys p q

lemma Sh.FinLisse.eval_strict {F : Sh etale (spec R)} (l : F.FinLisse)
    (p : etale.Pt (spec R)) :
    Function.Bijective (fun s : F.Γ => s.val p) :=
  StrictLocal.radial.stalk_eval l p

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
