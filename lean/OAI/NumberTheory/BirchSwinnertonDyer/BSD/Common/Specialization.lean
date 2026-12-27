module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpecializationDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.SpecializationImpl

/-!
# Specialization and inertia

Reduction from inertia-fixed points to geometric points on the special fiber,
inducing isomorphisms on prime-to-residue-characteristic torsion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory Function

variable (F : Type) [NontriviallyNormedField F] [LocalFld F]

theorem exists_specialization : Nonempty (Specialization F) := by
  exact Neron.Impl.exists_specialization F

def specialization : Specialization F := (exists_specialization F).some

namespace AV

variable {F} (A B : AV F)

/-- A specialization map (depends on an identification of residue algebraic closures). -/
def «specialize» : A.inertiaPts →+ A.special.pts (AlgebraicClosure (LocalRes F)) :=
  (specialization F).map A

lemma specialize_naturality (u : A.toGS ⟶ B.toGS) (x : A.inertiaPts) :
    B.specialize (u.onInertiaPts x) = (A.specialMap B u).onPts _ (A.specialize x) :=
  (specialization F).naturality A B u x

lemma specialize_toInertiaPts (x : A.toGS.pts F) :
    A.specialize (A.toInertiaPts x) = A.special.extend _ _ (A.reducePts x) :=
  (specialization F).compat A x

lemma specialize_frob [Fintype (LocalRes F)] (x : A.inertiaPts) :
    A.specialize (localFrob F • x) = FiniteField.frobeniusAlgEquivOfAlgebraic
      (LocalRes F) (AlgebraicClosure (LocalRes F)) • A.specialize x :=
  (specialization F).frob A x

lemma specialize_surjective : Surjective A.specialize :=
  (specialization F).surjective A

variable (n : ℕ) (hn : (n : LocalRes F) ≠ 0)
include hn

lemma specialize_lift (x y) (h : A.specialize x = n • y) :
    ∃! z, n • z = x ∧ A.specialize z = y :=
  (specialization F).lift A n hn x y h

lemma bijective_ntors_specialize :
    Bijective (ntors.map n A.specialize) := by
  constructor
  · intro x y e
    let z := ntors.map n A.specialize y
    have hz : A.specialize 0 = n • z.val := by rw [map_zero, ntors.smul_val]
    exact Subtype.ext <| (A.specialize_lift n hn _ _ hz).unique
      ⟨ntors.smul_val x, congrArg Subtype.val e⟩
      ⟨ntors.smul_val y, rfl⟩
  · intro z
    obtain ⟨x,⟨hx,h⟩⟩ := (A.specialize_lift n hn 0 z.val
      (by rw [map_zero, ntors.smul_val])).exists
    exact ⟨⟨x,hx⟩, Subtype.ext h⟩

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
