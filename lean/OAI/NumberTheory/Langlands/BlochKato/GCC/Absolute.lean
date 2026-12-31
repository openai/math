module

public import OAI.NumberTheory.Langlands.FieldMotionGroups
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Roof
public import OAI.NumberTheory.Langlands.AlgClosure.Countable
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence

/-!
Galleries as roofs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open TopologicalSpace

variable (G : Type) [Group G] [TopologicalSpace G] [GalCompact G] [SecondCountableTopology G]
variable {F : Type} [Field F] [NumberField F]

def roof : Roof (AbsGal ℚ) where
  Carrier := G
  π := (GalCompact.gal G).toMonoidHom
  continuous := (GalCompact.gal G).continuous
  surjective := GalCompact.gal_surjective _

lemma tab_range (e : ClosureHom ℚ F) :
    (roof G).tab e.range = (KF G e).toSubgroup :=
  Subgroup.ext fun g => (mem_KF G e g).symm

lemma exists_range (U : Subgroup (AbsGal F)) (h : IsOpen (U : Set (AbsGal F))) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : ClosureHom F E), f.range = U := by
  obtain ⟨E, _, f, hf, e⟩ := ClosureHom.exists_range ⟨U, h⟩
  let := f.base.toAlgebra
  have : Module.Finite F E := hf
  exact ⟨E, _, NumberField.of_module_finite F E, f, e⟩

lemma roof_connected [ComponentArtin G] : ConnectedSpace (roof G).ker := by
  change ConnectedSpace (GalCompact.gal G).toMonoidHom.ker
  rw [ComponentArtin.ker_eq]
  exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent

end OAI.NumberTheory.Langlands.BlochKato.GCC
