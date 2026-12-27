module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Pantry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Menu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Marks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Twist

/-!
# Geometry to primary coefficients

Use the split semi-abelian H₁ functor, and support all split semi-AV inputs.
Use the lift on Bloch defined with an integer multiple killing torsion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open BSDSpec Abelian Ports _root_.CategoryTheory CategoryTheory Common Relative
open scoped TensorProduct

namespace Supply

structure Valid (A : Points ℚ) : Prop where
  model : Nonempty A.Model
  split : (A.gs model).IsSplitSemiAV

lemma valid (Y : GS ℚ) [Y.IsSplitSemiAV] : Valid Y.spec where
  model := Y.representable.map (Points.modelEquiv _).symm
  split := ‹Y.IsSplitSemiAV›

@[instance_reducible]
def Back {A : Points ℚ} (h : Valid A) : GS ℚ := A.gs h.model

instance {A : Points ℚ} (h : Valid A) : (Back h).IsSplitSemiAV := h.split

section

variable (Y : GS ℚ) [Y.IsSplitSemiAV]

def action :
    Y.spec.Coeff →ₗ[ℂ] Tx Y.cof Y.cof :=
  cofTensor.comp (endAsHom.toLinearMap.comp (coeffEquiv Y).toLinearMap)

lemma action_one : action Y 1 = eye _ := by
  change cofTensor (endAsHom (coeffEquiv Y 1)) = _
  rw [map_one, endAsHom_one, cofTensor_id]
  rfl

lemma action_mul (b c) : action Y (b*c) = stack (action Y b) (action Y c) := by
  change cofTensor (endAsHom (coeffEquiv Y (b*c))) = _
  rw [map_mul, endAsHom_mul, cofTensor_comp]
  rfl

end

def lift (A : AV ℚ) : A.spec.Coeff →ₐ[ℂ] A.G.spec.Coeff :=
  (coeffEquiv A.G).symm.toAlgHom.comp (A.Gact.comp (coeffEquiv _).toAlgHom)

lemma gm (S) : Entry S (GS.Gm ℚ).primary :=
  Entry.gm _

end Supply

@[instance_reducible]
def pantry : Pantry menu where
  valid := Supply.Valid
  input _ h := (Supply.Back h).primary
  action _ h := Supply.action (Supply.Back h)
  action_one _ h := Supply.action_one (Supply.Back h)
  action_mul _ h := Supply.action_mul (Supply.Back h)
  bloch _ ha := ha.av.G.spec
  lift _ ha := Supply.lift ha.av
  av ha := Supply.valid ha.av.toGS
  gm_valid := Supply.valid (GS.Gm ℚ)
  bloch_valid _ ha := Supply.valid ha.av.G
  gm_entry _ := Supply.gm _

lemma pantry_valid (Y : GS ℚ) [Y.IsSplitSemiAV] : pantry.valid Y.spec :=
  Supply.valid Y

lemma pantry_all {T : Points ℚ → Prop}
    (h : ∀ (Y : GS ℚ) [Y.IsSplitSemiAV], T Y.spec) :
    ∀ X, pantry.valid X → T X :=
  fun _ hv => h (Supply.Back hv)

lemma lift_eq (A : AV ℚ) (b : A.spec.Coeff) :
    coeffEquiv A.G (pantry.lift A.spec A.spec_isAV b) =
      A.Gact (coeffEquiv A.toGS b) :=
  AlgEquiv.apply_symm_apply _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
