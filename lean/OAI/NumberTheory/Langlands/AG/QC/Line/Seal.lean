module

public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp
public import OAI.NumberTheory.Langlands.AG.QC.DualIso

/-!
# Turning a section into a stamp
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

namespace QC.Line
variable (L : QC.Line X) (s : L.sheaf.Sec)

def toSeal : QIdeal.Stamp X where
  L := L.dual
  e := {
    app x t := happ t (s.eval x)
    app_add := fun _ _ _ => rfl
    app_smul := fun _ _ _ => rfl
    naturality φ h t := by
      rw [← s.naturality φ h]
      exact happ_map φ h t _
  }

lemma toSeal_eval (x : X A) t : (L.toSeal s).e.app x t = happ t (s.eval x) := rfl

lemma toSeal_sec :
    (L.toSeal s).sec = s.map (bidualIso L.bund).hom := rfl

end OAI.NumberTheory.Langlands.AG.QC.Line
