module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.SiteAlphabet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Connect
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-!
# Rectangles embedded into ambient labels

Shared API for scope and anchors. `ScopeSite` uses these embeddings to certify the wiring.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec

open _root_.CategoryTheory CategoryTheory Limits
open BSDSpec Laurent SAC

variable {C : P4.Context}

def embed (D : Raw.Sheet C) : D.W ⟶ (alphabet C).ambient :=
  D.labelIso.hom ≫
    { app := fun M => C.R.embed D.rect M
      naturality := fun _ _ => C.R.label_embed _ }

theorem embed_inc {D E : Raw.Sheet C} (h : D ≤ E) :
    Raw.Sheet.inc h ≫ embed E = embed D := by
  rw [embed, Raw.Sheet.inc_label_assoc]
  apply congrArg (D.labelIso.hom ≫ ·)
  apply NatTrans.ext
  funext M
  exact C.R.labelDiagram_embed M (homOfLE (Raw.Sheet.rect_mono h))

theorem embed_mono (D : Raw.Sheet C) (M) : Mono ((embed D).app M) := by
  change Mono (D.labelIso.hom.app M ≫ C.R.embed D.rect M)
  infer_instance

theorem embed_image (D : Raw.Sheet C) (M) :
    imageSubobject ((embed D).app M) =
      (alphabet C).group (signal (C.R.field D.rect)) M := by
  change imageSubobject (D.labelIso.hom.app M ≫ (C.R.labels D.rect M).arrow)
    = C.R.labels D.rect M
  rw [Subobject.image_comp_epi, Subobject.image_arrow]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec
