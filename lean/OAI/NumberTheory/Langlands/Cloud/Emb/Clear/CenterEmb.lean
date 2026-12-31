module

public import OAI.NumberTheory.Langlands.Cloud.CoreLift
public import OAI.NumberTheory.Langlands.Clear

/-! # Centering embeddings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud
open scoped Ac

namespace Emb.Clear

variable [Wires.ExtensionKit.{0,0}] {A B : Cloud} [A.Central] [B.Central]
  {e : A.Emb B} (h : e.Clear)

def lift (h : e.Clear) : CoreLift A (B.tfCenterStrict e.F) where
  arr f := B.R.stored.centerMk (e.mat (A.R.stored.coeArrow f))
    ((h.mat_empty _).mpr (A.R.stored.supports_coeArrow f))
  wire f := B.R.stored.center_ext (e.mat_wire f)
  add f g := B.R.stored.center_ext (e.mat_add _ _)
  seq f g := B.R.stored.center_ext (e.mat_seq _ _)
  wr {X X'} f Y := by
    apply B.R.stored.center_ext
    let g : Mor (B.intoCenter.F (e.F (A.decenter X))) (B.intoCenter.F (e.F (A.decenter X'))) :=
      B.R.stored.centerMk (e.mat (A.R.stored.coeArrow f))
        ((h.mat_empty _).mpr (A.R.stored.supports_coeArrow f))
    let Z := B.intoCenter.F (e.F (A.decenter Y))
    change B.R.stored.coeArrow (g ▷ₐ Z) ≫ₐ _ =
      _ ≫ₐ e.mat (A.R.stored.coeArrow (f ▷ₐ Y))
    erw [B.R.stored.coeArrow_wr,A.R.stored.coeArrow_wr]
    exact e.wr_square ..


/-- Transport the centered wires functorially. -/
@[instance_reducible] def centerTF (h : e.Clear) : TFun A.center.N B.center.N :=
  h.lift.tf

lemma map_centerTF {X Y} (f : Mor X Y) :
    B.R.stored.coeArrow (h.centerTF.map f) = e.mat (A.R.stored.coeArrow f) := rfl

lemma arr_centerTF (d) {X Y : A.center.N} (f : Mor X Y) :
    (B.center.W.eval d).map (h.centerTF.map f) =
      e.arr (X := A.decenter X) (Y := A.decenter Y) ((A.center.W.eval d).map f) :=
  (e.arr_coeff d (A.R.stored.coeArrow f)).symm

lemma wire_centerTF {X Y : A.N} (f : Mor X Y) :
    h.centerTF.map (A.intoCenter.F.map f) = B.intoCenter.F.map (e.F.map f) :=
  h.lift.wire f

lemma mul_centerTF (X Y : A.center.N) :
    (h.centerTF.mul X Y).hom =
      B.intoCenter.F.map (e.F.mul (A.decenter X) (A.decenter Y)).hom := rfl

end Emb.Clear

end OAI.NumberTheory.Langlands.Cloud
