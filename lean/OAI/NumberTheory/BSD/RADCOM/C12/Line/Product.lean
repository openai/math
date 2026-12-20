module

public import OAI.NumberTheory.BSD.RADCOM.C12.Line.Action
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi

/-! # Product calculations -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.LineAction.Product
open Sheet CategoryTheory

variable {W : Coh} {X Y P : AG.Space KB} {l : P ⟶ X} {r : P ⟶ Y}
  {F : W.LineAction X} {H : W.LineAction Y} {G : W.LineAction P}
  {γ : AG.Line X → AG.Line Y → W.C.Arr}
  (p : G.Product l r F H γ)
include p

theorem d (h : F.Ex) (L M) :
    W.d (G.obj (AG.Line.pull L l + AG.Line.pull M r)) =
      W.r (F.obj L) * W.d (H.obj M) + W.d (F.obj L) * W.r (H.obj M) := by
  rw [← W.d_iso (p.on L M) (p.iso L M), W.d_mul (h.bundle L)]

variable [W.Metric] [W.TensorCompat]

theorem slope (h : F.Ex) (k : H.Ex) (L M) :
    W.slope (G.obj (AG.Line.pull L l + AG.Line.pull M r)) =
      W.slope (F.obj L) * W.slope (H.obj M) := by
  rw [← W.slope_mul (h.bundle L) (k.bundle M)]
  exact (W.slope_iso ((h.bundle L).mul (k.bundle M)) (p.on L M) (p.iso L M)).symm

theorem neutral (h : W.Neutral (F.obj 0)) (k : W.Neutral (H.obj 0)) :
    W.Neutral (G.obj 0) := by
  simpa using (h.mul k).of_iso (p.on 0 0) (p.iso 0 0)

end OAI.NumberTheory.BSD.RADCOM.Coh.LineAction.Product
