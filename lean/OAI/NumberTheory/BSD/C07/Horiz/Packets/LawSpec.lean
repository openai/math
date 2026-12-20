module

public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Spec
public import OAI.NumberTheory.BSD.C04.Panel

/-!
# Panel law on algebraic points (generic fiber)
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Horiz
open ShaFiniteness Stage HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen
open RankCircuits RankCircuits.EC

class PktLawAPI : Prop where
  pkt_law {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo) {w : ℚ}
      (hw : 0 < w) (s : Finset (Algebraic E)) (d : Algebraic E → ℝ) :
    len (s.sup fun g => pkt C E w g (d g)) =
      len (⊤ : (Z C w).DCut) * min 1 ((∑ g ∈ s, max (d g) 0) / w)

variable [PktAPI] [PktLawAPI]

def algPanel {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo) {w : ℚ} (hw : 0 < w) :
    Panel (Z C w).DCut (Algebraic E) where
  width := w
  pos := Rat.cast_pos.mpr hw
  pkt g := pkt C E w g
  mono g := pkt_mono C hw g.property
  law := PktLawAPI.pkt_law C E hw

def dyadPanel {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo) {w : ℚ} (hw : 0 < w) :
    Panel (Z C w).DCut Dyad :=
  (algPanel C E hw).relabel ⟨fun g => ⟨g, Dyad.horiz_algebraic E g⟩,
    fun _ _ h => Subtype.ext (congrArg (fun g : Algebraic E => (g : Pt)) h)⟩

end OAI.NumberTheory.BSD.Horiz
