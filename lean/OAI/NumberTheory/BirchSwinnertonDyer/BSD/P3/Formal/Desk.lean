module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Target
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Quot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RowSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Exact

/-!
# Contract for formalizing panels

This file specifies an assignment of formal tags to the panel values of
all actual wides. We use one such assignment with basic properties,
bundled here as `TagDesk`, to derive the desired properties of formal
scalar sections for stars.

An inner pro-object, embedded as a constant ind-object, is a compact
probe. We specify boundedness (factoring through b ↪ actual) for arrows
from such probes; thus we fully determine b.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Formal

open Raw P4 Wide SharedCat Common


/-- `Feeds f g`: g factors through f. -/
def Feeds {A : Type*} [Category* A] {X Y Z : A} (f : X ⟶ Y) (g : Z ⟶ Y) : Prop :=
  ∃ h, h ≫ f = g

variable {C : Context}

/-- Contract on one actual Wide. -/
structure PanelTags (X : Wide (Place ℚ) (Curr C)) where
  tag (p : Panel) : FTag ((incl C).obj (p.obj X))
  /-- Laurent kernel: formal intersection over depths. -/
  laur_k (v : Place ℚ) {U} (x : U ⟶ (incl C).obj (X.band v).L) :
    Feeds (tag (.laur v)).ka x ↔ ∀ d, Feeds ((incl C).map ((X.band v).jetι d)) x
  /-- Laurent boundedness: some pole suffices. -/
  laur_b (v : Place ℚ) {U} (x : Ind.yoneda.obj U ⟶ (incl C).obj (X.band v).L) :
    Feeds (tag (.laur v)).ba x ↔ ∃ d, Feeds ((incl C).map ((X.band v).jetι d)) x
  jet_k (v : Place ℚ) (d : ℝ) {U} (x : U ⟶ (incl C).obj ((X.band v).J d)) :
    Feeds (tag (.jet v d)).ka x ↔
      Feeds (tag (.laur v)).ka (x ≫ (incl C).map ((X.band v).jetι d))
  jet_b (v : Place ℚ) (d : ℝ) : IsIso (tag (.jet v d)).ba
  mero_k (S) : IsZero (tag (.mero S)).k
  /-- Along with laur_b this says b on meromorphic is precisely the
  formal union of stages supported on S. -/
  mero_b (S) {U} (x : U ⟶ (incl C).obj (X.M (Splaces ℚ S))) :
    Feeds (tag (.mero S)).ba x ↔
      ∀ v : SPlace ℚ S, Feeds (tag (.laur v.val)).ba (x ≫ (incl C).map (X.loc _ v.val))
  prin_b (S) : IsIso (tag (.prin S)).ba
  /-- Principal kernel: direct sum of Laurent kernels. -/
  prin_k (S) [Fintype (SPlace ℚ S)] {U} (x : U ⟶ (incl C).obj (X.Y (Splaces ℚ S))) :
    Feeds (tag (.prin S)).ka x ↔
      ∃ g : ∀ v : SPlace ℚ S, U ⟶ (tag (.laur v.val)).k,
        x = ∑ v : SPlace ℚ S, g v ≫ (tag (.laur v.val)).ka ≫ (incl C).map (component X v)

/-- Contract for the basic functoriality. -/
structure TagDesk (C : Context) where
  per (X : Wide (Place ℚ) (Curr C)) : PanelTags X
  jump_maps (X) {n n' : Node} (e : n ≤ n') :
    ((per X).tag n.panel).Maps ((per X).tag n'.panel) ((incl C).map (Node.jump X e))
  comp_maps (X) {S} (v : SPlace ℚ S) :
    ((per X).tag (.laur v.val)).Maps ((per X).tag (.prin S)) ((incl C).map (component X v))
  principal (X) (S) (c : Child) :
    RowSES (fun v : SPlace ℚ S => (jump_maps X (Node.toLaur S v.val)).child c)
      (fun v => (comp_maps X v).child c)
  panel_maps {p : Panel} {X Y} {f : X ⟶ Y} (h : p.Ready f) :
    ((per X).tag p).Maps ((per Y).tag p) ((incl C).map (p.map f h))
  ses (p : Panel) {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z} (h : WSES f g) (c : Child) :
    IsSES ((panel_maps (p.ready h.left)).child c) ((panel_maps (p.ready h.right)).child c)

end BSD.P3.Formal

end OAI.NumberTheory.BirchSwinnertonDyer
