import OAI.CategoryTheory.DG.NormalizedSubstitution
import OAI.Geometry.Skein.SeamGrammar.SingleSeam

/-!
A concrete pair of collar placements realizes stacking in the single-seam grammar.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open TangleCategory Collar SeamGrammar OAI.CategoryTheory.DG EnhancedSewing PhasedTangle

universe u
variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

namespace SeamGrammar.Labeling

variable {s : Seam.{u}} (A : Labeling h Y s)
variable (p q r : s.Node)

abbrev stackPlacement (P : VerticalStack.Pair) :
    Collar.Placement ctx⟦intervalColor (A.label p) (A.label q), intervalColor (A.label q)
      (A.label r)⟧.color
      (intervalColor (A.label p) (A.label r)) :=
  (A.realization.placement (VerticalStack.stackSchedule p q r P)).format

theorem setting_used (P : VerticalStack.Pair) (i) :
    i ∈ (A.stackPlacement p q r P).used := Finset.mem_univ _

theorem setting_l (P : VerticalStack.Pair) :
    ((A.stackPlacement p q r P).leg (i := 0)
      (A.setting_used ..)).ambient.f = Prod.map id P.lowerProfile.bandMap :=
  A.leg (VerticalStack.stackSchedule ..) 0 _

theorem setting_r (P : VerticalStack.Pair) :
    ((A.stackPlacement p q r P).leg (i := 1)
      (A.setting_used ..)).ambient.f = Prod.map id P.upperProfile.bandMap :=
  A.leg (VerticalStack.stackSchedule ..) 1 _

end SeamGrammar.Labeling

namespace Collar

/-- `ArrowColor`-only `Seam` without marks for a surface. -/
def labelGrammar (h : PhaseMode) (Y : Manifold.Collars.OrientedManifold 2) : Seam where
  Node := SurfacePoints h Y
  Mark _ _ := Empty

def canonicalLabels (h : PhaseMode) (Y : Manifold.Collars.OrientedManifold 2) :
    Labeling h Y (labelGrammar h Y) where
  label := id
  markedTerm := Empty.elim

variable (p q r : SurfacePoints h Y) (P : VerticalStack.Pair)

/-- Through-unit `Collar.Placement`, no inputs. -/
abbrev unitPlacement : Collar.Placement ctx⟦⟧.color (intervalColor p p) := Placement.vac _ _ rfl

def stackPlacement :
    Collar.Placement ctx⟦intervalColor p q, intervalColor q r⟧.color (intervalColor p r) :=
  (canonicalLabels h Y).stackPlacement p q r P

theorem stackPlacement_mem (i) : i ∈ (stackPlacement p q r P).used :=
  (canonicalLabels h Y).setting_used p q r P i

theorem stackPlacement_used : (stackPlacement p q r P).used = Set.univ :=
  Set.eq_univ_of_forall (stackPlacement_mem p q r P)

theorem stackPlacement_l :
    ((stackPlacement p q r P).leg (i := 0) (stackPlacement_mem ..)).ambient.f =
      Prod.map id P.lowerProfile.bandMap :=
  (canonicalLabels h Y).setting_l p q r P

theorem stackPlacement_r :
    ((stackPlacement p q r P).leg (i := 1) (stackPlacement_mem ..)).ambient.f =
      Prod.map id P.upperProfile.bandMap :=
  (canonicalLabels h Y).setting_r p q r P

theorem stackPlacement_equivalent (P' : VerticalStack.Pair) :
    (stackPlacement p q r P).Equivalent (stackPlacement p q r P') :=
  ((canonicalLabels h Y).realization.placement_same ..).format

variable {p q r}

theorem eq_stackPlacement {t : Collar.Placement ctx⟦intervalColor p q, intervalColor q r⟧.color
      (intervalColor p r)}
    {hl : 0 ∈ t.used} {hr : 1 ∈ t.used}
    (l : (t.leg hl).ambient.f = Prod.map id P.lowerProfile.bandMap)
    (rgt : (t.leg hr).ambient.f = Prod.map id P.upperProfile.bandMap) :
    t = stackPlacement p q r P := by
  apply Placement.ext
  · rw [stackPlacement_used]
    apply Set.eq_univ_of_forall
    intro i; fin_cases i
    · exact hl
    · exact hr
  · intro i hi hi'; fin_cases i
    · exact Embedding.ext (l.trans (stackPlacement_l ..).symm)
    · exact Embedding.ext (rgt.trans (stackPlacement_r ..).symm)

end Collar

namespace SeamGrammar.Realization
open OAI.CategoryTheory.DG.WordGrammar

variable {C : Type u} [WordGrammar C] {r : AnchorSystem C} (G : Realization r h)
variable {L : KeyColors C} (w : Values G.boundaryColor L)
variable {x : TermContext C} {c : C} {t : Expr x c}

theorem interpret_schedule (k : Schedule r t) :
    (G.rename w).normalizedTerm (x := x) (c := c) t = (G.placement k).format.erase := by
  rw [SubstitutionMap.normalizedTerm, ← G.erase_eq w k]
  exact (Placement.erase_format (x.post G.boundaryColor) _).symm

theorem map_schedule (k : Schedule r t) :
    (G.rename w).functor.map (termArrow (x := x) (c := c) t) =
    termArrow (x := (x.post G.boundaryColor).normalize) (c := G.boundaryColor c)
      (G.placement k).format.erase := by
  rw [SubstitutionMap.map_termArrow, G.interpret_schedule w k]

theorem interpret_key (k) (x : TermContext C) :
    (G.rename w).normalizedTerm (x := x) (c := L.color k) (L.key k x) =
    Inset.weakenClosed _ (w k) :=
  (G.rename w).normalizedTerm_if_constantTerm (G.rename_key ..)

theorem map_key (k) :
    (G.rename w).functor.map
      (termArrow (x := ctx⟦⟧) (c := L.color k) (L.key k ctx⟦⟧)) = termArrow (w k) := by
  rw [SubstitutionMap.map_termArrow, G.interpret_key]
  exact congrArg termArrow (Inset.weakenClosed_nil _)

end SeamGrammar.Realization

namespace SeamGrammar.Labeling

variable {s : Seam.{u}} (A : Labeling h Y s)
variable (p q r : s.Node) (P : VerticalStack.Pair)

theorem drawUnit_eq :
    unitPlacement (A.label p) = (A.realization.placement
        (VerticalStack.nullaryRealizableSchedule p)).format :=
  Placement.vac_eq _ _ (by ext i; exact Fin.elim0 i)

theorem drawStack_eq :
    Collar.stackPlacement (A.label p) (A.label q) (A.label r) P =
      (A.realization.placement (VerticalStack.stackSchedule p q r P)).format :=
  (eq_stackPlacement P (A.setting_l ..) (A.setting_r ..)).symm

theorem map_schedule {x : TermContext s.ArrowColor} {c : s.ArrowColor} {t : WordGrammar.Expr x c}
    (k : Schedule (intervalColorAnchorSystem s) t) :
    A.intervalColorRename.functor.map (termArrow (x := x) (c := c) t) =
    termArrow (x := (x.post A.color).normalize) (c := A.color c)
      (A.realization.placement k).format.erase :=
  A.realization.map_schedule A.values k

theorem map_key (k : s.Generator) :
    A.intervalColorRename.functor.map
      (termArrow (x := ctx⟦⟧) (c := (intervalColorKeyColors s).color k)
        ((intervalColorKeyColors s).key k ctx⟦⟧)) = termArrow (A.markedTerm k.name) :=
  A.realization.map_key A.values k

theorem map_nullaryRealizable :
    A.intervalColorRename.functor.map (termArrow (x := ctx⟦⟧) (c := VerticalStack.cell p p)
        (VerticalStack.nullaryRealizable p)) =
    termArrow (x := ctx⟦⟧) (c := intervalColor (A.label p) (A.label p))
      (unitPlacement (A.label p)).erase := by
  rw [A.drawUnit_eq]
  exact A.map_schedule (VerticalStack.nullaryRealizableSchedule p)

theorem map_stack :
    A.intervalColorRename.functor.map
      (termArrow (x := VerticalStack.pair p q r) (c := VerticalStack.cell p r)
          (VerticalStack.stack p q r)) =
    termArrow (x := ctx⟦intervalColor (A.label p) (A.label q), intervalColor (A.label q)
        (A.label r)⟧)
      (c := intervalColor (A.label p) (A.label r))
      (Collar.stackPlacement (A.label p) (A.label q) (A.label r) P).erase := by
  rw [A.drawStack_eq]
  exact A.map_schedule (VerticalStack.stackSchedule p q r P)

end SeamGrammar.Labeling

end

end OAI.Geometry.Skein
