module

public import OAI.NumberTheory.BSD.C06.Lex.WidthGrid

/-!
# Probe families whose range is a grid

Width-specialized natural transformation detection and construction.
Variant of `OAI.NumberTheory.BSD.C06.Lex.WidthGrid` API (`ofValidProbes`, `ofGrid`),
when given an indexed family with grid as range.
-/

-- See BSD.AG.Marks.Hom: for performance when synthesizing `Module Kalg`.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem
@[expose] public section

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD
open AG
open RankCircuits.EC (Geo)

variable {C : Stage} {E : Geo}
variable {t : Scope} {I : Type*}

namespace IsGrid

variable {w : I → Width}

theorem range_valid (hw : IsGrid t (Set.range w)) (i : I) : GoodWidthIn t (w i) :=
  hw.valid (Set.mem_range_self i)

theorem range_val {D : Set Width} (h : IsGrid t D) :
    IsGrid t (Set.range (fun i : D => i.val)) := by simpa

variable [stage.GradeAPI] [stage.SetupAPI]

theorem cogen_range (hw : IsGrid t (Set.range w)) (E : Geo) :
    LexMod.Cogen (fun i => widthTag E t (w i)) := by
  intro U
  obtain ⟨⟨_,i,rfl⟩, h⟩ := hw.cogen E U
  exact ⟨i,h⟩

end IsGrid

namespace LexMod

variable [stage.GradeAPI] [stage.SetupAPI] [LexCogenAPI]
variable {G G' : LexMod (widthChart E t) C}
variable (w : I → Width) (hw : IsGrid t (Set.range w))

namespace Hom

include hw in
theorem range_ext {f g : G.Hom G'} (h : ∀ i, f.eval (w i) = g.eval (w i)) :
    f = g :=
  probe_ext w (hw.cogen_range E) h

variable [EncodeAPI]
variable (p : ∀ i, G.eval (w i) ⟶ₒ G'.eval (w i))
variable (hp : ∀ i j, ∀ a ∈ marks E (w j - w i),
  (p j).comp (G.act _ _ a) = (G'.act _ _ a).comp (p i))

/-- Extend from probes covering a grid. -/
def ofRange : G.Hom G' :=
  ofValidProbes w (hw.cogen_range E) hw.range_valid p hp

theorem ofRange_eval (i : I) : (ofRange w hw p hp).eval (w i) = p i := by
  rw [ofRange, ofValidProbes_eval]

end Hom

namespace Iso

include hw in
theorem range_ext {f g : G.Iso G'} (h : ∀ i, f.eval (w i) = g.eval (w i)) :
    f = g :=
  probe_ext w (hw.cogen_range E) h

variable [EncodeAPI]
variable (p : ∀ i, G.eval (w i) ≅ₒ G'.eval (w i))
variable (hp : ∀ i j, ∀ a ∈ marks E (w j - w i),
  (p j).hom.comp (G.act _ _ a) = (G'.act _ _ a).comp (p i).hom)

/-- Extend from probes covering a grid. -/
def ofRange : G.Iso G' :=
  ofValidProbes w (hw.cogen_range E) hw.range_valid p hp

theorem ofRange_eval (i : I) : (ofRange w hw p hp).eval (w i) = p i := by
  rw [ofRange, ofValidProbes_eval]

end Iso

end LexMod
end OAI.NumberTheory.BSD
