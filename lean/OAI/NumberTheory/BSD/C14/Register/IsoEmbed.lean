module

public import OAI.NumberTheory.BSD.C14.DCut
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps

import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-! Isomorphisms act on dual cuts preserving length. -/

public section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Iso
variable {C : Stage} [C.Full] {X Y : C.Obj} (e : X ≅ₒ Y)

theorem dmap_embed : Embed 1 e.hom.dmap :=
  (show RIso Y.DCut X.DCut from ⟨e.dmapIso, e.len_dmap⟩).embed

theorem dcomap_embed : Embed 1 e.hom.dcomap :=
  (show RIso X.DCut Y.DCut from ⟨e.dmapIso.symm, e.len_dcomap⟩).embed
end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Iso
