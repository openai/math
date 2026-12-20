module

public import OAI.NumberTheory.BSD.RADCOM.C06.Label.SheetDefs
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict
import Mathlib.MeasureTheory.Measure.Real

/-!
# Sub-label laws and rank-nullity
-/

noncomputable section
open MeasureTheory OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.RADCOM.Sheet Set Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.Label

variable {C : Sheet} [C.Length] [C.Ranked] [C.Reg] {X Y : C.Ob}
variable {α : Type} [MeasurableSpace α] [Nonempty α]
variable {L : Label X.End α} {M : Label Y.End α} {f : C.Arr} {U : C.Cut}

public lemma sublaw_full (L : Label X.End α) : (L.sub X.full).law = L.law := by
  rw [← L.cut_univ, L.law_sub_cut MeasurableSet.univ, Measure.restrict_univ]

namespace Intertwines
variable (h : L.Intertwines M f)
include h

public lemma sublaw_add (hu : L.Stable U) :
    (L.sub (U ⊓ f.ker)).law + (M.sub (f.map U)).law = (L.sub U).law := by
  ext E he
  rw [← ofReal_measureReal (μ := (L.sub (U ⊓ f.ker)).law + _),
    ← ofReal_measureReal (μ := (L.sub U).law), measureReal_add_apply,
    law_sub_real (hu.inf h.stable_ker) he, law_sub_real (h.map_stable hu) he, law_sub_real hu he,
    ← h.map_inf_cut hu, add_comm, inf_right_comm U f.ker, f.len_map_add]
  rw [h.on.src]
  exact inf_le_left.trans hu.1

public lemma sublaw_map (m : f.Mono) (hu : L.Stable U) :
    (M.sub (f.map U)).law = (L.sub U).law := by
  have z := L.law_sub_cut MeasurableSet.empty
  rw [cut_empty, Measure.restrict_empty] at z
  have a := h.sublaw_add hu
  rw [m.ker, inf_bot_eq, z, zero_add] at a
  exact a

public lemma sublaw_im (m : f.Mono) :
    (M.sub f.im).law = L.law := by
  rw [← Arr.map_full h.on.src, h.sublaw_map m L.stable_full, sublaw_full]

public lemma sublaw_ker_im :
    (L.sub f.ker).law + (M.sub f.im).law = L.law := by
  have a := h.sublaw_add L.stable_full
  rw [Arr.map_full h.on.src, inf_eq_right.mpr h.stable_ker.1, sublaw_full] at a
  exact a

end Intertwines
end OAI.NumberTheory.BSD.RADCOM.Label
