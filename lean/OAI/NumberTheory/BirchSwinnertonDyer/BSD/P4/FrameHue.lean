module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.FrameScan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ForestValid

/-!
# Frame gauge

For scalar hubs. Dress the band using the rectangle at the tuned
cap. Both are compared at a marker in a common upper pole.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Ribbon
open _root_.CategoryTheory CategoryTheory Log
variable {C : Context} {X : Ribbon}

/-- Comparison dress via pole maximum. -/
abbrev bridge (X : Ribbon) (C : Context) (v k l) :=
  (X.wireData C).readDress C v k l (X.frameCap v k l)

namespace Valid

lemma bridge (hx : X.Valid C) (v k l) : (X.bridge C v k l).Valid :=
  hx.wireData.readDress ..

lemma band_bridge (hx : X.Valid C) (v k l) :
    ((X.wireData C).cellB v k l).Refines (X.bridge C v k l).cell :=
  (hx.wireData.res_readDress _ _ _ (X.frameCap v k l) (by simp)
    (hx.wireData.bDress ..) le_rfl rfl).1

lemma iso_bridge (hx : X.Valid C) {B : Dress C} (hb : B.Valid)
    {v k l} (s : B.support ⊆ X.axes C) (e : B.cell = (X.wireData C).cellB v k l) :
    IsoOver (C.inBlock (X.axes C)) (B.res (X.bridge C v k l)) :=
  (hx.wireData.res_readDress _ _ _ (X.frameCap v k l) (by simp) hb s e).2

end Valid

structure Lit (X : Ribbon) (C : Context) : Prop where
  valid : X.Valid C
  leaves : X.leaves = ∅
  scalar : X.coeff = 1

namespace Lit
variable (h : X.Lit C)
include h

lemma plain (v k l) : C.Plain (X.frameRect C v k l) :=
  h.valid.frameRect h.leaves ..

lemma crossing (v k l) :
    (C.plainCell (X.frameRect C v k l)).Refines (X.bridge C v k l).cell ∧
    IsoOver (C.inBlock (X.axes C))
      ((C.plain (X.frameRect C v k l)).res (X.bridge C v k l)) := by
  obtain ⟨x,e,r⟩ := h.valid.wireData.exists_box (WX.covers_basis h.valid.block)
  have s : x.FrameScan (fun _ => X) (.const _ v) (.const _ k) (.const _ l)
      (.const _ (X.frameCap v k l)) :=
    ⟨r,e,fun _ => h.valid,fun _ => h.leaves, fun _ => h.scalar,fun _ => rfl⟩
  let : Nonempty (WX.basis h.valid.block).α := ⟨()⟩
  exact s.captures.res_isoOver (e.readDress r (fun _ => h.valid.wireData) ..)
    _ s.iso_readE (WX.support_basis h.valid.block)

lemma bridge (v k l) :
    (C.plainCell (X.frameRect C v k l)).Refines (X.bridge C v k l).cell :=
  (h.crossing ..).1

lemma iso_bridge (v k l) :
    IsoOver (C.inBlock (X.axes C))
      ((C.plain (X.frameRect C v k l)).res (X.bridge C v k l)) :=
  (h.crossing ..).2

/-- Proposed band gauge. -/
@[instance_reducible] def hue (v k l) : Gauge ((X.wireData C).bDress C v k l).raw :=
  have := (h.iso_bridge v k l).isIso
  ((h.valid.iso_bridge (h.valid.wireData.bDress v k l) le_rfl rfl).comp
    (h.iso_bridge ..).symm).gauge

abbrev dress (v : Place ℚ) (k l : ℝ) : Dress C :=
  ⟨_,_,h.hue v k l⟩

lemma valid_dress (v k l) : (h.dress v k l).Valid :=
  have := (h.iso_bridge v k l).isIso
  ⟨h.valid.wireData.band .., ((h.valid.iso_bridge (h.valid.wireData.bDress v k l)
    le_rfl rfl).comp (h.iso_bridge ..).symm).over_gauge⟩

lemma fixed (v k l) :
    (h.dress v k l).res (X.bridge C v k l) =
      (C.plain (X.frameRect C v k l)).res (X.bridge C v k l) := by
  have hh : IsIso (h.hue v k l).hom :=
    ((h.hue v k l).iso (h.valid_dress v k l).basis.toValid).isIso_hom
  apply (cancel_epi (h.hue v k l).hom).mp
  have := (h.iso_bridge v k l).isIso
  let e := h.valid.band_bridge v k l
  refine ((congrArg (· ≫ _) (h.valid_dress v k l).dress_res.symm).trans
    ((h.valid.wireData.bDress ..).res_comp (h.valid_dress ..) (h.valid.bridge ..)
      (.refl _) e)).trans ?_
  exact (Category.assoc .. |>.trans (by rw [IsIso.inv_hom_id,Category.comp_id])).symm

end Lit
end BSD.P4.Ribbon

namespace BSD.P4.WX.WireBox.FrameScan
open _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C} {X : W.α → Ribbon}
 {x : W.WireBox} {v : W.Plc} {k l : W.Depth} {a : W.Cap}
 (h : x.FrameScan X v k l a)

include h in
lemma lit (i) : (X i).Lit C := ⟨h.ribbon i,h.leaves i,h.scalar i⟩

lemma dress :
    (x.boxB v k l).Captures (fun i => (h.lit i).dress (v i) (k i) (l i)) :=
  h.shows.bDressAux h.valid _ _ _ (fun i => (h.lit i).valid_dress ..) (fun _ => le_rfl)
    (fun _ => rfl)

include h in
lemma bridge :
    (x.readBox v k l a).Captures (fun i => (X i).bridge C (v i) (k i) (l i)) :=
  h.shows.readDressAux h.valid v k l a (fun i => (h.ribbon i).bridge ..) (fun _ => le_rfl)
    (fun i => by rw [h.cap]; rfl)

lemma strict_dress : h.dress.Strict := by
  cases isEmpty_or_nonempty W.α
  · exact h.dress.strict_empty
  have := h.iso_readE
  have := h.iso_readB
  exact (h.captures.lifts_res h.bridge (x.refines_readE v k l a)).viaStrict
    (h.dress.lifts_res h.bridge (x.refines_readB v k l a)) (fun _ => rfl)
    (fun i => ((h.lit i).fixed ..).symm.trans (Category.id_comp _).symm) h.strict

end BSD.P4.WX.WireBox.FrameScan

end OAI.NumberTheory.BirchSwinnertonDyer
