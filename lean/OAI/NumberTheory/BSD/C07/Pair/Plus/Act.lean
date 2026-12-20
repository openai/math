module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Display
public import OAI.NumberTheory.BSD.C07.Horiz.Action
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Comparing actions on diagonal steps

`C.vertOp`, `C.plainOp`: on the two factors. `C.yOp`, `C.zOp`:
on the Board. `h.acts` compares the BLex action with these maps.

Also for reductions at arbitrary Points.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.BLex

variable {E : Geo} {J : Scope} {A : AC} [A.Tensor]
variable (F : BLex (widthChart E J) A) (P : A.Point)
variable [LexRedAPI] {U V : Width} {B D : A.Bundle}

theorem compareTo_comp (h : F.Good U) (e : F.eval U ≅ᵦ B) :
    (F.compareTo P h e).hom ∘ₒ F.compareEval P U = P.map e.hom := by
  rw [compareTo, Obj.Iso.trans_hom, Obj.Hom.assoc, ← compareIso_hom F P h,
    Obj.Iso.symm_hom_comp, Obj.Hom.comp_id, AC.Point.mapIso_hom]

theorem compareTo_act (hu : F.Good U) (hv : F.Good V)
    (e : F.eval U ≅ᵦ B) (d : F.eval V ≅ᵦ D)
    {f : B ⟶ᵦ D} {s : MarkVal}
    (h : d.hom ∘ᵦ F.act U V s = f ∘ᵦ e.hom) :
    (F.compareTo P hv d).hom ∘ₒ (F.red P).act U V s =
      P.map f ∘ₒ (F.compareTo P hu e).hom := by
  have g : F.compareEval P V ∘ₒ P.map (F.act U V s) =
      (F.red P).act U V s ∘ₒ F.compareEval P U := F.compare_map ..
  apply (Obj.Hom.cancel_right (F.compareEval_bijective P hu).2).mp
  rw [Obj.Hom.assoc, ← g, ← Obj.Hom.assoc, compareTo_comp,
    ← P.map_comp, h, P.map_comp, Obj.Hom.assoc, compareTo_comp]

end OAI.NumberTheory.BSD.BLex

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed]
variable {S : ArithSys} {E G : Geo} {cv ch : Color}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
variable (C : Coupled S E G cv ch κ η Y Z J)

namespace Marks.Scored

variable [LexRedAPI]
variable {pkt : PacketSys S G κ} {M : Marks pkt E cv}
variable {v : View κ Y} {a b : κ → ℚ}
variable (h : M.Scored v) (hv : v.Valid cv) (B : Box) (w : ℝ) (P : S.A.Point)

@[expose] def slotAt (ha : v.Fit a) :
    ((M.slot B w v).red P).eval (v.wt a) ≅ₒ P.obj (pkt.slot (Herm.diag a) B w) :=
  (M.slot B w v).compareTo P (h.slot_good B w hv ha) (h.slotIso B w ha)

theorem slotAt_act (ha : v.Fit a) (hb : v.Fit b) {y : Y}
    (step : AxisStep (v.e y) a b)
    {s} (hs : s ∈ marks E (y.val.w (b (v.e y) - a (v.e y)))) :
    (h.slotAt hv B w P hb).hom ∘ₒ ((M.slot B w v).red P).act _ _ s =
      P.map ((M.arrow y (v.e y) a b s).rf.slot B w) ∘ₒ (h.slotAt hv B w P ha).hom :=
  (M.slot B w v).compareTo_act P _ _ _ _ (h.slotMap_act B w ha hb step hs)

end Marks.Scored

namespace Coupled

@[expose] section

def vertOp (y : Y) (a b : κ → ℚ) (s : MarkVal) :
    C.pkt.slot (Herm.diag a) C.B C.w ⟶ᵦ C.pkt.slot (Herm.diag b) C.B C.w :=
  (C.marks.arrow y (C.view.e y) a b s).rf.slot C.B C.w

def plainOp (j : η) (c d : η → ℚ) (s : MarkVal) :
    horizObj S.coord c ⟶ᵦ horizObj S.coord d :=
  C07.horizOp S.coord E (C.zaxis j) j c d s

def yOp (y : Y) (a b : κ → ℚ) (c : η → ℚ) (s : MarkVal) :
    (C.board a c).obj ⟶ᵦ (C.board b c).obj :=
  C.vertOp y a b s ⊗ₕᵦ (C.board a c).horiz.id

def zOp (j : η) (a : κ → ℚ) (c d : η → ℚ) (s : MarkVal) :
    (C.board a c).obj ⟶ᵦ (C.board a d).obj :=
  (C.board a c).vert.id ⊗ₕᵦ C.plainOp j c d s

structure ActLaw : Prop where
  vert {a b} (ha : C.view.Fit a) (hb : C.view.Fit b)
    {y : Y} (step : AxisStep (C.view.e y) a b)
    {s} (hs : s ∈ BSD.marks E (y.val.w (b (C.view.e y) - a (C.view.e y)))) :
    C.yMap b ∘ᵦ C.V.act _ _ s = C.vertOp y a b s ∘ᵦ C.yMap a
  horiz {c d} {j : η} (step : AxisStep j c d)
    {s} (hs : s ∈ BSD.marks E ((C.zaxis j).w (d j - c j))) :
    C.zMap d ∘ᵦ C.H.act _ _ s = C.plainOp j c d s ∘ᵦ C.zMap c
  y {a b c} (ha : C.Fit a c) (hb : C.Fit b c)
    {y : Y} (step : AxisStep (C.view.e y) a b)
    {s} (hs : s ∈ BSD.marks E (y.val.w (b (C.view.e y) - a (C.view.e y)))) :
    C.splitMap b c ∘ᵦ C.F.act _ _ s = C.yOp y a b c s ∘ᵦ C.splitMap a c
  z {a c d} (hc : C.Fit a c) (hd : C.Fit a d)
    {j : η} (step : AxisStep j c d)
    {s} (hs : s ∈ BSD.marks E ((C.zaxis j).w (d j - c j))) :
    C.splitMap a d ∘ᵦ C.F.act _ _ s = C.zOp j a c d s ∘ᵦ C.splitMap a c

end
end Coupled

class CoupledActAPI : Prop where
  acts {S : ArithSys} {E G : Geo} {cv ch : Color}
    {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
    {C : Coupled S E G cv ch κ η Y Z J} (h : C.Valid) :
    C.ActLaw

alias Coupled.Valid.acts := CoupledActAPI.acts

namespace Coupled.Valid

variable [LexRedAPI]
variable {C} (h : C.Valid) (P : S.A.Point)
variable {a b : κ → ℚ} {c d : η → ℚ}

section
variable [VerticalAPI]

@[expose] def yAt (ha : C.view.Fit a) :
    (C.V.red P).eval (C.view.wt a) ≅ₒ P.obj (C.pkt.slot (Herm.diag a) C.B C.w) :=
  h.scored.slotAt h.view C.B C.w P ha

theorem yAt_act (ha : C.view.Fit a) (hb : C.view.Fit b)
    {y : Y} (step : AxisStep (C.view.e y) a b)
    {s} (hs : s ∈ BSD.marks E (y.val.w (b (C.view.e y) - a (C.view.e y)))) :
    (h.yAt P hb).hom ∘ₒ (C.V.red P).act _ _ s =
      P.map (C.vertOp y a b s) ∘ₒ (h.yAt P ha).hom :=
  h.scored.slotAt_act h.view C.B C.w P ha hb step hs

end

section
variable [Horiz.PlainAPI]

include h
omit [LexRedAPI] in
theorem good_H (hc : ∀ j, 0 < c j) : C.H.Good (C.zwidth c) :=
  h.goodPD_H _ h.zvalid.good (diagW_pd.mpr (fun _ => hc _))

variable [Horiz.DiagAPI]

@[expose] def zAt (hc : ∀ j, 0 < c j) :
    (C.H.red P).eval (C.zwidth c) ≅ₒ P.obj (horizObj S.coord c) :=
  C.H.compareTo P (h.good_H hc) (h.zIso c)

theorem zAt_act [CoupledActAPI] (hc : ∀ j, 0 < c j) (hd : ∀ j, 0 < d j)
    {j : η} (step : AxisStep j c d)
    {s} (hs : s ∈ BSD.marks E ((C.zaxis j).w (d j - c j))) :
    (h.zAt P hd).hom ∘ₒ (C.H.red P).act _ _ s =
      P.map (C.plainOp j c d s) ∘ₒ (h.zAt P hc).hom :=
  C.H.compareTo_act P _ _ _ _ (h.acts.horiz step hs)

end

variable [AmbientAPI] [CoupledActAPI]

theorem splitAt_y (ha : C.Fit a c) (hb : C.Fit b c)
    {y : Y} (step : AxisStep (C.view.e y) a b)
    {s} (hs : s ∈ BSD.marks E (y.val.w (b (C.view.e y) - a (C.view.e y)))) :
    (h.splitAt P hb).hom ∘ₒ (C.F.red P).act _ _ s =
      P.map (C.yOp y a b c s) ∘ₒ (h.splitAt P ha).hom :=
  C.F.compareTo_act P _ _ _ _ (h.acts.y ha hb step hs)

theorem splitAt_z (hc : C.Fit a c) (hd : C.Fit a d)
    {j : η} (step : AxisStep j c d)
    {s} (hs : s ∈ BSD.marks E ((C.zaxis j).w (d j - c j))) :
    (h.splitAt P hd).hom ∘ₒ (C.F.red P).act _ _ s =
      P.map (C.zOp j a c d s) ∘ₒ (h.splitAt P hc).hom :=
  C.F.compareTo_act P _ _ _ _ (h.acts.z hc hd step hs)

end Coupled.Valid
end OAI.NumberTheory.BSD.C07
