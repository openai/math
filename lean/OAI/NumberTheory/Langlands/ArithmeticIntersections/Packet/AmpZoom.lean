module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomRepOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Foil
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PlaybackMore

/-!
# Amplified representatives
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter

variable [Zoom] {S : Space} {k l : ℕ}
variable {B : ZIdx → Ivl S} {b : Ivl (zoom S k)}

lemma Framed.zRep {X : ZIdx → Cut S} (h : Framed X) (k : ℕ) : (zCut k X).ZRep X := by
  obtain ⟨_,hx⟩ := h.bdd
  exact .of_bdd k (.of_forall hx)

lemma FramedI.zRep (h : FramedI B) (k : ℕ) : (zIvl k B).ZRep B :=
  .of_hi (Framed.zRep h k)

variable {r : Set Wire}

lemma Foil.zRep (f : Foil k r B) : (zIvl k B).ZRep B := f.framed.zRep _

lemma Foil.supports_z (f : Foil k r B) : Supports r (zIvl k B) :=
  f.zRep.supports (.of_forall f.supports)

lemma Foil.bare (f : Foil k r B) : (zIvl k B).Bare :=
  f.zRep.bare (f.ev_frame.mono fun _ h => h.1)

namespace Ivl

variable (I J : Ivl S)

lemma ZRep.cyl {c : Ivl (zoom S k)} {C : ZIdx → Ivl S}
    {x : Cut (zoom S k)} {X : ZIdx → Cut S}
    (hb : b.ZRep B) (hc : c.ZRep C) (hx : x.ZRep X) :
    (b.cyl c x).ZRep (fun n => (B n).cyl (C n) (X n)) :=
  hb.rect hc hx hc.hi

lemma ZRep.amp (hb : b.ZRep B) :
    (I.amp b).ZRep (fun n => I ⊗ᵥ B n) :=
  (std ..).tensor hb

lemma ZRep.ampSub (hb : b.ZRep B) (x : Cut S) :
    (I.ampSub b x).ZRep (fun n => I.cyl (B n) x) :=
  (std ..).cyl hb (.std ..)

lemma ZRep.ampRel (hb : b.ZRep B) (x : Cut S) :
    (I.ampRel J b x).ZRep (fun n => I.wk J x (B n)) :=
  (std ..).wk (.std ..) (.std ..) hb

variable (b) (x : Cut S)

lemma zLower_amp (h : l ≤ k) :
    (I.amp b).map (zLower h) = I.amp (b.map (zLower h)) := by
  simp [amp]

lemma zLower_ampSub (h : l ≤ k) :
    (I.ampSub b x).map (zLower h) = I.ampSub (b.map (zLower h)) x := by
  simp [ampSub, cyl]

lemma zLower_ampRel (h : l ≤ k) :
    (I.ampRel J b x).map (zLower h) = I.ampRel J (b.map (zLower h)) x := by
  simp [ampRel]

variable (g : Sym)

lemma smul_amp :
    g • I.amp b = (g • I).amp (g • b) := by
  simp [amp, Ivl.smul_zStd]

lemma smul_ampSub :
    g • I.ampSub b x = (g • I).ampSub (g • b) (g • x) := by
  simp [ampSub, cyl, Ivl.smul_zStd, Cut.smul_zStd]

lemma smul_ampRel :
    g • I.ampRel J b x = (g • I).ampRel (g • J) (g • b) (g • x) := by
  simp [ampRel, Ivl.smul_zStd, Cut.smul_zStd]

end Ivl

namespace Supports

variable {I J : Ivl S} {x : Cut S}

lemma amp (hi : Supports r I) (hb : Supports r b) :
    Supports r (I.amp b) := by
  intro g hg; rw [Ivl.smul_amp,hi g hg,hb g hg]

lemma ampSub (hi : Supports r I) (hb : Supports r b) (hx : Supports r x) :
    Supports r (I.ampSub b x) := by
  intro g hg; rw [Ivl.smul_ampSub,hi g hg,hb g hg,hx g hg]

lemma ampRel (hi : Supports r I) (hj : Supports r J) (hb : Supports r b) (hx : Supports r x) :
    Supports r (I.ampRel J b x) := by
  intro g hg; rw [Ivl.smul_ampRel,hi g hg,hj g hg,hb g hg,hx g hg]

end Supports
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
