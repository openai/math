module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.AmpZoom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Trim
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect

/-!
# Raw magnified seams
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open _root_.Filter

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable (A : Slots G ι S) (k : ℕ) (P Q : Chart G ι)

section Tabs

variable [Zoom]

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma zRep_zObj : (A.zObj k P).ZRep (fun _ => A.obj P) := .std ..

lemma zRep_zTab (F) : (A.zTab k P F).ZRep (A.tab P F) := (A.framedI_tab P F).zRep k

lemma hi_zTab (F) : (A.zTab k P F).hi = (A.zObj k P).hi :=
  (A.zRep_zTab ..).hi.uniq (A.zRep_zObj k P).hi

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma bare_zObj : (A.zObj k P).Bare := (A.bare_obj P).map _

lemma bare_zTab (F) : (A.zTab k P F).Bare := by
  rw [Ivl.Bare,hi_zTab]
  exact A.bare_zObj ..

lemma zLower_zTab {l} (h : l ≤ k) (F) : (A.zTab k P F).map (zLower h) = A.zTab l P F :=
  ((A.zRep_zTab ..).lower h).uniq (A.zRep_zTab ..)

variable {A}

lemma MDS.lo_le_lo_zTab (h : A.MDS) (F) :
    (A.zObj k P).lo ≤ (A.zTab k P F).lo :=
  (A.zRep_zObj ..).lo.le (A.zRep_zTab ..).lo
    (.of_forall fun _ => (h.has_slot ..).1)

lemma MDS.rk_zTab (h : A.MDS) {F : MP G ι} (hp : 0 < P.width) (hf : F.mass = P.width) :
    (A.zTab k P F).rk = ZRank.m k :=
  (A.zRep_zTab ..).rk.trans <|
    (ZRank.cls_congr (h.ev_rk_tab hp hf)).trans ZRank.cls_zMass

lemma Mobile.smul_zTab (h : A.Mobile) (g : Sym) (F) :
    g • A.zTab k P F = A.zTab k (g • P) F :=
  ((A.zRep_zTab ..).smul g).eq (A.zRep_zTab ..)
    (.of_forall fun _ => h.smul_obj ..)

lemma Mobile.supports_zTab (h : A.Mobile) (F) :
    Supports {P.wire} (A.zTab k P F) :=
  (A.zRep_zTab ..).supports (.of_forall (h.supports_tab P F))

end Tabs

variable [T2Space G] [SecondCountableTopology G]
variable [ZoomGeometry]

lemma hi_bandObj (i) :
    (A.bandObj P Q i).hi = A.tri P Q ((lens G).f i) :=
  (A.has_tri ..).clamp_eq

/-- Pitch at a single index. -/
def bandPitch (F : MP G ι) (i : ZIdx) : Cut S :=
  (A.bandObj P Q i).ident ≫ₖ
    (A.obj Q).wk (A.tab Q F i) (A.tab Q F i).ident (A.obj P)

def bandAct (R : Chart G ι) (a : Cut S) (i : ZIdx) : Cut S :=
  (A.bandObj P Q i).ident ≫ₖ
    (A.obj P).wk (A.obj R) a (A.obj Q)

variable [Zoom]

lemma zRep_delta :
    (A.delta k P Q).ZRep (A.bandObj P Q) :=
  (Ivl.ZRep.std ..).sub
    (.of_bdd k (.of_forall fun _ => (A.has_tri ..).2))

lemma zRep_hi_delta :
    (A.delta k P Q).hi.ZRep (fun i => A.tri P Q ((lens G).f i)) :=
  (A.zRep_delta ..).hi.congr (.of_forall fun _ => A.hi_bandObj ..)

lemma zRep_pitch (F) : (A.pitch k P Q F).ZRep (A.bandPitch P Q F) :=
  (A.zRep_delta ..).ident.seq
    ((A.zRep_zObj ..).wk (A.zRep_zTab ..) (A.zRep_zTab ..).ident (.std ..))

lemma zRep_deltaAct (R a) : (A.deltaAct k P Q R a).ZRep (A.bandAct P Q R a) :=
  (A.zRep_delta ..).ident.seq
    ((A.zRep_zObj ..).wk (.std ..) (.std ..) (.std ..))

lemma lo_delta :
    (A.delta k P Q).lo = (A.zObj k P ⊗ᵥ A.zObj k Q).lo :=
  (A.zRep_delta ..).lo.uniq
    ((A.zRep_zObj ..).tensor (A.zRep_zObj ..)).lo

lemma has_delta :
    (A.zObj k P ⊗ᵥ A.zObj k Q).Has (A.delta k P Q).hi :=
  ((A.zRep_zObj ..).tensor (A.zRep_zObj ..)).has (A.zRep_hi_delta ..)
    (.of_forall fun _ => A.has_tri ..)

lemma bare_delta : (A.delta k P Q).Bare :=
  Cut.In.of_le ((A.bare_zObj k P).tensor (A.bare_zObj k Q)) (A.has_delta ..).2

lemma zLower_delta {l} (h : l ≤ k) :
    (A.delta k P Q).map (zLower h) = A.delta l P Q :=
  ((A.zRep_delta ..).lower h).uniq (A.zRep_delta ..)

lemma zLower_pitch {l} (h : l ≤ k) (F) :
    (A.pitch k P Q F).map (zLower h) = A.pitch l P Q F :=
  ((A.zRep_pitch ..).lower h).uniq (A.zRep_pitch ..)

lemma zLower_deltaAct {l} (h : l ≤ k) (R a) :
    (A.deltaAct k P Q R a).map (zLower h) = A.deltaAct l P Q R a :=
  ((A.zRep_deltaAct ..).lower h).uniq (A.zRep_deltaAct ..)

lemma zLower_clip {l} (h : l ≤ k) (F) :
    (A.clip k P Q F).map (zLower h) = A.clip l P Q F :=
  A.zLower_deltaAct ..

lemma zLower_deltaSlot {l} (h : l ≤ k) (X) :
    (A.deltaSlot k P Q X).map (zLower h) = A.deltaSlot l P Q X := by
  rw [deltaSlot,Cut.map_inf,Cut.zLower_zStd, ← Ivl.map_hi,zLower_delta,deltaSlot]

lemma deltaSlot_eq (X) :
    A.deltaSlot k P Q X =
      (A.delta k P Q).hi ⊓ (A.obj P).ampSub (A.zObj k Q) (A.slot P X) := by
  rw [deltaSlot,slotIn,Ivl.cyl,Cut.map_rect]
  rfl

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
