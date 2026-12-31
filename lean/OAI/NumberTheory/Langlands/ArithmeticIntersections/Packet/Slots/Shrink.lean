module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Prism
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Carry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Projections
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Carrier
import OAI.NumberTheory.Langlands.CutCylinderMap

/-!
# Shrinking carriers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Slots

variable {ι : Type} {S : Space} {A : Slots G ι S}
  {P Q R : Chart G ι} {F : MP G ι}

variable [Zoom] {B C : Ivl (zoom S 1)}

variable [T2Space G] [SecondCountableTopology G] [ZoomGeometry] [Infinite ι]

namespace Prism

variable (h : A.Prism P R F)
include h

/-- A first-order shadow obtained by projecting after stitch is the image under
one transporting scalar arrow. -/
lemma shadow {a : Cut (zoom S 1)} (ha : a.Hom (A.zObj 1 (P.cut F)) Ivl.unit)
    (sa : Supports {P.wire} a) {X : Cut S} (hx : (A.obj P).Has X) (d : Apart R X) :
    ∃ c : Cut (zoom S 1),
      c.Hom (A.zObj 1 P) (A.zObj 1 R) ∧
      (∀ Q : Chart G ι, Apart Q P → Apart Q R → A.Ferry Q P Ivl.unit R Ivl.unit c) ∧
      c.image (X.map (zStd 1)) =
        ((A.zObj 1 (P.cut F)).collapse (A.zObj 1 R) a).image
          ((A.stitch P R F).image ((A.obj P).ampSub (A.zTab 1 R F) X)) := by
  obtain ⟨e,epi,se⟩ := h.toSeams.zTab_epi h.pos h.mass
  let T := A.zTab 1 R F
  let u := Ivl.unit.wk T e (A.zObj 1 P)
  let v := (A.zObj 1 (P.cut F)).collapse (A.zObj 1 R) a
  have bp := A.bare_zObj 1 P
  have dx := ((h.mobile.dzo h.pr.symm).prod (d.stdCut (k := 1))).symm
  have du := dx.supported_left.apart_unitI (S := zoom S 1)
  have dt : Apart _ T := ((h.mobile.tab ..).apart dx.symm).symm
  have de := apart_wire_aux dx se
  have dr := apart_wire_aux h.pr.symm sa
  have hu : u.Hom (A.zObj 1 P) (A.wing P T) := by
    rw [← wing_unit A P]
    exact epi.hom.wk' bp du.symm.fst.symm dt.symm.fst.symm de.symm.fst.symm
  have hv : v.Hom (A.wing R (A.zObj 1 (P.cut F))) (A.zObj 1 R) := by
    rw [wing_comm]
    exact ha.collapse (A.bare_zObj ..) (h.mobile.dzo h.cutR).symm
      (h.mobile.dzo dr.symm).symm
  refine ⟨_, (hu.seq h.hom).seq hv, ?_, ?_⟩
  · intro Q dp dq
    have f := h.ferry dp.symm dq.symm
    have s := Ferry.passive (.unit h.toGenerated dp.symm) f.src epi.hom
      (apart_wire_aux h.pr se) (apart_wire_aux dq se)
    exact (s.seq f).seq (Ferry.passive f.tgt (.unit h.toGenerated dq.symm)
      ha dr (apart_wire_aux dp sa))
  · have eq := epi.wk_cyl (hx.map _) bp du dt de
    rw [Ivl.cyl_unit (hx.map _)] at eq
    rw [Cut.image_seq, Cut.image_seq, show u.image _ = _ from eq]

end Prism

theorem Seams.shrink (h : A.Seams)
    {v l e W} (hv : A.Probe v) (hw : A.Invariant e W)
    (hh : ∀ P : Chart G ι, P.width = e → A.High v l P (W P))
    {R : Chart G ι} (hr : 0 < R.width) (he : R.width < e)
    {K} (hk : A.Invariant R.width K) (hc : A.Carrier e W R (K R))
    {l'} (hl : l' < l) :
    A.Carrier e W R (A.seed v l' R (K R)) := by
  obtain ⟨_, via⟩ := h.toGenerated.probeLaws.var hv
  have hs := ((via.viable R).high_seed l' hc.has).has
  refine ⟨hs, ?_⟩
  intro P F pr ds hp hf
  have r : A.Prism P R F := ⟨h, Chart.apart_iff.mpr pr, hr, hf, by rwa [hf,hp]⟩
  have high := hh P hp
  have dk := apart_wire_aux r.pr (hk.supports (P := R) rfl)
  have g := hc.carried pr dk hp hf
  rw [Carried, Cut.map_cyl] at g ⊢
  have dp := h.mobile.dzo r.pr
  have b := A.bare_zObj 1 R
  refine h.cyl_of_projections b ((Chart.cut_apart F).mpr (dp.prod ds.stdCut)).symm
    (hs.map _) (r.hom.rel.has_image _) ?_
  intro a ha sa
  obtain ⟨c,m,f,eq⟩ := r.shadow ha sa high.has (apart_wire_aux r.pr.symm (hw.supports hp))
  rw [← eq]
  refine hv.zcarry h.toGenerated hl high hc.has m ?_
    (fun Q x y => (f Q x y).carry_unit)
  rw [eq]
  apply le_trans (Cut.image_mono_right g)
  have d := ((Chart.cut_apart F).mpr (dp.prod (dk.stdCut (k := 1)))).symm
  have w := ha.wk_cyl_le (hc.has.map _) b (h.mobile.dzo d)
    d.supported_left.apart_unitI (apart_wire_aux d sa)
  rwa [Ivl.cyl_unit (hc.has.map _)] at w

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
