module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Refine
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Outer
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.MapDefs
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Transport
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Complete
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Rectangle

/-! Splitting in the outer category. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Link

variable {C D : Sheet} [C.Length] [C.Ranked] [D.Length] [D.Ranked]
  {F : C.Map D} [F.PP] [F.LengthPreserving]
  {X : C.Ob} {Y : D.Ob} {α : Type*} [MeasurableSpace α]

theorem label_lifts {l : F.Link} (s : l.src = X) (t : l.tgt = Y)
    {M : Label Y.End α} (h : ∀ J, ∃ f, (f :ₒ X ⟶ X) ∧ l.arr l f = M.proj J) :
    ∃ L : Label X.End α, l.MapsLabel L M := by
  subst X Y
  obtain ⟨L, e⟩ := M.exists_post l.isometry_mapEnd fun J => by
    obtain ⟨f,on,hf⟩ := h J
    exact ⟨⟨f,on⟩, Ob.Hom.ext hf⟩
  subst M
  exact ⟨_,l.mapsLabel_post _⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Link

namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open Sheet Coh Diag
open scoped Quaternion

variable [UPTheory] {ι : Type 1} {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {F : W.Strong V} {L : Joint U V D}
  {G : QGroup} {Φ : CoreAction W G} {R : Rig F L Φ}
  {a : ℕ} {I : Type} [Fintype I]
  {c : CalBase D a I (ZSeq G ι)} {s : ZSeq G ι → ℍ} {p : c.Packs F L}

set_option synthInstance.maxHeartbeats 80000 in
theorem rot_split [FreeUl U] [Split.RepSplitting (UP U (fun _ => W.N))]
    (o : Outer F L) (hc : c.Good s) (hp : p.Valid R) :
    ∃ K : Label c.B.End (Rot a), c.R.Splits K ∧ ∀ J, p.P.Graph p.P (K.proj J) := by
  let l := o.link p.P
  have t : l.tgt = c.B := by rw [o.tgt_link, Pack.base, hp.tgt, hc.gen]
  have pos : 0 < l.src.rk := by rw [← l.rk_tgt, t]; exact hc.pos
  obtain ⟨Z, hZ⟩ : ∃ Z : Label (l.src * l.src).End (Rot a), (l*l).MapsLabel Z c.R := by
    refine (l*l).label_lifts rfl (congrArg₂ (· * ·) t t) ?_
    intro J
    simpa only [o.link_mul] using o.lift_graph (hp.R J)
  obtain ⟨K,hK⟩ := Split.RepSplitting.splits _ _ QMat.unitaryCol_continuous
    QMat.unitaryCol_injective pos Z ((hZ.isCocycle_iff rfl t).mp hc.cocycle)
  obtain ⟨M,hM⟩ : ∃ M : Label c.B.End (Rot a), l.MapsLabel K M := by
    rw [← t]
    exact ⟨_,l.mapsLabel rfl K⟩
  refine ⟨M, hZ.splits hM hK, fun J => (o.graph_iff hp.nl hp.nl).mpr ?_⟩
  exact ⟨_, K.on_proj J, hM.proj J⟩

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
