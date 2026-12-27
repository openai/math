module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Refine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Concrete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Agrees.Formulas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.Nil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Adapter


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.SharedCat

namespace BSD.P2.IsFrame

variable {I P : Type*} [Fintype I] [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
variable {C : Type*} [Category* C] [Abelian C] {L : LocalLen C}
variable {R : ChDiagram (Twist I P Seam) C}

theorem worksOn (h : IsFrame 0 0 FrameRule R) (L : LocalLen C)
    (hw : ∀ D : Twist I P Seam, D.Wide → L.ok ((R.obj D).homology 0)) :
    L.WorksOn R := by
  exact RR.Adapter.worksOn h L hw

theorem exists_agrees (h : IsFrame 0 0 FrameRule R) (hw : L.WorksOn R) :
    ∃ c, (L.slotStat R).Agrees Finset.univ [] c := by
  exact RR.Adapter.exists_agrees h hw

theorem agrees (h : IsFrame 0 0 FrameRule R) (hw : L.WorksOn R)
    (c : ℝ) {D : Twist I P Seam} (hn : D.Null) (hp : ∀ i, 0 < D.width i)
    (he : L.len ((R.obj D).homology 0) = c * ∏ i, D.width i) :
    (L.slotStat R).Agrees Finset.univ [] c := by
  obtain ⟨c',hc'⟩ := h.exists_agrees hw
  have eq := hc'.norm_unique (SeamTuple.Null.nullOn hn _) (fun i _ => hp i)
    ((L.betti_nil ..).trans he)
  exact eq ▸ hc'

theorem agrees_rectangle (h : IsFrame 0 0 FrameRule R) (hw : L.WorksOn R)
    (c : ℝ) (p : I → P) (hp : ∀ i, 0 < mass (p i))
    (he : L.len ((R.obj (Twist.rectangle p)).homology 0) = c * ∏ i, mass (p i)) :
    (L.slotStat R).Agrees Finset.univ [] c :=
  h.agrees hw c (.rectangle p) (by simpa) (by simpa)

end BSD.P2.IsFrame

end OAI.NumberTheory.BirchSwinnertonDyer
