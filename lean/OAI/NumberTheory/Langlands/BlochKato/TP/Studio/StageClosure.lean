module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.StageAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HaveRect.RectAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.RegularityTheorem.Regularity
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Portal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RawPortal
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixed.StageCore
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.MirrorClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.InvoiceProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TrianglesProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Nonover
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.OK.Loom
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Signed.SignedSeal

/-!
# Stage assembly

Adapters to pixel kit, Mirror, Migration Weft, InvoiceTheorem,
Triangles.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale

theorem stageAPI [HaveRect] [Fabric.ForestTheorem] [Fabric.RegularityTheorem]
    [Bar.Portal] [RawPortal] (h : Point.Completion) : StageAPI := by
  constructor
  intro K _ _ _ _ _ _ _ _ _ _ R _ S g
  have kit := Pixel.kit R
  have test := HaveRect.test K
  have := mirror K h
  apply g.bright
  refine {
    air := ?_
    test := test
    pad := ?_
    passes := fun _ b => b.passes kit.era
    dew := fun _ _ u => u.loom_boost kit.voyage dew_qBatch
    invoice := Fabric.invoiceTheorem
    triangles := fun _ _ loupe pol loom boost inv guard =>
      trianglesTheorem (HaveRect.jaw K) S.pos loupe pol loom boost loom.bounds inv (@guard)
  }
  · intro s κ T U I _ r x y hx hy sx sy apart k hk
    obtain ⟨t,pin,eligible,-⟩ := kit.voyage.air r.ne hx hy sx sy apart k ((r.mem_ends k).mp hk)
    rw [seam_of_lt r.lt, seam_of_lt r.lt] at eligible
    refine ⟨t,pin,?_⟩
    have e := (heligible_iff ((draw x).stitch r) ((draw y).stitch r) ((draw t).mark k)).mp eligible
    exact e.mono fun n el i =>
      ((g.signed (U n)).seal test (fun j => (S.pos j).le) (el i)).2
  · intro p q hp hq
    obtain ⟨u,hu,v,hv,pu,qv,k,-⟩ := S.P.extend_disjoint hp hq
    exact ⟨u,hu,v,hv,pu,qv,fun d => k (fun z => by rcases d z with a|a <;> simp [a])⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
