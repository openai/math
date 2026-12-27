module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pane.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Map
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pane.TransportMask
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pane.TransportImpl

/-!
# Mapping transport by an additive functor
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pane
open _root_.CategoryTheory CategoryTheory SharedCat P2 Rect

variable {C : Type*} [Category* C] [Preadditive C] {W : Pole ⥤ C}
variable {D : Type*} [Category* D] [Preadditive D]
variable {v : Place ℚ} {S T : Pane v} {a : LocallyConstant (PlaceOver v) (Motion W W)}

lemma Allows.transfer {W' : Pole ⥤ D} (ha : S.Allows T a) (G : Sat.Transfer id W W') :
    S.Allows T (a.map G.action) := by
  refine ⟨ha.subset, fun x hx => ?_⟩
  obtain ⟨k,h,hk⟩ := ha.fee x hx
  exact ⟨k,G.admits h,hk⟩

lemma map_transport (F : C ⥤ D) [F.Additive] (hW : Binary 0 W) (ha : S.Allows T a) :
    F.map (S.transport T a) = S.transport T (a.map (Sat.Transfer.map W F).action) := by
  have hb := ha.transfer (Sat.Transfer.map W F)
  have hW' := hW.post F
  apply proj_ext_local hW'
  intro x hx
  obtain ⟨u,hu,k,f,hm,e⟩ := ha.locate hx
  refine ⟨u,hu, ?_⟩
  erw [transport_proj hW' hb, ← map_proj F hW, ← F.map_comp, transport_proj hW ha,
    transport_eq hW f hm (fun y hy => e y hy.2), map_onPane F hW f hm]
  exact (transport_eq hW' _ hm (fun y hy =>
    congrArg (Sat.Transfer.map W F).action (e y hy.2))).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pane
