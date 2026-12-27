module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Maps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Local

/-!
# Local columns to Laurent arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4.Wide.Band.Local
open SharedCat

variable {C : Type*} [Category* C] [Abelian C]
variable {X Y : Band C} {U : C} (x : X.Local U) {i k : ℝ}

def flow (h : x.Depth k) : IP.const.obj U ⟶ X.tail k :=
  X.tailLift (fun l => IP.const.map (x.app h l))
    (fun _ _ _ => by rw [← Functor.map_comp,x.app_tr])

@[reassoc] lemma flow_π (h : x.Depth k) (l) :
    x.flow h ≫ X.tailπ k l = IP.const.map (x.app h l) := X.tailLift_π ..

@[reassoc] lemma flow_tr (h : x.Depth k) (r : i ≤ k) :
    x.flow h ≫ X.tailTr r = x.flow (h.mono r) :=
  X.tail_ext fun l => by
    rw [assoc, tailTr_π, flow_π_assoc, flow_π, ← Functor.map_comp, x.app_tr]

@[reassoc] lemma flow_map (h : x.Depth i) {m : X ⟶ Y} (r : m.Allows i k) :
    x.flow h ≫ m.tailMap r = (x.map m).flow (h.map r) :=
  Y.tail_ext fun l => by
    obtain ⟨j,t⟩ := m.high l
    rw [assoc,m.tailMap_π r t,flow_π_assoc,flow_π,← Functor.map_comp,map_app h r t]

def pour : IP.const.obj U ⟶ X.laur :=
  x.flow x.exists_depth.choose_spec ≫ X.tailι _

@[reassoc] lemma flow_ι (h : x.Depth k) :
    x.flow h ≫ X.tailι k = x.pour := by
  unfold pour
  let i := x.exists_depth.choose
  have e (k j : ℝ) (h : x.Depth k) (hj : j ≤ k) :
      x.flow h ≫ X.tailι k = x.flow (h.mono hj) ≫ X.tailι j := by
    rw [← flow_tr x h hj, assoc, tailTr_ι]
  rw [e k (min i k) h (min_le_right _ _), e i (min i k) _ (min_le_left _ _)]

@[reassoc] lemma pour_head (h : x.Depth k) (l) :
    x.pour ≫ X.headπ l = IP.const.map (x.app h l) ≫ X.headι k l := by
  rw [← flow_ι x h, assoc, tailι_headπ, flow_π_assoc]

@[reassoc] lemma pour_map (m : X ⟶ Y) :
    x.pour ≫ m.laurMap = (x.map m).pour := by
  obtain ⟨k,h⟩ := x.exists_depth
  obtain ⟨i,r⟩ := m.low k
  rw [← flow_ι x h, assoc, m.tailι_map r, flow_map_assoc, flow_ι]

end BSD.P4.Wide.Band.Local

end OAI.NumberTheory.BirchSwinnertonDyer
