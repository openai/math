module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Joint
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Bridge
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.BundleDefs

/-!
# Joint marker pencil
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.VMark

variable {T : Tower} [T.CoreBridge] {h : Color} {W : Coh} [W.Coords]
  {P : GoodSet} [W.RRegular P] {v : VMark T h W P}

/-- Results at a fixed pair of axis sets. -/
structure JointLaw (v : VMark T h W P) (y z : Finset ℕ) : Prop where
  joint_pd : (v.joint z).PD (y ∪ z)
  joint_product : (v.joint z).ProductAct v.V (W.nmarker T z) (W.ract P)
  vertex_pd (i) : (v.vertex z i).PD (y ∪ z)
  slot_product (B w) : (v.slot z B w).Product (v.vertical B w) (W.marker T z)

lemma JointLaw.slot_pd {y z} (h : v.JointLaw y z) (B w) : (v.slot z B w).PD (y ∪ z) :=
  h.vertex_pd (.slot B w)

class JointTheory : Prop where
  /-- General product via action on restrictions. -/
  action {T : Tower} [T.Laws] {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
    {F : Pen T (W.R P)} {G : Pen T W.N}
    (hf : F.Fine) (hg : G.Fine) (hd : Disjoint F.supp G.supp) :
    (F.prodAct G (W.ract P)).Fine ∧
      (F.prodAct G (W.ract P)).ProductAct F G (W.ract P)
  /-- Vertical markers with horizontal markers. -/
  joint {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {h : Color} {v : VMark T h W P}
    {y z : Finset ℕ} (hv : v.Actions y) (hd : Disjoint y z) :
    v.JointLaw y z

alias Actions.jointLaw := JointTheory.joint

variable (v)

lemma vertex_bun (z i) : (v.vertex z i).Bun :=
  fun _ _ => W.bundle_vertex i _

lemma slot_bun (z B w) : (v.slot z B w).Bun :=
  v.vertex_bun z (.slot B w)

end OAI.NumberTheory.BSD.RADCOM.VMark
