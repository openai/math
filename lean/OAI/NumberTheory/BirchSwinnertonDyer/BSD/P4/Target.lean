module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Needle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PadApi

/-!
# Needle of a branch pose

We check the bookkeeping needed at windows and for comparison
between removal problems:
* placement and charges;
* the needle (edge, pad, pin);
* its inherent data, not depending on other retained leaves, windows,
  or choice of root;
* its zigzag-node geometry.

Use stamps to identify the needle in any layout.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat


namespace Branch

variable (b : Branch) (X Y : Ribbon)

/-- Branch edge cut. -/
def edgeCut : Cut (TT ℝ) :=
  LegTwist.edgeCut b.leaf b.hook ⟨b.edge.seam,b.edge.seam_nonneg⟩

/-- Pad twist, not effective for junk inputs. -/
def padTwist : TT ℝ :=
  LegTwist.pair b.leaf b.hook (b.pad X)

/-- Leaf pin cut. -/
def pinCut : Cut (TT ℝ) :=
  LegTwist.pinCut b.leaf ⟨b.pin Y • Pole.atBase b.place,
    smul_nonneg (b.pin_nonneg Y) (Pole.atBase_nonneg _)⟩


variable {b X Y} {Z W : Ribbon}

lemma MatchLeaf.padTwist (h : b.MatchLeaf X Y Z W) :
    b.padTwist X = b.padTwist Z := by
  rw [Branch.padTwist,h.pad]; rfl

lemma MatchLeaf.pinCut (h : b.MatchLeaf X Y Z W) :
    b.pinCut Y = b.pinCut W := by
  apply Subtype.ext
  change LegTwist.unary b.leaf (b.pin Y • _) = _
  rw [h.pin]; rfl

end Branch


namespace WX

variable {C : Context} {W : WX C}
variable {p q : W.Pose} {X Y : W.α → Ribbon} {b : W.α → Branch}
variable {hx : p.Lays X} {hy : q.Lays Y}

namespace BranchPose

variable (h : W.BranchPose hx hy b)


/-- Cost mark at the common root (using the output root). -/
def bill : Cut W.T :=
  ⟨W.pole q.root h.cost,map_nonneg _ h.cost_nonneg⟩

lemma bill_val : h.bill.val = W.pole q.root h.cost := rfl


def edge : W.S := ⟨_,h.ctrl.edge.seam⟩

@[simp] lemma edge_apply (i) : h.edge i = (b i).edge.seam := rfl

lemma edge_nonneg : 0 ≤ h.edge := fun i => (b i).edge.seam_nonneg


def pad : W.S := ⟨_,h.ctrl.pad hx.geo⟩

@[simp] lemma pad_apply (i) : h.pad i = (b i).pad (X i) := rfl

lemma pad_nonneg : 0 ≤ h.pad :=
  fun i => (b i).edge.pad_nonneg (h.fits i).gap_pos.le


/-- Needle of the posed branch. -/
def needle : W.Needle where
  F := LegTwist.edgeCut h.leaf h.hook ⟨h.edge,h.edge_nonneg⟩
  P := LegTwist.edgeCut h.leaf h.hook ⟨h.pad,h.pad_nonneg⟩
  Z := W.pin h.leaf h.place h.duration

lemma F : h.needle.F = LegTwist.edgeCut h.leaf h.hook ⟨h.edge,h.edge_nonneg⟩ := rfl

lemma P : h.needle.P = LegTwist.edgeCut h.leaf h.hook ⟨h.pad,h.pad_nonneg⟩ := rfl

lemma Z : h.needle.Z = W.pin h.leaf h.place h.duration := rfl

lemma F_val : h.needle.F.val = LegTwist.pair h.leaf h.hook h.edge := rfl

lemma P_val : h.needle.P.val = LegTwist.pair h.leaf h.hook h.pad := rfl

lemma Z_val : h.needle.Z.val = W.pole h.leaf (h.place.single h.duration) := by
  simp [Z,h.duration_nonneg]


@[simp] lemma stamp_F (i) :
    (W.stamp i).cut h.needle.F = (b i).edgeCut := by
  apply Subtype.ext
  rw [TMap.coe_cut,F_val,stamp_pair,h.leaf_eq,h.hook_eq]
  rfl

@[simp] lemma stamp_P (i) :
    (W.stamp i).lin h.needle.P.val = (b i).padTwist (X i) := by
  rw [P_val,stamp_pair,h.leaf_eq,h.hook_eq]
  rfl

@[simp] lemma stamp_Z (i) :
    (W.stamp i).cut h.needle.Z = (b i).pinCut (Y i) := by
  apply Subtype.ext
  rw [TMap.coe_cut,Z_val,stamp_pole,h.leaf_eq,Places.single_apply,Pole.uniform_single]
  rfl

/-- Needle equality criterion. -/
lemma needle_eq {p' q' : W.Pose} {X' Y' : W.α → Ribbon}
    {hx' : p'.Lays X'} {hy' : q'.Lays Y'} (k : W.BranchPose hx' hy' b)
    (same : ∀ i, (b i).MatchLeaf (X i) (Y i) (X' i) (Y' i)) :
    h.needle = k.needle := by
  apply Needle.ext
  · exact stamp_cut_ext fun _ => by simp
  · apply Subtype.ext
    exact stamp_lin_ext fun i => by rw [stamp_P,stamp_P,(same i).padTwist]
  · exact stamp_cut_ext fun i => by rw [stamp_Z,stamp_Z,(same i).pinCut]


/-- Actual payment of the pole bill by a pair of caps (unmarked
or with same mark duration on both sides). -/
lemma bill_pay [Nonempty W.α] {a c : W.Cap}
    (pay : a + h.cost ≤ c) :
    (hx.wireBox.boxE a).d + h.bill.val ≤ (hy.wireBox.boxE c).d := by
  rw [WireBox.boxE_d, WireBox.boxE_d,bill_val,add_assoc]
  have hle := (hx.twist_le_iff hy.toSample).mpr fun i => (h.fits i).base
  refine add_le_add hle ?_
  simp only [WireBox.pole, Pose.Lays.wireBox_root, h.root, ← map_add]
  exact (pole_le ..).mpr pay


end BranchPose
end WX


/-! ### Global addresses of zigzag vertices -/

namespace Branch

variable (b : Branch) (X Y : Ribbon)

/-- Zigzag node at mid, for chosen endpoints. -/
def midCell (x y : TCell) : TCell :=
  { y with d := x.d + b.padTwist X }

/-- Zigzag node at gate. -/
def gateCell (x y : TCell) : TCell :=
  (b.midCell X x y).cut b.edgeCut

/-- Zigzag node at lock. -/
def lockCell (y : TCell) : TCell :=
  (y.cut (b.pinCut Y)).shift (b.padTwist X)


variable {b X Y} {Z V : Ribbon}

lemma MatchLeaf.midCell (h : b.MatchLeaf X Y Z V) (x y) :
    b.midCell X x y = b.midCell Z x y := by rw [Branch.midCell,h.padTwist]; rfl

lemma MatchLeaf.gateCell (h : b.MatchLeaf X Y Z V) (x y) :
    b.gateCell X x y = b.gateCell Z x y := by rw [Branch.gateCell,h.midCell]; rfl

lemma MatchLeaf.lockCell (h : b.MatchLeaf X Y Z V) (y) :
    b.lockCell X Y y = b.lockCell Z V y := by
  rw [Branch.lockCell,h.pinCut,h.padTwist]; rfl

end Branch

namespace WX

variable {C : Context} {W : WX C}
variable {p q : W.Pose} {X Y : W.α → Ribbon} {b : W.α → Branch}
variable {hx : p.Lays X} {hy : q.Lays Y}

namespace BranchPose

variable (h : W.BranchPose hx hy b)

lemma addr_mid (x y : W.Box) (i) :
    (h.needle.mid x y).addr i =
      (b i).midCell (X i) (x.addr i) (y.addr i) := by
  refine TCell.ext rfl rfl ?_
  change W.stamp i (x.d + h.needle.P.val) = _
  rw [(W.stamp i).add,stamp_P]; rfl

lemma addr_gate (x y : W.Box) (i) :
    (h.needle.gate x y).addr i =
      (b i).gateCell (X i) (x.addr i) (y.addr i) := by
  rw [Needle.gate,Box.cut_addr,stamp_F,h.addr_mid]
  rfl

lemma addr_lock (y : W.Box) (i) :
    (h.needle.lock y).addr i =
      (b i).lockCell (X i) (Y i) (y.addr i) := by
  rw [Needle.lock,Box.cut_addr,Box.shift_addr,stamp_P,stamp_Z]
  rfl

end BranchPose
end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
