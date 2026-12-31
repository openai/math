module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Rotate
public import OAI.NumberTheory.Langlands.BlochKato.Descent.Cloth
public import OAI.NumberTheory.Langlands.BlochKato.StitchSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Relocate

/-!
# Lay down pavement on cloth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Descent Mark Lab EN
open ArithmeticIntersections.Packet
open scoped Pointwise

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
variable {A Y : Lab finiteKit}

namespace Kit

open Analysis.Langlands

variable {K : Kit F}
variable {ι : Type}

theorem lay [Fintype ι] (v : K.Valid)
    {f : ι → Age G} (a : Pitched B f)
    {p : Place A} {x : ι → Score2 K.Ext} (b : K.Paved p x)
    (t : Set Wire) (l : Local t) (d : Disjoint p.wires t) :
    ∃ (u : Set Wire), Local u ∧ p.wires ⊆ u ∧ Disjoint u t ∧
      ∃ w : Cloth G K.Ext ι, w.Valid ∧ w.stitches.Based u ∧ w.age = f ∧ w.temp = x := by
  classical
  choose I n R y e using b.frame
  choose s ls sp using fun j U => v.meter.std.focused (R j U)
  let r := ⋃ j, ⋃ U, s j U
  have lr : Local r := Local.iUnion_countable fun j => Local.iUnion_countable (ls j)
  have lp : Local p.wires := .of_finite p.finite
  obtain ⟨g,k,h⟩ := lr.relocate_fix l lp (d.symm.mono_left Set.inter_subset_right)
  let N j := ∑ i, |y j i|
  have nn j : 0 ≤ N j := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let w : Cloth G K.Ext ι := {
    age := f
    I := I
    fintype := n
    frame j := Rotate.frame (K:=K) g (R j)
    val := y
    lift := N
    width j := N j + N j
  }
  have wx : w.temp = x := by
    funext j
    change (Rotate.frame (K:=K) g (R j)).point (y j) = _
    rw [Rotate.frame_point, e]
    exact b.supp j _ h
  refine ⟨_,lp.union (lr.smul g), Set.subset_union_left, d.union_left k, w, ?_,?_,rfl,wx⟩
  · refine ⟨a.nonneg,a.short,a.sep,wx.symm ▸ b.center,fun j => ⟨nn j,le_add_of_nonneg_right (nn j)⟩,
        fun j i => ?_⟩
    have h : |y j i| ≤ N j :=
      Finset.single_le_sum (f := fun k => |y j k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    change N j - y j i ∈ Set.Icc 0 (N j + N j)
    constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]
  · intro j U
    have sub : s j U ⊆ r :=
      (Set.subset_iUnion _ U).trans (Set.subset_iUnion (fun j => ⋃ U, s j U) j)
    exact (((sp j U).mono sub).smul g).mono Set.subset_union_right

end Kit
end OAI.NumberTheory.Langlands.BlochKato
