module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Turn
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.UL
import OAI.NumberTheory.BSD.RADCOM.Pencil.JointMore

/-!
# Adding a passive factor
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter Topology
open scoped Quaternion

set_option maxHeartbeats 60000

namespace Gear
variable {T : Tower} {C : Sheet} {r : Recipe} [UPTheory] [C.Length] [C.Tensor]
  {u : Ultrafilter ℕ} {g : Gear T C r}
  {F H : Pen T C} {G : Pen T (UP u (fun _ => C))}
  {a : HMat ℕ → ℕ → C.Arr}

namespace Turn

theorem passive
    [T.Laws] [Steps] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Reg]
    [C.Linear KB] [C.Compatible KB]
    {Z F' H' : Pen T C} {G' : Pen T (UP u (fun _ => C))}
    (h : g.Turn F.dom F H G a)
    (hg : g.Valid) (hz : Z.Fine) (hf : F.Fine) (sub : F.dom ⊆ G.dom)
    (hx : r.x ∉ Z.supp)
    (jf : F'.Joint Z F) (jh : H'.Joint Z H) (jg : G'.Joint (Z.push (UP.diag u C)) G)
    (hf' : F'.Act) (hh' : H'.Fine) (hg' : G'.Act) :
    ∃ a', g.Turn (boxDom Z.dom F.dom) F' H' G' a' := by
  have hj : H.Joint F g.test := h.joint
  have hj' := jh.assoc_left_grid jf hj hz.toWidths hf.toWidths hf' hh'.act
  -- Swing commutes with tensoring Z.
  have hjn n : (g.swing F'.supp H' n).Joint Z (g.swing F.supp H n) := by
    rw [jf.supp]
    exact g.joint_swing jh hz.toWidths jf.disjoint hx n
  have fz : ULFits u (fun _ => Z) Z.dom :=
    ⟨fun hd => .of_forall (fun _ => hd), fun _ => .const ..⟩
  have fit' := fz.boxDom h.fit (.of_forall hjn)
  -- UL of swings on the split grid.
  let J := ul u (g.swing F'.supp H') F'.supp (boxDom Z.dom F.dom)
  have hjul : J.Joint (Z.push (UP.diag u C))
      (ul u (g.swing F.supp H) F.supp F.dom) := by
    have h0 := fz.joint h.fit jf.disjoint (.of_forall hjn)
    rw [← jf.supp] at h0
    exact h0
  have act : J.Act := by
    apply fit'.act (jf.supp.symm ▸ hz.toWidths.boxDom hf.toWidths)
    obtain ⟨v,hv⟩ := hz.nonempty
    obtain ⟨d,hd⟩ := hf.nonempty
    have hm : Set.MapsTo r.send (F'.supp : Set ℕ) (H'.supp : Set ℕ) := by
      have he : H'.supp = F'.supp ∪ g.test.supp := hj'.supp
      rw [he,hg.supp]
      exact r.sends Finset.subset_union_left (by simp)
    filter_upwards [fit'.mem (mem_boxDom hv hd)] with n hn
    exact (g.fine_swing hh' hm _ ⟨_,hn⟩).act
  -- Comparisons with Z added.
  let a' d n := uncurryBox Z.dom F.dom (fun v d => (Z.obj v).id * a d n) d
  have ea v (hv : v ∈ Z.dom) d (hd : d ∈ F.dom) (n) :
      a' (v+d) n = (Z.obj v).id * a d n :=
    uncurryBox_add hz.toWidths hf.toWidths jf.disjoint _ hv hd
  refine ⟨a', ?_, hj', ?_, fit', ?_⟩
  · rintro _ ⟨v,hv,d,hd,rfl⟩
    exact r.add (hz.width hv).on hx (h.swing hd)
  · rintro _ ⟨v,hv,d,hd,rfl⟩
    filter_upwards [h.cmp hd] with n hn
    rw [ea v hv d hd n, jf.obj hv hd, r.stake_add (hz.width hv).on hx]
    exact hn.joint hz.act jh hv
  · refine hjul.isoOn_boxDom jg hz.toWidths hf.toWidths act hg'
      Set.Subset.rfl sub (IsoOn.refl ..) h.iso ?_
    intro v hv d hd
    rw [show a' (v+d) = _ from funext (ea v hv d hd),
      UP.arr_mul (.const ..) (h.fit_arr hd)]
    rw [UP.arr_id (.const ..)]
    rfl

end Turn
end Gear
end OAI.NumberTheory.BSD.RADCOM.Rot
