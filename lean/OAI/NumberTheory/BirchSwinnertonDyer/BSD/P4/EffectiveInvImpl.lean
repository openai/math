module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.EffectBound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.AddOnDisplay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Teich
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Collapse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Splice.White
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LampEta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mooring

/-!
# Effective clearance

To realize the rational clearance fee on an extraction row:
start with the spliced η row with its coarse fee d (an integer
clearance). On the window of length d, by the white formula, this
row followed by multiplication by z to a rational power r clearing
the matrix vanishes -- it is an ordinary operator increased by d.
So an increase of the row by the duration of that rational power
vanishes on that window too. Divide away d to get the required
operator.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory CategoryTheory.Limits
open scoped SharedCat.Cut

private lemma vanishes {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type} [Preorder C] {D : Type*} [Category* D] [Preadditive D]
    {F G : T ⥤ C ⥤ D} {b : Cut T} {f : G ⟶ G} (hd : NatDuration f b)
    {d e : T} {g : Sat F G d} (h : g.append f = 0)
    (he : b.val ≤ e) (hl : d ≤ e + d) :
    g.relax hl = 0 := by
  obtain ⟨v,hv,rfl⟩ := hd
  refine Sat.ext fun x y le => ?_
  rw [← cancel_mono (v.asNat.app y), Sat.zero_app, zero_comp, Sat.relax_app]
  change _ ≫ v.app y (y + -b.val) le_rfl = _
  have l : x + d ≤ y + -b.val := by
    rw [← sub_eq_add_neg, le_sub_iff_add_le, add_assoc, add_comm d]
    exact (add_le_add le_rfl (add_le_add he le_rfl)).trans le
  rw [← g.post l (homOfLE (add_le_of_nonpos_right (neg_nonpos.mpr b.2))),
    Category.assoc,v.pre]
  exact congrArg (fun z => Sat.app z _ _ l) h

private lemma hoist {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {D : Type*} [Category* D] [Preadditive D]
    {F G : T ⥤ D} {d : Cut T} (hd : QSlot.Killed G d) (f : F ⟶ G) :
    (Sat.ofNat f).relax d.2 = 0 := by
  refine Sat.ext fun x y le => ?_
  rw [Sat.relax_app, Sat.ofNat_app, hd.eq_zero _ le, comp_zero, Sat.zero_app]

open scoped NNRat
variable {R : Realization} [R.World] {p : Nat.Primes}
  {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

namespace Sense
open _root_.MeasureTheory MeasureTheory Common.Hodge

private lemma strand (x : Wrd I) (i : I) (hx : (S.basis x).Unary i)
    (b : x.ι) {e : STw p I} {r : ℚ≥0} (he : (STw.exp p i r).val ≤ e)
    (h : ∀ j, S.per.incl (SimpleFunc.const _ (WInt.map p S.n (AInf.zPow p r))) *
      (S.basis x i).val b j ∈ S.per.incl.range) :
    ∃ g : Sat (S.X x) (S.X 1) e, S.DisplayX g (Coord.row _ b) := by
  obtain ⟨n,hn⟩ := hx.clear
  let k : I → ℕ := Pi.single i n
  let d := S.net.cost k
  let f := (S.eta x).out k hn b
  have hd : S.Killed [d] d := S.killed (by simp)
  have mo : S.Moored [d] i := by
    refine ⟨n,Killed.flood_net ?_⟩
    rw [← Net.cost_single]
    exact hd
  have le : d.val ≤ e + d.val :=
    le_add_of_nonneg_left ((STw.exp p i r).2.trans he)
  let z : S.per.A := SimpleFunc.const _ (WInt.map p S.n (AInf.zPow p r))
  have hz : NatDuration ((S.sky 1).act i (mo.live 1) z) (STw.exp p i r) :=
    S.zPow_duration_slot 1 i r _
  choose m hm using h
  have ho : (f.qslot [d]).append ((S.sky 1).act i (mo.live 1) z) = 0 :=
    (((S.eta x).strip i hx).out_eq (mo.live 1) (mo.live x) k hn b z m hm).trans
      (hoist (hd 1) _)
  have hv : (f.relax le).qslot [d] = 0 := by
    rw [Sat.relax_qslot]
    exact vanishes hz ho he le
  obtain ⟨g,hg⟩ := Sat.refines_of_vanish (S.bright_nil.reg 1 d (S.fog_cost k)) le hv
  have hf : S.DisplayX f (Coord.row _ b) :=
    S.displayX_addOn_out x none k hn b
  exact ⟨g, displayX_iff.mpr ((displayX_iff.mp hf).of_refines (S.fog_cost k) hg)⟩

lemma effectiveInv_impl (A : Primary) (i : I) (c : ℝ) (k : A.obj.ι)
    {h : ℕ} (hw : A.obj.DRWeights 0 h) :
    (WAtom.effectiveInv A i c k (effectFee p (S.n * h) c)).op.Ready S := by
  obtain ⟨r,le,b⟩ := S.effective_clears A hw i c
  let a := WAtom.effectiveInv A i c k (effectFee p (S.n * h) c)
  have hr : (STw.exp p i r).val ≤ STw.ofTT p a.cost := by
    rwa [WAtom.cost_effectiveInv]
  obtain ⟨g,hg⟩ := strand S _ i (S.unary_basis_ins i (.plus A) c) k hr (b k)
  have ha : a.WF :=
    (WAtom.wf_effectiveInv ..).mpr ⟨effectFee_nonneg p _ _, effectFee_pin p _ _⟩
  refine WAtom.ready_glob ha rfl (f := g) ?_
  rw [WAtom.testMat, WAtom.effectiveInv_mat, Coord.map_row]
  exact displayX_iff.mp hg

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
