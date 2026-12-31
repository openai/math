module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Frozen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.LoomMaps

/-!
# Descending to a retract (label)
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter ArithmeticIntersections.Toric
open ArithmeticIntersections MDS
open scoped Ac

variable {ι : Type} {B : Base} [Arith.Coherent B.R]
  {A A' C : B.R.Bundle}

abbrev Loom.singlePair (v : Loom A.gen ι) (w : Rack C.gen ι) (i) :=
  alloy A C (v.fit i) (w.ax i)

/-- The ambient age/band box on the tensor product. -/
lemma alloy_box (b : BaseGeo A.gen) (j u) :
    (b.map (ambL A C)).box j u = ambL A C (b.box j u) :=
  b.room_map (ambL A C) j _

lemma alloy_tile {a : MDS A.gen} {b : BaseGeo A.gen} (k : a.Fit b)
    (c : MDS C.gen) (j u P y z) :
    (alloy A C k c).tile j u P y z =
      (a.pkt P y ⊓ b.box j u).tensor (c.pkt P z) := by
  rw [Mate.tile,Mate.rect,alloy_box,←amb_inf A C,map_inf]
  exact (inf_left_comm ..).trans (inf_comm ..)

variable {v : Loom A.gen ι} {w : Loom A'.gen ι} {f : Mor A.gen A'.gen}

namespace Loom
namespace Maps
variable (h : v.Maps w f)
include h

lemma box (j u) : f.push (v.base.box j u) ≤ w.base.box j u := by
  refine le_inf ((f.push_mono inf_le_left).trans ?_)
    (le_inf ((f.push_mono (inf_le_right.trans inf_le_left)).trans (h.band _).1)
      ((f.push_mono (inf_le_right.trans inf_le_right)).trans (h.band _).2))
  exact (h.age _).trans (by unfold BaseGeo.L; rw [h.freq])

variable (r : Rack C.gen ι) (i : ι)

lemma tile (j u P y z) :
    (f ⊗ₐ aid _).push ((v.singlePair r i).tile j u P y z) ≤
      (w.singlePair r i).tile j u P y z := by
  rw [singlePair,alloy_tile,singlePair,alloy_tile,Sb.push_tensor,Mor.aid_push]
  exact Sb.tensor_mono (le_inf ((f.push_mono inf_le_left).trans (h.pkt ..))
    ((f.push_mono inf_le_right).trans (h.box ..))) le_rfl

lemma tensor_age (u) : -- age extended to tensor
    (f ⊗ₐ aid _).push ((v.base.map (ambL A C)).age u) ≤
      (w.base.map (ambL A' C)).age u := by
  simp only [BaseGeo.map,ambL_eq,Sb.push_tensor]
  exact Sb.tensor_mono (h.age _) le_top

lemma freeze (j H t) :
    (f ⊗ₐ aid _).push ((v.singlePair r i).freeze j H t) ≤
      (w.singlePair r i).freeze j H t := by
  rw [Mor.push_le_iff]
  refine (v.singlePair r i).freeze_le (fun u hu P y z lt => ?_)
  rw [←Mor.push_le_iff]
  exact (h.tile ..).trans ((w.singlePair r i).freeze_tile hu P lt)

end Maps

namespace Peel
variable {g} (h : v.Peel w f g) {r : Rack C.gen ι} {i : ι}
include h

lemma freeze (j H t) :
    (f ⊗ₐ aid _).push ((v.singlePair r i).freeze j H t) =
      (w.singlePair r i).freeze j H t := by
  refine (h.out.freeze ..).antisymm (le_trans ?_ (Mor.push_mono _ (h.back.freeze ..)))
  rw [←Mor.seq_push,h.cancelT,Mor.aid_push]

lemma sharp (k : (v.singlePair r i).Sharp) :
    (w.singlePair r i).Sharp where
  zero := by
    apply le_bot_iff.mp
    erw [←Mor.aid_push ((w.base.map (ambL A' C)).age 0),←h.cancelT C,Mor.seq_push]
    exact (Mor.push_mono _ (h.back.tensor_age ..)).trans (by rw [k.zero,Mor.push_bot])
  keeps hj n p x t := by
    rw [←h.freeze]
    have le : (v.base.map (ambL A C)).freq = (w.base.map (ambL A' C)).freq := h.out.freq
    exact (h.out.thread r i p x).keeps (k.keeps (hj.trans le.ge) n ..)
  thin := by
    intro j H hj n t z hz low x gx high
    have le : (v.base.map (ambL A C)).freq = (w.base.map (ambL A' C)).freq := h.out.freq
    have eq : (v.singlePair r i).extent j = (w.singlePair r i).extent j := by
      change j.hi*v.width i + r.width i = _
      rw [h.out.width]
      rfl
    rw [←eq] at high
    filter_upwards [k.thin (hj.trans le.ge) n hz low gx high] with N hn
    intro d T inj U base e take
    rw [←h.freeze,Mor.push_le_iff] at base ⊢
    refine hn T inj _ base _ (fun p u hu a l => ?_)
    rw [←Mor.push_le_iff]
    exact (h.out.tile ..).trans (take p u hu a l)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Loom.Peel
