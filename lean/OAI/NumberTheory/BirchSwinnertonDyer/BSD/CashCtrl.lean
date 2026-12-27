module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PriceCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Cash
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonPads.PadPrim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass

/-! Control of padding and costs. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} {u d : I → ℝ}

lemma P2.Controlled.credit {p : I → Seam} (h : Controlled u p)
    (hd : ExpLin u d) (hi : ExpLin u (fun i => (d i)⁻¹)) :
    ExpLin u (fun i => (p i).credit (d i)) := by
  exact (ExpLin.const _ 0).max (hd.mul
    (P4.RibbonPads.unitPair_ctrl (h.seam_smul hi)).total.seam_nu)

namespace P4.Spoke.Ctrl

variable {w : I → Spoke} {v : I → Place ℚ} {s z b : I → ℝ}

lemma reach (h : Ctrl u w) : Lin u (fun i => (w i).reach) :=
  (h.lo.neg.max h.hi).add (Lin.const _ 1)

lemma pad (h : Ctrl u w) (hd : ExpLin u d) (hi : ExpLin u (fun i => (d i)⁻¹)) :
    Controlled u (fun i => (w i).pad (d i)) := by
  exact (RibbonPads.unitPad_ctrl (h.seam.seam_smul hi) h.reach).seam_smul hd

lemma stop (h : Ctrl u w) (hi : ExpLin u (fun i => (d i)⁻¹)) :
    Lin u (fun i => (w i).stop (d i)) := by
  exact RibbonPads.unitStop_ctrl (h.seam.seam_smul hi) h.reach

lemma lock (h : Ctrl u w) (hd : ExpLin u d) (hi : ExpLin u (fun i => (d i)⁻¹))
    (hv : ExpLin u (fun i => (v i).size)) (hs : ExpLin u s) :
    ExpLin u (fun i => (w i).lock (d i) (v i) (s i)) :=
  (h.pad hd hi).price (h.stop hi) hv hs

lemma pull (h : Ctrl u w) (hz : ExpLin u z) (hb : ExpLin u b) :
    ExpLin u (fun i => (w i).pull (z i) (b i)) :=
  (hb.abs.add h.mass).add hz.abs

lemma core (h : Ctrl u w) (hz : ExpLin u z) (hi : ExpLin u (fun i => (z i)⁻¹))
    (hb : ExpLin u b) : ExpLin u (fun i => (w i).core (z i) (b i)) :=
  (ExpLin.const _ 2).mul <| (h.nu.add (h.seam.neg.credit hz hi)).add
    ((ExpLin.const _ 2).mul (h.price (.const ..) (h.pull hz hb)))

lemma returnCost (h : Ctrl u w) (hz : ExpLin u z) (hi : ExpLin u (fun i => (z i)⁻¹)) :
    ExpLin u (fun i => (w i).returnCost (z i)) :=
  (h.price (.const ..) hz.abs).add (h.lock hz hi (.const ..) h.mass)

lemma cash (h : Ctrl u w) (hz : ExpLin u z) (hi : ExpLin u (fun i => (z i)⁻¹))
    (hb : ExpLin u b) : ExpLin u (fun i => (w i).cash (z i) (b i)) :=
  (h.core hz hi hb).max <| ((h.core hz hi h.mass).add (h.returnCost hz hi)).add
    ((ExpLin.const _ 3).mul (h.toll (.const ..) (hb.sub h.mass)))

lemma bonus (h : Ctrl u w) (hb : ExpLin u b)
    (hi : ExpLin u (fun i => (b i - (w i).mass)⁻¹)) :
    ExpLin u (fun i => (w i).bonus (b i)) :=
  h.seam.neg.credit (hb.sub h.mass) hi

end P4.Spoke.Ctrl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
