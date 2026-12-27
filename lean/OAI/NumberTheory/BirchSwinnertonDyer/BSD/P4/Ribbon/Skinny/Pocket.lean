module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Tr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Skinny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.PocketImpl


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P5

namespace Skinny
variable {I : Type} {C : Context} {u : I → ℝ} {X Y : I → Ribbon}
variable {v : I → Place ℚ} (hx : Skinny C u X)
include hx

lemma quickBand (hv : ExpLin u (fun i => (v i).size)) :
    QuickBand u (fun i => ((X i).wide C).band (v i)) := by
  exact hx.quickBand_aux hv

lemma paid_sparse (sx : Sparse X) (hy : Skinny C u Y) (sy : Sparse Y)
    (hv : ExpLin u (fun i => (v i).size))
    (w : ∀ i, Switch (X i) (Y i))
    (b : BoundedCard (fun i => {j | (X i).base j ≠ (Y i).base j})) :
    PaidBand .lin u (fun i => (res C (X i) (Y i)).localMap (v i)) := by
  exact hx.paid_sparse_aux sx hy sy hv w b

end Skinny
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
