module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WiresDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter

namespace BSD.P2
open SharedCat

variable {c r : ℝ}
variable {C : Type*} [Category* C] [Abelian C]
attribute [local instance 2000] Preorder.smallCategory

lemma posPart_mul_of_pos (hc : 0 < c) (x : ℝ) : (c * x)⁺ = c * x⁺ := by
  simp [posPart, mul_max_of_nonneg _ _ hc.le]

namespace Wire

variable (W : Wire C) (hc : 0 < c)

def rescale (hc : 0 < c) : Wire C :=
  W.reindex (c • ·) fun p q => (OrderIso.smulRight hc).map_inf p q

lemma rescale_obj (p : Pole) : (W.rescale hc).obj p = W.obj (c • p) := rfl

lemma rescale_incl {p q : Pole} (h : p ≤ q) :
    (W.rescale hc).incl h = W.incl (smul_le_smul_of_nonneg_left h hc.le) := rfl

lemma rescale_cut {p q : Pole} (h : p ≤ q) :
    (W.rescale hc).cut h = W.cut (smul_le_smul_of_nonneg_left h hc.le) := rfl

variable {W} [Length C]

lemma HasLengths.rescale (h : W.HasLengths r) (hc : 0 < c) :
    (W.rescale hc).HasLengths (c * r) := by
  intro p
  rw [rescale_obj, h, Pole.width_smul, posPart_mul_of_pos hc]
  ring

end Wire

namespace PairSheet

variable (W : PairSheet C) (hc : 0 < c)

def rescale (hc : 0 < c) : PairSheet C :=
  W.reindex (c • ·) fun p q => (OrderIso.smulRight hc).map_inf p q

lemma rescale_obj (D) : (W.rescale hc).obj D = W.obj (c • D) := rfl

lemma rescale_incl {D E} (h : D ≤ E) :
    (W.rescale hc).incl h = W.incl (smul_le_smul_of_nonneg_left h hc.le) := rfl

lemma rescale_cut {D E} (h : D ≤ E) :
    (W.rescale hc).cut h = W.cut (smul_le_smul_of_nonneg_left h hc.le) := rfl

end PairSheet

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
