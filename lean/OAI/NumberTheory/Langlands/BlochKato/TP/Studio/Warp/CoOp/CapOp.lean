module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.CoOp
public import OAI.NumberTheory.Langlands.BlochKato.TP.CapOp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.WarpCap

/-! Cap operators for coherent operators. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.CoOp

open Function DC Local
open scoped LiftChain

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {X Y Z : Warp R D} (S : List (ℝ →+o D))
  {K L : Set D} {r s d e : D}
  (a : X.CoOp Y K r)

def cap (k : d+r ≤ e) : X.cap S K d ⟶l Y.cap S K e where
  f n := (a.op n).capMap S k
  down_f {m n} h x := by
    apply (Y.F m).cap_ext
    intro t ht
    rw [capEval_down, Fabric.Op.capEval_map, Fabric.Op.capEval_map, capEval_down]
    exact ((a.cut (subset_panes S K t)).map k).down_f h _

lemma cap_f (k : d+r ≤ e) (n) :
    (a.cap S k).f n = (a.op n).capMap S k := rfl

lemma eval_cap (k : d+r ≤ e) (t) (ht : 0 ≤ t) :
    (Y.capEval S K e t ht).comp (a.cap S k) =
      ((a.cut (subset_panes S K t)).map k).comp (X.capEval S K d t ht) := by
  ext n x
  exact (a.op n).capEval_map S k t ht x


lemma cap_slot (k : d+r ≤ e) :
    (a.cap S k).comp (X.slotCap S K d) =
      (Y.slotCap S K e).comp (a.map k) := by
  ext n x
  exact (a.op n).capMap_slot S k x

lemma cap_pre {t} (h : t ≤ d) (k : d+r ≤ e) :
    (a.cap S k).comp (X.capUp S K h) =
      a.cap S ((add_le_add_left h _).trans k) := by
  ext n x
  exact (a.op n).capMap_pre S h k x

lemma cap_post {t} (k : d+r ≤ e) (h : e ≤ t) :
    (Y.capUp S K h).comp (a.cap S k) = a.cap S (k.trans h) := by
  ext n x
  exact (a.op n).capMap_post S k h x

lemma pay_cap (i : r ≤ s) (k : d+s ≤ e) :
    (a.pay i).cap S k = a.cap S ((add_le_add_right i _).trans k) := by
  ext n : 2
  exact (a.op n).capMap_pay S i k

lemma id_cap (k : d+0 ≤ e) :
    (id X K).cap S k = X.capUp S K ((add_zero d).symm.le.trans k) := by
  ext n : 2
  exact Fabric.Op.capMap_id S k

lemma comp_cap (b : Y.CoOp Z K s) (a : X.CoOp Y K r)
    {t} (h : d+r ≤ e) (k : e+s ≤ t) :
    (b.comp a).cap S ((add_assoc ..).symm.le.trans ((add_le_add_left h _).trans k)) =
      (b.cap S k).comp (a.cap S h) := by
  ext n : 2
  exact Fabric.Op.capMap_comp S (b.op n) (a.op n) h k


lemma cut_capRes (h : K ⊆ L) (k : d+r ≤ e) :
    ((a.cut h).cap S k).comp (X.capRes S h d) =
      (Y.capRes S h e).comp (a.cap S k) := by
  ext n x
  exact (a.op n).capMap_cut S h k x

variable {S} {T : List (ℝ →+o D)}

lemma restrict_cap (i : ∀ n, (Y.F n).Covers K L)
    (u : ∀ n, (X.F n).CapTo S K d T L d) (v : ∀ n, (Y.F n).CapTo S K e T L e)
    (k : d+r ≤ e) :
    ((a.restrict i).cap T k).comp (X.capMap u) =
      (Y.capMap v).comp (a.cap S k) := by
  ext n x
  exact (a.op n).capMap_restrict (i n) (u n) (v n) k x

lemma cap_same (u : ∀ n, (X.F n).CapTo S K d T K d)
    (v : ∀ n, (Y.F n).CapTo S K e T K e) (k : d+r ≤ e) :
    (a.cap T k).comp (X.capMap u) = (Y.capMap v).comp (a.cap S k) := by
  ext n x
  have H := (a.op n).capMap_restrict (.refl _ _) (u n) (v n) k x
  rw [Fabric.Op.restrict_refl] at H
  exact H

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.CoOp
