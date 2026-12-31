module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Formal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TranslateWindow
import OAI.CategoryTheory.Langlands.FBWin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LineCoherence

/-! # Reversing tail windows to prefix windows -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac

variable {R : Arith}

namespace Place

open CategoryTheory.Langlands

variable (v : R.Place) [v.Central] {X Y : R.C} {d e : ℝ}

/-- The prefix window of the formal bundle is obtained from the
tail window using centrality. -/
def prefixIso (d : ℝ) (X : R.C) : IsoA (v.tail d X) (v.reduce 0 d X) :=
  (v.triv d (v.isLocal_reduce (-d) 0 X)).symm.trans
    (v.translateIso (by simp [width]) (zero_add d) X)

theorem cut_prefix (d : ℝ) (X : R.C) :
    (v.shift d).map (v.cutTail d X) ≫ₐ (v.triv d (v.isLocal_reduce _ _ _)).hom ≫ₐ
      (v.prefixIso d X).hom = v.proj 0 d X := by
  rw [prefixIso,IsoA.trans_hom,IsoA.symm_hom,IsoA.hom_inv_seq,cutTail,
    AF.map_seq,Mor.seq_assoc,proj_translateIso,shiftMul_zero_add,← raₐ% AF.map_seq,IsoA.inv_hom,
    AF.map_aid,Mor.aid_seq]

theorem prefix_nat (d : ℝ) (f : Mor X Y) :
    (v.tail d).map f ≫ₐ (v.prefixIso d Y).hom =
      (v.prefixIso d X).hom ≫ₐ (v.reduce 0 d).map f := by
  rw [prefixIso,prefixIso,IsoA.trans_hom,IsoA.trans_hom,IsoA.symm_hom,IsoA.symm_hom,
    Mor.seq_assoc,← v.translateIso_nat]
  rw [raₐ% (IsoA.inv_natural (v.triv_nat d (v.isLocal_reduce _ _ _) _ ((v.tail d).map f)))]

/-- Compatibility characterizing prefix inclusions. -/
theorem tailDrop_prefix (h : d ≤ e) (X : R.C) :
    v.tailDrop h X ≫ₐ (v.prefixIso d X).hom ≫ₐ v.slide 0 d 0 e X =
      v.param (e-d) (v.isLocal_reduce (-e) 0 X) ≫ₐ (v.prefixIso e X).hom := by
  apply (v.triv d (v.isLocal_reduce (-e) 0 X)).hom_epic.cancel.mp
  rw [← raₐ% (v.triv_nat _ _ (v.isLocal_reduce (-d) 0 X)),
    raₐ% (v.triv_param (show d+(e-d) = e by ring) (sub_nonneg.mpr h))]
  apply ((v.shift_exact d).map_epic (v.cutTail_epic e X)).cancel.mp
  rw [← raₐ% AF.map_seq, cut_tailDrop, raₐ% cut_prefix, proj_slide _ le_rfl h,
    raₐ% trans_nat, cut_prefix]

/-- On the formal bundle's prefix window, the up-map is just sliding. -/
theorem up_prefix (h : d ≤ e) (X : R.C) [IsBundle X] :
    v.forget.map (up (v.formalObj X) h) ≫ₐ (v.prefixIso e X).hom =
      (v.prefixIso d X).hom ≫ₐ v.slide 0 d 0 e X := by
  have u : v.tailDrop h X ≫ₐ v.forget.map (up (v.formalObj X) h) =
      v.param (e-d) (v.isLocal_reduce (-e) 0 X) := by
    have m := congrArg v.forget.map (down_up (v.formalObj X) h)
    rw [v.forget_tau (sub_nonneg.mpr h)] at m
    exact m
  apply (v.tailDrop_epic h X).cancel.mp
  rw [raₐ% u, tailDrop_prefix]

end Place

namespace Reversal.Reflects

variable {S : Arith} {r : Reversal R S} {v : R.Place} {w : S.Place} (h : r.Reflects v w)
  [v.Central] {d e : ℝ}

def windowFlip (d : ℝ) (A : R.Bundle) :
    IsoA (w.tail d (r.bundle A).obj) (r.tor (v.tail d A.obj)) :=
  (h.reduceIso (zero_add _) (add_neg_cancel d) A).trans
    (r.torIso (v.prefixIso d A.obj))

theorem windowFlip_hom (d : ℝ) (A : R.Bundle) :
    (h.windowFlip d A).hom = (h.reduceIso (zero_add _) (add_neg_cancel d) A).hom ≫ₐ
      r.tmap (v.prefixIso d A.obj).hom := rfl

theorem windowFlip_nat (d : ℝ) (A B : R.Bundle) (f : Mor A.obj B.obj) :
    (w.tail d).map (r.map A B f) ≫ₐ (h.windowFlip d A).hom =
      (h.windowFlip d B).hom ≫ₐ r.tmap ((v.tail d).map f) := by
  rw [windowFlip_hom,windowFlip_hom,raₐ% reduceIso_nat, Mor.seq_assoc,
    ← tmap_seq,← tmap_seq,Place.prefix_nat]

theorem windowFlip_drop (k : d ≤ e) (A : R.Bundle) :
    w.tailDrop k (r.bundle A).obj ≫ₐ (h.windowFlip d A).hom =
      (h.windowFlip e A).hom ≫ₐ r.tmap (v.forget.map (up (v.formal A) k)) := by
  have s (X : S.C) : w.tailDrop k X = w.slide (-e) 0 (-d) 0 X := by
    apply (w.cutTail_epic e X).cancel.mp
    rw [Place.cut_tailDrop,Place.cutTail,Place.cutTail,Mor.seq_assoc,
      w.proj_slide_suffix (neg_le_neg k)]
  rw [s,windowFlip_hom,windowFlip_hom,
    raₐ% (h.reduceIso_slide _ _ A (zero_add _) (add_neg_cancel e) le_rfl k),
    Mor.seq_assoc, ← tmap_seq, ← tmap_seq, v.up_prefix]

end Reversal.Reflects
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
