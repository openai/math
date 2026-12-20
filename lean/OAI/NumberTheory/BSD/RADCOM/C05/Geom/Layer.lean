module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ChainOrder
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Push

/-!
# Restriction to an interval and grading
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open MeasureTheory

variable {L : Type*} [RankLat L]

section

variable (a b : L) [Fact (a ≤ b)]

theorem coe_layerCut (U : L) : (layerCut a b U : L) = a ⊔ b ⊓ U := rfl

theorem coe_layerCut' (U : L) : (layerCut a b U : L) = b ⊓ (a ⊔ U) := by
  rw [inf_comm, sup_inf_assoc_of_le _ Fact.out, inf_comm, coe_layerCut]

theorem layerCut_of_lo {U : L} (h : U ≤ a) : layerCut a b U = ⊥ :=
  Subtype.ext (sup_eq_left.mpr (inf_le_right.trans h))

theorem layerCut_of_hi {U : L} (h : b ≤ U) : layerCut a b U = ⊤ :=
  Subtype.ext ((coe_layerCut' a b U).trans (inf_eq_left.mpr (h.trans le_sup_right)))

theorem layerCut_self (u : Set.Icc a b) : layerCut a b (u : L) = u := by
  apply Subtype.ext
  rw [coe_layerCut, inf_eq_right.mpr u.2.2, sup_eq_right.mpr u.2.1]

theorem len_layerCut (U : L) : len (layerCut a b U) = len (b ⊓ U) - len (a ⊓ U) := by
  rw [len_Icc, coe_layerCut, sub_eq_sub_iff_add_eq_add, add_comm, add_comm (len (b ⊓ U))]
  simpa only [← inf_assoc, inf_eq_left.mpr (show a ≤ b from Fact.out)] using len_val a (b ⊓ U)

theorem push_layerCut : Push 1 (layerCut a b) where
  nonneg := zero_le_one
  bot := layerCut_of_lo _ _ bot_le
  top := layerCut_of_hi _ _ le_top
  gap_le _ _ := by
    rw [gap_Icc, one_mul]
    exact (gap_sup_left_le ..).trans (gap_inf_left_le ..)

variable {a b}

theorem layerCut_inf (V : L) (u : Set.Icc a b) :
    layerCut a b (V ⊓ u) = layerCut a b V ⊓ u := by
  apply Subtype.ext
  rw [coe_layerCut, Set.Icc.coe_inf, coe_layerCut, sup_inf_assoc_of_le _ u.2.1, inf_assoc]

theorem layerCut_sup (V : L) (u : Set.Icc a b) :
    layerCut a b (V ⊔ u) = layerCut a b V ⊔ u := by
  apply Subtype.ext
  rw [coe_layerCut', Set.Icc.coe_sup, coe_layerCut', inf_sup_assoc_of_le _ u.2.2, sup_assoc]

theorem len_layerCut_inf (V : L) (u : Set.Icc a b) :
    len (layerCut a b V ⊓ u) = len (V ⊓ u) - len (V ⊓ a) := by
  rw [← layerCut_inf, len_layerCut, inf_eq_right.mpr (inf_le_right.trans u.2.2),
      inf_left_comm a V, inf_eq_left.mpr u.2.1]

theorem layerCut_layerCut {l h : L} [Fact (l ≤ h)] (hl : a ≤ l) (he : h ≤ b) (V : L) :
    layerCut l h (layerCut a b V : L) = layerCut l h V := by
  apply Subtype.ext
  rw [coe_layerCut, coe_layerCut', ← inf_assoc, inf_eq_left.mpr he,
      sup_comm a, ← inf_sup_assoc_of_le _ (hl.trans Fact.out), sup_comm _ a,
      ← sup_assoc, sup_eq_left.mpr hl, coe_layerCut]

variable (a b)

theorem cut_layerFlag (x : F L) (t : ℝ) : cut (layerFlag a b x) t = layerCut a b (cut x t) :=
  (push_layerCut a b).cut_pushF x t

theorem pair_layerFlag_indic (x : F L) (u : Set.Icc a b) :
    pair (layerFlag a b x) (indic u) = pair x (indic (u : L)) - pair x (indic a) := by
  rw [← integral_layer_pair, ← integral_layer_pair x, ← integral_layer_pair x (indic a),
      ← integral_sub (integrable_layer_pair ..) (integrable_layer_pair ..)]
  congr 1
  funext t
  have k (V : L) :
      pair (indic (layerCut a b V)) (indic u) =
      pair (indic V) (indic (u : L)) - pair (indic V) (indic a) := by
    simp only [indic, pair_ind]
    exact len_layerCut_inf V u
  simp only [layer]
  rw [cut_layerFlag]
  split
  · rw [← (push_layerCut a b).top]
    exact (congrArg₂ (· - ·) (k (cut x t)) (k ⊤)).trans (sub_sub_sub_comm ..)
  · simpa only [sub_zero] using k (cut x t)

theorem len_layerFlag (x : F L) :
    len (layerFlag a b x) = pair x (indic b) - pair x (indic a) := by
  calc
    _ = pair (layerFlag a b x) (ind ⊤) := by rw [ind_top, pair_anchor, one_mul]
    _ = _ := pair_layerFlag_indic a b x ⊤

end

section
variable {a b : L} [Fact (a ≤ b)] {l h : L} [Fact (l ≤ h)]

theorem push_layerCut_restrict (hl : a ≤ l) (he : h ≤ b) :
    Push 1 (fun u : Set.Icc a b => layerCut l h u) where
  nonneg := zero_le_one
  bot := layerCut_of_lo _ _ hl
  top := layerCut_of_hi _ _ he
  gap_le u v := by rw [gap_Icc u v]; exact (push_layerCut l h).gap_le _ _

theorem push_restrict_layerFlag (hl : a ≤ l) (he : h ≤ b) (x : F L) :
    pushF (fun u : Set.Icc a b => layerCut l h u) (layerFlag a b x) = layerFlag l h x := by
  refine cut_ext fun t => ?_
  rw [(push_layerCut_restrict hl he).cut_pushF, cut_layerFlag, cut_layerFlag]
  exact layerCut_layerCut hl he _

end

section
variable {a b : L} [Fact (a ≤ b)] (l h : Set.Icc a b)
variable [Fact (l ≤ h)]

/-- Flatten nested intervals. -/
def layerIso : RIso (Set.Icc l h) (Set.Icc (l : L) h) where
  toOrderIso := {
    toFun u := ⟨u.1.1, u.2⟩
    invFun u := ⟨⟨u.1, l.2.1.trans u.2.1, u.2.2.trans h.2.2⟩, u.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := Iff.rfl
  }
  len_eq _ := (sub_sub_sub_cancel_right ..).symm

theorem coe_layerIso (u) : (layerIso l h u : L) = u.val.val := rfl

theorem coe_layerIso_symm (u) : ((layerIso l h).symm u).val.val = u.val := rfl

theorem layerIso_layerCut (u : Set.Icc a b) :
    layerIso l h (layerCut l h u) = layerCut (l : L) h u := rfl

theorem push_layerIso_layerFlag (x : F (Set.Icc a b)) :
    pushF (layerIso l h) (layerFlag l h x) =
      pushF (fun u : Set.Icc a b => layerCut (l : L) h u) x := by
  refine cut_ext fun t => ?_
  rw [(layerIso l h).toPush.cut_pushF, cut_layerFlag,
      (push_layerCut_restrict l.2.1 h.2.2).cut_pushF]
  rfl

theorem layerFlag_layerFlag (x : F L) :
    pushF (layerIso l h) (layerFlag l h (layerFlag a b x)) = layerFlag (l : L) h x := by
  rw [push_layerIso_layerFlag, push_restrict_layerFlag l.2.1 h.2.2]

end

namespace RProd

variable {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, RankLat (M i)]

theorem len_eq (x : RProd M) :
    len x = ∑ i, len (x i) := by
  simpa only [one_mul] using WProd.len_eq x

theorem gap_eq (x y : RProd M) :
    gap x y = ∑ i, gap (x i) (y i) := by
  simpa only [one_mul] using WProd.gap_eq x y

theorem dist_eq (x y : RProd M) :
    dist x y = ∑ i, dist (x i) (y i) := by
  simpa only [one_mul] using WProd.dist_eq x y

theorem len_get (x : F (RProd M)) :
    len x = ∑ i, len (WProd.get x i) := by
  simpa only [one_mul] using WProd.len_get x

theorem gap_get (x y : F (RProd M)) :
    gap x y = ∑ i, gap (WProd.get x i) (WProd.get y i) := by
  simpa only [one_mul] using WProd.gap_get x y

theorem dist_sq_get (x y : F (RProd M)) :
    dist x y ^ 2 = ∑ i, dist (WProd.get x i) (WProd.get y i) ^ 2 := by
  simpa only [one_mul] using WProd.dist_sq_get x y

theorem size_sq_get (x : F (RProd M)) :
    size x ^ 2 = ∑ i, size (WProd.get x i) ^ 2 := by
  simpa only [one_mul] using WProd.size_sq_get x

theorem pair_get (x y : F (RProd M)) :
    pair x y = ∑ i, pair (WProd.get x i) (WProd.get y i) := by
  simpa only [one_mul] using WProd.pair_get x y

end RProd

namespace FChain

variable (c : FChain L)

theorem mass_nonneg (i) : 0 ≤ c.mass i :=
  sub_nonneg.mpr (len_mono (c.le i))

theorem Strict.mass_pos {c : FChain L} (h : c.Strict) (i) : 0 < c.mass i :=
  sub_pos.mpr (strictMono_len (h i))

theorem sum_mass : ∑ i, c.mass i = total L := by
  unfold mass; rw [c.telesc len, len_bot, sub_zero]; rfl

theorem total_layer (i) : total (c.Layer i) = c.mass i := rfl

theorem grade_apply (U : L) (i) :
    c.grade U i = layerCut (c.lo i) (c.hi i) U := rfl

theorem len_grade_apply (U : L) (i) :
    len (c.grade U i) = len (c.hi i ⊓ U) - len (c.lo i ⊓ U) :=
  len_layerCut ..

theorem len_grade (U : L) : len (c.grade U) = len U := by
  rw [RProd.len_eq]
  simp_rw [len_grade_apply]
  simpa using c.telesc (fun u => len (u ⊓ U))

theorem grade_grade : Grade 1 c.grade where
  nonneg := zero_le_one
  top := WProd.ext fun i => (push_layerCut (c.lo i) (c.hi i)).top
  mono _ _ h i := (push_layerCut (c.lo i) (c.hi i)).mono h
  len_eq U := (c.len_grade U).trans (one_mul _).symm

theorem push_grade : Push 1 c.grade := c.grade_grade.toPush

theorem grade_top : c.grade ⊤ = ⊤ := c.push_grade.top
theorem grade_bot : c.grade ⊥ = ⊥ := c.push_grade.bot

theorem total_gr : total c.Gr = total L := by
  rw [total, ← c.grade_top, len_grade]; rfl

theorem dist_grade_le (U V : L) : dist (c.grade U) (c.grade V) ≤ dist U V :=
  (c.push_grade.dist_le ..).trans_eq (one_mul _)

theorem cut_gradeF (x : F L) (t : ℝ) : cut (c.gradeF x) t = c.grade (cut x t) :=
  c.push_grade.cut_pushF ..

theorem get_gradeF (x : F L) (i) :
    WProd.get (c.gradeF x) i = layerFlag (c.lo i) (c.hi i) x := by
  refine cut_ext fun t => ?_
  rw [WProd.cut_get, cut_gradeF, cut_layerFlag]
  rfl

theorem len_gradeF (x : F L) : len (c.gradeF x) = len x :=
  (c.grade_grade.len_pushF x).trans (one_mul _)

theorem size_gradeF (x : F L) : size (c.gradeF x) = size x :=
  (sq_eq_sq₀ (size_nonneg _) (size_nonneg _)).mp
    ((c.grade_grade.size_pushF_sq x).trans (one_mul _))

theorem le_pair_gradeF (x y : F L) : pair x y ≤ pair (c.gradeF x) (c.gradeF y) :=
  (one_mul _).symm.trans_le (c.grade_grade.le_pair_pushF x y)

theorem dist_gradeF_le (x y : F L) : dist (c.gradeF x) (c.gradeF y) ≤ dist x y :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    ((c.push_grade.dist_pushF_sq_le x y).trans_eq (one_mul _))

theorem d1_gradeF_le (x y : F L) : d1 (c.gradeF x) (c.gradeF y) ≤ d1 x y :=
  (c.push_grade.d1_pushF_le x y).trans_eq (one_mul _)

theorem continuous_gradeF : Continuous c.gradeF := c.push_grade.continuous_pushF

theorem gradeF_zero : c.gradeF 0 = 0 := c.push_grade.pushF_zero

theorem gradeF_anchor (s : ℝ) : c.gradeF (anchor s) = anchor s :=
  c.push_grade.pushF_anchor _

theorem gradeF_shift (x : F L) (s : ℝ) : c.gradeF (shift x s) = shift (c.gradeF x) s :=
  c.push_grade.pushF_shift _ _

theorem gradeF_dil (x : F L) (s : ℝ) : c.gradeF (dil s x) = dil s (c.gradeF x) :=
  c.push_grade.pushF_dil _ _

theorem gradeF_indic (U : L) : c.gradeF (indic U) = indic (c.grade U) :=
  c.push_grade.pushF_indic U

/-- Pairing a graded component with an indicator is a difference of pairings. -/
theorem pair_get_gradeF_indic (x : F L) (i) (u : c.Layer i) :
    pair (WProd.get (c.gradeF x) i) (indic u) =
      pair x (indic (u : L)) - pair x (indic (c.lo i)) := by
  rw [get_gradeF, pair_layerFlag_indic]

theorem len_get_gradeF (x : F L) (i) :
    len (WProd.get (c.gradeF x) i) =
      pair x (indic (c.hi i)) - pair x (indic (c.lo i)) := by
  rw [get_gradeF, len_layerFlag]

theorem simple_gradeF {x : F L} (h : Simple x) : Simple (c.gradeF x) :=
  h.pushF c.push_grade

namespace Refine

variable {c} {d e : FChain L} (r : Refine c d)

/-- Cut restriction within a child layer. -/
def child (i) (u : c.Layer (r.parent i)) : d.Layer i :=
  layerCut (d.lo i) (d.hi i) (u : L)

theorem push_child (i) : Push 1 (r.child i) :=
  push_layerCut_restrict (r.lo_le i) (r.le_hi i)

theorem tr_apply (U : c.Gr) (i) : r.tr U i = r.child i (U (r.parent i)) := rfl

theorem sum_mass (j) : ∑ i with r.parent i = j, d.mass i = c.mass j := r.telesc j len

theorem sum_len_tr (U : c.Gr) (j) :
    ∑ i with r.parent i = j, len (r.tr U i) = len (U j) := by
  refine Eq.trans (Finset.sum_congr rfl ?_) ((r.telesc j (fun V => len (V ⊓ U j))).trans ?_)
  · intro i hi
    obtain rfl := (Finset.mem_filter.mp hi).2
    exact len_layerCut ..
  · rw [inf_eq_right.mpr (U j).2.2, inf_eq_left.mpr (U j).2.1]
    rfl

theorem len_tr (U : c.Gr) : len (r.tr U) = len U := by
  rw [RProd.len_eq, RProd.len_eq U, ← Finset.sum_fiberwise _ r.parent]
  exact Finset.sum_congr rfl fun j _ => r.sum_len_tr U j

theorem grade_tr : Grade 1 r.tr where
  nonneg := zero_le_one
  top := WProd.ext fun i => (r.push_child i).top
  mono _ _ h i := (r.push_child i).mono (h _)
  len_eq U := (r.len_tr U).trans (one_mul _).symm

theorem push_tr : Push 1 r.tr := r.grade_tr.toPush

theorem tr_grade (U : L) : r.tr (c.grade U) = d.grade U :=
  WProd.ext fun i => layerCut_layerCut (r.lo_le i) (r.le_hi i) U

theorem tr_refl (U : c.Gr) : (refl c).tr U = U :=
  WProd.ext fun i => layerCut_self _ _ (U i)

theorem tr_trans (s : Refine d e) (U : c.Gr) : (r.trans s).tr U = s.tr (r.tr U) :=
  WProd.ext fun i =>
    (layerCut_layerCut (s.lo_le i) (s.le_hi i) (U (r.parent (s.parent i)))).symm

theorem cut_trF (x : F c.Gr) (t : ℝ) : cut (r.trF x) t = r.tr (cut x t) :=
  r.push_tr.cut_pushF ..

theorem get_trF (x : F c.Gr) (i) :
    WProd.get (r.trF x) i = pushF (r.child i) (WProd.get x (r.parent i)) := by
  refine cut_ext fun t => ?_
  rw [WProd.cut_get, cut_trF, (r.push_child i).cut_pushF, WProd.cut_get]
  rfl

theorem trF_gradeF (x : F L) : r.trF (c.gradeF x) = d.gradeF x :=
  cut_ext fun t => by rw [cut_trF, cut_gradeF, cut_gradeF, tr_grade]

theorem trF_refl (x : F c.Gr) : (refl c).trF x = x :=
  cut_ext fun t => by rw [cut_trF, tr_refl]

theorem trF_trans (s : Refine d e) (x : F c.Gr) :
    (r.trans s).trF x = s.trF (r.trF x) :=
  cut_ext fun t => by rw [cut_trF, cut_trF, cut_trF, tr_trans]

theorem trF_center (s : c.ι → ℝ) : r.trF (c.center s) = d.center (s ∘ r.parent) := by
  refine WProd.get_ext fun i => ?_
  rw [get_trF]
  simp only [center, WProd.central, WProd.get_join, (r.push_child i).pushF_anchor,
             Function.comp_apply]

theorem sum_len_get_trF (x : F c.Gr) (j) :
    ∑ i with r.parent i = j, len (WProd.get (r.trF x) i) = len (WProd.get x j) := by
  simp_rw [len_eq_cut]
  rw [← integral_finsetSum _ (fun i _ => integrable_tail (WProd.get (r.trF x) i))]
  congr 1
  funext t
  simp only [tailLen, WProd.cut_get, cut_trF, Finset.sum_sub_distrib]
  rw [sum_len_tr]
  split
  · exact congrArg (_ - ·) (r.sum_mass j)
  · rw [Finset.sum_const_zero]

end Refine
end FChain
end OAI.NumberTheory.BSD.RADCOM
