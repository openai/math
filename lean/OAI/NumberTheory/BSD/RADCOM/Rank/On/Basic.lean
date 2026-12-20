module
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Defs
public import OAI.NumberTheory.BSD.RADCOM.Rank.FMeet
import OAI.NumberTheory.HeckeWeil.AR.Gap

/-!
# Basic interval valuations

Unbundled version of `OAI.NumberTheory.HeckeWeil.AR.Val`. For domains not equipped with a
preferred valuation on the entire lattice.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Set OrderDual

variable {α β ι : Type*} [Lattice α] [Lattice β]
  {r : α → ℝ} {a b x y z w : α} {c d : β}

theorem inf_mem_Icc (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : x ⊓ y ∈ Icc a b :=
  ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩

theorem sup_mem_Icc (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : x ⊔ y ∈ Icc a b :=
  ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩

theorem dual_mem_Icc (hx : x ∈ Icc a b) : toDual x ∈ Icc (toDual b) (toDual a) :=
  ⟨hx.2,hx.1⟩

theorem fmeet_mem_Icc {s : Finset ι} {f : ι → α}
    (hx : x ∈ Icc a b) (hf : ∀ i ∈ s, f i ∈ Icc a b) :
    fmeet x s f ∈ Icc a b :=
  fmeet_mem (fun _ _ => inf_mem_Icc) hx hf

theorem fjoin_mem_Icc {s : Finset ι} {f : ι → α}
    (hx : x ∈ Icc a b) (hf : ∀ i ∈ s, f i ∈ Icc a b) :
    fjoin x s f ∈ Icc a b :=
  fjoin_mem (fun _ _ => sup_mem_Icc) hx hf

theorem rankGap_of_le (r : α → ℝ) (h : x ≤ y) : rankGap r x y = 0 := by
  rw [rankGap, inf_eq_left.mpr h, sub_self]

theorem rankGap_of_ge (r : α → ℝ) (h : y ≤ x) : rankGap r x y = r x - r y := by
  rw [rankGap, inf_eq_right.mpr h]

theorem rankDist_of_le (r : α → ℝ) (h : x ≤ y) : rankDist r x y = r y - r x := by
  rw [rankDist, inf_eq_left.mpr h, sup_eq_right.mpr h]

section
variable (r x y)

@[simp] theorem rankGap_self : rankGap r x x = 0 := rankGap_of_le _ le_rfl

theorem rankGap_sub_rev : rankGap r x y - rankGap r y x = r x - r y := by
  rw [rankGap, rankGap, inf_comm, sub_sub_sub_cancel_right]

@[simp] theorem rankDist_self : rankDist r x x = 0 :=
  (rankDist_of_le _ le_rfl).trans (sub_self _)

theorem rankDist_comm : rankDist r x y = rankDist r y x := by
  rw [rankDist, rankDist, inf_comm, sup_comm]

theorem rankDist_dual :
    rankDist (fun z => -r (ofDual z)) (toDual x) (toDual y) = rankDist r x y :=
  neg_sub_neg ..

end

namespace IsValOn

theorem ofVal (v : OAI.NumberTheory.HeckeWeil.AR.Val α) (hab : a ≤ b) : IsValOn a b v :=
  ⟨hab, v.mono.monotoneOn _, fun _ _ => v.add _ _⟩

theorem ofLen {L : Type*} [OAI.NumberTheory.HeckeWeil.AR.ValLat L] {a b : L} (h : a ≤ b) :
    IsValOn a b OAI.NumberTheory.HeckeWeil.AR.len :=
  ofVal (OAI.NumberTheory.HeckeWeil.AR.lenVal L) h

variable (h : IsValOn a b r)
include h

theorem left : a ∈ Icc a b := left_mem_Icc.mpr h.le
theorem right : b ∈ Icc a b := right_mem_Icc.mpr h.le
theorem nonneg : 0 ≤ r b - r a := sub_nonneg.mpr (h.mono h.left h.right h.le)

def toVal : OAI.NumberTheory.HeckeWeil.AR.Val (Icc a b) :=
  ⟨fun x => r x, fun x y => h.mono x.2 y.2, fun x y => h.val x.2 y.2⟩

theorem interval (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) : IsValOn x y r :=
  ⟨hxy, h.mono.mono (Icc_subset_Icc hx hy), fun hx' hy' =>
    h.val (Icc_subset_Icc hx hy hx') (Icc_subset_Icc hx hy hy')⟩

theorem below (hx : x ∈ Icc a b) : IsValOn a x r :=
  h.interval le_rfl hx.1 hx.2

theorem above (hx : x ∈ Icc a b) : IsValOn x b r :=
  h.interval hx.1 hx.2 le_rfl

theorem dual : IsValOn (toDual b) (toDual a) (fun x => -r (ofDual x)) where
  le := h.le
  mono _ hx _ hy hxy := neg_le_neg (h.mono (dual_mem_Icc hy) (dual_mem_Icc hx) hxy)
  val hx hy := by
    rw [← neg_add, ← neg_add, add_comm]
    exact congrArg Neg.neg (h.val (dual_mem_Icc hx) (dual_mem_Icc hy))

section
variable (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
include hx hy

theorem gap_eq_sup : rankGap r x y = r (x ⊔ y) - r y :=
  h.toVal.gap_eq_sup ⟨_,hx⟩ ⟨_,hy⟩

theorem gap_nonneg : 0 ≤ rankGap r x y :=
  h.toVal.gap_nonneg ⟨_,hx⟩ ⟨_,hy⟩

theorem sub_le_gap : r x - r y ≤ rankGap r x y :=
  h.toVal.sub_le_gap ⟨_,hx⟩ ⟨_,hy⟩

theorem gap_dual :
    rankGap (fun z => -r (ofDual z)) (toDual x) (toDual y) = rankGap r y x := by
  rw [rankGap, neg_sub_neg, h.gap_eq_sup hy hx, sup_comm y x]; rfl

theorem gap_triangle (hz : z ∈ Icc a b) :
    rankGap r x z ≤ rankGap r x y + rankGap r y z :=
  h.toVal.gap_triangle ⟨_,hx⟩ ⟨_,hy⟩ ⟨_,hz⟩

theorem gap_mono (hz : z ∈ Icc a b) (hw : w ∈ Icc a b)
    (hxz : x ≤ z) (hwy : w ≤ y) : rankGap r x y ≤ rankGap r z w :=
  h.toVal.gap_mono (show (⟨_,hx⟩ : Icc a b) ≤ ⟨_,hz⟩ from hxz)
    (show (⟨_,hw⟩ : Icc a b) ≤ ⟨_,hy⟩ from hwy)

theorem gap_inf_le (hz : z ∈ Icc a b) (hw : w ∈ Icc a b) :
    rankGap r (x ⊓ y) (z ⊓ w) ≤ rankGap r x z + rankGap r y w :=
  h.toVal.gap_inf_le ⟨_,hx⟩ ⟨_,hy⟩ ⟨_,hz⟩ ⟨_,hw⟩

theorem gap_sup_le (hz : z ∈ Icc a b) (hw : w ∈ Icc a b) :
    rankGap r (x ⊔ y) (z ⊔ w) ≤ rankGap r x z + rankGap r y w :=
  h.toVal.gap_sup_le ⟨_,hx⟩ ⟨_,hy⟩ ⟨_,hz⟩ ⟨_,hw⟩

theorem gap_inf_right (hz : z ∈ Icc a b) :
    rankGap r x (y ⊓ z) ≤ rankGap r x y + rankGap r x z := by
  simpa only [inf_idem] using h.gap_inf_le hx hx hy hz

theorem gap_sup_left (hz : z ∈ Icc a b) :
    rankGap r (x ⊔ y) z ≤ rankGap r x z + rankGap r y z := by
  simpa only [sup_idem] using h.gap_sup_le hx hy hz hz

theorem dist_eq_gap : rankDist r x y = rankGap r x y + rankGap r y x :=
  (h.toVal.d1_eq_sub ⟨_,hx⟩ ⟨_,hy⟩).symm

theorem gap_le_dist : rankGap r x y ≤ rankDist r x y := by
  rw [h.dist_eq_gap hx hy]
  exact le_add_of_nonneg_right (h.gap_nonneg hy hx)

theorem dist_nonneg : 0 ≤ rankDist r x y :=
  (h.gap_nonneg hx hy).trans (h.gap_le_dist hx hy)

theorem abs_sub_le_dist : |r x - r y| ≤ rankDist r x y := by
  rw [h.dist_eq_gap hx hy]
  exact h.toVal.abs_sub_le_d1 ⟨_,hx⟩ ⟨_,hy⟩

theorem dist_triangle (hz : z ∈ Icc a b) :
    rankDist r x z ≤ rankDist r x y + rankDist r y z := by
  rw [h.dist_eq_gap hx hz, h.dist_eq_gap hx hy, h.dist_eq_gap hy hz]
  exact h.toVal.d1_triangle ⟨_,hx⟩ ⟨_,hy⟩ ⟨_,hz⟩

theorem dist_inf_le (hz : z ∈ Icc a b) (hw : w ∈ Icc a b) :
    rankDist r (x ⊓ y) (z ⊓ w) ≤ rankDist r x z + rankDist r y w := by
  rw [h.dist_eq_gap (inf_mem_Icc hx hy) (inf_mem_Icc hz hw),
    h.dist_eq_gap hx hz, h.dist_eq_gap hy hw]
  exact h.toVal.d1_inf_le ⟨_,hx⟩ ⟨_,hy⟩ ⟨_,hz⟩ ⟨_,hw⟩

theorem dist_sup_le (hz : z ∈ Icc a b) (hw : w ∈ Icc a b) :
    rankDist r (x ⊔ y) (z ⊔ w) ≤ rankDist r x z + rankDist r y w := by
  rw [h.dist_eq_gap (sup_mem_Icc hx hy) (sup_mem_Icc hz hw),
    h.dist_eq_gap hx hz, h.dist_eq_gap hy hw]
  exact h.toVal.d1_sup_le ⟨_,hx⟩ ⟨_,hy⟩ ⟨_,hz⟩ ⟨_,hw⟩

variable {s : Finset ι} {f : ι → α}

theorem gap_fmeet_right (hf : ∀ i ∈ s, f i ∈ Icc a b) :
    rankGap r x (fmeet y s f) ≤ rankGap r x y + ∑ i ∈ s, rankGap r x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [fmeet_insert, Finset.sum_insert hi, add_left_comm]
    rw [Finset.forall_mem_insert] at hf
    exact (h.gap_inf_right hx hf.1 (fmeet_mem_Icc hy hf.2)).trans
      (add_le_add le_rfl (ih hf.2))

theorem gap_fjoin_left (hf : ∀ i ∈ s, f i ∈ Icc a b) :
    rankGap r (fjoin x s f) y ≤ rankGap r x y + ∑ i ∈ s, rankGap r (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [fjoin_insert, Finset.sum_insert hi, add_left_comm]
    rw [Finset.forall_mem_insert] at hf
    exact (h.gap_sup_left hf.1 (fjoin_mem_Icc hx hf.2) hy).trans
      (add_le_add le_rfl (ih hf.2))

end
end IsValOn

namespace IsStrictOn

theorem ofLen {L : Type*} [OAI.NumberTheory.HeckeWeil.AR.ValLat L] [OAI.NumberTheory.HeckeWeil.AR.Strict L] {a b : L} (h : a ≤ b) :
    IsStrictOn a b OAI.NumberTheory.HeckeWeil.AR.len :=
  ⟨.ofLen h, OAI.NumberTheory.HeckeWeil.AR.strictMono_len.strictMonoOn _⟩

variable (h : IsStrictOn a b r)
include h

theorem interval (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) : IsStrictOn x y r :=
  ⟨h.toIsValOn.interval hx hxy hy, h.strict.mono (Icc_subset_Icc hx hy)⟩

theorem below (hx : x ∈ Icc a b) : IsStrictOn a x r :=
  h.interval le_rfl hx.1 hx.2

theorem above (hx : x ∈ Icc a b) : IsStrictOn x b r :=
  h.interval hx.1 hx.2 le_rfl

theorem dual : IsStrictOn (toDual b) (toDual a) (fun x => -r (ofDual x)) :=
  ⟨h.toIsValOn.dual,
    fun _ hx _ hy hxy => neg_lt_neg (h.strict (dual_mem_Icc hy) (dual_mem_Icc hx) hxy)⟩

variable (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
include hx hy

theorem eq_of_le (hxy : x ≤ y) (h' : r y ≤ r x) : x = y :=
  hxy.eq_or_lt.resolve_right fun hl => (h.strict hx hy hl).not_ge h'

theorem le_of_gap (h' : rankGap r x y ≤ 0) : x ≤ y :=
  (h.eq_of_le (inf_mem_Icc hx hy) hx inf_le_left
    (sub_nonpos.mp h')).ge.trans inf_le_right

theorem gap_eq_zero : rankGap r x y = 0 ↔ x ≤ y :=
  ⟨fun he => h.le_of_gap hx hy he.le, rankGap_of_le _⟩

theorem eq_of_dist (h' : rankDist r x y ≤ 0) : x = y :=
  le_antisymm (h.le_of_gap hx hy ((h.gap_le_dist hx hy).trans h'))
    (h.le_of_gap hy hx ((h.gap_le_dist hy hx).trans ((rankDist_comm ..).le.trans h')))

theorem dist_eq_zero : rankDist r x y = 0 ↔ x = y :=
  ⟨fun he => h.eq_of_dist hx hy he.le, by rintro rfl; exact rankDist_self ..⟩

end IsStrictOn

end OAI.NumberTheory.BSD.RADCOM
