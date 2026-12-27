module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Window
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic

/-!
# Seams with time bounded above
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace Seam

def Capped (p : Seam) : Prop :=
  ∃ t : ℝ, ∀ z, p z ≠ 0 → z.t ≤ t

variable {p q : Seam}

namespace Capped

lemma of_edge (h : edge p) : p.Capped := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t,fun z hz => (le_abs_self _).trans (ht z hz)⟩

lemma of_support (h : p.Capped) (h' : ∀ z, p z = 0 → q z = 0) : q.Capped :=
  ⟨_,fun z hz => h.choose_spec z (mt (h' z) hz)⟩

lemma mono (h : p.Capped) (hq : 0 ≤ q) (hl : q ≤ p) : q.Capped :=
  h.of_support (fun z hz => le_antisymm ((hl z).trans_eq hz) (hq z))

lemma zero : (0 : Seam).Capped :=
  ⟨0,fun _ hz => (hz rfl).elim⟩

lemma neg (h : p.Capped) : (-p).Capped :=
  h.of_support (fun z hz => show -(p z) = 0 by simp [hz])

lemma add (h : p.Capped) (k : q.Capped) : (p+q).Capped := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨s,hs⟩ := k
  refine ⟨max t s, fun z hz => ?_⟩
  change p z + q z ≠ 0 at hz
  by_cases h : p z = 0
  · exact (hs z (by simpa [h] using hz)).trans (le_max_right ..)
  · exact (ht z h).trans (le_max_left ..)

lemma sub (h : p.Capped) (k : q.Capped) : (p-q).Capped := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma smul (h : p.Capped) (x : ℝ) : (x • p).Capped :=
  h.of_support (fun z hz => show x * p z = 0 by simp [hz])

end Capped
end Seam

variable {ι κ : Type} {u : ι → ℝ} {v : κ → ℝ}

namespace Ctrl

def Capped (p : Ctrl u Seam) : Prop :=
  ∃ t, Lin u t ∧ ∀ i z, p i z ≠ 0 → z.t ≤ t i

namespace Capped

variable {p q : Ctrl u Seam}

lemma eval (h : p.Capped) (i : ι) : (p i).Capped := by
  obtain ⟨_,_,ht⟩ := h
  exact ⟨_,ht i⟩

lemma of_edge (h : edge p) : p.Capped := by
  obtain ⟨t,hl,ht⟩ := h
  exact ⟨t,hl,fun i z hz => (le_abs_self _).trans (ht i z hz)⟩

lemma of_support (h : p.Capped) (h' : ∀ i z, p i z = 0 → q i z = 0) : q.Capped := by
  obtain ⟨t,hl,ht⟩ := h
  exact ⟨t,hl,fun i z hz => ht i z (mt (h' i z) hz)⟩

lemma mono (h : p.Capped) (hq : 0 ≤ q) (hl : q ≤ p) : q.Capped :=
  h.of_support (fun i z hz => le_antisymm ((hl i z).trans_eq hz) (hq i z))

lemma zero : (0 : Ctrl u Seam).Capped :=
  ⟨_,Lin.const u 0,fun _ _ hz => (hz rfl).elim⟩

lemma neg (h : p.Capped) : (-p).Capped :=
  h.of_support (fun i z hz => show -(p i z) = 0 by simp [hz])

lemma add (h : p.Capped) (k : q.Capped) : (p+q).Capped := by
  obtain ⟨t,hl,ht⟩ := h
  obtain ⟨s,hl',hs⟩ := k
  refine ⟨_,hl.max hl', fun i z hz => ?_⟩
  change p i z + q i z ≠ 0 at hz
  by_cases h : p i z = 0
  · exact (hs i z (by simpa [h] using hz)).trans (le_max_right ..)
  · exact (ht i z h).trans (le_max_left ..)

lemma sub (h : p.Capped) (k : q.Capped) : (p-q).Capped := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma reindex (h : p.Capped) (r : κ → ι) (hr : Lin v (u ∘ r)) :
    (reindex r hr p).Capped := by
  obtain ⟨t,hl,ht⟩ := h
  exact ⟨_, (hl.comp r).mono hr, fun i => ht (r i)⟩

end Capped
end Ctrl

lemma Seam.Capped.const {p : Seam} (h : p.Capped) (u : ι → ℝ) :
    (Ctrl.const u p).Capped := by
  obtain ⟨t,ht⟩ := h
  exact ⟨_,Lin.const u t,fun _ => ht⟩

namespace Seam

private def posWin (p : Seam) : Seam :=
  p.win (trStep 0 1) (P1.decay_trStep ..).1

private lemma posWin_ctrl {p : ι → Seam} (hp : Controlled u p) :
    Controlled u (fun i => posWin (p i)) := by
  obtain ⟨⟨F,hF⟩,_,ha,h⟩ := hp
  refine ⟨⟨F, fun i => atLevel_win (hF i) _ _⟩, _,ha,
    fun i => hasDecay_win (h.decay i) _ _,fun k => ?_⟩
  exact expLin_norm_of_le ((ExpLin.const u _).mul (h.norm k))
    (fun i => decayNorm_win (h.decay i) _ _ k)

private lemma nonneg_posWin {p : Seam} (hp : 0 ≤ p) : 0 ≤ posWin p :=
  fun z => mul_nonneg (trStep.nonneg ..) (hp z)
private lemma posWin_le {p : Seam} (hp : 0 ≤ p) : posWin p ≤ p :=
  fun z => mul_le_of_le_one_left (hp z) (trStep.le_one ..)

private lemma supp_pre (p : Seam) {z} (h : (p-posWin p) z ≠ 0) : z.t ≤ 1 := by
  by_contra! hl
  apply h
  change p z - trStep 0 1 z.t * p z = 0
  rw [trStep.one zero_lt_one hl.le,one_mul,sub_self]

private lemma supp_rev (p : Seam) {z} (h : rev (posWin p) z ≠ 0) : z.t ≤ 0 := by
  by_contra! hl
  apply h
  rw [rev_eq,toProfile_transpose,Profile.transpose_apply,posWin,win_apply,
    TimeType.inv_t,trStep.zero (neg_nonpos.mpr hl.le),zero_mul,mul_zero]


lemma split_time (p : Cut Seam) :
    ∃ q r : Cut Seam, p.val = q.val + rev r.val ∧
      (∀ z, q.val z ≠ 0 → z.t ≤ 1) ∧ (∀ z, r.val z ≠ 0 → z.t ≤ 0) :=
  ⟨⟨_,sub_nonneg.mpr (posWin_le p.2)⟩, ⟨_,map_nonneg rev (nonneg_posWin p.2)⟩,
    by simp,fun _ => supp_pre _,fun _ => supp_rev _⟩

lemma split_capped (p : Cut Seam) :
    ∃ q r : Cut Seam, p.val = q.val + rev r.val ∧ q.val.Capped ∧ r.val.Capped := by
  obtain ⟨q,r,e,h,k⟩ := split_time p
  exact ⟨q,r,e,⟨_,h⟩,⟨_,k⟩⟩

end Seam

open Seam in
lemma Ctrl.split_time (p : Cut (Ctrl u Seam)) :
    ∃ q r : Cut (Ctrl u Seam), p.val = q.val + rev r.val ∧
      (∀ i z, q.val i z ≠ 0 → z.t ≤ 1) ∧ (∀ i z, r.val i z ≠ 0 → z.t ≤ 0) := by
  let s : Ctrl u Seam := ⟨_,posWin_ctrl p.val.controlled⟩
  have hp : 0 ≤ s := fun i => nonneg_posWin (p.2 i)
  have hl : s ≤ p.val := fun i => posWin_le (p.2 i)
  exact ⟨⟨_, sub_nonneg.mpr hl⟩, ⟨_, map_nonneg rev hp⟩, by simp,
    fun _ _ => supp_pre _,fun _ _ => supp_rev _⟩

lemma Ctrl.split_capped (p : Cut (Ctrl u Seam)) :
    ∃ q r : Cut (Ctrl u Seam), p.val = q.val + rev r.val ∧ q.val.Capped ∧ r.val.Capped := by
  obtain ⟨q,r,e,h,k⟩ := Ctrl.split_time p
  exact ⟨q,r,e,⟨_,Lin.const u 1,h⟩,⟨_,Lin.const u 0,k⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
