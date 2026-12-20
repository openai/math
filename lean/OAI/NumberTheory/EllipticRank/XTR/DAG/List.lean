module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Bill

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

/-- A flag-like list of sectors. Not required tight (see `clean`). -/
structure Ready (n : ℤˢ) (x : ℤˢ → V.Sector) : Prop where
  leg : Legal x
  anti : Antitone x
  below {i} : i ≤ 0 → x i = v.north
  above {i} : n < i → x i = v.south

def clean (x : ℤˢ → V.Sector) := ∀ i, v.Tight (x i)

def nil (i : ℤˢ) := if i ≤ 0 then v.north else v.south
@[legal] theorem legal_nil : Legal v.nil := by unfold nil; legal

theorem ready_nil : v.Ready 0 v.nil where
  leg := by legal
  anti i j h := by
    unfold nil; split
    · next e => rw [ite_eq_left (h.trans e)]
    · split; exact v.ord; exact le_rfl
  below e := ite_eq_left e
  above e := ite_eq_right (not_le.mpr e)

theorem clean_nil : v.clean v.nil := by
  intro i; unfold nil; split; exact v.tight_north; exact v.tight_south

variable {v} {N m n : ℤˢ} {x y : ℤˢ → V.Sector}

namespace Ready
variable (h : v.Ready n x)
include h

theorem mono (le : n ≤ m) : v.Ready m x :=
  ⟨h.leg,h.anti,h.below,fun k => h.above (le.trans_lt k)⟩

theorem lower (i) : v.south ≤ x i :=
  (h.above (lt_of_lt_of_le (show n < n+1 by linarith) (le_max_left _ i))).symm.trans_le
    (h.anti (le_max_right ..))

theorem upper (i) : x i ≤ v.north :=
  (h.anti (min_le_right 0 i)).trans_eq (h.below (min_le_left ..))

theorem clean_of (cap : FitsZ G N) (size : n ≤ N)
    (l : v.bill cap x n ≤ₐ[H.res G.v] 0) : v.clean x := by
  intro i
  rcases le_or_gt i 0 with lo|lo
  · rw [h.below lo]; exact v.tight_north
  rcases lt_or_ge n i with hi|hi
  · rw [h.above hi]; exact v.tight_south
  obtain ⟨j,j0,rfl⟩ : ∃ j, 0 ≤ j ∧ i = j+1 := by
    standardize with lo; exact ⟨i-1,by omega⟩
  have lt : j < N := by linarith
  have e := v.bill_mono cap h.leg hi
  rw [v.bill_step cap h.leg j0 lt] at e
  exact v.tight_iff.mpr ⟨h.lower _,h.upper _, by
    trop only [e,l,v.bill_nonneg cap h.leg j]⟩

end Ready

theorem clean.bill (cx : v.clean x) (cap : FitsZ G N) (lx : Legal x) (n) :
    v.bill cap x n ≤ₐ[H.res G.v] 0 := by
  have := (cap.mono v.fine).seg
  have := cap.seg
  have e := Scale.sum_nonpos_thru v.fine
    (fun j : ZSeg 0 N =>
      if 0 < ZSeg.val j ∧ ZSeg.val j ≤ n then v.toll (x (ZSeg.val j)) else 0) (by legal) (by
        intro j; split
        · rtrop only [v.fine,v.toll_tight (cx (ZSeg.val j))]
        · rtrop)
  change (v.bill cap x n).val ≤ₐ[G.v] _ at e
  rtrop only [v.fine,e]

end OAI.NumberTheory.RankCircuits.XTR.Vertical
