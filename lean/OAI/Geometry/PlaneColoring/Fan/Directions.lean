module

public import Mathlib.Data.BitVec

public import OAI.Geometry.PlaneColoring.Fan.Bits

/-! # Bit-level direction calculations -/

open OAI.Tactic

@[expose] public section
namespace OAI.Geometry.PlaneColoring.Fan
open FiniteModel

variable {l : Lot} {d : D}

@[simp] lemma dir_j (k j : J) : (dir k j).j = j := by revert k j; decide +kernel
@[simp] lemma dir_k (k j : J) : (dir k j).k = k := by revert k j; decide +kernel
@[simp] lemma D.dir_k_j (d : D) : dir d.k d.j = d := by revert d; decide +kernel

lemma dir_ok {k j} : (dir k j).ok l ↔ k < 6 ∧ j < h l := by
  have e : dir k j < 48 ↔ k < 6 := by revert k j; decide +kernel
  rw [D.ok, dir_j, e]

lemma zero_ok (hpos : 1 ≤ h l) : (0 : D).ok l := ⟨by decide,hpos⟩

namespace D

lemma toNat_parts (d : D) : d.toNat = 8*d.k.toNat + d.j.toNat := by revert d; decide +kernel

@[simp] lemma zero_k : (0 : D).k = 0 := rfl
@[simp] lemma zero_j : (0 : D).j = 0 := rfl

lemma ok.hpos (hd : d.ok l) : 1 ≤ h l := by
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) hd.2

lemma ok.k (hd : d.ok l) : d.k < 6 :=
  (dir_ok.mp (show (dir d.k d.j).ok l by rw [dir_k_j]; exact hd)).1

-- Finite checks after generalizing the only lot field used.
local macro "dircheck" : tactic =>
  `(tactic| (
    revert d
    delta ok D.next prev
    generalize h l = n
    revert n; decide +kernel
  ))

lemma ok.opp (hd : d.ok l) : d.opp.ok l := by dircheck

lemma ok.flip (hd : d.ok l) (t : Bool) : (d.flip t).ok l := by
  cases t
  · exact hd
  · exact hd.opp

lemma ok.opp_opp (hd : d.ok l) : d.opp.opp = d := by dircheck

lemma ok.rot (hd : d.ok l) : d.rot.ok l := by dircheck

lemma ok.rotBack_rot (hd : d.ok l) : d.rot.rotBack = d := by dircheck

lemma ok.rotBack (hd : d.ok l) : d.rotBack.ok l := by dircheck

lemma ok.rot_rotBack (hd : d.ok l) : d.rotBack.rot = d := by dircheck

lemma ok.next (hd : d.ok l) : (d.next l).ok l := by dircheck

lemma ok.prev_next (hd : d.ok l) : ((d.next l).prev l) = d := by dircheck

lemma ok.prev (hd : d.ok l) : (d.prev l).ok l := by dircheck

lemma ok.next_prev (hd : d.ok l) : ((d.prev l).next l) = d := by dircheck

lemma ok.next_same (hd : d.ok l) (h' : d.j + 1 < h l) :
    (d.next l).k = d.k ∧ (d.next l).j.toNat = d.j.toNat+1 := by dircheck

lemma ok.next_other (hd : d.ok l) (h' : ¬ d.j + 1 < h l) :
    (d.next l).j = 0 ∧ d.j.toNat+1 = (h l).toNat ∧
    ((d.next l).k.toNat = d.k.toNat+1 ∨ (d.next l).k = 0 ∧ d.k.toNat = 5) := by
  dircheck

lemma ok.next_opp (hd : d.ok l) : d.opp.next l = (d.next l).opp := by dircheck

lemma ok.k_opp (hd : d.ok l) :
    if d < 24 then d.opp.k.toNat = d.k.toNat + 3 else d.k.toNat = d.opp.k.toNat + 3 := by
  dircheck

@[simp] lemma even_dir (d : D) : d.even.dir = d := by revert d; decide +kernel
@[simp] lemma even_gap (d : D) : d.even.gap = false := by revert d; decide +kernel
@[simp] lemma gap_dir (d : D) : d.gap.dir = d := by revert d; decide +kernel
@[simp] lemma gap_gap (d : D) : d.gap.gap = true := by revert d; decide +kernel

@[simp] lemma even_opp (d : D) : d.even.opp = d.opp.even := by revert d; decide +kernel
@[simp] lemma gap_opp (d : D) : d.gap.opp = d.opp.gap := by revert d; decide +kernel

lemma ok.even (hd : d.ok l) : d.even.ok l := by rwa [Bin.ok, even_dir]
lemma ok.gap (hd : d.ok l) : d.gap.ok l := by rwa [Bin.ok, gap_dir]

end D

namespace Bin

variable {a b : Bin}

lemma of_not_gap (hb : b.gap = false) : b = b.dir.even := by revert b; decide +kernel
lemma of_gap (hb : b.gap = true) : b = b.dir.gap := by revert b; decide +kernel

@[simp] lemma opp_dir (b : Bin) : b.opp.dir = b.dir.opp := by revert b; decide +kernel
@[simp] lemma opp_gap (b : Bin) : b.opp.gap = b.gap := by revert b; decide +kernel

lemma toNat_parts (b : Bin) :
    b.toNat = 2*b.dir.toNat + if b.gap then 1 else 0 := by revert b; decide +kernel

lemma lt_iff_half (b : Bin) : b < 48 ↔ b.dir < 24 := by revert b; decide +kernel

lemma ok.dir (hb : b.ok l) : b.dir.ok l := hb

lemma ok.opp (hb : b.ok l) : b.opp.ok l := by
  rw [Bin.ok, opp_dir]; exact hb.dir.opp

lemma ok.bound (hb : b.ok l) : b < 96 :=
  (by decide +kernel : ∀ b : Bin, b.dir < 48 → b < 96) b hb.dir.1

lemma ok.opp_opp (hb : b.ok l) : b.opp.opp = b :=
  (by decide +kernel : ∀ b : Bin, b < 96 → b.opp.opp = b) b hb.bound

lemma inner_iff : a.inner b ↔
    if a < 48 then a < b ∧ b < a.opp else a < b ∨ b < a.opp := by
  unfold inner opp; split <;> rfl

lemma ok.cases (ha : a.ok l) (b : Bin) :
    a.inner b ∨ b = a ∨ a.opp.inner b ∨ b = a.opp := by
  have h : a.opp < 48 ↔ ¬ a < 48 :=
    (by decide +kernel : ∀ a : Bin, a < 96 → (a.opp < 48 ↔ ¬ a < 48)) a ha.bound
  rw [inner_iff, inner_iff, ha.opp_opp]
  simp only [BitVec.lt_def, ← BitVec.toNat_inj] at *
  split <;> split <;> omega

end Bin
end OAI.Geometry.PlaneColoring.Fan
