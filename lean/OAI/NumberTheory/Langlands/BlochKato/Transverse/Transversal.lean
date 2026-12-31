module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Stamp
public import OAI.NumberTheory.Langlands.BlochKato.Patch

/-!
# Transversal loss

Modulo a principal cut, changes away from it have a precise finite stamp,
given by charges against the bidegree of the cut. A one-cut difference for
a rank-zero module.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Fam

variable {D : DivSys} {F : Fam D} [F.Sound] [AxisAPI]
variable {M N : F.Model} {d : D}

lemma transversal_meet (le : M ≤ N) (hne : Near d M N) {p : D.pr}
    (disj : d ⊓ (p : D) = 0) (x y) :
    F.cut p (N.sect x y) ⊓ M.sect x y = F.cut p (M.sect x y) := by
  have hp := disj.symm.trans_le inf_le_right
  have e : twist (-p.val) N ⊓ M = twist (-p.val) M := by
    apply (twist p.val).injective
    rw [OrderIso.map_inf, twist_neg', twist_neg', inf_comm, hne.twist_inf le disj]
  have down : twist (-p.val) N ≤ N := twist_le_iff.mpr (by rw [neg_neg]; exact twist_ge hp N)
  have off : LeOff (p : D) M (twist (-p.val) N) :=
    ⟨1, zero_le_one, by rw [one_smul, twist_neg']; exact le⟩
  rw [F.ax.cut_sect, F.ax.cut_sect,
    ← F.ax.sect_meet disj ((LeOff.of_le down).trans hne.2) off, e]

variable [RRAPI] {x y : F.Generic}

lemma stamp_reduction (hm : M.FiniteChi) (hn : N.FiniteChi) (hc : F.Cell x y)
    (le : M ≤ N) (hne : Near d M N) {p : D.pr}
    (disj : d ⊓ (p : D) = 0) :
    Stamp (N.sect x y) (F.cut p (N.sect x y) ⊔ M.sect x y) 0 0
      (polar (N.chargesOn x y - M.chargesOn x y) (D.deg p)) :=
  (stamp_change hm hn le hc).one_cut _
    (F.cut_le (disj.symm.trans_le inf_le_right) _) (transversal_meet le hne disj x y)

lemma stamp_reduction_scalar (hm : M.FiniteChi) (hl : (twist (-d) M).FiniteChi)
    (hc : F.Cell x y) {p : D.pr} (disj : d ⊓ (p : D) = 0) :
    Stamp (M.sect x y) (F.cut p (M.sect x y) ⊔ (twist (-d) M).sect x y) 0 0
      (polar ((rk y - rk x) • D.deg d) (D.deg p)) := by
  have hd := disj.symm.trans_le inf_le_left
  have h : twist (-d) M ≤ M := twist_le_iff.mpr (by rw [neg_neg]; exact twist_ge hd M)
  have hn : Near d M (twist (-d) M) := by simpa using Near.step hd (-1) M
  have k := stamp_reduction hl hm hc h hn.symm disj
  rw [F.rr.chargesOn_twist M hc, map_neg, smul_neg, ← sub_eq_add_neg, sub_sub_cancel] at k
  exact k

end OAI.NumberTheory.Langlands.BlochKato.Transverse
