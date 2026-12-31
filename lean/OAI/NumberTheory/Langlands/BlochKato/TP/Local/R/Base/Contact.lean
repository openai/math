module

import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

public import OAI.NumberTheory.Langlands.BlochKato.TP.RBase

/-!
# Geometry of a finite contact
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}


lemma tree (he : Fray e) :
    LoomTree (shortRoad K) {a.x,a.y} ({a.cut e} : Set (Paint K)) :=
  LoomTree.edge a.ne he.nn he.compact (Seam.compact_flip he.compact)

private lemma pt_nn (p : ℕ) [Fact p.Prime] (ht : 0 ≤ t) :
    0 ≤ Pole.pin K ((⊤ : Spot p).tick t) :=
  (Pole.pin_nonneg ..).mpr (map_nonneg _ ht)

lemma spindle (he : Fray e) (ht : 0 ≤ t) :
    Spindle (shortRoad K) {a.x,a.y} {a.x,a.y} (B.cuts a e t) :=
  (tree a he).mark_at (by simp) (pt_nn p ht)

lemma tick_reg (he : Fray e) (n i) :
    (B.F n).RadReg (B.tick i) {a.cut e} :=
  ((B.F n).radReg_iff _).mpr fun _ ht => (tree a he).monic_mark (B.loom n) i (pt_nn p ht)

lemma reg (he : Fray e) (n) (ht : 0 ≤ t) : (B.F n).Reg (B.cuts a e t) :=
  (B.loom n).reg (B.spindle a he ht).forest

lemma pos (n) : (B.F n).Pos := (B.loom n).pos

lemma polish (he : Fray e) (n d) (ht : 0 ≤ t) : (B.slot a e n t d).Polished :=
  (B.polished n).slot (by simp [cuts]) (B.reg a he n ht) d

lemma stone (he : Fray e) (n d) (ht : 0 ≤ t) : B.E.Stone (B.H a e n t d) :=
  Point.Stone.of_bijective ((B.polish a he n d ht).stone 0)
    (B.E.equivar_linearMap _) ((B.pos n).slot _ _).bij

lemma finite (he : Fray e) (n d) (ht : 0 ≤ t) : B.E.length (B.H a e n t d) ≠ ⊤ := by
  rw [B.E.length_equiv (LinearEquiv.ofBijective _ ((B.pos n).slot _ _).bij)]
  exact (B.polish a he n d ht).finite _

abbrev Hot (d : Paint K) : Prop := B.S.bed.Hot ({a.x,a.y}ᶜ) d

lemma warm (he : Fray e) (n) (ht : 0 ≤ t) (hd : B.Hot a d) :
    (B.slot a e n t d).AtMost 0 := by
  obtain ⟨l,h,r,s,k⟩ := B.spindle a he ht
  rw [slot,←r]
  exact (B.boost n).upper h ∅ (by simpa [k]) (by simpa [k] using hd)

lemma hot_sub_tick (hd : B.Hot a d) (u : ℝ) : B.Hot a (d - B.tick a.x u) := by
  apply hd.of_le
  · simp [tick, timer, Spot.stepper_apply, tack_eq]
  · intro i hi
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hi
    simp [tick, timer, Spot.stepper_apply, tack_eq, Bed.w_sub, Ne.symm hi.1]

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
