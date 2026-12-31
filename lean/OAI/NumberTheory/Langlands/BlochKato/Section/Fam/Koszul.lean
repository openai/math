module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.TurnBeta

/-!
# Disjoint layers imply Koszul meets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open scoped ENNReal

namespace Fam

variable {D : DivSys} (F : Fam D) [F.Sound] (i : Bool) {d e t : D} {x y z : F}

/-- Above a disjoint layer the rank of z is preserved after cutting. -/
theorem layer (h : d ⊓ e = 0) (hz : z ≤ F.scalar t) :
    F.beta i (F.turn (-e) z) (F.scalar (t + d)) =
      F.beta i z (F.scalar (t + d)) := by
  have hde : d ⊔ e = d + e := by simpa only [h,zero_add] using inf_add_sup d e
  have hz' : F.turn (-e) z ≤ F.scalar (t + e) := by
    simpa only [turn_scalar, sub_neg_eq_add] using F.turn_mono' (le_refl (-e)) hz
  rw [← Gap.trim_inf _ hz', ← scalar_sup, ← add_sup, hde, ← add_assoc,
      ← sub_neg_eq_add (t+d) e, ← turn_scalar, beta_turn]

private theorem layer_tail (h : d ⊓ e = 0) (hz : z ≤ F.scalar t) (he : z ≤ F.turn e y) :
    F.beta i z y = F.beta i (z ⊓ F.scalar (t + d)) y := by
  let T := F.scalar (t + d)
  have ge : F.beta i z T ≤ F.beta i (z ⊓ y) T := by
    have e0 : -e ≤ 0 := neg_nonpos.mpr (h.symm.trans_le inf_le_right)
    have b : F.turn (-e) z ≤ F.bd (z ⊓ y) := by
      rw [bd_inf]
      exact le_inf ((F.turn_mono' e0 le_rfl).trans_eq (F.turn_zero _)) (F.le_turn_iff.mp he)
    unfold T
    rw [← F.layer i h hz]
    exact ((F.beta i).mono_left b).trans_eq (F.beta_bd_left ..)
  rw [Gap.split' _ (show z ⊓ y ≤ z from inf_le_left)] at ge
  have fin : F.beta i (z ⊓ y) T ≠ ⊤ := (F.beta_finite i
    ((F.small_scalar t).mono (inf_le_left.trans hz)) (F.large_scalar _)).ne
  have eq : F.beta i z (z ⊓ y ⊔ T) = 0 :=
    nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_right fin).mp (by simpa using ge))
  rw [← Gap.inf, ← Gap.diag_eq _ inf_le_left T, Gap.sup_diag, eq, zero_add,
    Gap.inf_diag, inf_comm z y, Gap.trim_inf _ inf_le_left]

/-- Disjointness is additive on the left. -/
theorem disj_add {a b c : D} (ha : a ⊓ c = 0) (hb : b ⊓ c = 0) : (a+b) ⊓ c = 0 := by
  have a0 := ha.symm.trans_le inf_le_left
  have b0 := hb.symm.trans_le inf_le_left
  have c0 := ha.symm.trans_le inf_le_right
  refine le_antisymm ?_ (le_inf (add_nonneg a0 b0) c0)
  have h : (a+b) ⊓ c ≤ a := by
    refine (inf_le_inf le_rfl (le_add_of_nonneg_left a0)).trans ?_
    rw [← add_inf, hb, add_zero]
  exact (le_inf h inf_le_right).trans_eq ha

/-- A disjoint double intersection adds no length above a large family.
Use scalar layers T inside a fixed scalar top. Cutting by e acts fully on any
piece modulo a disjoint layer: it shrinks and preserves its finite rank there.
So the excess length would persist in all deeper such layers, but the layer
tail lengths telescope by d. -/
private theorem disj_small (h : d ⊓ e = 0) (hy : F.Large y)
    (hz : z ≤ F.scalar t) (hd : z ≤ F.turn d y) (he : z ≤ F.turn e y) :
    F.beta i z y = 0 := by
  let c := ⨅ r : {r : D // r ⊓ e = 0}, F.beta i (F.scalar (t + r.val)) y
  have lb {r : D} (hr : r ⊓ e = 0) : c ≤ F.beta i (F.scalar (t+r)) y :=
    iInf_le_of_le ⟨r,hr⟩ le_rfl
  have fin := ((lb h).trans_lt (F.beta_finite i (F.small_scalar _) hy)).ne
  suffices c + F.beta i z y ≤ c from
    nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left fin).mp (by simpa))
  apply le_iInf
  rintro ⟨r,hr⟩
  have ge : y ≤ F.turn d y := by
    refine (F.le_bd y).trans ?_
    rw [← turn_zero]
    exact F.turn_mono' (h.symm.trans_le inf_le_left) le_rfl
  let T := F.scalar (t+r)
  change _ ≤ F.beta i T y
  rw [F.layer_tail i hr hz he, (F.beta i).split T ge]
  refine add_le_add ?_ ((F.beta i).mono_left (le_inf inf_le_right (inf_le_left.trans hd)))
  rw [← F.beta_turn i (-d), turn_neg, beta_bd_right]
  unfold T
  rw [turn_scalar, sub_neg_eq_add, add_assoc]
  exact lb (disj_add hr h)

theorem disj_le (h : d ⊓ e = 0) (hy : F.Large y)
    (hd : z ≤ F.turn d y) (he : z ≤ F.turn e y) :
    z ≤ F.bd y := by
  rw [← F.exhaust_inf z]
  refine iSup_le fun p => F.le_bd_iff.mpr ⟨?_, fun i => ?_⟩
  · rw [F.gen_large hy]; exact le_top
  exact disj_small F i h hy inf_le_right (inf_le_left.trans hd) (inf_le_left.trans he)

theorem turn_koszul (hy : F.Large y) (d e : D) :
    F.turn (d ⊓ e) y = F.turn d y ⊓ F.turn e y := by
  refine le_antisymm (le_inf (F.turn_mono' inf_le_left le_rfl)
    (F.turn_mono' inf_le_right le_rfl)) ?_
  rw [F.le_turn_iff, turn_inf, ← turn_add, ← turn_add]
  exact F.disj_le (by rw [← add_inf, neg_add_cancel]) hy inf_le_left inf_le_right

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
