module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap
public import OAI.NumberTheory.Langlands.Subrank
public import OAI.NumberTheory.Langlands.ELength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Locality
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.Length.EGap

/-!
# Evaluation subrank

The evaluated length is a (nonstrict) length on local objects. Thus yields a
`Subrank` on the lattice of subobjects. Use extended length as a bookkeeping
device (top on nonlocals); this allows sharing the proofs about categorical length.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open scoped Ac ENNReal

variable {R : Arith} {v : Place R} (e : v.Eval)
variable {X Y : R.C}

private theorem zero_length : e.len 0 = 0 := by
  simpa using e.len_exact v.isLocal_zero (isoshort (IsoA.refl 0))

open Classical in
/-- Extended length, value infinite on non-local objects. -/
def eLength : Length R.C ℝ≥0∞ where
  toFun X := if v.IsLocal X then ENNReal.ofReal (e.len X) else ⊤
  zero := by rw [ite_eq_left v.isLocal_zero, zero_length, ENNReal.ofReal_zero]
  nonneg _ := bot_le
  add := by
    intro X Y Z i p h
    by_cases hy : v.IsLocal Y
    · rw [ite_eq_left hy, ite_eq_left (hy.of_monic h.monic), ite_eq_left (hy.of_epic h.epic),
        e.len_exact hy h, ENNReal.ofReal_add (e.len_nonneg _) (e.len_nonneg _)]
    · rw [ite_eq_right hy]
      by_cases hx : v.IsLocal X
      · rw [ite_eq_right fun hz => hy (hx.of_exact hz h.exact), add_top]
      · rw [ite_eq_right hx, top_add]

theorem eLength_local (hx : v.IsLocal X) : e.eLength X = ENNReal.ofReal (e.len X) :=
  ite_eq_left hx

theorem eLength_ne_top (hx : v.IsLocal X) : e.eLength X ≠ ⊤ := by
  rw [e.eLength_local hx]
  exact ENNReal.ofReal_ne_top

theorem eLength_toReal (X : R.C) : (e.eLength X).toReal = e.len X := by
  by_cases hx : v.IsLocal X
  · rw [e.eLength_local hx, ENNReal.toReal_ofReal (e.len_nonneg _)]
  · rw [show e.eLength X = ⊤ from ite_eq_right hx, e.len_off hx, ENNReal.toReal_top]

theorem sb_ne_top (hx : v.IsLocal X) (u : Sb X) : e.eLength.sb u ≠ ⊤ :=
  e.eLength_ne_top (hx.of_monic u.incl_monic)

theorem sb_toReal (u : Sb X) : (e.eLength.sb u).toReal = e.len u.obj := e.eLength_toReal _

/-- Subobject length at an evaluation. -/
def subrank (hx : v.IsLocal X) : Subrank (Sb X) where
  toFun u := e.len u.obj
  mono u t h := by
    simpa only [e.sb_toReal] using ENNReal.toReal_mono (e.sb_ne_top hx _) (e.eLength.sb_mono h)
  mod u t := by
    simpa only [ENNReal.toReal_add (e.sb_ne_top hx _) (e.sb_ne_top hx _), e.sb_toReal]
      using congrArg ENNReal.toReal (e.eLength.modular u t)

theorem subrank_apply (hx : v.IsLocal X) (u : Sb X) :
    e.subrank hx u = e.len u.obj := rfl

theorem subrank_gap (hx : v.IsLocal X) (u t : Sb X) :
    (e.subrank hx).gap u t = e.gap u t := rfl

theorem subrank_dist (hx : v.IsLocal X) (u t : Sb X) :
    (e.subrank hx).dist u t = e.dx u t := rfl

@[simp] theorem subrank_top (hx : v.IsLocal X) : e.subrank hx ⊤ = e.len X := by
  rw [subrank_apply, ← sb_toReal, e.eLength.sb_top, eLength_toReal]

@[simp] theorem subrank_bot (hx : v.IsLocal X) : e.subrank hx ⊥ = 0 := by
  rw [subrank_apply, ← sb_toReal, e.eLength.sb_bot, ENNReal.toReal_zero]

theorem eGap_ne_top (hx : v.IsLocal X) (u t : Sb X) : e.eLength.eGap u t ≠ ⊤ :=
  ne_top_of_le_ne_top (e.sb_ne_top hx u) <|
    (le_add_of_nonneg_right bot_le).trans_eq (e.eLength.eGap_add_sb u t)

theorem eGap_toReal (hx : v.IsLocal X) (u t : Sb X) :
    (e.eLength.eGap u t).toReal = e.gap u t := by
  rw [gap, eq_sub_iff_add_eq, ← sb_toReal, ← sb_toReal,
    ← ENNReal.toReal_add (e.eGap_ne_top hx _ _) (e.sb_ne_top hx _), Length.eGap_add_sb]

theorem gap_gc (hx : v.IsLocal X) (hy : v.IsLocal Y) (f : Mor X Y) (u : Sb X) (t : Sb Y) :
    e.gap (f.push u) t = e.gap u (f.pull t) := by
  rw [← eGap_toReal e hy, ← eGap_toReal e hx, Length.eGap_gc]

theorem gap_of_le {u t : Sb X} (h : u ≤ t) : e.gap u t = 0 := by
  rw [gap, inf_eq_left.mpr h, sub_self]

theorem dx_comm (u t : Sb X) : e.dx u t = e.dx t u := add_comm _ _

variable (hx : v.IsLocal X)
include hx

theorem gap_eq (u t : Sb X) :
    e.gap u t = e.len (u ⊔ t).obj - e.len t.obj :=
  (e.subrank hx).gap_eq u t

theorem gap_nonneg (u t : Sb X) : 0 ≤ e.gap u t := (e.subrank hx).gap_nonneg u t

theorem gap_triangle (u t s : Sb X) : e.gap u s ≤ e.gap u t + e.gap t s :=
  (e.subrank hx).gap_triangle ..

theorem gap_mono {u t u' t' : Sb X} (hu : u ≤ u') (ht : t' ≤ t) : e.gap u t ≤ e.gap u' t' :=
  (e.subrank hx).gap_mono hu ht

theorem gap_le_dx (u t : Sb X) : e.gap u t ≤ e.dx u t := (e.subrank hx).gap_le_dist ..

theorem dx_nonneg (u t : Sb X) : 0 ≤ e.dx u t := (e.subrank hx).dist_nonneg ..

theorem dx_triangle (u t s : Sb X) : e.dx u s ≤ e.dx u t + e.dx t s :=
  (e.subrank hx).dist_triangle ..

theorem gap_length (u t : Sb X) : e.gap u t = e.len (t.proj.push u).obj := by
  rw [← eGap_toReal e hx, Length.eGap_eq_sb, e.sb_toReal]

variable (hy : v.IsLocal Y)
include hy

theorem gap_push (f : Mor X Y) (u t : Sb X) :
    e.gap (f.push u) (f.push t) ≤ e.gap u t := by
  rw [e.gap_gc hx hy]
  exact e.gap_mono hx le_rfl (Mor.push_le_iff.mp le_rfl)

theorem gap_pull (f : Mor X Y) (u t : Sb Y) :
    e.gap (f.pull u) (f.pull t) ≤ e.gap u t := by
  rw [← e.gap_gc hx hy]
  exact e.gap_mono hy (Mor.push_le_iff.mpr le_rfl) le_rfl

theorem dx_push (f : Mor X Y) (u t : Sb X) :
    e.dx (f.push u) (f.push t) ≤ e.dx u t :=
  add_le_add (e.gap_push hx hy f u t) (e.gap_push hx hy f t u)

theorem dx_pull (f : Mor X Y) (u t : Sb Y) :
    e.dx (f.pull u) (f.pull t) ≤ e.dx u t :=
  add_le_add (e.gap_pull hx hy f u t) (e.gap_pull hx hy f t u)

theorem subrank_exchange (f : Mor X Y) (u : Sb X) (t : Sb Y) :
    e.subrank hy (f.push u ⊔ t) + e.subrank hx (u ⊓ f.pull t) =
      e.subrank hx u + e.subrank hy t := by
  have h := e.gap_gc hx hy f u t
  rw [e.gap_eq hy, gap] at h
  exact (sub_eq_sub_iff_add_eq_add).mp h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
