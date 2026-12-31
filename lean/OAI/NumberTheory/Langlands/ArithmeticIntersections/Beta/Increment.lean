module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Belt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Quotients
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.Shape

/-!
# Increments and belt ranks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
open Arith Mixed

variable {p : Nat.Primes} {R : Arith} {s : Spindle R} {A} (hs : s.Valid A Set.univ 1)
  {a : Params p} {b : Blade p}

namespace Blade

def target (b : Blade p) (s : Spindle R) : Target b.F (b.Q s) :=
  (s.target b.width p b.r).push (b.Q s) (b.proj s)

lemma level_def (k u) : b.level s k u = (b.target s).level k (b.color k) u := rfl

lemma level_zero_span {k} (hk : a.Allowed k) : b.level s k 0 ≤ b.span s a :=
  Finset.le_sup (f := fun k ↦ b.level s k 0) (Finset.mem_insert.mpr hk)

lemma full_arrow : (b.full s).arrow = aid (b.Q s).gen :=
  (b.Q s).map_aid

lemma full_level (k u) : (b.full s).level k u = b.level s k u := by
  rw [Belt.level, full_arrow]; simp [full]

lemma full_fits (hb : b.Fits a) : (b.full s).Fits a where
  blade := hb
  monic := by simp [full, Mor.monic_iff_ker]
  saturated := by
    change IsBundle (aid (b.Q s).obj).range.quot
    rw [Mor.range_aid, ← Bundle.sat_top]
    exact (b.Q s).rational_top.isSat.2
  cover := by
    rw [full_arrow]
    change _ ≤ (aid (b.Q s).gen).range
    exact le_trans le_top (Mor.range_aid _).ge

variable (hb : b.Fits a)
include hs hb

lemma exit : s.Exit b.width b.r (b.Q s) (b.proj s) :=
  hs.exit_drop trivial hb.fits

lemma q_pos : 0 < (b.Q s).rank :=
  hs.exit_pos (exit hs hb) trivial hb.fits

lemma slot_rational : (s.X b.width).Rational (b.slot s) :=
  hs.step_rational hb.fits.width_pos.le trivial hb.fits.step

lemma level_rational (k u) : (b.Q s).Rational (b.level s k u) :=
  (hs.step_rational hb.fits.width_pos.le trivial (hb.fits.step_level _ _ _)).push _ _

lemma drop_ker : (b.drop s).ker = b.slot s :=
  (slot_rational hs hb).ker_dropGen

lemma ker_rank : R.rank (b.drop s).ker.obj = b.r.A.mass := by
  have W := (hs.holds hb.fits.width_pos.le).active (F := b.F) trivial
  have ha := mul_pos hb.fits.base_pos hb.fits.area_pos
  rw [drop_ker hs hb, slot, W.slot_rank, one_mul,
    min_eq_right ((lt_add_of_pos_right _ ha).trans hb.fits.slack).le]

lemma target_mass : (b.target s).mass = b.mass := by
  change b.r.mean - R.rank (b.drop s).ker.obj = _
  rw [Request.mean, ker_rank hs hb, mass]
  ring

lemma target_good : (b.target s).Good :=
  (hs.target_good trivial hb.fits).push (fun _ _ _ _ ↦
    hs.kernel_level (exit hs hb) trivial hb.fits.width_pos.le ..)

lemma level_anti (k) : AntitoneOn (b.level s k) (Set.Icc 0 1) :=
  (target_good hs hb).anti ..

lemma level_rank (k) {u} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    R.rank (b.level s k u).obj = (b.r.a - b.r.b * u) * b.r.area := by
  let x := b.r.level p k (b.color k) u
  have W := (hs.holds hb.fits.width_pos.le).active (F := b.F) trivial
  have h := (len R.G).sb_push_add (b.drop s) (s.slot b.width b.F x)
  have hker : (b.drop s).ker ≤ s.slot b.width b.F x :=
    hs.kernel_level (exit hs hb) trivial hb.fits.width_pos.le k _ _
  rw [inf_eq_right.mpr hker] at h
  change R.rank (b.level s k u).obj + R.rank (b.drop s).ker.obj = R.rank _ at h
  rw [ker_rank hs hb, W.slot_rank, one_mul,
      min_eq_right (hb.fits.level_mass_lt _ _ hu.1).le, hb.fits.level_mass _ _ hu.2] at h
  exact add_right_cancel (h.trans (add_comm _ _))

lemma increment_rank (k) :
    R.rank (b.level s k 0).obj = b.r.a * b.r.area := by
  rw [level_rank hs hb k (Set.left_mem_Icc.mpr zero_le_one), mul_zero, sub_zero]

lemma span_rational : (b.Q s).Rational (b.span s a) := by
  unfold span
  generalize insert a.j a.K = S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact Bundle.rational_bot _
  | insert _ _ _ ih =>
    rw [Finset.sup_insert]
    exact (level_rational hs hb _ _).sup ih

lemma span_rank_le :
    R.rank (b.span s a).obj ≤ (a.m + 1 : ℝ) * (b.r.a * b.r.area) := by
  have h (S : Finset ℤ) :
      R.rank (S.sup (fun k ↦ b.level s k 0)).obj ≤ (S.card : ℝ) * (b.r.a * b.r.area) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact ((len R.G).sb_bot _).le
    | insert _ _ h ih =>
      rw [Finset.sup_insert, Finset.card_insert_of_notMem h, Nat.cast_add, Nat.cast_one, add_mul,
        one_mul, add_comm]
      exact ((len R.G).sb_sup_le ..).trans (add_le_add (increment_rank hs hb _).le ih)
  have he : a.j ∉ a.K := fun hm ↦ lt_irrefl _ (a.jump _ hm)
  simpa only [span, Params.m, Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one] using h (insert a.j a.K)

/-- A small allowable belt. -/
lemma span_belt :
    ∃ L : Belt p s, L.b = b ∧ L.Fits a ∧
      L.X.rank ≤ (a.m + 1 : ℝ) * (b.r.a * b.r.area) := by
  have h := span_rational hs hb
  let U := (b.Q s).sat (b.span s a)
  let L : Belt p s := ⟨b, h.subbundle, U.incl⟩
  refine ⟨L, rfl, ⟨hb, U.incl_monic, ?_, ?_⟩, span_rank_le hs hb⟩
  · change IsBundle U.incl.range.quot
    rw [Sb.range_incl]; exact h.isSat.2
  · change b.span s a ≤ (h.subbundle.map _ U.incl).range
    unfold U
    rw [h.subbundle_map, Sb.range_incl]

end Blade

namespace Belt.Fits

variable {L : Belt p s} (h : L.Fits a)
include h

lemma arrow_monic : L.arrow.Monic :=
  (Bundle.monic_map_iff ..).mpr h.monic

include hs

lemma le_range {k} (hk : a.Allowed k) {u} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    L.b.level s k u ≤ L.arrow.range :=
  le_trans (Blade.level_anti hs h.blade k (Set.left_mem_Icc.mpr zero_le_one) hu hu.1)
    ((Blade.level_zero_span hk).trans h.cover)

lemma level_rank {k} (hk : a.Allowed k) {u} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    R.rank (L.level k u).obj = (L.b.r.a - L.b.r.b * u) * L.b.r.area := by
  rw [← Blade.level_rank hs h.blade k hu]
  change (len R.G).sb (L.arrow.pull _) = (len R.G).sb _
  rw [Length.sb_pull, inf_eq_left.mpr (h.le_range hs hk hu), h.arrow_monic.ker, Length.sb_bot, add_zero]

lemma level_anti (k) : AntitoneOn (L.level k) (Set.Icc 0 1) :=
  fun _ hx _ hy hxy ↦ L.arrow.pull_mono (Blade.level_anti hs h.blade k hx hy hxy)

lemma pos : 0 < L.X.rank := by
  let S := L.level a.j 0
  have hs' : 0 < R.rank S.obj := by
    rw [h.level_rank hs (.inl rfl) (Set.left_mem_Icc.mpr zero_le_one), mul_zero, sub_zero]
    exact mul_pos h.blade.fits.base_pos h.blade.fits.area_pos
  exact hs'.trans_le (((len R.G).sb_mono le_top).trans_eq ((len R.G).sb_top _))

end Belt.Fits
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
