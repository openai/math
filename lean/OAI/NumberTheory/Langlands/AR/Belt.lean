module

public import OAI.NumberTheory.Langlands.AR.Maps
import Mathlib.Tactic.Linarith

/-! # Saturated inclusions past a sharp isogeny -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.AR
open scoped Ac

variable {I : Type} {n : I → ℝ} (R : AR n)
variable {X Y Z X' Y' : R.C}

/-- A saturated inclusion. -/
structure Snug (f : Mor X Y) : Prop where
  strict : R.Strict f
  monic : (R.gen.map f).Monic

variable {f f' : Mor X Y} {g : Mor Y Z}

lemma strict_iff_of_monic (h : (R.gen.map f).Monic) :
    R.Strict f ↔ R.d Y (R.gen.map f).range = R.deg X := by
  rw [Strict, h.ker, R.d_bot, add_zero, R.coe_deg]

variable {R}

lemma Snug.congr (hf : R.Snug f) (e : R.gen.map f = R.gen.map f') : R.Snug f' :=
  ⟨by unfold Strict; rw [← e]; exact hf.strict, by rw [← e]; exact hf.monic⟩

lemma Snug.range (hf : R.Snug f) : R.d Y (R.gen.map f).range = R.deg X :=
  (R.strict_iff_of_monic hf.monic).mp hf.strict

lemma Snug.d (hf : R.Snug f) (U) : R.d Y ((R.gen.map f).push U) = R.d X U := by
  rw [hf.strict.push (U:=U) (by rw [hf.monic.ker]; exact bot_le), hf.monic.ker, R.d_bot,
    zero_add]

lemma Snug.seq (hf : R.Snug f) (hg : R.Snug g) : R.Snug (f ≫ₐ g) := by
  have h : (R.gen.map (f ≫ₐ g)).Monic := by rw [AF.map_seq]; exact hf.monic.seq hg.monic
  refine ⟨(R.strict_iff_of_monic h).mpr ?_,h⟩
  rw [AF.map_seq,Mor.range_seq,hg.d,hf.range]

lemma Snug.of_seq (h : R.Snug (f ≫ₐ g)) (hg : R.Snug g) : R.Snug f := by
  have m := h.monic
  rw [AF.map_seq] at m
  refine ⟨(R.strict_iff_of_monic m.of_seq).mpr ?_,m.of_seq⟩
  rw [← hg.d, ← Mor.range_seq, ← AF.map_seq, h.range]

lemma Snug.win (hf : R.Snug f) (v : I) (a b : ℝ) :
    ((R.winAt v a b).map f).Monic := hf.strict.monic hf.monic ..

variable (R)

lemma snug_of_iso (h : (R.gen.map f).IsIso) (d : R.deg X = R.deg Y) : R.Snug f :=
  ⟨(R.strict_iff_of_monic h.monic).mpr (by rw [h.epic.range,d,R.coe_deg]),h.monic⟩

variable (s : Finset I) (b : ℝ)

def tally (f : Mor X Y) : ℝ := ∑ v ∈ s, n v * R.loss v f ⊤ ⊥ 0 b

/-- Isogeny with degree difference accounted for by window kernels in a belt. -/
structure Belted (f : Mor X Y) : Prop where
  iso : (R.gen.map f).IsIso
  eq : R.deg X + R.tally s b f = R.deg Y

lemma loss_iso (h : (R.gen.map f).IsIso) (v) :
    R.loss v f ⊤ ⊥ 0 b = rk (((R.winAt v 0 b).map f).ker) := by
  rw [loss_eq_inf, sp_top, sp_bot, Mor.pull_bot, Mor.pull_bot, h.monic.ker]
  simp

lemma tally_le (h : (R.gen.map f).IsIso) :
    R.deg X + R.tally s b f ≤ R.deg Y := by
  have t := R.angle_map f ⊤ ⊥ s (fun _ => 0) (fun _ => b)
  rw [d_bot, add_zero, sup_bot_eq, Mor.push_top, h.epic.range, top_inf_eq, Mor.pull_bot,
    h.monic.ker,d_bot,add_zero,← R.coe_deg,← R.coe_deg,← EReal.coe_add,
    EReal.coe_le_coe_iff] at t
  exact t

variable {R} {s} {b} {g' : Mor X' Y'} {u : Mor X X'} {v : Mor Y Y'}

/-- Compare loss on a quotient across a square. -/
private lemma compare
    (hf : (R.gen.map f).IsIso) (hg : (R.gen.map g').IsIso)
    (e : R.gen.map (u ≫ₐ g') = R.gen.map (f ≫ₐ v))
    (hv : (R.gen.map v).Monic)
    (i : I) (hm : ((R.winAt i 0 b).map v).Monic) :
    R.loss i g' ⊤ ⊥ 0 b - R.loss i f ⊤ ⊥ 0 b ≤
      R.loss i g' ⊤ (R.gen.map v).range 0 b := by
  let W := R.winAt i 0 b
  let S := R.sp i (R.gen.map v).range 0 b
  have p : rk S = rk (⊤ : Sb (W Y)) := by
    have k : rk (R.gen.map v).range = rk (⊤ : Sb (R.gen Y)) :=
      ((len _).rk_monic hv).trans ((len _).sb_top _).symm
    rw [← R.sp_top i Y, R.rk_sp,R.rk_sp,k]
  have z : rk (W.map f).range ≤ rk ((W.map g').range ⊓ S) := by
    have hi : (W.map v).push (W.map f).range ≤ (W.map g').range ⊓ S := by
      refine le_inf ?_ ((Mor.push_le_range ..).trans (R.range_le_sp ..))
      rw [← Mor.range_seq, ← AF.map_seq, ← R.winAt_map_congr i e, AF.map_seq]
      exact Mor.range_seq_le ..
    exact le_trans (le_of_eq ((len _).sb_push_monic hm _).symm) (rk_mono hi)
  simp only [loss_eq_sup,Mor.push_top,hg.epic.range,hf.epic.range, top_sup_eq, sp_top,
    sp_bot, sup_bot_eq]
  linarith [rk_sup_add_rk_inf (W.map g').range S]

lemma mono_of_pair {D : Ac} [Abel D] {A B C : D} {s : Mor A B} {t : Mor B C}
    (h : s.Epic) (m : (s ≫ₐ t).Monic) : t.Monic := by
  intro x y e
  obtain ⟨x,rfl⟩ := h x
  obtain ⟨y,rfl⟩ := h y
  simp only [m (show (s ≫ₐ t) x = (s ≫ₐ t) y by simpa using e)]

/-- Transport a saturated inclusion along a pair of sharp isogenies. -/
lemma Belted.transport (hf : R.Belted s b f) (hg : R.Belted s b g')
    (e : R.gen.map (u ≫ₐ g') = R.gen.map (f ≫ₐ v))
    (hu : R.Snug u)
    (mono : ∀ i ∈ s, ((R.winAt i 0 b).map v).Monic) :
    R.Snug v := by
  rw [AF.map_seq,AF.map_seq] at e
  have m := hu.monic.seq hg.iso.monic
  rw [e] at m
  have hv := mono_of_pair hf.iso.epic m
  refine ⟨(R.strict_iff_of_monic hv).mpr (le_antisymm ?_ ?_),hv⟩
  · have t := R.angle_map g' ⊤ (R.gen.map v).range s (fun _ => 0) (fun _ => b)
    have p : (R.gen.map g').pull (R.gen.map v).range = (R.gen.map u).range := by
      rw [← hf.iso.epic.range_seq,← e,Mor.range_seq,hg.iso.monic.pull_push]
    let r := (R.d _ (R.gen.map v).range).toReal
    have r' : (r : EReal) = R.d _ (R.gen.map v).range :=
      EReal.coe_toReal (R.d_ne_top _ _) (R.d_range_ne_bot _)
    rw [p,top_inf_eq,hu.range,Mor.push_top,hg.iso.epic.range,top_sup_eq,
      ← R.coe_deg,← R.coe_deg,← r'] at t
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at t
    have c : R.tally s b g' - R.tally s b f ≤
        ∑ i ∈ s, n i * R.loss i g' ⊤ (R.gen.map v).range 0 b := by
      rw [tally,tally,← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro i hi
      rw [← mul_sub]
      rw [← AF.map_seq,← AF.map_seq] at e
      exact mul_le_mul_of_nonneg_left (compare hf.iso hg.iso e hv i (mono i hi)) (R.n_pos i).le
    rw [← r', EReal.coe_le_coe_iff]
    linarith [hf.eq,hg.eq]
  · simpa [hv.ker,coe_deg] using R.d_range v

variable (R)

/-- Rank of object, notation here. -/
def spanLen (X : R.C) := len _ (R.gen X)

lemma span_bip (X Y : R.C) : R.spanLen (bip X Y) = R.spanLen X + R.spanLen Y :=
  ((len _).iso (R.gen.bipIso X Y)).trans ((len _).bip ..)

lemma span_eq_win {X Y : R.C} (h : R.spanLen X = R.spanLen Y) (i : I) (a b : ℝ) :
    len _ (R.winAt i a b X) = len _ (R.winAt i a b Y) := by
  have aux (Z : R.C) : len _ (R.winAt i a b Z) = max (b-a) 0 * R.spanLen Z := by
    simpa only [R.sp_top,Sb.rk_eq,Length.sb_top] using! R.rk_sp i (⊤ : Sb (R.gen Z)) a b
  rw [aux,aux,h]

lemma docket_bip (X Y : R.C) : R.deg (bip X Y) = R.deg X + R.deg Y := by
  rw [← EReal.coe_eq_coe_iff,EReal.coe_add,R.coe_deg,R.coe_deg,R.coe_deg]
  simpa using R.d_prodSb (⊤ : Sb (R.gen X)) (⊤ : Sb (R.gen Y))

variable {D : Ac} [Abel D] [Measured D] {A B : D} {k : Mor A B}

lemma iso_span_epic (h : len _ A = len _ B) (m : k.Epic) : k.IsIso :=
  (len_faithful _).isIso_iff.mpr ⟨((len _).rk_epic m).trans h.symm, (len _).rk_epic m⟩

lemma iso_span_monic (h : len _ A = len _ B) (m : k.Monic) : k.IsIso :=
  (len_faithful _).isIso_iff.mpr ⟨(len _).rk_monic m, ((len _).rk_monic m).trans h⟩

end OAI.NumberTheory.Langlands.AR
