module

import OAI.Analysis.AsymptoticField.NI
public import OAI.Analysis.AsymptoticField.ValuationHistory.MCad.Control
public import OAI.Analysis.AsymptoticField.Sequence
import OAI.Analysis.AsymptoticField.Growth
import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PressureIntervalAndTags
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonClock

/-!
# Peak heights

Three masks of exceptional times:
* own tag times (`own`),
* K: any ancestor's tag times,
* S: any descendant's tag times.
Each has small mass in the strong sense of an NI nonnegative cutoff one even
on a neighborhood, with small integral (`Dust`). K and S are disjoint
from the own tags, by the offset of scaled lattice centers.

The corresponding height weight (`height`) is a pointwise allowance
for possible height excursions at these times. For histories satisfying
this allowance, we obtain a primitive bound (`Dust.iiLe_height`), with
the max of ordinary length gain and a tiny term.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.Restart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.Ball
open Set Analysis.AsymptoticField PressureLaw Age
open scoped FastCol

variable [Scale] [p : Params]

/-- Own tags on times of norm ≤1. -/
def own : Set 𝓡 := {t | ‖t‖ ≤ 1 ∧ Tag t (peak (-0.97))}

/-- Ancestors' tags. -/
def maskK : Set 𝓡 := {t | ‖t‖ ≤ 1 ∧ ∃ a : ℕ, 0 < a ∧ C.dnN a t ∈ own}

/-- Descendants' tags. -/
def maskS : Set 𝓡 := {u | ∃ a : ℕ, 0 < a ∧ ∃ t ∈ own, C.dnN a t = u}

/-- Own or descendants' tags. -/
def maskJ : Set 𝓡 := own ∪ maskS

open Classical in
def height (m : Set 𝓡) (t : 𝓡) : ℝ := if t ∈ m then peak 0.65 else 1

/-- Sparseness criterion via a small-integral majorant. -/
def Dust (m : Set 𝓡) : Prop :=
  ∃ h : 𝓡 → 𝓡, NearlyInternal h ∧ (∀ t, h t ∈ Icc 0 1) ∧
    (∀ t ∈ m, ∀ s : 𝓡, ‖s - t‖ ≤ peak (-1) → h s = 1) ∧
    ∀ a b, ‖intervalIntegral a b h‖ ≤ peak (-0.94)

section Heights
variable {m n : Set 𝓡} {t u : 𝓡}

lemma maskK_of_dn (ht : ‖t‖ ≤ 1) (h : C.dn t ∈ maskK ∪ own) : t ∈ maskK := by
  rcases h with ⟨_, a, _, ha⟩ | h
  · exact ⟨ht, a + 1, Nat.succ_pos _, ha⟩
  · exact ⟨ht, 1, Nat.zero_lt_one, h⟩

lemma dn_maskJ (ht : t ∈ maskJ) : C.dn t ∈ maskS := by
  rcases ht with h | ⟨a, _, s, hs, rfl⟩
  · exact ⟨1, Nat.zero_lt_one, t, h, rfl⟩
  · exact ⟨a + 1, Nat.succ_pos _, s, hs, IV.Age.Clock.dnN_succ ..⟩

lemma height_of_mem (h : t ∈ m) : height m t = peak 0.65 := ite_eq_left h
lemma height_of_notMem (h : t ∉ m) : height m t = 1 := ite_eq_right h

omit [Scale] in
private lemma peak_one : 1 ≤ peak 0.65 :=
  Real.one_le_exp (mul_nonneg (p.B_pos _).le (by norm_num))

lemma one_le_height (m : Set 𝓡) (t : 𝓡) : 1 ≤ height m t := by
  unfold height; split; exact peak_one; exact le_rfl

lemma height_pos (m : Set 𝓡) (t : 𝓡) : 0 < height m t :=
  zero_lt_one.trans_le (one_le_height m t)

lemma height_le (m : Set 𝓡) (t : 𝓡) : height m t ≤ peak 0.65 := by
  unfold height; split; exact le_rfl; exact peak_one

lemma height_mono (h : t ∈ m → u ∈ n) : height m t ≤ height n u := by
  by_cases ht : t ∈ m
  · rw [height_of_mem ht, height_of_mem (h ht)]
  · rw [height_of_notMem ht]
    exact one_le_height ..

lemma height_emitK {t : Hyper ℝ} (ht : t.Slow) :
    height maskK (dn t).col ≤ height maskK t.col := by
  rw [(projectsTo_dn ht.moderate.represents).col]
  exact height_mono fun h => maskK_of_dn ht.norm_col (.inl h)

lemma height_emit {t : Hyper ℝ} (ht : t.Slow) :
    height own (dn t).col ≤ height maskK t.col := by
  rw [(projectsTo_dn ht.moderate.represents).col]
  exact height_mono fun h => maskK_of_dn ht.norm_col (.inr h)

lemma height_receive {t : Hyper ℝ} (ht : t.Moderate) :
    height maskJ t.col ≤ height maskS (dn t).col := by
  rw [(projectsTo_dn ht.represents).col]
  exact height_mono dn_maskJ

end Heights

/-! ## Dust calculus -/

namespace Dust
open MCad
variable {m n : Set 𝓡}

section II
variable {X : Type} {E : ℕ → Type} [Model X E]
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]
variable {a b : Hyper ℝ} {A : ℝ} {f : MCad X}

/-- Primitive bound throughout, paying the tiny integral cost on the mask. -/
lemma iiLe_height (hm : Dust m) (ha : a.Moderate) (hb : b.Moderate) (hA : 0 ≤ A)
    (hf : ∀ t ∈ uIoo a b, ‖f t‖ ≤ A * height m t.col) :
    IILe a b f (A * max ‖b.col - a.col‖ (peak (-0.29))) := by
  have hp : peak 0.65 * peak (-0.94) = peak (-0.29) := by
    unfold peak; rw [← Real.exp_add]; congr 1; ring
  rw [mul_max_of_nonneg _ _ hA, ← hp, ← mul_assoc]
  obtain ⟨h, hn, h0, hm, hi⟩ := hm
  intro c hc
  have mod := ha.of_mem_uIcc hb hc
  -- Lift the cutoff to a nonnegative càdlàg port for the comparison test.
  let g := ofCurve a.col c.col h
  have tr : Traces g h (uIcc a c) := fun _ ht =>
    traces_ofCurve hn.onSet _
      ⟨ha.of_mem_uIcc mod ht, ha.col_mem_uIcc mod ht⟩
  have pos : 0 ≤ A * peak 0.65 := mul_nonneg hA (Real.exp_nonneg _)
  apply (norm_ii_le_max ha mod f g hA pos
    (fun _ ht => by rw [tr _ (uIoo_subset_uIcc_self ht)]; exact (h0 _).1) ?_).trans
  · rw [tr.ii_eq_intervalIntegral ha mod]
    exact max_le_max
      (mul_le_mul_of_nonneg_left (col_step (ha.col_mem_uIcc hb hc)) hA)
      (mul_le_mul_of_nonneg_left (hi ..) pos)
  intro t ht
  have ht' : t ∈ uIoo a b := uIoo_subset_Ioo left_mem_uIcc hc ht
  refine (hf t ht').trans ?_
  by_cases mem : t.col ∈ m
  · rw [height_of_mem mem, tr _ (uIoo_subset_uIcc_self ht),
      hm _ mem _ (by rw [sub_self, norm_zero]; exact Real.exp_nonneg _), norm_one, mul_one]
    exact le_max_right ..
  · rw [height_of_notMem mem, mul_one]
    exact le_max_left ..

lemma iiLe_slow (hm : Dust m) (ha : a.Slow) (hb : b.Slow) (hA : 0 ≤ A)
    (hf : ∀ t ∈ uIoo a b, ‖f t‖ ≤ A * height m t.col) : IILe a b f A :=
  (hm.iiLe_height ha.moderate hb.moderate hA hf).mono <|
    mul_le_of_le_one_right hA (max_le
      (by rw [← hb.moderate.col_sub ha.moderate]; exact (hb.sub ha).norm_col)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (p.B_pos _).le (by norm_num))))

end II

private lemma of_majorant {h : 𝓡 → 𝓡} (hn : NearlyInternal h) (h0 : ∀ t, 0 ≤ h t)
    (hm : ∀ t ∈ m, ∀ s : 𝓡, ‖s - t‖ ≤ peak (-1) → 1 ≤ h s)
    (hi : ∀ a b, ‖intervalIntegral a b h‖ ≤ peak (-0.94)) : Dust m := by
  have hg := hn.min (NearlyInternalOn.const 1)
  have hg0 t := le_min (h0 t) zero_le_one
  refine ⟨_, hg, fun t => ⟨hg0 t, min_le_right ..⟩,
    fun _ ht _ hs => min_eq_right (hm _ ht _ hs), fun a b => ?_⟩
  simpa only [one_mul] using (norm_intervalIntegral_le_norm_intervalIntegral hg.onSet hn.onSet
    (fun _ _ => h0 _) zero_le_one
    (fun t _ => by rw [one_mul]; exact norm_mono (hg0 t) (min_le_left ..))).trans
    (mul_le_mul_of_nonneg_left (hi a b) zero_le_one)

lemma mono (hm : Dust m) (h : n ⊆ m) : Dust n := by
  obtain ⟨_, hf, h0, hm, hi⟩ := hm
  exact ⟨_, hf, h0, fun _ ht => hm _ (h ht), hi⟩

lemma union (hm : Dust m) (hn : Dust n) : Dust (m ∪ n) := by
  obtain ⟨f, hf, hf0, hm, hfi⟩ := hm
  obtain ⟨g, hg, hg0, hn, hgi⟩ := hn
  apply of_majorant (hf.add hg) (fun t => add_nonneg (hf0 t).1 (hg0 t).1)
  · rintro t (ht | ht) s hs
    · exact (hm t ht s hs).ge.trans (le_add_of_nonneg_right (hg0 s).1)
    · exact (hn t ht s hs).ge.trans (le_add_of_nonneg_left (hf0 s).1)
  · intro a b
    rw [intervalIntegral_add hf.onSet hg.onSet]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hfi ..) (hgi ..))

lemma empty : Dust ∅ :=
  of_majorant (NearlyInternalOn.const 0) (fun _ => le_rfl) (by simp)
    (fun _ _ => by rw [intervalIntegral_const, smul_zero, norm_zero]; exact Real.exp_nonneg _)

lemma of_finite_union {k : ℕ} {m : ℕ → Set 𝓡} (h : ∀ i, Dust (m i)) :
    Dust {t | ∃ i < k, t ∈ m i} := by
  induction k with
  | zero => simpa using empty
  | succ k ih =>
    apply (ih.union (h k)).mono
    rintro t ⟨i, hi, ht⟩
    rcases (Nat.le_of_lt_succ hi).lt_or_eq with h | rfl
    · exact .inl ⟨i, h, ht⟩
    · exact .inr ht

variable [HarmonicTransfer.FarApart]

private abbrev cap := cpowN (p.B 612)

private lemma size : ‖isize 0 cap‖ * peak (-0.95) ≤ peak (-0.94) := by
  have hu : isize 0 cap ≤ cap + 1 := max_le
    ((sub_le_self _ (le_cceil 0)).trans (add_le_add_left (cfloor_le _) _))
    (add_nonneg (cpowN_pos _).le zero_le_one)
  trop [norm_mono (isize_nonneg ..) hu]

-- Abstract the bump here to keep later proofs light.
omit [Params] [HarmonicTransfer.FarApart] in
private lemma bump {r : ℝ} (hr : 0 < r) :
    ∃ f : 𝓡 → 𝓡, NearlyInternal f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, ‖x‖ < r → f x = 1) ∧ ∀ x, ‖x‖ * ‖f x‖ ≤ r := by
  rw [← norm_cpowN_log hr]
  have hp := cpowN_pos (Real.log r)
  refine ⟨ccut _, (regular_ccut _).ni, ccut_nonneg _, fun _ => ccut_eq_one_of_lt hp, fun x => ?_⟩
  rcases lt_or_ge ‖cpowN (Real.log r)‖ ‖x‖ with h | h
  · rw [ccut_eq_zero_of_lt hp h, norm_zero, mul_zero]; exact norm_nonneg _
  · exact (mul_le_of_le_one_right (norm_nonneg _) (cjet_ccut hp x).norm).trans h

/-- Thin cover by a hyperfinite grid implies `Dust`. -/
private theorem grid (c : 𝓡 → 𝓡) (hc : NearlyInternal c)
    (h : ∀ t ∈ m, ∃ i ∈ cInt, 0 ≤ i ∧ ‖i‖ ≤ cost 611 ∧ ‖t - c i‖ ≤ peak (-0.955)) :
    Dust m := by
  -- Majorant: hyperfinite sum of bump translates.
  obtain ⟨f, ni, pos, one, width⟩ := bump (show 0 < peak (-0.95) from Real.exp_pos _)
  let g t i := f (t - c i)
  have hg : NearlyInternal (fun p : 𝓡 × 𝓡 => g p.1 p.2) :=
    ni.after (NearlyInternalOn.id.fst.sub (hc.after NearlyInternalOn.id.snd))
  have hg' t : NearlyInternal (g t) := hg.after ((NearlyInternalOn.const t).prod .id)
  apply of_majorant (h := fun t => isum 0 cap (g t))
    hg.onSet.isum
    (fun t => isum_nonneg (hg' t).onSet fun _ _ => pos _)
  · intro t ht s hs
    obtain ⟨i, hi, h0, hn, ht⟩ := h t ht
    have hi' : i ≤ cap := by
      by_contra! hh
      trop [norm_mono (cpowN_pos _).le hh.le, hn]
    apply le_trans _ (le_isum (hg' s).onSet (fun _ _ => pos _) ⟨hi, h0, hi'⟩)
    apply ge_of_eq
    apply one
    rw [← sub_add_sub_cancel s t]
    trop [hs, ht]
  · intro a b
    rw [intervalIntegral_isum hg.onSet]
    apply le_trans (norm_isum_bound (hg.after
      (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst)).intervalIntegral_const ?_) size
    intro i _
    exact norm_intervalIntegral_le_of_center (hg.after (NearlyInternalOn.id.prod (.const i))) (c i)
      (fun _ _ => width _)

end Dust

/-! ## Ancestor tag separation -/

section Clock
omit [Params]

lemma finish_eq : finish = C.last := rfl

lemma factor_ge (a : ℕ) : 1 ≤ ‖C.factor a‖ := by
  unfold C.factor IV.Age.Clock.factor
  rw [norm_pow]
  apply one_le_pow₀
  trop []

include p in
lemma factor_cost {q : ℚ} {a : ℕ} (ha : p.K q ≤ a) : cost q ≤ ‖C.factor a‖ := by
  unfold C.factor IV.Age.Clock.factor cost Params.B
  rw [← mul_one (p.K q : ℝ), Real.exp_nat_mul]
  rw [norm_pow]
  apply le_trans (pow_le_pow_left₀ (Real.exp_nonneg _) (show Real.exp 1 ≤ ‖C.n ^ 2‖ by trop []) _)
  exact pow_le_pow_right₀ (by trop []) ha

lemma width_age (a : ℕ) :
    ‖(Age.start (a + 1)).col - (Age.start a).col‖ = ‖C.factor a‖⁻¹ := by
  rw [(projectsTo_start _).col, (projectsTo_start _).col]
  rw [C.start, IV.Age.Clock.start_succ', IV.Age.Clock.dnN_eq, mul_one, add_sub_cancel_left, norm_inv]

private lemma image_mem {a : ℕ} {i : 𝓡} (ha : 0 < a) (hi : i ∈ cInt) :
    C.factor a * (i + phase) ∈ cInt := by
  have hn : C.n ∈ cInt :=
    ⟨fun j => Scale.grain j, (represents_cpowN HarmonicTransfer.Ex.N).congr (holds_of_all fun j => by
      push_cast
      exact (Scale.cast_grain j).symm)⟩
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  unfold C.factor IV.Age.Clock.factor
  rw [pow_succ, sq, mul_assoc, mul_assoc, mul_add C.n]
  exact mul_mem (pow_mem (mul_mem hn hn) _) (mul_mem hn
    (add_mem (mul_mem hn hi) phase_mul_mem))

end Clock

-- Lattice coordinates per `PressureLaw`. Times at centers are integer + phase.
private def coord (t : 𝓡) := (finish - t) / mesh

variable {t i : 𝓡} {a : ℕ}

private lemma coord_dn (a : ℕ) (t : 𝓡) :
    coord t = C.factor a * coord (C.dnN a t) := by
  rw [coord, coord, finish_eq, C.dnN, C.last, C.good.last_sub_dnN,
    ← mul_div_assoc, mul_div_cancel₀ _ (C.good.factor_pos a).ne']

private lemma dist_coord (t i : 𝓡) :
    t - (finish - mesh * i) = -mesh * (coord t - i) := by
  rw [coord, neg_mul, mul_sub, mul_div_cancel₀ _ mesh_pos.ne']
  ring

private lemma coord_bound (ht : ‖t‖ ≤ 1) : ‖coord t‖ ≤ cost 610 := by
  have hf : ‖finish‖ = 1 := HarmonicTransfer.Slot.norm_last
  unfold coord
  trop [ht, hf]

omit [Params] in
private lemma phase_floor (hi : i ∈ cInt) : 1 ≤ ‖i + phase‖ := by
  have h : phase ≤ |i + phase| := by
    rcases lt_or_ge i 0 with h | h
    · refine le_trans ?_ (neg_le_abs _)
      rw [neg_add, ← sub_eq_add_neg, le_sub_iff_add_le]
      exact ((add_le_add phase_band.2 phase_band.2).trans_eq (add_halves _)).trans
        (le_neg_iff_add_nonpos_left.mpr ((cInt_succ_le_iff hi (zero_mem _)).mpr h))
    · exact (le_add_of_nonneg_left h).trans (le_abs_self _)
  simpa only [norm_phase, norm_abs_eq_norm] using norm_mono phase_pos.le h

variable [HarmonicTransfer.FarApart]

private lemma coord_phase (h : ‖t - center i‖ ≤ peak (-0.96)) :
    ‖coord t - (i + phase)‖ ≤ peak (-0.959) := by
  rw [PressureLaw.center, dist_coord] at h
  trop [h]

-- Pullback of an ancestor's phase-shifted tag, near an integer.
private lemma ancestor (ht : ‖t‖ ≤ 1) (ha : 0 < a)
    (h : Tag (C.dnN a t) (peak (-0.96))) :
    ∃ i ∈ cInt, 0 ≤ i ∧ ‖coord t - i‖ ≤ peak (-0.955) := by
  obtain ⟨i, hi, h0, h⟩ := h
  have h := coord_phase h
  -- The shifted center is separated from zero, so the
  -- rescaling can't be too large.
  have ht := coord_bound ht
  rw [coord_dn a] at ht
  have hf : ‖C.factor a‖ ≤ cost 610 := by trop [ht, phase_floor hi, h]
  refine ⟨_, image_mem ha hi, mul_nonneg (C.good.factor_pos a).le (add_nonneg h0 phase_pos.le), ?_⟩
  rw [coord_dn a, ← mul_sub]
  trop [hf, h]

private lemma incompatible (ht : ‖t‖ ≤ 1) (ha : 0 < a)
    (h : Tag (C.dnN a t) (peak (-0.96))) : ¬ Tag t (peak (-0.96)) := by
  obtain ⟨i, hi, _, hx⟩ := ancestor ht ha h
  rintro ⟨j, hj, _, hy⟩
  have l := phase_floor (sub_mem hj hi)
  rw [show j - i + phase = (coord t - i) - (coord t - (j + phase)) by ring] at l
  trop [hx, coord_phase hy, l]

lemma tag_of_own (ht : t ∈ own) : Tag t (peak (-0.96)) := by
  obtain ⟨_, i, hi, h0, h⟩ := ht
  exact ⟨i, hi, h0, h.trans (by trop [])⟩

lemma not_tag_maskK (ht : t ∈ maskK) : ¬ Tag t (peak (-0.96)) := by
  obtain ⟨ht, a, ha, h⟩ := ht
  exact incompatible ht ha (tag_of_own h)

lemma not_tag_maskS (ht : t ∈ maskS) : ¬ Tag t (peak (-0.96)) := by
  obtain ⟨a, ha, s, hs, rfl⟩ := ht
  exact fun h => incompatible hs.1 ha h (tag_of_own hs)

/-! ## Sparseness

* For K, a single covering lattice works for all ancestors at once.
* For S, the lattice depends on the generation a.
  But at high generations all tags are seen very near the finish.
-/

lemma dust_maskK : Dust maskK := by
  apply Dust.grid (fun i => finish - mesh * i)
    ((NearlyInternalOn.const _).sub ((NearlyInternalOn.const _).mul .id))
  rintro t ⟨ht, a, ha, h⟩
  obtain ⟨i, hi, h0, h⟩ := ancestor ht ha (tag_of_own h)
  refine ⟨i, hi, h0, ?_, ?_⟩
  · trop [coord_bound ht, h]
  · rw [dist_coord]
    trop [h]

private def shifted (a : ℕ) :=
  {u | ∃ t ∈ own, C.dnN a t = u}

private lemma dust_shifted (a : ℕ) : Dust (shifted a) := by
  apply Dust.grid (fun i => C.dnN a (center i))
  · simp only [C.dnN, IV.Age.Clock.dnN_eq, PressureLaw.center]
    exact (NearlyInternalOn.const _).add
      ((NearlyInternalOn.const _).mul ((NearlyInternalOn.const _).sub
      ((NearlyInternalOn.const _).mul (NearlyInternalOn.id.add (.const _)))))
  · rintro _ ⟨t, ⟨ht, i, hi, h0, h⟩, rfl⟩
    have h := h.trans (show _ ≤ peak (-0.96) by trop [])
    refine ⟨i, hi, h0, ?_, ?_⟩
    · trop [coord_bound ht, coord_phase h]
    · rw [C.dnN, IV.Age.Clock.dnN_eq, IV.Age.Clock.dnN_eq, add_sub_add_left_eq_sub, ← mul_sub]
      have hf := factor_ge a
      unfold C.factor at hf
      trop [h, hf]

lemma dust_own : Dust own := (dust_shifted 0).mono fun t ht => ⟨t, ht, rfl⟩

private lemma dust_finish : Dust {t | ‖t - finish‖ ≤ peak (-0.955)} :=
  Dust.grid _ (.const finish) fun _ h =>
    ⟨0, zero_mem _, le_rfl, by rw [norm_zero]; exact Real.exp_nonneg _, h⟩

lemma dust_maskS : Dust maskS := by
  apply ((Dust.of_finite_union (k := p.K 690) dust_shifted).union dust_finish).mono
  rintro _ ⟨a, _, t, ht, rfl⟩
  rcases lt_or_ge a (p.K 690) with ha | ha
  · exact .inl ⟨a, ha, t, ht, rfl⟩
  · right
    change ‖C.dnN a t - finish‖ ≤ _
    have hh : finish - C.dnN a t = (finish - t) / C.factor a := by
      rw [finish_eq]; exact C.good.last_sub_dnN ..
    rw [norm_sub_rev, hh]
    have hf : ‖finish‖ = 1 := HarmonicTransfer.Slot.norm_last
    trop [factor_cost ha, hf, ht.1]

lemma dust_maskJ : Dust maskJ := dust_own.union dust_maskS

end StableCascade.Ball

end

end OAI.MathematicalPhysics.NavierStokes
