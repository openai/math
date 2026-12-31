module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.SwitchScale
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Padding
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SeamCompact
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Thin all-color needles and their translations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]

open Real (exp)

structure Needle (E : Seam K) (r d H : ℝ) : Prop where
  rad : 0 < r
  height : 0 < H
  nn : 0 ≤ E
  hi (z) : E z ≤ H
  peak {z} : |z.1.toAdd - d| ≤ r/2 → E z = H
  span {z} : E z ≠ 0 → |z.1.toAdd - d| ≤ r

variable {r d H : ℝ} {E : Seam K}

lemma Needle.pos (h : Needle E r d H) : 0 < E := by
  refine lt_of_le_of_ne h.nn (fun bad => ?_)
  have e := h.peak (z := (Multiplicative.ofAdd d, 1)) (by simpa using (half_pos h.rad).le)
  rw [← bad] at e
  exact h.height.ne e

lemma Needle.pos_flip (h : Needle E r d H) : 0 < E.flip :=
  lt_of_le_of_ne (Seam.flip_nonneg.mpr h.nn) (fun e => h.pos.ne (by
    rw [← E.flip_flip, ← e, map_zero]))

lemma Needle.short [CompactSpace K] (h : Needle E r d H) :
    HasCompactSupport E :=
  Seam.InBox.compact (T := r + |d|) (fun z hz =>
    by simpa using (abs_add_le (z.1.toAdd - d) d).trans (add_le_add_left (h.span hz) _))

@[no_expose] def roll (E : Seam K) (d H : ℝ) :=
  (H * exp (d/2)) • E.translate d

private lemma roll_cancel (x : ℝ) :
    H * exp (d/2) * (exp (-(d/2)) * x) = H * x := by
  rw [mul_assoc, ← mul_assoc (exp _), ← Real.exp_add]
  simp

private lemma roll_double (x : ℝ) :
    H * exp (d/2) * (exp (d/2) * x) = exp d * (H * x) := by
  rw [mul_assoc, ← mul_assoc (exp _), ← Real.exp_add, add_halves, mul_left_comm]

lemma roll_apply (E : Seam K) (d H z) :
    roll E d H z = H * E (advance (-d) z) := by
  rw [roll, Seam.smul_apply, Seam.translate_apply, roll_cancel]

lemma Needle.rolled (h : Needle E r 0 1) (hh : 0 < H) (d) :
    Needle (roll E d H) r d H where
  rad := h.rad
  height := hh
  nn z := by rw [roll_apply]; exact mul_nonneg hh.le (h.nn _)
  hi z := by rw [roll_apply]; exact mul_le_of_le_one_right hh.le (h.hi _)
  peak g := by rw [roll_apply, h.peak, mul_one]; simpa [sub_eq_add_neg]
  span g := by
    rw [roll_apply,mul_ne_zero_iff] at g
    simpa [sub_eq_add_neg] using h.span g.2

variable [IsTopologicalGroup K] [CompactSpace K]

lemma Needle.unit (hr : 0 < r) : ∃ E : Seam K, Needle E r 0 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨.ofCompact (fun z => f z.1.toAdd) (K:=coarse K) (fun _ _ _ _ => rfl)
    (fun _ => f.contDiff) (fun _ => f.hasCompactSupport), hr, zero_lt_one,
    fun _ => f.nonneg, fun _ => f.le_one, fun h => f.one_of_mem_closedBall ?_, ?_⟩
  · rwa [Metric.mem_closedBall,Real.dist_eq]
  · intro z hz
    apply le_of_lt
    rw [← Real.dist_eq]
    exact show _ ∈ Metric.ball _ f.rOut from f.support_eq ▸ hz

lemma needle_any (hr : 0 < r) (h : 0 < H) (d : ℝ) :
    ∃ E : Seam K, Needle E r d H := by
  obtain ⟨E,e⟩ := Needle.unit (K:=K) hr
  exact ⟨_,e.rolled h _⟩

variable [MeasurableSpace K] [BorelSpace K]

lemma roll_mass (E : Seam K) (d H) :
    (roll E d H).mass = H * E.mass := by
  rw [roll, map_smul, Seam.mass_translate, smul_eq_mul, roll_cancel]

lemma roll_flip_mass (E : Seam K) (d H) :
    (roll E d H).flip.mass = exp d * (H * E.flip.mass) := by
  rw [roll, map_smul, Seam.flip_translate, map_smul, Seam.mass_translate,
    neg_div, neg_neg, smul_eq_mul, roll_double]

lemma allows_roll {P : Packets K} {u v} (h : P.Allows E u v) (d)
    (hh : 0 < H) :
    P.Allows (roll E d H) (H*u) (exp d * (H*v)) := by
  have k := (h.translate d).smul (mul_nonneg hh.le (Real.exp_pos (d/2)).le)
  rwa [roll_cancel, roll_double] at k

open Filter

lemma early (P : Packets K) (hr : 0 < r) (M : ℝ) :
    ∃ H m u : ℝ, 0 < H ∧ M + u ≤ m ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atBot, ∃ E : Seam K,
        Needle E r d H ∧ E.mass = m ∧ P.Allows E u ε := by
  obtain ⟨E,e⟩ := Needle.unit (K:=K) hr
  have pos := Seam.mass_pos e.pos
  obtain ⟨v,h⟩ := P.allows E (half_pos pos)
  obtain ⟨H,gt⟩ := exists_gt (max (2*M/E.mass) 0)
  have hh := (le_max_right ..).trans_lt gt
  refine ⟨H,H * E.mass,H * (E.mass/2),hh, ?_, fun ε he => ?_⟩
  · linarith [(div_lt_iff₀ pos).mp ((le_max_left ..).trans_lt gt)]
  · filter_upwards [(Real.tendsto_exp_atBot.mul_const (H*v)).eventually
      (ge_mem_nhds (show 0 * (H*v) < ε by simpa))] with d hd
    exact ⟨_, e.rolled hh d, roll_mass .., (allows_roll h d hh).mono le_rfl hd⟩

def Late (P : Packets K) (r C : ℝ) : Prop :=
  ∀ H : ℝ, 0 < H → ∀ M : ℝ, ∀ᶠ d in atTop, ∃ E : Seam K,
    Needle E r d H ∧ P.Allows E (C*H) (E.flip.mass - M)

lemma Late.mono {P : Packets K} {C C'} (h : Late P r C) (le : C ≤ C') : Late P r C' := by
  intro H hh M
  filter_upwards [h H hh M] with d hd
  obtain ⟨E,e,p⟩ := hd
  exact ⟨E,e,p.mono (mul_le_mul_of_nonneg_right le hh.le) le_rfl⟩

lemma late (P : Packets K) (hr : 0 < r) :
    ∃ C, Late P r C := by
  obtain ⟨E,e⟩ := Needle.unit (K:=K) hr
  have pos := Seam.mass_pos e.pos_flip
  obtain ⟨u,h⟩ := P.allows E.flip (half_pos pos)
  have h' := h.flip
  rw [Seam.flip_flip] at h'
  refine ⟨u,fun H hh M => ?_⟩
  filter_upwards [(Real.tendsto_exp_atTop.atTop_mul_const (mul_pos hh pos)).eventually
    (eventually_ge_atTop (2*M))] with d hd
  refine ⟨_, e.rolled hh d, (allows_roll h' d hh).mono (mul_comm ..).le ?_⟩
  rw [roll_flip_mass]
  linarith

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
