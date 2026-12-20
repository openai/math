module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Widths
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Step

import OAI.NumberTheory.BSD.RADCOM.HMat.Cross

/-!
# Mixed differences on paired tests

Positivity, monotonicity and cofinal majorants.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired

open HMat SF
open scoped Quaternion

variable {p : Finset Pos} {q : ℍ} {f g : HMat ℕ → ℝ} {A : HMat ℕ}

lemma step_opposite {i j : ℕ} (hne : i ≠ j) (hq : star q * q = 1) :
    step i j q + step i j (-q) = (2:ℚ) • diagId {i,j} := by
  have sq : (QMat.scalar q).sq = 1 := by
    rw [← mat_inj, mat_sq, QMat.adj_scalar, ← QMat.scalar_mul, hq, QMat.scalar_one, mat_one]
  have disj : Disjoint ({i} : Finset ℕ) {j} := by simpa
  rw [step, step, QMat.scalar_neg, QMat.neg_mul, ← sub_eq_add_neg, QMat.sq_add,
    QMat.sq_sub, QMat.sq_mul, sq, one_pull, QMat.sq_unitRow, QMat.sq_unitRow,
    ← Finset.singleton_union, diagId_union disj, two_smul ℚ]
  abel

namespace Pin

variable (σ : Pin p)

lemma vy_opposite (hq : star q * q = 1) :
    σ.vy q + σ.vy (-q) = (2:ℚ) • diagId (yAxes σ.pair) := by
  simpa only [vy, yAxes, pair, Finset.image_insert, Finset.image_singleton] using
    step_opposite (Pos.b_injective.ne σ.ne) hq

lemma vz_opposite (hq : star q * q = 1) :
    σ.vz q + σ.vz (-q) = (2:ℚ) • diagId (zAxes σ.pair) := by
  simpa only [vz, zAxes, pair, Finset.image_insert, Finset.image_singleton] using
    step_opposite (Pos.a_injective.ne σ.ne) hq

lemma vy_le (hq : star q * q = 1) :
    σ.vy q ≤ (2:ℚ) • diagId (yAxes σ.pair) := by
  rw [← σ.vy_opposite hq]
  exact le_add_of_nonneg_right (step_nonneg _ _ _)

lemma vz_le (hq : star q * q = 1) :
    σ.vz q ≤ (2:ℚ) • diagId (zAxes σ.pair) := by
  rw [← σ.vz_opposite hq]
  exact le_add_of_nonneg_right (step_nonneg _ _ _)

lemma ray_vy (hq : q ∈ σ.x.src.coeff) : Ray (marks p) (σ.vy q) :=
  ⟨σ.sw.on_step_b q, step_step_b σ.y hq⟩

lemma ray_vz (hq : q ∈ σ.x.src.coeff) : Ray (marks p) (σ.vz q) :=
  ⟨σ.sw.on_step_a q, step_step_a σ.sw.kind hq⟩

lemma mixed_add (q f g) : σ.mixed q (f+g) = σ.mixed q f + σ.mixed q g :=
  blend_add ..

lemma mixed_sub (q f g) : σ.mixed q (f-g) = σ.mixed q f - σ.mixed q g :=
  blend_sub ..

lemma both_apply (q f A) : σ.both q f A = σ.mixed q f A + σ.mixed (-q) f A :=
  rfl

lemma both_neg (q) : σ.both (-q) = σ.both q := by
  funext f
  rw [both, both, neg_neg, add_comm]

lemma both_add (q f g) : σ.both q (f+g) = σ.both q f + σ.both q g := by
  rw [both, both, both, mixed_add, mixed_add, add_add_add_comm]

lemma both_sub (q f g) : σ.both q (f-g) = σ.both q f - σ.both q g := by
  rw [both, both, both, mixed_sub, mixed_sub]
  abel

end Pin

namespace Beam

variable {σ : Pin p} {D : Set (HMat ℕ)}

lemma mixed_beam (h : Beam (marks p) D f) (hq : q ∈ σ.x.src.coeff) :
    Beam (marks p) D (σ.mixed q f) :=
  h.blend_beam (σ.ray_vy hq) (σ.ray_vz hq)

lemma both_beam (h : Beam (marks p) D f) (hq : q ∈ σ.x.src.coeff) :
    Beam (marks p) D (σ.both q f) :=
  (mixed_beam h hq).plus (mixed_beam h (neg_mem hq))

lemma mixed_le_band [Pen.Steps] (h : Beam (marks p) D f) (ha : A ∈ D)
    (hq : q ∈ σ.x.src.coeff) (hq' : star q * q = 1) :
    σ.mixed q f A ≤ f (A + band σ.pair 2 2) := by
  have hy := σ.ray_vy hq
  have hz := σ.ray_vz hq
  have hl : A + σ.vy q + σ.vz q ≤ A + band σ.pair 2 2 := by
    rw [add_assoc]
    exact add_le_add le_rfl (add_le_add (σ.vy_le hq') (σ.vz_le hq'))
  have hm := h.advance (h.advance ha hy) hz
  have hw := (h.width ha).add
    ((band_width σ.pair 2 2).mono (marks_mono σ.pair_subset))
  exact (h.blend_le ha hy hz).trans (h.mono hm (h.upper hm hw hl) hl)

lemma gap_stretch (h : Beam (marks p) D f)
    (hq : q ∈ σ.x.src.coeff) {t : ℚ} (ht : 0 ≤ t)
    (ha : band p (t/2) (t/2) ∈ D) :
    gap (fun W => f (t • (W + base p))) σ.x.b σ.y.b σ.x.a σ.y.a q =
      (t:ℝ)^2 * σ.both q f (band p (t/2) (t/2)) := by
  have hb : t • base p = band p (t/2) (t/2) := by
    rw [base, band_same, smul_smul, mul_one_div]
  have one_side {u : ℍ} (hu : u ∈ σ.x.src.coeff) :
      diff (fun W => f (t • (W + base p))) (σ.vy u) (σ.vz u) =
        (t:ℝ)^2 * σ.mixed u f (band p (t/2) (t/2)) := by
    rw [pow_two, Pin.mixed,
      ← h.blend_smul ha (σ.ray_vy hu) (σ.ray_vz hu) ht ht, blend_apply]
    simp only [diff, add_comm _ (base p), smul_add, hb, add_zero, add_assoc]
  rw [Pin.both_apply, mul_add, ← one_side hq, ← one_side (neg_mem hq)]
  rfl

end Beam

namespace Sound

variable {R : Readings p}

lemma error (h : Sound R) (σ : Pin p) :
    Beam (marks p) (arena p) (R.pair σ - R.whole) :=
  (h.pair σ).sub h.whole (h.le σ)

lemma real_whole (h : Sound R) (σ : Pin p) (ha : Fit p A) :
    σ.both 1 R.whole A = 0 := by
  have hq : (1:ℍ) ∈ σ.x.src.coeff := one_mem _
  have he := ((h.error σ).both_beam hq).nonneg ha.mem
  rw [Pin.both_sub, Pi.sub_apply, h.real σ ha, sub_nonneg] at he
  exact le_antisymm he ((h.whole.both_beam hq).nonneg ha.mem)

lemma pair_signal_le [Pen.Steps] (h : Sound R) (σ : Pin p)
    (ha : A ∈ arena p) (hq : q ∈ σ.x.src.coeff) (hq' : star q * q = 1) :
    σ.mixed q (R.pair σ) A ≤
      σ.both q R.whole A + (R.pair σ - R.whole) (A + band σ.pair 2 2) := by
  have he := (h.error σ).mixed_le_band ha hq hq'
  rw [Pin.mixed_sub, Pi.sub_apply] at he
  have hp := (h.whole.mixed_beam (neg_mem hq)).nonneg ha
  rw [Pin.both_apply]
  linarith only [he,hp]

end Sound
end OAI.NumberTheory.BSD.RADCOM.Paired
