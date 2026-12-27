module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Upper

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-!
# Null majorants

A pointwise padding operation that produces null majorants from arbitrary profiles.
It is independent of estimates used. With an input sup bound in an exponential
decay weight we get uniform bounds in every seminorm. Symmetrized to commute
with transposition.
-/

open Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

namespace Profile

variable (p : Profile)

def nullHullAux : Seam := ((|p|).hull 1).cover 0 0 false

lemma le_nullHullAux : |p| ≤ p.nullHullAux.toProfile :=
  (le_hull _ zero_lt_one).trans (Seam.le_cover _ _ _ _)

lemma nullHullAux_nonneg : 0 ≤ p.nullHullAux :=
  (abs_nonneg p).trans (le_nullHullAux p)

def nullHull : Seam := p.nullHullAux + rev (p.transpose.nullHullAux)

lemma abs_le_nullHull : |p| ≤ p.nullHull.toProfile :=
  p.le_nullHullAux.trans (show p.nullHullAux ≤ p.nullHull from
    le_add_of_nonneg_right (rev.monotone' p.transpose.nullHullAux_nonneg |>.trans_eq' (map_zero rev)))

lemma nullHull_nonneg : 0 ≤ p.nullHull := (abs_nonneg p).trans (abs_le_nullHull p)

lemma nullHull_nulls : p.nullHull ∈ P2.nulls Seam :=
  (P2.nulls Seam).add_mem (Seam.cover_nulls ..)
    (Seam.rev_mem_nulls.mpr (Seam.cover_nulls ..))

@[simp] lemma nullHull_zero : nullHull 0 = 0 := by simp [nullHull, nullHullAux]

@[simp] lemma nullHull_transpose : p.transpose.nullHull = rev p.nullHull := by
  rw [nullHull, transpose_transpose, nullHull, map_add, SeamFlip.rev_rev, add_comm]

@[simp] lemma nullHull_abs : (|p|).nullHull = p.nullHull := by simp [nullHull, nullHullAux]

@[simp] lemma nullHull_neg : (-p).nullHull = p.nullHull := by simp [nullHull, nullHullAux]

variable {p} {F : Level}

lemma AtLevel.nullHullAux (hp : p.AtLevel F) : p.nullHullAux.AtLevel F :=
  Seam.cover_atLevel (hp.abs.hull _) _ _ _

lemma AtLevel.nullHull (hp : p.AtLevel F) : p.nullHull.AtLevel F :=
  hp.nullHullAux.add hp.transpose.nullHullAux.transpose

variable {a : ℝ}

lemma nullHullAux_bound (F : Level) (ha : 1/2 < a) (ha' : a ≤ 2) (j : ℕ) :
    ∃ C > 0, ∀ (p : Profile), p.AtLevel F → ∀ M, Bound a M p →
      p.nullHullAux.HasDecay a ∧ p.nullHullAux.decayNorm a j ≤ C * M := by
  obtain ⟨k,hk⟩ := Seam.panel_norm_bound F
  obtain ⟨D,hD,b⟩ := hk j
  let A n := P1.hullCost n * exp a
  have hA n : 0 ≤ A n := mul_nonneg (P1.hullCost_nonneg n) (exp_nonneg _)
  refine ⟨A j + D * A (j+k) + 1, add_pos_of_nonneg_of_pos
    (add_nonneg (hA _) (mul_nonneg hD.le (hA _))) zero_lt_one, fun p hp M hb => ?_⟩
  let q := (|p|).hull 1
  have hqb : q.HasDecay a ∧ ∀ k, q.decayNorm a k ≤ A k * M := by
    have h : Bound a M (|p|) := hb.mono_fun (by simp)
    simpa [A] using decay_hull h (by linarith) zero_lt_one
  have hd := Seam.panel_decay (-q) 0 0 false
  refine ⟨hqb.1.add (hd.mono ha'), (hqb.1.norm_add (hd.mono ha') j).trans ?_⟩
  rw [add_mul, one_mul, add_mul, mul_assoc D]
  refine le_add_of_le_of_nonneg (add_le_add (hqb.2 j) ((hd.norm_mono ha' j).trans ?_))
    hb.nonneg
  have h := b (-q) (hp.abs.hull _).neg 0 0 false
  rw [abs_zero, mul_zero, exp_zero, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hD.le)
  exact (hqb.1.neg.norm_mono (by linarith) _).trans ((hqb.1.norm_neg _).trans (hqb.2 _))

lemma nullHull_bound (F : Level) (ha : 1/2 < a) (ha' : a ≤ 2) (j : ℕ) :
    ∃ C > 0, ∀ (p : Profile), p.AtLevel F → ∀ M, Bound a M p →
      p.nullHull.HasDecay a ∧ p.nullHull.decayNorm a j ≤ C * M := by
  obtain ⟨C,hC,b⟩ := nullHullAux_bound F ha ha' j
  refine ⟨_, add_pos hC hC, fun p hp M hb => ?_⟩
  obtain ⟨h₁,h₁'⟩ := b p hp M hb
  obtain ⟨h₂,h₂'⟩ := b p.transpose hp.transpose M hb.transpose
  rw [add_mul]
  exact ⟨h₁.add h₂.transpose, (h₁.norm_add h₂.transpose j).trans
    (add_le_add h₁' ((h₂.norm_transpose j).trans h₂'))⟩

lemma nullHull_mass (F : Level) (ha : 1/2 < a) :
    ∃ C > 0, ∀ (p : Profile), p.AtLevel F → ∀ M, Bound a M p →
      p.nullHull.mu ≤ C * M ∧ p.nullHull.nu ≤ C * M := by
  have ht := lt_min ha (by norm_num : (1:ℝ)/2 < 2)
  obtain ⟨D,hD,b⟩ := nullHull_bound F ht (min_le_right ..) 0
  have h : 0 < 2 / (min a 2 - 1/2) := div_pos (by norm_num) (sub_pos.mpr ht)
  refine ⟨_, mul_pos h hD, fun p hp M hb => ?_⟩
  obtain ⟨hd,hn⟩ := b p hp M (hb.mono (min_le_left ..) le_rfl)
  rw [mul_assoc, mul_comm _ (D * M)]
  exact ⟨(le_abs_self _).trans ((hd.abs_mu_le ht).trans
      (mul_le_mul_of_nonneg_right hn h.le)),
    (le_abs_self _).trans ((hd.abs_nu_le ht).trans
      (mul_le_mul_of_nonneg_right hn h.le))⟩

lemma nullHull_controlled {I : Type} {u M : I → ℝ} {p : I → Profile}
    (hp : ∀ i, (p i).AtLevel F) (ha : 1/2 < a) (hM : ExpLin u M)
    (hb : ∀ i, Bound a (M i) (p i)) :
    Controlled u (fun i => (p i).nullHull) := by
  have ht := lt_min ha (by norm_num : (1:ℝ)/2 < 2)
  have b := nullHull_bound F ht (min_le_right ..)
  refine ⟨⟨F, fun i => (hp i).nullHull⟩, _, ht, ⟨fun i => ?_, fun j => ?_⟩⟩
  · obtain ⟨_,_,b⟩ := b 0
    exact (b _ (hp i) _ ((hb i).mono (min_le_left ..) le_rfl)).1
  · obtain ⟨C,_,b⟩ := b j
    exact Seam.expLin_norm_of_le ((ExpLin.const u C).mul hM)
      (fun i => (b _ (hp i) _ ((hb i).mono (min_le_left ..) le_rfl)).2)

end Profile

namespace Seam

variable (p : Seam)

def nullUpper : Seam := p.nullHull

lemma nullUpper_nonneg : 0 ≤ p.nullUpper := p.nullHull_nonneg

lemma le_nullUpper : p ≤ p.nullUpper :=
  (le_abs_self p.toProfile).trans p.abs_le_nullHull

lemma neg_le_nullUpper : -p ≤ p.nullUpper :=
  (neg_le_abs p.toProfile).trans p.abs_le_nullHull

lemma nullUpper_nulls : p.nullUpper ∈ nulls Seam := p.nullHull_nulls

@[simp] lemma nullUpper_zero : nullUpper 0 = 0 := Profile.nullHull_zero

@[simp] lemma nullUpper_neg : (-p).nullUpper = p.nullUpper := p.nullHull_neg

@[simp] lemma nullUpper_transpose : p.transpose.nullUpper = p.nullUpper.transpose :=
  p.nullHull_transpose

@[simp] lemma nullUpper_rev : (rev p).nullUpper = rev p.nullUpper := p.nullUpper_transpose

lemma nullUpper_atLevel {p : Seam} {F : Level} (hp : p.AtLevel F) :
    p.nullUpper.AtLevel F := hp.nullHull

end Seam

lemma Controlled.nullUpper {I : Type} {u : I → ℝ} {p : I → Seam}
    (hp : Controlled u p) : Controlled u (fun i => (p i).nullUpper) := by
  obtain ⟨⟨F,hF⟩,a,ha,h⟩ := hp
  exact Profile.nullHull_controlled hF ha (h.norm 0) (fun i => (h.decay i).bound)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
