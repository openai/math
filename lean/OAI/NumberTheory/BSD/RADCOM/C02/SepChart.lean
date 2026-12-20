module
public import OAI.NumberTheory.BSD.RADCOM.C02.SepGrid
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Power
public import OAI.NumberTheory.BSD.RADCOM.C02.StageCuts
public import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

/-!
# Casting metric flags on a finite grid
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open OAI.NumberTheory.HeckeWeil AR G OAI.NumberTheory.ShaFiniteness C03.Casting Sheet

namespace Chart

variable {P : Type} {ν : P → ℝ} {W : Coh} {S : Stage ν}
  {sh : P → ℝ → W.C.Ob → W.C.Ob}
  {A : S.F} {B : W.C.Ob} (T : Item S sh A B)

include T in
lemma neutral : W.Neutral B :=
  ⟨T.bundle, by rw [T.total, zero_mul], fun h => by rw [zero_mul]; exact T.nonpos h⟩

lemma clear {x} (h : IsInd x) (h0 : S.h x = 0) : W.Clear B (T.cut x) := by
  have hfin : S.h x ≠ ⊤ := by simp [h0]
  refine (T.reg h hfin).clear_of_nonneg (neutral T) ?_
  simpa [h0] using T.le_deg h hfin

variable [RecognitionAPI.{1}]

def chart (p : ℕ) (x : S.X A) (i : Fin (steps p)) : W.G.Cut :=
  T.cut (ind ((grid p).sample x i))

variable [CutAPI.{1}] (p : ℕ)

lemma chart_le_full (x : S.X A) (i) : chart T p x i ≤ (W.η.ob B).full :=
  (T.host (isInd_ind _)).le

lemma chart_clear {x : S.X A} (h : S.h x = 0) (i) : W.Clear B (chart T p x i) :=
  clear T (isInd_ind _) (S.h_ind_cut_zero h _)

lemma chart_anti (x : S.X A) : Antitone (chart T p x) := by
  intro i j h
  apply inf_eq_left.mp
  rw [chart, chart, ← T.cut_inf (isInd_ind _) (isInd_ind _), ← ind_inf,
    inf_eq_left.mpr ((grid p).sample_anti x h)]

lemma len_inf_chart (x y : S.X A) (i j) :
    len (chart T p x i ⊓ chart T p y j) =
    W.r B * len ((grid p).sample x i ⊓ (grid p).sample y j) := by
  rw [chart, chart, ← T.cut_inf (isInd_ind _) (isInd_ind _), ← ind_inf,
    T.len_cut (isInd_ind _), len_ind]

lemma dist_round {x : S.X A} (h : InCap (-20) 20 x) :
    dist ((grid p).round x) x ≤ mesh p := by
  rw [← grid_lo p, ← grid_hi p] at h
  refine ((grid p).dist_round h).trans ?_
  rw [Lat.rate_one, Real.sqrt_one, one_mul]
  exact (grid p).mesh_le (mesh_pos p).le (fun i => (grid_jump p i).le)

variable [ScoreAPI.{1}]

lemma distSq_chart (x y : S.X A) :
    distSq (mesh p) (chart T p x) (chart T p y) =
      W.r B * dist ((grid p).round x) ((grid p).round y) ^ 2 := by
  rw [Levels.round, Levels.round, ← distSq_eq (grid_jump p)
    ((grid p).sample_anti x) ((grid p).sample_anti y)]
  simp only [distSq, len_inf_chart, ← mul_add, ← mul_sub, ← Finset.mul_sum]
  rw [mul_left_comm]
  rfl

lemma dist_chart_error (rank : 0 < W.r B)
    {x y : S.X A} (hx : InCap (-20) 20 x) (hy : InCap (-20) 20 y) :
    |√(distSq (mesh p) (chart T p x) (chart T p y) / W.r B) - dist x y| ≤ 2 * mesh p := by
  rw [distSq_chart, mul_div_cancel_left₀ _ rank.ne', Real.sqrt_sq dist_nonneg, two_mul]
  rw [← Real.dist_eq]
  exact (dist_dist_dist_le ..).trans (add_le_add (dist_round p hx) (dist_round p hy))

end Chart

lemma distSq_map {C : Sheet} [C.Length] {n : ℕ} {δ : ℝ} {u v : Fin n → C.Cut}
    {f : C.Arr} (hf : f.Mono) (hu : ∀ i, u i ≤ f.src.full) (hv : ∀ i, v i ≤ f.src.full) :
    distSq δ (fun i => f.map (u i)) (fun i => f.map (v i)) = distSq δ u v := by
  simp [distSq, ← hf.map_inf,
    hf.len_map (inf_le_of_left_le (hu _)), hf.len_map (inf_le_of_left_le (hv _))]

end OAI.NumberTheory.BSD.RADCOM.Sep
