module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Center

/-!
# Grow k slowly, keeping all scales within logarithmic factors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

open Real Filter Finset
open scoped BigOperators

namespace Sampler

def Fits (n j : ℕ) : Prop :=
  let k := j+3
  (k:ℝ) ≤ log n ∧ (k:ℝ)^(3*(k^(k+6))+4) ≤ log n

open Classical

lemma eventuallyLog (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ log n :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop c)

lemma eventuallyFits (j : ℕ) : ∀ᶠ n in atTop, Fits n j :=
  (eventuallyLog _).and (eventuallyLog _)

opaque ticker :
    {f : ℕ → ℕ // Tendsto f atTop atTop ∧ ∀ᶠ n in atTop, Fits n (f n)} := by
  refine ⟨fun n ↦ Nat.findGreatest (Fits n) n, tendsto_atTop.2 ?_, ?_⟩
  · intro j
    filter_upwards [eventually_ge_atTop j, eventuallyFits j] with n hn h
    exact Nat.le_findGreatest hn h
  · filter_upwards [eventuallyFits 0] with n h
    exact Nat.findGreatest_spec (Nat.zero_le n) h

end Sampler

namespace Round

open Sampler

variable (ι : Type)

/-- Canonical round sampler. Projections on N/W/tint definitionally the arguments. -/
def sample (n : ℕ) (W tint : ℝ) : Round ι :=
  ⟨n,W,tint,_,Nat.le_add_left 3 (ticker.val n)⟩

lemma sample_k (W : ℝ) (tint : ℕ → ℝ) :
    Tendsto (fun n ↦ (sample ι n W (tint n)).k) atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ Nat.le_add_right _ _) ticker.property.1

lemma sample_ε (W : ℝ) (tint : ℕ → ℝ) :
    Tendsto (fun n ↦ (sample ι n W (tint n)).ε) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (sample_k ι W tint))

lemma sample_ok [Fintype ι] {W : ℝ} (hW : 0 < W) :
    ∀ᶠ n : ℕ in atTop, ∀ tint, 1/log n ≤ tint → tint ≤ 1 →
      (sample ι n W tint).Ok := by
  have hl := (isLittleO_pow_log_id_atTop (n := 100)).bound (show (0:ℝ)<1 by norm_num)
  filter_upwards [(sample_k ι W (fun _ => 0)).eventually (eventually_ge_atTop (Nat.card ι+1+2)),
    ticker.property.2,
    tendsto_natCast_atTop_atTop.eventually hl,
    eventuallyLog W, eventuallyLog (1/W),
    eventuallyLog (((Nat.card ι + 1 : ℕ):ℝ)+2),
    eventuallyLog (Nat.card ι + 1 + 1).factorial] with n hn hf h100 hi lo hd hfact
  intro tint tlo thi
  refine ⟨hf.1, ?_, ?_, hi, Nat.succ_pos _, hd,hfact,tlo,thi, ?_, hn⟩
  · simp only [id_eq, one_mul, Real.norm_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ n by positivity)] at h100
    exact (le_abs_self _).trans h100
  · exact (one_div_le (hW.trans_le hi) hW).mpr lo
  · rw [turns]; exact hf.2

end Round
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
