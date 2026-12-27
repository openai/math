module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Vol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Formation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.ChargeAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Short

/-!
# Circle potential

Here the marked and unmarked potentials coincide by construction,
since the same primary short recurrence is used. We want the
arithmetic volume interpretation for the marked version. We'll
record the displacement (all places) as well as the central value.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose

open Common P3 Potential Vol Relative OpenPort
open Filter Real
open scoped Topology

variable (B : Basin) {S : Finset Nat.Primes} (hs : Guarded S)

include hs in
lemma two_mem : two ∈ S :=
  hs.spaced.mem (by
    change log (2 : ℕ) ≤ _
    rw [Nat.cast_ofNat]
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), T₀_large])

/-- Same recurrence for the marked and unmarked potential. -/
abbrev sheet := (analytic B S hs).obj ⟨Y,entry (two_mem hs)⟩

/-- Circle potential, primary = marked. -/
def Φ : ℂ → ℝ := potential (sheet B hs)

lemma series : SeriesResult (sheet B hs) (Φ B hs) :=
  seriesResult ((analytic_ready B S hs).strict _)

abbrev pair := centerPair (sheet B hs)
abbrev τ := Dyad.τ (pair B hs)

/-- Local displacement; finite shifts from indices,
archimedean shift from the factor and the degree. -/
def displacement (S : Finset Nat.Primes) : Place ℚ → ℝ :=
  Lambda.both
    (fun p => -(index S p : ℝ) * log p.val)
    (log (factor S) + B.degree (GS.Gm ℚ))

lemma displacement_sum (S : Finset Nat.Primes) :
    HasSum (displacement B S) (B.degree (GS.Gm ℚ)) := by
  unfold displacement
  simp_rw [Lambda.hasSum_both_iff, neg_mul]
  rw [add_comm, ← sub_sub, sub_self, zero_sub]
  exact (log_scale S).neg

/-- Arithmetic calibration of the potential, including the underlying
acyclicity, displacement and torsion. -/
structure Calibrated : Prop where
  series : SeriesResult (sheet B hs) (Φ B hs)
  acyclic : Dyad.Acyclic (pair B hs)
  key : Lambda.Key.entry (displacement B S) = B.pool.stamp (GS.Gm ℚ)
  torsion : τ B hs = 2 * (log (V S) + B.degree (GS.Gm ℚ))
  limit : Tendsto (Φ B hs) (ap 0) (𝓝 (2 * (log (V S) + B.degree (GS.Gm ℚ))))

lemma reduce {d : Place ℚ → ℝ} (h : Lambda.Key.entry d = B.pool.stamp (GS.Gm ℚ)) :
    Lambda.cl d = B.lambda (GS.Gm ℚ) := by
  rw [B.lambda_eq, Pool.charge_eq_reduce, ← h, Lambda.reduce_entry]

lemma Calibrated.shift {B : Basin} {hs : Guarded S} (h : Calibrated B hs) :
    Lambda.cl (displacement B S) = B.lambda (GS.Gm ℚ) :=
  reduce B h.key

lemma of_shifts (ha : Dyad.Acyclic (pair B hs))
    {ρ : Nat.Primes → ℝ} {t : ℝ} (h : Lambda.Key.entry (Lambda.both ρ t) = B.pool.stamp (GS.Gm ℚ))
    (ht : τ B hs = 2 * (t + log |per.det|))
    (hρ : ∀ p, ρ p = -(index S p : ℝ) * log p.val) :
    displacement B S = Lambda.both ρ t ∧ Calibrated B hs := by
  have hp : HasSum ρ (-log (factor S)) := by
    simp_rw [neg_mul] at hρ
    exact (log_scale S).neg.congr_fun hρ
  have hd : B.degree (GS.Gm ℚ) = -log (factor S) + t := by
    rw [Basin.degree, ← reduce B h, Lambda.cl_inc_iff.mpr (Lambda.hasSum_both hp t), Lambda.real_inc]
  have he : displacement B S = Lambda.both ρ t := by
    rw [displacement, funext hρ, hd, ← add_assoc, add_neg_cancel, zero_add]
  have hv : τ B hs = 2 * (log (V S) + B.degree (GS.Gm ℚ)) := by
    rw [ht, log_V, hd]
    ring
  refine ⟨he,series B hs,ha,he ▸ h,hv,?_⟩
  rw [← hv]
  exact (series B hs).ap_center ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose
