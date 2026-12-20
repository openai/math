module
public import OAI.NumberTheory.EllipticRank.Oscillator.Clay.Budget
public import OAI.NumberTheory.EllipticRank.Desk.Concert

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous Leaf Igneous.Radio
open scoped Rack
set_option synthInstance.maxSize 4096

variable (E : EC.Env)

open Classical in
theorem ticket_exists :
    ∃ p : XTR.Menu (Button E),
      XTR.precision.Mod (hlog (HFinset.card p + 1)) ∧
      (∀ g : HPerm (Blob E), Broad g → g ∈ p) := by
  obtain ⟨q,h,c,_⟩ := wideBudget.capture (Q 60000000) (by trop)
    (by rw [wide_scale]; trop)
    (X := HPerm (Blob E)) (by brief)
  let P : HFinset (HPerm (Blob E)) :=
    ★(Finset.univ.filter q)
  have cd : HFinset.card P = hcard (ISub q) := by
    standardize
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨P,?_,fun g b => ?_⟩
  · rw [cd]
    unfold XTR.precision
    generalize hcard (ISub q) = n at *
    have t : 0 ≤ hlog (n + 1) ∧ hlog (n + 1) ≤ hlog n + hlog 2 := by
      standardize
      refine ⟨Real.log_nonneg (by simp), ?_⟩
      cases n with
      | zero => simpa using Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
      | succ n =>
        rw [← Real.log_mul (by positivity) (by positivity)]
        apply Real.log_le_log (by positivity)
        push_cast; linarith
    trop [hlog_two]
  · have m := c g b
    standardize with m
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩

/-- Requested Gaussian certificate experiment. -/
def ticket : XTR.Concert where
  I := Button E
  size := by
    rw [fin_card]; unfold XTR.precision
    trop [wordLength_bound E]
  menu := (ticket_exists E).choose
  bound := (ticket_exists E).choose_spec.1

theorem ticket_wants (g : HPerm (Blob E)) (h : Broad g) :
    g ∈ (ticket E).menu := (ticket_exists E).choose_spec.2 g h

theorem ticket_testable : Testable (XTR.Lane (ticket E).I XTR.lanes) := by
  rw [XTR.lanes, ← replicas_eq]
  exact inferInstanceAs (Testable (Ear E))
