module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Gate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.ComparisonRapid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Formation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Decomposition

/-!
# Long-window estimates for primary potentials

Here is how to use `measured_window` in the Euler comparison.
In particular: using trivial invariant datum for the ordinary
analytic short recurrence (still with projectors).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows

open _root_.CategoryTheory CategoryTheory
open P4 OpenPort Relative P3 Vol Depth Behavior Filter MeasureTheory Invariant Common
open scoped TensorProduct

variable {φ : Finset Nat.Primes → ℂ → ℝ}

@[expose] def Decay (φ : Finset Nat.Primes → ℂ → ℝ) : Prop :=
  ∀ a, 0 < a → ∃ d, ∀ᶠ T in atTop, ∀ S, Window T S → ∃ μ, Measured a d T (φ S) μ

/-- Estimates for projected low primaries at any one basin,
on invariant coefficients. -/
theorem estimates_datum {B : Basin} (D : Datum B) {V : Primary} (low : V.Low)
    {b : ℂ ⊗[ℤ] (V.obj ⟶ V.obj)} (hb : tcomp b b = b)
    (h : ∀ᶠ S : Finset Nat.Primes in atTop, ∀ (hs : Guarded S) (hv : Entry S V),
      Plots default (act (analyticY D S hs) ⟨V,hv⟩ ⟨V,hv⟩ b) (φ S)) :
    Decay φ := by
  obtain ⟨U, hU⟩ := eventually_atTop.1 h
  intro a ha
  obtain ⟨d, hd⟩ := measured_window B low ha
  refine ⟨d, ?_⟩
  filter_upwards [hd, window_subset U] with T hT hs S hw
  obtain ⟨hg,hv,hv'⟩ := hT S hw
  exact hv' D b hb _ (hU S (hs S hw) hg hv)

/-- Estimates for projected low primaries at any one basin. -/
theorem estimates_act (B : Basin) {Y : Primary} (low : Y.Low)
    {b : ℂ ⊗[ℤ] (Y.obj ⟶ Y.obj)} (hb : tcomp b b = b)
    (h : ∀ᶠ S : Finset Nat.Primes in atTop, ∀ (hs : Guarded S) (hy : Entry S Y),
      Plots default (act (analytic B S hs) ⟨Y,hy⟩ ⟨Y,hy⟩ b) (φ S)) :
    Decay φ := by
  apply estimates_datum (Datum.trivial B) low hb
  filter_upwards [h] with S hS hs hy
  have p := hS hs hy
  unfold analytic at p
  rw [← analyticY_trivial] at p
  exact p

/-- In particular, apply to the identity projection. -/
theorem estimates_one (B : Basin) {Y : Primary} (low : Y.Low)
    (h : ∀ᶠ S : Finset Nat.Primes in atTop, ∀ (hs : Guarded S) (hy : Entry S Y),
      Plots default (𝟙 ((analytic B S hs).obj ⟨Y,hy⟩)) (φ S)) :
    Decay φ := by
  refine estimates_act B low (b := 1 ⊗ₜ 𝟙 _) ?_ ?_
  · rw [tcomp_tmul, mul_one, Category.id_comp]
  · filter_upwards [h] with S hS hs hy
    rw [act_id]
    exact hS _ _

/-- Or a geometric projector. -/
theorem estimates_entryProj (B : Basin) {Y : GS ℚ} [Y.IsSplitSemiAV] {b : ℂ ⊗[ℤ] End Y}
    (hb : IsIdempotentElem b)
    (h : ∀ᶠ S : Finset Nat.Primes in atTop, ∀ (hs : Guarded S) (hy : Entry S Y.primary),
      Plots default (entryProj (analytic B S hs) hy b) (φ S)) :
    Decay φ := by
  refine estimates_act B Y.low_primary (b := cofTensor (endAsHom b)) ?_ h
  change tcomp (cofTensor _) (cofTensor _) = _
  rw [← cofTensor_comp, ← endAsHom_mul, hb.eq]

/-- The primary estimates, including projectors. -/
theorem primary_decay (B : Basin) {Y : GS ℚ} [Y.IsSplitSemiAV] {b : ℂ ⊗[ℤ] End Y}
    (hb : IsIdempotentElem b) :
    Decay (primary B Y b) :=
  estimates_entryProj B hb (Eventually.of_forall fun _ hs hy =>
    (primary_result B hs hy hb).2 default)

theorem eventually_window (S : Finset Nat.Primes) :
    ∀ᶠ n : ℕ in atTop, Window n (punctures S n) := by
  filter_upwards [eventually_punctures S, eventually_gt_atTop 0] with n hp hpos
  have : (0 : ℝ) < n := by exact_mod_cast hpos
  exact ⟨fun _ hl => mem_punctures_of_le S (hl.trans (by linarith)), hp.2.2,
    _, auxPrime_mem_punctures S n, lt_of_lt_of_le (by linarith) (le_log_auxPrime n)⟩

theorem Decay.rapid (h : Decay φ) (S : Finset Nat.Primes) : Rapid S φ := by
  apply rapid_of_punctures (β := 1/4) (by norm_num)
  intro a ha
  obtain ⟨d,hd⟩ := h a ha
  filter_upwards [eventually_window S, tendsto_natCast_atTop_atTop.eventually hd]
    with n hw hn
  obtain ⟨μ,hμ⟩ := hn _ hw
  refine ⟨hμ.quadratic.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall ..), ?_⟩
  simpa [div_eq_mul_inv, mul_comm] using hμ.move _ le_rfl

theorem Decay.frequent (h : Decay φ) :
    ∃ᶠ S in atTop, DiskQuadratic (φ S) ∧ (Potential.Atomic (φ S) → Loud (φ S)) := by
  rw [frequently_atTop]
  intro S
  obtain ⟨d,hd⟩ := h _ one_pos
  obtain ⟨n,hw,hn⟩ := ((eventually_window S).and (tendsto_natCast_atTop_atTop.eventually hd)).exists
  obtain ⟨μ,hμ⟩ := hn _ hw
  exact ⟨_, subset_punctures S n, hμ.quadratic, hμ.loud⟩

theorem Decay.growth (h : Decay φ) : ∃ᶠ S in atTop, DiskQuadratic (φ S) :=
  h.frequent.mono (fun _ => And.left)

theorem Decay.loud (h : Decay φ) :
    ∃ᶠ S in atTop, Potential.Atomic (φ S) → Loud (φ S) :=
  h.frequent.mono (fun _ => And.right)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows
