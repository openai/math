module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.Plateau
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Window

/-!
# TP END: ladders of test windows

Coverage geometry: pass from a low cutoff δ to r by short steps.
Test every one of these x-bands against a single z-band of our choice.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open Studio Real

/-- A multiplicative mesh to a prescribed endpoint (finite segment).
Mix will only use neighbors of its values. -/
structure Ladder (δ r : ℝ) where
  levels : ℕ
  rail : ℕ → ℝ
  start : rail 0 = δ
  stop : rail levels = r
  pos (i : ℕ) : 0 < rail i
  top (i : ℕ) : rail i ≤ r
  step (i : ℕ) : i < levels → rail i < rail (i+1)
  ratio (i : ℕ) : rail (i+1) ≤ (101 / 100) * rail i

theorem ladder {δ r : ℝ} (h : 0 < δ) (hle : δ ≤ r) : Nonempty (Ladder δ r) := by
  let a : ℝ := 101 / 100
  have ha : 1 < a := by norm_num [a]
  have hex : ∃ n : ℕ, r ≤ a^n * δ := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (r/δ) ha
    exact ⟨n,(div_lt_iff₀ h).mp hn |>.le⟩
  have hr := h.trans_le hle
  refine ⟨⟨Nat.find hex, fun i => min (a^i * δ) r, by simpa,
    min_eq_right (Nat.find_spec hex), fun i => lt_min (by positivity) hr,
    fun i => min_le_right .., ?_, ?_⟩⟩
  · intro i hi
    have hv := lt_of_not_ge (Nat.find_min hex hi)
    apply (min_le_left ..).trans_lt
    apply lt_min _ hv
    gcongr
    exact Nat.lt_succ_self i
  · intro i
    rw [mul_min_of_nonneg _ _ (by positivity), pow_succ', mul_assoc]
    exact min_le_min le_rfl (le_mul_of_one_le_left hr.le ha.le)

variable (K : Type) [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K]

/-- Window testing a short x band [a,b] against the z band from
c to 1.01 c; height D. -/
structure Lookout (a b c D : ℝ) where
  p : Seam K
  l : ℝ
  nn : 0 ≤ p
  short (z) : p z ≠ 0 → z.1.toAdd ∈ Ioo l (l + 1/25)
  bound (z) : p z ≤ D
  full : ∀ q ∈ Icc a b, ∀ w ∈ Icc c ((101/100)*c), ∀ z,
    z.1.toAdd = log w - log q → p z = D

theorem lookout {a b c D : ℝ} (ha : 0 < a) (hr : b ≤ (101/100)*a)
    (hc : 0 < c) (hD : 0 ≤ D) : Nonempty (Lookout K a b c D) := by
  let l := log c - log a - 1/50
  let u := l + 3/100
  let f : ℝ → ℝ := Window.shade 100 l u
  have hlu : l ≤ u := by unfold u; linarith
  have fn (x) : 0 ≤ f x := Window.shade_nonneg (by norm_num) hlu _
  have fs (x) (hx : f x ≠ 0) : x ∈ Ioo l (l+1/25) := by
    rw [show l+1/25=u+1/100 by unfold u; ring]
    exact Window.shade_support (by norm_num) hlu hx
  have fc : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => Ioo_subset_Icc_self (fs x hx)) isClosed_Icc)
  obtain ⟨p,hp,pf⟩ := Seam.place (coarse K) 1 fn (Window.shade_rapid _ _ _).smooth fc
  have eval (z : TimeGroup K) : (D • p) z = D * f z.1.toAdd :=
    congrArg (D * ·) (pf z trivial)
  refine ⟨⟨D • p, l, (hp.smul hD).1, ?_, ?_, ?_⟩⟩
  · intro z hz
    rw [eval,mul_ne_zero_iff] at hz
    exact fs _ hz.2
  · intro z
    rw [eval]
    exact mul_le_of_le_one_right hD (Window.shade_le_one ..)
  intro q hq w hw z hz
  have e (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ (101/100)*x) :
      log x ≤ log y ∧ log y ≤ log x + 1/100 := by
    refine ⟨log_le_log hx hxy,(log_le_log (hx.trans_le hxy) hy).trans ?_⟩
    rw [log_mul (by norm_num) hx.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 101/100)]
  have he : f z.1.toAdd = 1 := by
    apply Window.shade_one (by norm_num)
    unfold u l
    constructor <;> linarith [e a q ha hq.1 (hq.2.trans hr), e c w hc hw.1 hw.2]
  rw [eval,he,mul_one]

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
