module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec.Job
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Approx
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Place.Jobs
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Place.Lift
import OAI.MathematicalPhysics.NewtonianGravity.Convergence
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Bound
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Packet jobs from simultaneous placement

We finish the quantitative approximation: take the inputs on fixed complex
collars of the separated patches, add tags to distinguish lanes (scale
`N^8`), then keep these tags while doing a layout placement (scale `N^4`).
Both asymptotic moves use patch tagging via growth. Extract rounded words
and pass to real estimates by Cauchy.

This discharges the hypothesis in `Compile`, which implements such
placements at the virtual tick level. And this in turn discharges the
placement hypothesis in `Jobs`, which schedules all the packet jobs needed
for reproduction. See the end of the file.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Place

section

set_option maxSynthPendingDepth 3

open Set Filter Metric Cplx
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

variable {d : ℕ}

local notation "P" => PC d
local notation "Z" => Cplx (PC d)

open Function Exec

section Growth

variable {ι J : Type} {j : ι → J} {s : ℕ}

/-! ## A geometric chain of modest segments -/

theorem base_tier (n s : ℕ) : tier n s = ((16 : ℝ) ^ s) ^ n := by
  rw [tier_bits, pow_mul, pow_mul]; norm_num

theorem step_tier (n s : ℕ) :
    tier (n + 1) s = tier n s * tier 1 s := by
  rw [base_tier, base_tier, base_tier, pow_succ, pow_one]

theorem tier_mono_left {m n : ℕ} (h : m ≤ n) (s : ℕ) :
    tier m s ≤ tier n s := by
  simp only [base_tier]; exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) h

theorem room (hs : 3 ≤ s) (C : ℝ) :
    ∀ᶠ n in atTop, C * tier n 1 ≤ slip n s := by
  filter_upwards [eventually_tier C] with n hn
  rw [show s = 1 + (s - 1) by omega, slip_succ]
  exact tier_gain hn (by omega)

-- Exponential stretch still costs just polynomial precision.
theorem trip_stretch {x y : ℕ → ι → Z} {C : ℝ} (hc : 1 ≤ C)
    (h : ∀ᶠ n in atTop,
      Stretch (Cluster j (C * tier n s) (slip n s)) (C * tier n s)
        (C * (n + 1 : ℝ)) (C ^ (n + 1)) (points (x n)) (points (y n))) :
    Trip s j x y := by
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt (C ^ (2 : ℕ)) (by norm_num : (1 : ℝ) < 16)
  intro D
  refine ⟨B + D, Nat.le_add_left .., C, hc, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n h hn
  have h₁ : C ^ (n + 1) ≤ tier n B := by
    rw [base_tier]
    calc
      _ ≤ C ^ (2 * n) := pow_le_pow_right₀ hc (by omega)
      _ ≤ _ := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) hB.le _
  have hp := (tiny_pos n (B + D)).le
  have h₂ : C ^ (n + 1) * tiny n (B + D) ≤ tiny n D :=
    (mul_le_mul_of_nonneg_right h₁ hp).trans (tier_tiny_add ..).le
  exact (h.can hp (h₂.trans (tiny_le ..))).finish (halo_mono h₂)

def Both (G : Cloud d ι → Prop) (T L C : ℝ) (x y : ι → Z) : Prop :=
  Stretch G T L C (points x) (points y) ∧ Stretch G T L C (points y) (points x)

theorem chain_both {G : Cloud d ι → Prop} {T C : ℝ}
    {x : ι → Z} {y : ℕ → ι → Z} (h : Both G T C C x (y 0))
    {n : ℕ} (more : ∀ k < n, Both G T C C (y k) (y (k + 1))) :
    Both G T (C * (n + 1 : ℝ)) (C ^ (n + 1)) x (y n) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_add, pow_one, mul_one] using h
  | succ n ih =>
    obtain ⟨f, r⟩ := ih (fun _ hk => more _ (Nat.lt_succ_of_lt hk))
    obtain ⟨f', r'⟩ := more _ (Nat.lt_succ_self n)
    rw [Nat.cast_succ, mul_add C (_ + 1) 1, mul_one, pow_succ]
    refine ⟨f.cat f' le_rfl, ?_⟩
    rw [mul_comm (C ^ _)]
    exact r'.cat r (add_comm ..).le

-- With resolution n fixed, any one segment at any scale S in range.
theorem bridge (hs : 3 ≤ s) (j : ι → J) (B : ℕ)
    {R A : ℝ} (hr : 1 ≤ R) (ha : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ {x y : ι → Z} {w} {S : ℝ}, 1 ≤ S → S ≤ A * tier n s → Modest B w →
        Cluster j (R * S) (R * tier n 1) (points x) →
        Cluster j (R * S) (R * tier n 1) (points y) →
        (∀ i, y i = scaled S w (x i)) →
        Both (Cluster j (C * tier n s) (slip n s)) (C * tier n s) C C x y := by
  obtain ⟨C, hc, seg⟩ := segment (d := d) j B R
  have hC : C ≤ C * A := by est [hc, ha]
  refine ⟨C * A, hc.trans hC, ?_⟩
  filter_upwards [room hs (C * (R + 1))] with n hn
  intro x y w S hS hA hw hx hy he
  have h₁ : C * S ≤ C * A * tier n s := by est [hc, hA]
  have h₂ : C * (R * tier n 1 + 1) ≤ slip n s := by est [hc, hn, one_tier n 1]
  have hp : 0 ≤ R * tier n 1 := by est [hr, one_tier n 1]
  have f := seg hS hp hx hw
  have r := seg hS hp hy hw.rev
  rw [run_points, ← funext he] at f
  have he' : (fun i => scaled S w.rev (y i)) = x := by
    funext i; rw [he, scaled_rev (zero_lt_one.trans_le hS)]
  rw [run_points, he'] at r
  exact ⟨f.mono (fun g => g.mono h₁ h₂) h₁ hC hC, r.mono (fun g => g.mono h₁ h₂) h₁ hC hC⟩

-- Initial unit-scale segment, then n rounds.
theorem chain (hs : 3 ≤ s) {x : ι → Z} {y : ℕ → ι → Z}
    {R : ℝ} (hr : 1 ≤ R) (hx : Box R (points x))
    (hy : ∀ n, Cluster j (R * tier n s) (R * tier n 1) (points (y n)))
    (v w : Word d) {A : ℝ} (ha : 1 ≤ A)
    (launch : ∀ i, y 0 i = act v (x i))
    (grow : ∀ n i, y (n + 1) i = scaled (A * tier n s) w (y n i)) :
    Trip s j (fun _ => x) y ∧ Trip s j y (fun _ => x) := by
  obtain ⟨K, hv⟩ := Modest.exists_bound v
  obtain ⟨L, hw⟩ := Modest.exists_bound w
  have hR : R ≤ R * tier 1 s := by est [hr, one_tier 1 s]
  obtain ⟨C, hc, go⟩ := bridge (d := d) hs j (max K L) (hr.trans hR) ha
  have h : ∀ᶠ n in atTop,
      Both (Cluster j (C * tier n s) (slip n s)) (C * tier n s)
        (C * (n + 1 : ℝ)) (C ^ (n + 1)) x (y n) := by
    filter_upwards [go] with n go
    have hradius {m} (hm : m ≤ n) : R * tier m 1 ≤ R * tier 1 s * tier n 1 :=
      mul_le_mul hR (tier_mono_left hm _) (tier_pos ..).le
        (zero_le_one.trans (hr.trans hR))
    have hp := zero_le_one.trans hr
    apply chain_both
    · have hb := go le_rfl (by est [ha, one_tier n s]) (hv.mono (le_max_left ..))
        (x := x) (y := y 0)
      rw [mul_one] at hb
      have hy0 := hy 0
      rw [base_tier 0 s, pow_zero, mul_one] at hy0
      refine hb ((hx.cluster hp j).mono hR (by est [one_tier n 1, hr, hR]))
        (hy0.mono hR (hradius (Nat.zero_le n))) ?_
      intro i; rw [launch, scaled, inv_one, one_smul, one_smul]
    · intro k hk
      have hnext : R * tier (k + 1) s ≤ R * tier 1 s * (A * tier k s) := by
        rw [step_tier, mul_comm (tier k s), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (tier_pos ..).le ha)
          (hp.trans hR)
      have hnow := mul_le_mul_of_nonneg_left (tier_mono_left (Nat.le_succ k) s) hp
      exact go (one_le_mul_of_one_le_of_one_le ha (one_tier ..))
        (mul_le_mul_of_nonneg_left (tier_mono_left hk.le _) (zero_le_one.trans ha))
        (hw.mono (le_max_right ..))
        ((hy k).mono (hnow.trans hnext) (hradius hk.le))
        ((hy _).mono hnext (hradius hk)) (grow k)
  exact ⟨trip_stretch hc (h.mono fun _ p => p.1), trip_stretch hc (h.mono fun _ p => p.2)⟩

-- If groups are known about distinct centers in y up to errors on the
-- smaller scale, lift the return path from y.
theorem tag_chain [Finite J] (hd : 2 ≤ d) (hs : 3 ≤ s)
    {t : ℕ → J → P} (ht : Distinct t)
    {x : ι → Z} {y : ℕ → ι → Z} {c : J → P} (hc : Injective c)
    {R : ℝ} (hr : 1 ≤ R) (hx : Box R (points x))
    (hy : ∀ n i, dist (y n i) (offsetAt n s (c (j i))) ≤ R * tier n 1)
    (v w : Word d) {A : ℝ} (ha : 1 ≤ A)
    (launch : ∀ i, y 0 i = act v (x i))
    (grow : ∀ n i, y (n + 1) i = scaled (A * tier n s) w (y n i)) :
    Goes s (fun _ => x) (tagged s j t (fun _ => x)) := by
  obtain ⟨B, hb, bound⟩ := finite_bound (fun k => ‖c k‖)
  have hR : R ≤ B + R := by est [hb]
  have clustered (n) :
      Cluster j ((B + R) * tier n s) ((B + R) * tier n 1) (points (y n)) := by
    have hc' (k) : ‖tier n s • c k‖ ≤ B * tier n s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (tier_pos ..), mul_comm B]
      exact mul_le_mul_of_nonneg_left (bound k) (tier_pos ..).le
    refine ⟨box_points fun i => ?_, fun k => tier n s • c k,
      fun k => (hc' k).trans (by est [hr, tier_pos n s]), ?_⟩
    · refine (norm_le_norm_add_dist _ (offsetAt n s (c (j i)))).trans ?_
      rw [add_mul]
      exact add_le_add ((norm_ofReal _).le.trans (hc' _)) ((hy n i).trans
        (mul_le_mul_of_nonneg_left (tier_mono n (by omega)) (zero_le_one.trans hr)))
    · intro i z hz
      rw [mem_singleton_iff.mp hz]
      exact (hy n i).trans (mul_le_mul_of_nonneg_right hR (tier_pos ..).le)
  obtain ⟨f, r⟩ := chain hs (hr.trans hR) (hx.mono hR) clustered v w ha launch grow
  have p : Port s j y 0 := by
    obtain ⟨ε, he, gap⟩ := positive_gap hc
    refine ⟨B, ε, he, ?_⟩
    filter_upwards [room hs (1 + R)] with n hn
    refine ⟨c, bound, ?_, ?_⟩
    · intro i z hz
      exact (dist_triangle ..).trans
        ((add_le_add (mem_halo_points.mp hz) (hy n i)).trans (by est [hn, one_tier n 1]))
    · rw [Pi.zero_apply, add_zero]
      exact ⟨bound, fun hne => (gap _ _ hne).le⟩
  have fit : Fits 0 (fun _ => x) :=
    ⟨R, hr, Eventually.of_forall fun n => by rw [tier_zero, mul_one]; exact hx⟩
  have h := r.lift hd p (fit.port (by omega) ht)
  have e : tagged s j 0 y = y := by
    funext n i
    simp only [tagged, Pi.zero_apply, smul_zero, ofReal_zero, add_zero]
  rw [e] at h
  exact f.goes.trans h

/-! ## Growing the separation -/

theorem magnifier [Finite J] (hd : 2 ≤ d) (s : ℕ)
    {c : J → P} (hc : Injective c) :
    ∃ w : Word d, ∃ δ : ℝ, 0 < δ ∧
      ∀ k (z : Z), ‖z‖ ≤ δ →
        dist (act w (z + ofReal (c k))) (ofReal (tier 1 s • c k)) ≤ 2 * ‖z‖ := by
  have hinj : Injective (fun k => tier 1 s • c k) :=
    (smul_right_injective _ (tier_pos 1 s).ne').comp hc
  obtain ⟨w, C, hC, h⟩ := translate_fixed hd 1 hc hinj
  refine ⟨w, (C + 1)⁻¹, by est [hC], fun k z hz => ?_⟩
  have e := h k (z := z) (by est [hC, hz])
  refine (dist_triangle ..).trans ((add_le_add e le_rfl).trans ?_)
  rw [dist_eq_norm, add_sub_cancel_right]
  rw [pow_succ, pow_one]
  est [hC, hz]

def track (s : ℕ) (A : ℝ) (w : Word d) (x : Z) : ℕ → Z
  | 0 => x
  | n + 1 => scaled (A * tier n s) w (track s A w x n)

theorem tracking (hs : 3 ≤ s) {A R δ : ℝ}
    (ha : 1 ≤ A) (hr : 1 ≤ R) (hA : R ≤ δ * A)
    {c : P} {w : Word d}
    (hw : ∀ z, ‖z‖ ≤ δ →
      dist (act w (z + ofReal c)) (ofReal (tier 1 s • c)) ≤ 2 * ‖z‖)
    {x : Z} (hx : dist x (ofReal (A • c)) ≤ R) (n : ℕ) :
    dist (track s A w x n) (offsetAt n s (A • c)) ≤ R * tier n 1 := by
  induction n with
  | zero =>
    simp only [track, offsetAt, base_tier, pow_zero, one_smul, mul_one]
    exact hx
  | succ n ih =>
    let S := A * tier n s
    have hp : 0 < S := mul_pos (zero_lt_one.trans_le ha) (tier_pos ..)
    let y := track s A w x n
    have eq : offsetAt n s (A • c) = S • ofReal c := by
      rw [offsetAt, smul_smul, mul_comm _ A, ofReal_smul]
    have eq' : offsetAt (n + 1) s (A • c) = S • ofReal (tier 1 s • c) := by
      rw [offsetAt, step_tier, smul_smul, mul_comm _ A, ← mul_assoc, mul_smul,
        ofReal_smul]
    let z := S⁻¹ • (y - S • ofReal c)
    have hz : S * ‖z‖ ≤ R * tier n 1 := by
      unfold z
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
        mul_inv_cancel_left₀ hp.ne', ← dist_eq_norm, ← eq]
      exact ih
    have hz' : ‖z‖ ≤ δ := by
      refine le_of_mul_le_mul_left (hz.trans ?_) hp
      rw [mul_comm _ δ]
      unfold S
      rw [← mul_assoc]
      exact mul_le_mul hA (tier_mono n (by omega)) (tier_pos ..).le
        (zero_le_one.trans (hr.trans hA))
    have e : S⁻¹ • y = z + ofReal c := by
      unfold z; rw [smul_sub, inv_smul_smul₀ hp.ne', sub_add_cancel]
    rw [track, scaled, e, eq', dist_smul₀, Real.norm_eq_abs, abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_left (hw z hz') hp.le).trans ?_
    rw [step_tier, show tier 1 1 = 16 by rw [base_tier, pow_one, pow_one]]
    est [hz, hr, tier_pos n 1]

/-! ## Launch by qualitative approximation -/

open Symp

variable {I : Type}

theorem shift_patch {K : Set P} {f : P → P}
    (h : PatchEmb (std d) K f) (u : P) :
    PatchEmb (std d) K (fun x => f x + u) where
  compact := h.compact
  convex := h.convex
  smooth := h.smooth.mono (fun _ hf => hf.add contDiffAt_const)
  injOn := fun _ hx _ hy e => h.injOn hx hy (add_right_cancel e)
  preserves := h.preserves.mono (fun _ hf => by rw [fderiv_add_const]; exact hf)

-- Accuracy one suffices here.
theorem qualitative [Finite I] (ha : KickApprox) (hd : 2 ≤ d)
    {K : I → Set P} {f g : I → P → P} (hf : Patches (std d) K f)
    (hg : Patches (std d) K g) :
    ∃ v : Word d, ∀ i, ∀ x ∈ K i, dist (v.act (f i x)) (g i x) ≤ 1 := by
  obtain ⟨v, -, hv⟩ := ha.approx hd hf hg
  have h : ∀ᶠ n in atTop, ∀ i, ∀ x ∈ K i, dist ((v n).act (f i x)) (g i x) ≤ 1 := by
    refine eventually_all.mpr (fun i => ?_)
    obtain ⟨_, -, sub, -, -, hu⟩ := (hv i).uniform (hf.patch i).compact
    filter_upwards [hu 0 (by simp) 1 zero_lt_one] with n hn x hx
    rw [dist_eq_norm]
    exact (hn x (sub hx)).norm_le
  obtain ⟨n, hn⟩ := h.exists
  exact ⟨_, hn⟩

theorem patches_bound [Finite I] {K : I → Set P} {f : I → P → P}
    (hf : Patches (std d) K f) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ i, ∀ x ∈ K i, ‖f i x‖ ≤ R := by
  have h (i) : ContinuousOn (f i) (K i) := by
    intro x hx
    have h := ((hf.patch i).smooth.filter_mono
      (nhds_le_nhdsSet hx)).self_of_nhds
    exact h.continuousAt.continuousWithinAt
  choose c hc using fun i => (hf.patch i).compact.exists_bound_of_continuousOn (h i)
  obtain ⟨R, hr, bound⟩ := finite_bound c
  exact ⟨R, hr, fun i x hx => (hc i x hx).trans (bound i)⟩

theorem launch [Finite I] (ha : KickApprox) (hd : 2 ≤ d)
    {K : I → Set P} {f : I → P → P} (hf : Patches (std d) K f)
    {R : ℝ} (hb : ∀ i, ∀ x ∈ K i, ‖f i x‖ ≤ R)
    (p : I → J) {q : J → P} (gap : ∀ i k, i ≠ k → 2 * R < dist (q i) (q k)) :
    ∃ v : Word d, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ i, ∀ x ∈ K i, ∀ z : Z, dist z (ofReal (f i x)) ≤ ρ →
        ‖z‖ ≤ R + 2 ∧ dist (act v z) (ofReal (q (p i))) ≤ R + 2 := by
  have hg : Patches (std d) K (fun i x => f i x + q (p i)) := by
    refine ⟨fun i => shift_patch (hf.patch i) _, ?_⟩
    intro i k hik
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    beta_reduce at e
    rcases eq_or_ne (p i) (p k) with h | h
    · rw [h] at e
      exact Set.disjoint_left.mp (hf.disjoint hik)
        ⟨x, hx, rfl⟩ ⟨y, hy, add_right_cancel e⟩
    · exact seed_ne (gap _ _ h) (hb i x hx) (hb k y hy) e.symm
  obtain ⟨v, hv⟩ := qualitative ha hd hf hg
  obtain ⟨B, hB⟩ := Modest.exists_bound v
  obtain ⟨C, hc, ctrl⟩ := controls_act d B (R + 2)
  refine ⟨v, C⁻¹, by est [hc], fun i x hx z hz => ?_⟩
  have hx' := hb i x hx
  have h₁ : ‖ofReal (f i x)‖ ≤ R + 2 := by rw [norm_ofReal]; est [hx']
  have h₂ : ‖z‖ ≤ R + 2 := by
    refine (norm_le_norm_add_dist z (ofReal (f i x))).trans ?_
    rw [norm_ofReal]
    est [hx', hz, hc]
  have hd : dist (act v z) (act v (ofReal (f i x))) ≤ 1 :=
    ((ctrl hB).lip h₂ h₁).trans (by est [hz, hc])
  refine ⟨h₂, (dist_triangle ..).trans (le_trans (add_le_add hd le_rfl) ?_)⟩
  rw [act_real, dist_eq_norm, ← ofReal_sub, norm_ofReal, ← dist_eq_norm]
  have bound := dist_triangle (v.act (f i x)) (f i x + q (p i)) (q (p i))
  rw [dist_eq_norm (f i x + q _), add_sub_cancel_right] at bound
  est [bound, hv i x hx, hx']

/-- Add a tag on each patch, on fixed complex collars of all the patches,
using a single robust path for each desired precision.

Here each patch is `K i` shifted by `u i`, `p` groups the patches,
and the requested addition on patch `i` is
`tier n s • t n (p i)`. The points tested in these collars may be
indexed however convenient. -/
theorem tag_patches [Finite I] [Finite J] (ha : KickApprox) (hd : 2 ≤ d)
    (hs : 3 ≤ s) {K : I → Set P} (hK : ∀ i, IsPatch (K i))
    (u : I → P) (sep : ∀ i k, i ≠ k →
      ∀ x ∈ K i, ∀ y ∈ K k, x + u i ≠ y + u k)
    (p : I → J) {t : ℕ → J → P} (ht : Distinct t) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ {α : Type} (a : α → I) (x : α → Z),
        (∀ i, ∃ y ∈ K (a i), dist (x i) (ofReal (y + u (a i))) ≤ ρ) →
        Goes s (fun _ => x) (tagged s (p ∘ a) t (fun _ => x)) := by
  choose D w hD ew using hK
  let f i z := w i z + u i
  have hf : Patches (std d) D f := by
    refine ⟨fun i => shift_patch (hD i) _, ?_⟩
    intro i k hik
    have h := sep i k hik
    rw [ew i, ew k] at h
    apply Set.disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
    exact h _ (mem_image_of_mem _ hz) _ (mem_image_of_mem _ hz') e.symm
  obtain ⟨R, hr, bound⟩ := patches_bound hf
  obtain ⟨c, hc⟩ := inject_points hd J
  obtain ⟨m, δ, hδ, hm⟩ := magnifier hd s hc
  -- Scale large enough both to launch and to grow.
  obtain ⟨A, gap, hA, hA'⟩ := ((gaps_scaled hc (2 * R + 1)).and
    ((eventually_ge_atTop 1).and (eventually_ge_atTop ((R + 2) / δ)))).exists
  have large : R + 2 ≤ δ * A := (div_le_iff₀' hδ).mp hA'
  let q := fun k => A • c k
  have sep' (i k) (hne : i ≠ k) : 2 * R < dist (q i) (q k) :=
    (lt_add_one _).trans_le (gap i k hne)
  have hq : Injective q :=
    (smul_right_injective _ (zero_lt_one.trans_le hA).ne').comp hc
  obtain ⟨v, ρ, hρ, hv⟩ := launch ha hd hf bound p sep'
  refine ⟨ρ, hρ, ?_⟩
  intro α a x hx
  have hv' (i) : ‖x i‖ ≤ R + 2 ∧ dist (act v (x i)) (ofReal (q (p (a i)))) ≤ R + 2 := by
    obtain ⟨y, hy, hd⟩ := hx i
    rw [ew] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact hv (a i) z hz (x i) hd
  let y n i := track s A m (act v (x i)) n
  have hR : 1 ≤ R + 2 := by est [hr]
  refine tag_chain (y := y) hd hs ht hq hR (box_points (fun i => (hv' i).1)) ?_
    v m hA (fun _ => rfl) (fun _ _ => rfl)
  exact fun n i => tracking hs hA hR large (hm (p (a i))) (hv' i).2 n

end Growth

/-! # Full placement -/

variable {ι J : Type}

/-! ## Tag calibration -/

-- Add the large tag but remove a fixed offset in the same operation.
def adjust (s : ℕ) (t u : J → P) (n : ℕ) (j : J) : P :=
  t j - tiny n s • u j

theorem adjusted (s : ℕ) (t u : J → P) (n : ℕ) (j : J) :
    tier n s • adjust s t u n j = tier n s • t j - u j := by
  rw [adjust, smul_sub, smul_smul, tier_tiny, one_smul]

theorem distinct_adjust [Finite J] {s : ℕ} (hs : 1 ≤ s) {t : J → P}
    (ht : Injective t) (u : J → P) : Distinct (adjust s t u) := by
  have h : Tendsto (fun n => tier n s) atTop atTop :=
    tendsto_atTop.mpr (fun b => (eventually_tier b).mono (fun n hn =>
      hn.trans (tier_mono n hs)))
  refine distinct_limit (fun k => ?_) ht
  simpa only [adjust, tiny, Pi.inv_apply, zero_smul, sub_zero] using
    (tendsto_const_nhds (x := t k)).sub
      (h.inv_tendsto_atTop.smul (tendsto_const_nhds (x := u k)))

/-! ## Layout motion -/

def target (L : Layout d) (b : Fin L.n) (n : ℕ) (z : Z) : Z :=
  scaled (tier n 4) (L.h b) z

theorem target_real (L : Layout d) (b : Fin L.n) (n : ℕ) (x : P) :
    target L b n (ofReal x) = ofReal (L.model (resolution n) b x) :=
  scaled_real ..

theorem target_cd (L : Layout d) (b : Fin L.n) (n : ℕ) :
    ContDiff ℂ ω (target L b n) := by
  unfold target scaled
  exact ((cd_act _).comp (contDiff_id.const_smul _)).const_smul _

theorem fits_target (L : Layout d) (b : ι → Fin L.n) {R : ℝ} (hr : 0 ≤ R)
    {z : ι → Z} (hz : ∀ i, ‖z i‖ ≤ R) :
    Fits 4 (fun n i => target L (b i) n (z i)) := by
  choose m hm using fun k => Modest.exists_bound (L.h k)
  obtain ⟨B, hB⟩ := (finite_range m).bddAbove
  obtain ⟨C, hc, ctrl⟩ := controls_act d B R
  exact ⟨C, hc, Eventually.of_forall fun n => box_points fun i =>
    (ctrl ((hm (b i)).mono (hB (mem_range_self _)))).scaled_norm (tier_pos ..)
      ((hz i).trans (le_mul_of_one_le_right hr (one_tier ..)))⟩

-- From distinct tagged centers to the desired chart centers with one segment.
theorem place_centers (hd : 2 ≤ d) (L : Layout d) (b : ι → Fin L.n)
    {c : Fin L.n → P} (hc : Injective c) {R : ℝ} (hr : 0 ≤ R)
    {z : ι → Z} (hz : ∀ i, ‖z i‖ ≤ R) :
    Goes 4 (fun n i => z i + offsetAt n 4 (c (b i)))
      (fun n i => target L (b i) n (z i)) := by
  intro D
  obtain ⟨A, ha, bound⟩ := finite_bound (fun k => ‖c k‖)
  obtain ⟨w, F, hf, hw⟩ := layout_word hd (4 + (D + 1)) L hc
  obtain ⟨B, hB⟩ := Modest.exists_bound w
  obtain ⟨C, hC, seg⟩ :=
    segment_can (d := d) (ι := ι) 4 D B (show 0 ≤ R + A by est [hr, ha])
  refine ⟨D + 1, Nat.le_succ D, C, hC, ?_⟩
  filter_upwards [seg, eventually_tier R, high_contact 4 (D + 1) d (zero_le_one.trans hf)]
    with n seg hn gain
  refine (seg (box_points ?_) hB ?_).mono (fun g => g) le_rfl le_rfl (by est [hC])
  · intro i
    rw [add_mul]
    refine (norm_add_le ..).trans (add_le_add ((hz i).trans
      (le_mul_of_one_le_right hr (one_tier ..))) ?_)
    rw [offsetAt, norm_ofReal, norm_smul, Real.norm_eq_abs,
      abs_of_pos (tier_pos ..), mul_comm A]
    exact mul_le_mul_of_nonneg_left (bound _) (tier_pos ..).le
  · rw [run_points]
    rintro i _ rfl
    simp only [mem_halo_points, target, scaled]
    rw [smul_add, offsetAt, ofReal_smul,
      inv_smul_smul₀ (tier_pos ..).ne']
    have he : ‖(tier n 4)⁻¹ • z i‖ ≤ tiny n 1 := by
      apply unit_bound (tier_pos ..)
      change _ ≤ slip n 4
      rw [slip_succ n 3]
      exact (hz i).trans (hn.trans (tier_mono n (by decide)))
    obtain ⟨he', hg⟩ := gain _ he
    exact hg (hw _ he')

theorem placement_scale (ha : KickApprox) (hd : 2 ≤ d) (L : Layout d)
    {u : Fin L.n → P} {r : ℝ} (hr : 0 < r)
    (hu : Pairwise (fun i k => 2 * r < dist (u i) (u k))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {α : Type} (b : α → Fin L.n) (z : α → Z),
      (∀ i, ∃ x : P, ‖x‖ ≤ r ∧ dist (z i) (ofReal x) ≤ ρ) →
      Goes 4 (fun _ i => z i + ofReal (u (b i))) (fun n i => target L (b i) n (z i)) ∧
        Fits 4 (fun n i => target L (b i) n (z i)) := by
  obtain ⟨c, hc⟩ := inject_points hd (Fin L.n)
  let K (_ : Fin L.n) : Set P := closedBall 0 r
  have hK : ∀ i, IsPatch (K i) := fun _ => (disk_shell hr le_rfl).patch ()
  have sep : ∀ i k, i ≠ k → ∀ x ∈ K i, ∀ y ∈ K k, x + u i ≠ y + u k := by
    intro i k hik x hx y hy e
    exact seed_ne (hu hik) (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy) e
  obtain ⟨ρ, hρ, tag⟩ := tag_patches ha hd (by decide : 3 ≤ 4) hK u sep id
    (distinct_adjust (by decide : 1 ≤ 4) hc u)
  refine ⟨ρ, hρ, ?_⟩
  intro α b z hz
  have bound (i) : ‖z i‖ ≤ r + ρ := by
    obtain ⟨x, hx, hd⟩ := hz i
    exact (norm_le_norm_add_dist ..).trans (add_le_add ((norm_ofReal x).le.trans hx) hd)
  have hR := add_nonneg hr.le hρ.le
  refine ⟨Goes.trans ?_ (place_centers hd L b hc hR bound), fits_target L b hR bound⟩
  have eq : tagged 4 (id ∘ b) (adjust 4 c u) (fun _ i => z i + ofReal (u (b i))) =
      fun n i => z i + offsetAt n 4 (c (b i)) := by
    funext n i
    rw [tagged, id_comp, adjusted, ofReal_sub, add_assoc, add_sub_cancel, offsetAt]
  rw [← eq]
  apply tag
  intro i
  obtain ⟨x, hx, hd⟩ := hz i
  exact ⟨x, mem_closedBall_zero_iff.mpr hx, by rw [ofReal_add, dist_add_right]; exact hd⟩

/-! ## Full placement across the lanes -/

variable {I : Type} {L : Layout d}

theorem fits_tagged [Finite J] {y : ℕ → ι → Z}
    (hy : Fits 4 y) (p : ι → J) (t : J → P) :
    Fits 8 (tagged 8 p (fun _ => t) y) := by
  obtain ⟨R, hr, hy⟩ := hy
  obtain ⟨B, hb, ht⟩ := finite_bound (fun k => ‖t k‖)
  refine ⟨R + B, by est [hr, hb], ?_⟩
  filter_upwards [hy] with n hy
  apply box_points
  intro i
  rw [add_mul, tagged]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · have he : y n i ∈ points (y n) i := rfl
    exact (hy he).trans
      (mul_le_mul_of_nonneg_left (tier_mono n (by decide)) (zero_le_one.trans hr))
  · rw [norm_ofReal, norm_smul, Real.norm_eq_abs, abs_of_pos (tier_pos ..), mul_comm B]
    exact mul_le_mul_of_nonneg_left (ht _) (tier_pos ..).le

def goalPose (A : Pattern L I J) (a : ι → I) (z : ι → Z) (n : ℕ) (i : ι) : Z :=
  target L (A.role (a i)) n (z i) + ofReal (A.offset (resolution n) (a i))

variable [Finite I] [Finite J]

theorem full_travel (ha : KickApprox) (hd : 2 ≤ d) (A : Pattern L I J)
    (valid : A.Valid) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {α : Type} (a : α → I) (z : α → Z),
      (∀ i, ∃ x ∈ A.patch (a i), dist (z i) (ofReal x) ≤ ρ) →
      Goes 8 (fun _ i => z i + ofReal (A.seed (a i))) (goalPose A a z) ∧
        Fits 8 (goalPose A a z) := by
  obtain ⟨r, hr, bound, berths⟩ := valid.berths
  obtain ⟨ρ, hρ, packet⟩ := placement_scale ha hd L hr berths
  obtain ⟨σ, hσ, tag⟩ := tag_patches ha hd (by decide : 3 ≤ 8)
    valid.patches A.seed (fun _ _ h => valid.separate h) A.lane
    (distinct_adjust (by decide : 1 ≤ 8) valid.lanes A.bay)
  refine ⟨min ρ σ, lt_min hρ hσ, ?_⟩
  intro α a z hz
  let b := A.role ∘ a
  let j := A.lane ∘ a
  obtain ⟨base, fit⟩ := packet b z (fun i => by
    obtain ⟨x, hx, he⟩ := hz i
    exact ⟨x, bound _ _ hx, he.trans (min_le_left ..)⟩)
  have tags : Distinct (fun _ => A.tag) :=
    distinct_limit (fun _ => tendsto_const_nhds) valid.lanes
  have lift := base.lift hd (by decide : 4 + 2 ≤ 8) j fit tags
  have goal : goalPose A a z =
      tagged 8 j (fun _ => A.tag) (fun n i => target L (b i) n (z i)) := rfl
  rw [goal]
  refine ⟨Goes.trans ?_ lift, fits_tagged fit j _⟩
  have eq : tagged 8 j (adjust 8 A.tag A.bay) (fun _ i => z i + ofReal (A.seed (a i))) =
      tagged 8 j (fun _ => A.tag) (fun _ i => z i + ofReal (A.berth (b i))) := by
    funext n i
    simp only [tagged, adjusted, Pattern.seed, b, j, Function.comp_apply,
      ofReal_add, ofReal_sub, add_assoc, add_sub_cancel]
  rw [← eq]
  apply tag a
  intro i
  obtain ⟨x, hx, he⟩ := hz i
  refine ⟨x, hx, ?_⟩
  rw [ofReal_add, dist_add_right]
  exact he.trans (min_le_right ..)

/-! ## Extraction & Cauchy -/

theorem cauchy (k : ℕ) {ρ M N C : ℝ} (hρ : 0 < ρ) {x : P} {f : P → P} {g : Z → Z}
    (hc : ∀ i : Fin (k + 1), ((i.val : ℝ) / ρ) ^ i.val ≤ C)
    (hN : C * M ≤ N)
    (hg : ContDiff ℂ ω g) (he : ∀ y, g (ofReal y) = ofReal (f y))
    (hb : ∀ z, dist z (ofReal x) ≤ ρ → ‖g z‖ ≤ M) :
    CBound k f x N := by
  have h : ABound ρ f x M :=
    ABound.of_hol ⟨fun _ _ => hg.contDiffAt.analyticAt,
      fun z hz => hb z (mem_ball.mp hz).le⟩ (fun y _ => he y)
  exact ⟨h.contDiffAt hρ, fun i hi =>
    (h.norm_iteratedFDeriv_le hρ i).trans ((mul_le_mul_of_nonneg_right
      (hc ⟨i, Nat.lt_succ_of_le hi⟩) (h.nonneg hρ)).trans hN)⟩

theorem approximate (ha : KickApprox) (hd : 2 ≤ d)
    (A : Pattern L I J) (valid : A.Valid) (k D : ℕ) :
    ∃ B, ∀ᶠ n in atTop, ∃ w, Budget n B w ∧ Approx A k D n w := by
  obtain ⟨ρ, hρ, full⟩ := full_travel ha hd A valid
  -- Index the entire collar.
  let α := { q : I × Z // ∃ x ∈ A.patch q.1, dist q.2 (ofReal x) ≤ ρ }
  let a (i : α) := i.val.1
  let z (i : α) := i.val.2
  obtain ⟨travel, fit⟩ := full a z (fun i => i.property)
  obtain ⟨B, extract⟩ := travel.extract fit (D + 1)
  obtain ⟨C, -, hc⟩ := finite_bound (fun i : Fin (k + 1) => ((i.val : ℝ) / ρ) ^ i.val)
  refine ⟨B, ?_⟩
  filter_upwards [extract, eventually_tier C] with n ⟨w, hw, ew⟩ hn
  refine ⟨w, hw, ?_, ?_⟩
  · intro i x hx
    let t := A.offset (resolution n) i
    let g (y : Z) := act w (y + ofReal (A.seed i)) -
      (target L (A.role i) n y + ofReal t)
    have hg : ContDiff ℂ ω g :=
      ((cd_act w).comp (contDiff_id.add contDiff_const)).sub
        ((target_cd ..).add contDiff_const)
    refine cauchy k hρ hc (tiny_gain hn (Nat.lt_succ_self D)) hg ?_ ?_
    · intro y
      unfold g t
      rw [← ofReal_add, act_real, target_real, ← ofReal_add, ← ofReal_sub,
        add_comm (L.model ..), ← sub_sub, sub_eq_add_neg _ (A.offset ..)]
    · intro y hy
      unfold g
      rw [← dist_eq_norm]
      exact (ew ⟨(i,y), x, hx, hy⟩).1
  · intro i x hx v hv
    have hg : ContDiff ℂ ω (fun y => act v (y + ofReal (A.seed i))) :=
      (cd_act v).comp (contDiff_id.add contDiff_const)
    exact cauchy k hρ hc (tier_gain hn (by decide : 9 < 10)) hg
      (fun y => by rw [← ofReal_add, act_real])
      (fun y hy => (ew ⟨(i,y), x, hx, hy⟩).2 v hv)

end

public theorem jobs (ha : KickApprox) : Exec.Job.Jobs := by
  have h : Approximation := by
    intro d hd L I J _ _ A valid
    exact approximate ha hd A valid
  exact @jobs_of h.placement motions

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Place
