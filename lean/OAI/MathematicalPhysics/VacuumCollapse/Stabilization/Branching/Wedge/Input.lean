module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabRegDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeTaped
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge

open scoped Names

open_stabilization_methods

/-!
# Inputs for linear wedge regularity

We allow any actual solution on the whole time axis with suitable estimates
for its drive (force, rates, tape) and for its readings on the seam. Also
given here: criteria for these estimates in the periodic and twisted cases.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Wedge
open Branching.Stab SmoothBranching.Stab SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.Weyl.Fast

variable [Tracks] {θ : Turf}

structure WInput (B : Budget) (τ : Hy (Take θ)) (lo : Hy ℝ)
    (s : Hy (Song θ)) (A : Hy (ℝ → ℝ)) : Prop where
  breath : Breath τ.rates.κ A
  flows : Ev (τ.Flows s)
  /-- Mid-level estimate on the seam. We use the seam at zero of each
  integer shift to make twisted criteria very simple. -/
  seam (n : Hy ℤ) : τ.slice 0 (Song.shift τ.P n s) ≲g[B, stGauge θ θ.mid] A (n * τ.P)
  per : Ev (s.force.Per Set.univ)
  force (x : Hy (V 4)) : AllJetAt B (A (x 0)) s.force.uncurry x
  rates (t : Hy ℝ) : ‖s.rates‖ ≲[B] A t
  tape : Taped B τ.rates lo (tab θ τ.P τ.rates A) s.tape

omit [Tracks] in
lemma enlarge_bound {B : Budget} {x y C : Hy ℝ}
    (hc : Ev (0 < C)) (hbig : 1 ≺[B] C) (h : x ≲[B] y) :
    x ≲[Budget.base] C * y := by
  obtain ⟨K, hk, _, h⟩ := h
  have hkc : Ev (K ≤ C) := by
    by_contra hle
    apply hbig
    refine .trans (.of_le (hc.mono le_of_lt) ((ev_not.mpr hle).mono not_le.mp |>.mono le_of_lt))
      (B.bound_one.mpr hk)
  apply Budget.Bound.of_abs_le
  filter_upwards [h, hkc, hc] with _ h hkc hc
  rw [abs_mul, abs_of_pos hc]
  exact h.trans (mul_le_mul_of_nonneg_right hkc (abs_nonneg _))

namespace WInput

variable {B B' : Budget} {τ : Hy (Take θ)} {lo : Hy ℝ} {A : Hy (ℝ → ℝ)}
variable {s : Hy (Song θ)}

lemma mono (h : WInput B τ lo s A) {A' : Hy (ℝ → ℝ)}
    (hA : Breath τ.rates.κ A') (hle : ∀ t : Hy ℝ, A t ≲[B] A' t) :
    WInput B τ lo s A' :=
  { h with
    breath := hA
    seam := fun n => (h.seam n).trans (hle _)
    force := fun x => (h.force x).mono (hle _)
    rates := fun t => (h.rates t).trans (hle _)
    tape := h.tape.mono (fun _ t => (hle t).mul .rfl) }

lemma weaken (h : WInput B τ lo s A) (hle : B ≤ B') :
    WInput B' τ lo s A :=
  { h with
    seam := fun n => (h.seam n).mono hle
    force := fun x => (h.force x).mono_budget hle
    rates := fun t => (h.rates t).mono hle
    tape := h.tape.weaken hle }

/-- The amplitude has absorbed any budgeted loss if scaled up by `C` this large. -/
lemma enlarge (h : WInput B τ lo s A)
    {C : Hy ℝ} (hc : Ev (0 < C)) (hbig : 1 ≺[B] C) :
    WInput .base τ lo s (fun t => C * A t) := by
  refine { h with
    breath := h.breath.mul hc
    seam := ?_
    force := fun x k => ⟨(h.force x k).cd, enlarge_bound hc hbig (h.force x k).bound⟩
    rates := fun t => enlarge_bound hc hbig (h.rates t)
    tape := { h.tape with size := ?_ } }
  · intro n
    obtain ⟨r, hr, h⟩ := h.seam n
    exact ⟨r, hr, enlarge_bound hc hbig h⟩
  · intro k j t
    simpa only [tab, mul_assoc] using enlarge_bound hc hbig (h.tape.size k j t)

lemma plays (h : WInput B τ lo s A) : Ev (τ.Plays s) := by
  filter_upwards [h.flows, (h.seam 0).mem] with _ h hm
  exact ⟨h, by simpa only [Song.shift_zero] using hm⟩

section
omit [Tracks]

lemma shift_periodic {s : Song θ} {P : ℝ} (hs : Song.shift P 1 s = s) (n : ℤ) :
    Song.shift P n s = s := by
  induction n using Int.induction_on with
  | zero => exact Song.shift_zero ..
  | succ _ ih => rw [← Song.shift_shift, hs, ih]
  | pred n ih =>
    rw [← hs, Song.shift_shift, sub_add_cancel, ih, hs]

lemma shift_echo {s : Cx (Song θ)} {P : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hs : Cx.map (Song.shift P 1) s = z • s) (n : ℤ) (w : ℂ) :
    Song.shift P n (s w) = s (w * z ^ n) := by
  have he (w : ℂ) : Song.shift P 1 (s w) = s (w * z) := DFunLike.congr_fun hs w
  induction n using Int.induction_on generalizing w with
  | zero => simp
  | succ _ ih =>
    rw [add_comm, ← Song.shift_shift, ih, he, add_comm, zpow_add₀ hz, zpow_one, mul_assoc]
  | pred n ih =>
    rw [← div_mul_cancel₀ w hz, ← he, Song.shift_shift, sub_add_cancel, ih,
      div_mul_cancel₀ w hz, zpow_sub₀ hz, zpow_one, div_mul_eq_mul_div, mul_div_assoc]

end

lemma of_zero_force (hA : Breath τ.rates.κ A) (hf : Ev (τ.Flows s))
    (hs : ∀ n : Hy ℤ, τ.slice 0 (Song.shift τ.P n s) ≲g[B, stGauge θ θ.mid] A (n * τ.P))
    (hz : Ev (s.force = 0))
    (hr : ∀ t : Hy ℝ, ‖s.rates‖ ≲[B] A t)
    (ht : Taped B τ.rates lo (tab θ τ.P τ.rates A) s.tape) : WInput B τ lo s A := by
  refine ⟨hA, hf, hs, ?_, fun _ => AllJetAt.zero.congr ?_, hr, ht⟩
  · filter_upwards [hz] with _ hz
    rw [hz]
    exact fun _ _ => .zero
  · filter_upwards [hz] with _ hz
    rw [hz]
    exact .rfl

lemma of_periodic (hκ : Ev (0 ≤ τ.rates.κ)) (hf : Ev (τ.Flows s))
    (he : Ev (Song.shift τ.P 1 s = s))
    (hs : τ.slice 0 s ≲g[B, stGauge θ θ.mid] 1)
    (hz : Ev (s.force = 0)) (hr : ‖s.rates‖ ≲[B] 1)
    (ht : Taped B τ.rates lo 1 s.tape) : WInput B τ lo s 1 :=
  .of_zero_force (.one hκ) hf
    (fun n => hs.congr (he.mono fun he => by rw [shift_periodic he])) hz
    (fun _ => hr) (ht.to_tab hκ)

/-- In particular for ordinary periodic plays. -/
lemma of_periodic_play {τ : Take θ} {s : Song θ} {lo Q : ℝ}
    (hκ : 0 ≤ τ.rates.κ) (hf : τ.Plays s)
    (he : Song.shift τ.P 1 s = s) (hz : s.force = 0) (hQ : 0 < Q)
    (hb : tsupport (s.tape 0) ⊆ Page.box Q) (hc : Clears τ.rates lo (s.tape 0)) :
    WInput .base τ lo s 1 := by
  refine .of_periodic (.of_forall hκ) (.of_forall hf.1) (.of_forall he) ?_ (.of_forall hz)
    (.const ‖s.rates‖) ?_
  · obtain ⟨r, hr⟩ := hf.2
    exact ⟨r, .of_forall hr, .const r⟩
  · have h : s.tape = fun _ => s.tape 0 := by
      funext n
      simpa using congrArg (fun t => t.tape 0) (shift_periodic he n)
    rw [h]
    exact Taped.const τ.rates lo hQ _ hb hc

/-! ### Twisted seam criterion -/

section
omit [Tracks]

variable {w : Hy ℂ} {r : Hy ℝ}

private lemma re_bound (h : ‖w‖ ≲[B] r) : w.re ≲[B] r :=
  .trans (.of_abs_le (.of_forall ((Complex.abs_re_le_norm w).trans (le_abs_self _)))) h

private lemma im_bound (h : ‖w‖ ≲[B] r) : w.im ≲[B] r :=
  .trans (.of_abs_le (.of_forall ((Complex.abs_im_le_norm w).trans (le_abs_self _)))) h

private lemma mul_bound {z : Hy ℂ} (h : ‖w‖ ≲[B] 1)
    (g : ‖z‖ ≲[B] r) : ‖w * z‖ ≲[B] r := by simpa using h.mul_left g

private lemma cx_gauge {E : Type} [AddCommGroup E] [Module ℝ E]
    {f : Hy (Cx E)} {p : Gauge E} (hp : p.Valid)
    (hf : ∀ w : ℂ, f w ≲g[B, p] 1) (hw : ‖w‖ ≲[B] r) :
    f w ≲g[B, p] r := by
  have h := hp.evValid.sub
    (hp.evValid.smul (re_bound hw) (hf 1))
    (hp.evValid.smul (im_bound hw) (hf (-Complex.I)))
  simp only [mul_one] at h
  exact h.congr (.of_forall (Cx.formula _ _).symm)

end

section

variable {s : Hy (Cx (Song θ))} {w z : Hy ℂ}

lemma echo_seam (hg : (stGauge θ θ.mid).Valid)
    (hz : Ev (z ≠ 0)) (he : Ev (Cx.map (Song.shift τ.P 1) s = z • s))
    (hs : ∀ w : ℂ, τ.slice 0 (s w) ≲g[B, stGauge θ θ.mid] 1)
    (hw : ‖w‖ ≲[B] 1) (n : Hy ℤ) {a : Hy ℝ} (ha : ‖z ^ n‖ ≲[B] a) :
    τ.slice 0 (Song.shift τ.P n (s w)) ≲g[B, stGauge θ θ.mid] a := by
  refine (cx_gauge (f := Cx.map (τ.slice 0) s) hg hs (mul_bound hw ha)).congr ?_
  filter_upwards [hz, he] with _ hz he
  rw [shift_echo hz he]
  rfl

omit [Tracks] in
lemma echo_tape {cost : Hy (ℤ → ℝ → ℝ)}
    (hz : Ev (z ≠ 0)) (he : Ev (Cx.map (Song.shift τ.P 1) s = z • s))
    (hs : ∀ k : ℕ, ∀ w : ℂ, Weyl.size k ((s w).tape 0) ≲[B] 1)
    {Q : ℝ} (hQ : 0 < Q)
    (hb : Ev (∀ w, tsupport ((s w).tape 0) ⊆ Page.box Q))
    (hc : Ev (∀ w, Clears τ.rates lo ((s w).tape 0)))
    (ha : ∀ n : Hy ℤ, ∀ t : Hy ℝ, ‖z ^ n‖ ≲[B] cost n t) (hw : ‖w‖ ≲[B] 1) :
    Taped B τ.rates lo cost (s w).tape := by
  have hshift : Ev (∀ n, (s w).tape n = (s (w * z ^ n)).tape 0) := by
    filter_upwards [hz, he] with _ hz he n
    simpa using congrArg (fun t => t.tape 0) (shift_echo hz he n w)
  refine ⟨⟨Q, hQ, ?_⟩, ?_, fun k n t => ?_⟩
  · filter_upwards [hb, hshift] with _ hb hshift n
    rw [hshift]
    apply hb
  · filter_upwards [hc, hshift] with _ hc hshift n
    rw [hshift]
    apply hc
  · let tape0 : Song θ →ₗ[ℝ] Page :=
      (LinearMap.proj 0).comp (Drive.tape.comp Song.drive)
    have hf : ∀ w : ℂ, (Cx.map tape0 s) w ≲g[B, Page.gauge k] 1 :=
      fun w => ⟨_, .of_forall le_rfl, hs k w⟩
    obtain ⟨r, hr, h⟩ := cx_gauge (Page.gauge_valid k) hf (mul_bound hw (ha n t))
    refine .trans (.of_le (.of_forall (Weyl.size_nonneg ..)) ?_) h
    filter_upwards [hshift, hr] with _ hshift hr
    rw [hshift]
    exact hr

omit [Tracks]

lemma echo_force (hP : Ev (0 < τ.P)) (hp : τ.P ≲ 1)
    (hz : Ev (z ≠ 0)) (he : Ev (Cx.map (Song.shift τ.P 1) s = z • s))
    (hA : Steady A) (ha : ∀ n : Hy ℤ, ‖z ^ n‖ ≲[B] A (n * τ.P))
    (hf : ∀ w : ℂ, ∀ x : Hy (V 4), Ev (x 0 ∈ Set.Icc 0 τ.P) →
      AllJetAt B 1 (s w).force.uncurry x)
    (hw : ‖w‖ ≲[B] 1) (x : Hy (V 4)) :
    AllJetAt B (A (x 0)) (s w).force.uncurry x := by
  obtain ⟨n, hn⟩ : ∃ n : Hy ℤ, Ev (x 0 - n * τ.P ∈ Set.Icc 0 τ.P) := by
    suffices Ev (∃ n : ℤ, x 0 - n * τ.P ∈ Set.Icc 0 τ.P) from ev_exists.mp this
    filter_upwards [hP] with _ hP
    obtain ⟨n, h⟩ := existsUnique_sub_zsmul_mem_Ico hP (x 0) 0 |>.exists
    simpa using (show ∃ n : ℤ, x 0 - n • τ.P ∈ Set.Icc 0 (0 + τ.P) from
      ⟨n, Set.Ico_subset_Icc_self h⟩)
  let v : Hy ℂ := w * z ^ n
  have hv : ‖v‖ ≲[B] A (x 0) := by
    have ht : x 0 - n * τ.P ≲ 1 :=
      .trans (.of_le (hn.mono fun h => h.1) (hn.mono fun h => h.2)) hp
    exact mul_bound hw ((ha n).trans
      (B.of_bound (hA.ratio _ _ (by simpa only [neg_sub] using ht.neg))))
  let d : Hy (V 4) := tx (-(n * τ.P)) 0
  have ht : Ev ((d + x) 0 ∈ Set.Icc 0 τ.P) := by simpa [d, sub_eq_neg_add] using hn
  have h := ((hf 1 (d + x) ht).const_smul (re_bound hv)).sub
    ((hf (-Complex.I) (d + x) ht).const_smul (im_bound hv))
  simp only [mul_one] at h
  refine (h.comp_add_left d).congr ?_
  filter_upwards [hz, he] with _ hz he
  apply Filter.Eventually.of_forall
  intro y
  have h := congrArg (fun t => t.force.uncurry (d + y))
    ((shift_echo hz he n w).trans (Cx.formula _ _))
  change (s w).force ((d + y) 0 + n * τ.P) (sp (d + y)) = _ at h
  have ht : (d + y) 0 + n * τ.P = y 0 := by simp [d]
  have hs : sp (d + y) = sp y := by
    ext i
    change (d + y) i.succ = y i.succ
    simp [d]
  rw [ht, hs] at h
  exact h

end

end WInput

omit [Tracks] in
lemma echo_exp {z : ℂ} {P : ℝ} (hz : z ≠ 0) (hP : P ≠ 0) (n : ℤ) :
    ‖z ^ n‖ = Real.exp (Real.log ‖z‖ / P * (n * P)) := by
  rw [norm_zpow, mul_comm (n : ℝ), ← mul_assoc, div_mul_cancel₀ _ hP, mul_comm,
    ← Real.log_zpow, Real.exp_log (zpow_pos (norm_pos_iff.mpr hz) _)]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge
