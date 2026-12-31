module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Global.Para
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.SeamLoom
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.SeamAffordable
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring.WiringAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Wave
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.AlmanacHome
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.AlmanacCabinet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Cooling
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

/-!
# Feeding the global regularity argument

We first obtain renewal inputs for the global regularity argument.
Here we construct an admissible seam step and its cold variant, for the telescope.
The cutoffs are ordinary (standard), including a fixed high-pass threshold chosen by
underspill. This keeps the low-pass error smoothing at limited prices, uniformly as
the actual medium varies near reference.

Then we establish the low field and environment estimates.
For songs we first use seam estimates to get the mid level on the
remainder on all slices, and global low estimates; then these feed back
into estimates for the environment variation.
Finally, apply the preceding results to discharge `BaseAPI`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

namespace Branching.Wedge.Global
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Wedge
open Set Filter Branching.Stab SmoothBranching.Stab Branching.Ultra SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ

open scoped ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast

sb_fix_matrix

variable {θ : Turf}

open Branching.Micro SmoothBranching.Micro
open scoped Topology

/-! ## Renewal for the telescope -/

section
local notation "B" => OBd Budget.base
local notation "w" => waveWt

variable {I : Type} [Fintype I]

open SmoothBranching.He Bridge

namespace Tuner

/-! ### Smooth walls and inward high-passes -/

section
open SmoothBranching.Extensions

variable {χ : V 3 → ℝ} (hχ : Fence univ χ)
include hχ

private lemma per : TPer (fun x => (χ x : ℂ)) :=
  fun x k => congrArg Complex.ofReal (hχ.per x k)

private lemma smooth : ContDiff ℝ ∞ (fun x => (χ x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hχ.smooth

private lemma maps (n : ℕ) : Maps (sob n) (sob n) (mulOp (fun x => (χ x : ℂ))) := by
  have hd : ContDiff ℝ n (fun x => (χ x : ℂ)) := (smooth hχ).of_le (by exact_mod_cast le_top (α := ℕ∞))
  have hp : TPer (jnorm n (fun x => (χ x : ℂ))) := by
    intro x k
    rw [← jnorm_comp_add_right]
    congr! 2
    exact per hχ _ k
  obtain ⟨C, hc⟩ := hp.exists_bound hd.continuous_jnorm
  exact ⟨_, bd_mulOp_sob_nat n (per hχ) hd fun l hl x =>
    (norm_pds_le_jnorm hd.contDiffAt hl).trans ((le_abs_self _).trans (hc x))⟩

omit hχ in
def Stage (s : ℝ) : Prop := 20 ≤ s ∧ ∃ n : ℕ, s = (n : ℝ)

omit hχ in
lemma stage_twenty : Stage 20 := ⟨le_rfl, 20, by norm_num⟩

variable [ParaAPI]

omit [Fintype I] in
lemma wall_maps {s : ℝ} (hs : Stage s) : Maps (w s) (w s) (wall χ : DeckOp I) := by
  obtain ⟨hs,n,rfl⟩ := hs
  have h1 : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by linarith)
  obtain ⟨_,h⟩ := maps hχ n
  obtain ⟨_,g⟩ := maps hχ (n-1)
  rw [Nat.cast_sub h1, Nat.cast_one] at g
  exact ⟨_, bd_wave (h.component I) (g.component I)⟩

omit [Fintype I]

variable {Ω : Set (V 3)} {x : Tape I}

omit [ParaAPI] hχ in
lemma summable_pr (hx : Fits (w 20) x) (i : Bool × I) : Summable (pr i x) :=
  ((hx.wmono (vsob_le_waveWt _)).pr i).summable_sob (by norm_num)

omit hχ in
lemma vanished (hx : Fits (w 20) x) (ho : TorOpen Ω) :
    Vanish Ω x ↔ ∀ i, ∀ y ∈ Ω, synth (pr i x) y = 0 := by
  unfold Vanish
  refine forall_congr' fun i => ?_
  have hi := gone_analyze_iff ho (tper_synth _) (continuous_synth (summable_pr hx i))
  rw [analyze_synth (summable_pr hx i)] at hi
  exact hi

lemma synth_wall (hx : Fits (w 20) x) (i : Bool × I) (y) :
    synth (pr i (wall χ x)) y = χ y * synth (pr i x) y := by
  have hs := summable_pr hx i
  have hf := (smooth hχ).continuous
  have hm : pr i (wall χ x) = analyze ((fun y => (χ y : ℂ)) * synth (pr i x)) :=
    mulOp_eq_analyze (memLp_tvol hf _) hs
  have hv := summable_pr ((wall_maps hχ stage_twenty).ap hx) i
  rw [hm] at hv ⊢
  rw [synth_analyze _ (hf.mul (continuous_synth hs)) hv]
  · rfl
  · exact fun _ _ => congrArg₂ (· * ·) (per hχ ..) (tper_synth ..)

lemma vanish_wall (hx : Fits (w 20) x) (ho : TorOpen Ω)
    (hv : Vanish Ω x) : Vanish Ω (wall χ x) := by
  rw [vanished ((wall_maps hχ stage_twenty).ap hx) ho]
  intro i y hy
  rw [synth_wall hχ hx, (vanished hx ho).mp hv i y hy, mul_zero]

end

section
omit [Fintype I]
variable [ParaAPI] (st : Stencil 3) (n : ℕ) {m : ℕ} (hm : 0 < m)
include hm

lemma avg_maps {l h : ℝ} (hle : l ≤ h) :
    Maps (w l) (w h) (st.avgSmooth n m : DeckOp I) :=
  let ⟨_,_,h₀⟩ := st.bd_avgSmooth hle
  let ⟨_,_,h₁⟩ := st.bd_avgSmooth (sub_le_sub_right hle (1:ℝ))
  ⟨_, bd_wave (h₀ I n hm) (h₁ I n hm)⟩

lemma hp_maps (s : ℝ) : Maps (w s) (w s) (HP st n m : DeckOp I) :=
  Maps.id.sub (avg_maps st n hm le_rfl)

end

lemma Stage.nonneg {s} (hs : Stage s) : 0 ≤ s := le_trans (by norm_num) hs.1

end Tuner
open Tuner

namespace Rig

variable (D : Rig θ)

def raw (l : LCField I) (n m : ℕ) : DeckOp I :=
  D.flow l 0 D.P ∘ₗ HP D.st n m

def step (χ : V 3 → ℝ) (l : LCField I) (n m : ℕ) : DeckOp I :=
  wall χ ∘ₗ D.raw l n m

def port (d : ℝ) := Real.exp (-D.κmax * D.P) * d

def Covers (τ : Take θ) (χ : V 3 → ℝ) : Prop :=
  ∀ y ∈ D.zone τ 0 0, χ y = 1

def Targets (τ : Take θ) (σ : V 3 → ℝ) (d : ℝ) : Prop :=
  ∀ y ∈ D.zone τ 0 0, y ∉ D.zone τ 0 d → σ y = 1

variable {D}

namespace OK

variable {τ : Take θ} {l : LCField I} (h : D.OK τ l) {d : ℝ}
include h

lemma shrink_mem : shrink D τ ∈ Ioc 0 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by simpa using h.κ.le) h.P_pos.le)⟩

lemma shrinks (hd : d ∈ D.total) : shrink D τ * d ≤ d :=
  mul_le_of_le_one_left hd.1 h.shrink_mem.2

lemma shrink_total (hd : d ∈ D.total) : shrink D τ * d ∈ D.total :=
  ⟨mul_nonneg h.shrink_mem.1.le hd.1, (h.shrinks hd).trans hd.2⟩

lemma port_le (hd : d ∈ D.band) : D.port d ≤ shrink D τ * d :=
  mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h.κ_le) h.P_pos.le)) hd.1.le

lemma port_mem (hd : d ∈ D.band) : D.port d ∈ D.band :=
  ⟨mul_pos (Real.exp_pos _) hd.1,
    (h.port_le hd).trans (h.shrink_total (Ioc_subset_Icc_self hd)).2⟩

lemma covers {χ : V 3 → ℝ} (hχ : Fence univ χ) (hc : ∀ x ∈ Ha.ki, χ x = 1) :
    D.Covers τ χ := by
  rintro y hy
  obtain ⟨k,hk⟩ := mem_replicate.mp hy
  rw [dip_zero] at hk
  have hi := h.ki hk
  simp only [sp_tx] at hi
  rw [← hχ.per y k, hc _ hi]

variable [ParaAPI] {χ σ : V 3 → ℝ} {x : Tape I} {s : ℝ}

lemma mute (hd : d ∈ D.total) (hx : Fits (w 20) x) :
    D.cut τ 0 d x = 0 ↔ Vanish (D.zone τ 0 d) x :=
  (h.inward hd 0).extend_eq_zero_iff (distrib hx)

lemma cut_wall (hd : d ∈ D.total) (hχ : Fence univ χ) (hc : D.Covers τ χ)
    (hx : Fits (w 20) x) :
    D.cut τ 0 d (wall χ x) = D.cut τ 0 d x := by
  rw [← sub_eq_zero, ← map_sub]
  apply (h.inward hd 0).extend_zero
  rw [vanished (((wall_maps hχ stage_twenty).ap hx).sub hx) (h.inward hd 0).torOpen]
  intro i y hy
  rw [map_sub, map_sub, Pi.sub_apply, synth_wall hχ hx, hc _ (h.zone_anti 0 hd.1 hy)]
  simp

lemma cut_target (hd : d ∈ D.total) (hσ : Fence univ σ) (ht : D.Targets τ σ d)
    (hx : Fits (w 20) x) (hv : Vanish (D.zone τ 0 d) x) :
    D.cut τ 0 0 (wall σ x) = D.cut τ 0 0 x := by
  rw [← sub_eq_zero, ← map_sub]
  apply (h.inward h.zero 0).extend_zero
  rw [vanished (((wall_maps hσ stage_twenty).ap hx).sub hx) (h.inward h.zero 0).torOpen]
  intro i y hy
  rw [map_sub, map_sub, Pi.sub_apply, synth_wall hσ hx]
  by_cases hu : y ∈ D.zone τ 0 d
  · rw [(vanished hx (h.inward hd 0).torOpen).mp hv i y hu]
    simp
  · rw [ht _ hy hu]
    simp

variable [WaveWPAPI] [WaveGenAPI] (n : ℕ) {m : ℕ} (hm : 0 < m)
include hm

lemma raw_maps (hs : 0 ≤ s) : Maps (w s) (w s) (D.raw l n m) :=
  (h.flow_maps h.P_pos.le hs).comp (hp_maps D.st n hm s)

lemma step_maps (hs : Stage s) (hχ : Fence univ χ) :
    Maps (w s) (w s) (D.step χ l n m) :=
  (wall_maps hχ hs).comp (h.raw_maps n hm hs.nonneg)

lemma error (hd : d ∈ D.total) (hχ : Fence univ χ) (hc : D.Covers τ χ)
    (hx : Fits (w 20) x) :
    D.cut τ 0 d ((D.flow l 0 D.P - D.step χ l n m) x) =
      D.cut τ 0 d (D.flow l 0 D.P (D.st.avgSmooth n m x)) := by
  rw [LinearMap.sub_apply, map_sub, step, LinearMap.comp_apply,
    h.cut_wall hd hχ hc ((h.raw_maps n hm stage_twenty.nonneg).ap hx),
    raw, LinearMap.comp_apply, HP_apply, map_sub, map_sub, sub_sub_cancel]

lemma grows {r t C : ℝ} (hχ : Fence univ χ) (hs : Stage s)
    (hg : Grows D.P r (w s) (w t)
      (wall χ ∘ₗ period D.P s (D.wave l) ∘ₗ HP D.st n m) C) :
    Grows D.P r (w s) (w t) (D.step χ l n m) C := by
  let U := wall χ ∘ₗ period D.P s (D.wave l) ∘ₗ HP D.st n m
  have he x (hx : Fits (w s) x) : U x = D.step χ l n m x :=
    congrArg (wall χ) (h.flow_eq h.P_pos.le hs.nonneg ((hp_maps D.st n hm s).ap hx)).symm
  intro k
  apply (hg k).congr
  change ∀ x, Fits (w s) x → (U ^ k) x = _
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, he _ hx]
    exact ih _ ((h.step_maps n hm hs hχ).ap hx)

variable [WavePhysicalAPI] [MoldStencilAPI]

lemma raw_cone (hd : d ∈ D.total) (hx : Fits (w 20) x)
    (hv : Vanish (D.zone τ 0 (shrink D τ * d)) x) :
    Vanish (D.zone τ 0 d) (D.raw l n m x) := by
  have hz : D.zone τ D.P d = D.zone τ 0 d := by simpa using h.zone_shift 0 d 1
  rw [← hz]
  apply h.cone h.P_pos.le hd
    ((hp_maps D.st n hm 0).ap (hx.wmono (waveWt_mono stage_twenty.nonneg)))
  have hb : back τ d (D.P - 0) = shrink D τ * d := by
    simp [back, shrink, mul_comm]
  rw [hb]
  exact hv.sub (((h.inward (h.shrink_total hd) 0).vanish_avgSmooth n m hv).mono subset_closure)

lemma hotcold (hχ : Fence univ χ)
    (hd : d ∈ D.total) (hx : Fits (w 20) x)
    (hv : D.cut τ 0 (shrink D τ * d) x = 0) :
    D.cut τ 0 d (D.step χ l n m x) = 0 :=
  (h.inward hd 0).extend_zero
    (vanish_wall hχ ((h.raw_maps n hm stage_twenty.nonneg).ap hx) (h.inward hd 0).torOpen
      (h.raw_cone n hm hd hx ((h.mute (h.shrink_total hd) hx).mp hv)))

lemma locality (hχ : Fence univ χ) (hc : D.Covers τ χ)
    (hσ : Fence univ σ) (hd : d ∈ D.band) (ht : D.Targets τ σ d) :
    Discrete.Local D.M.d₀ (shrink D τ) (D.port d) (w 20) (D.cut τ 0)
      (D.step χ l n m) (D.step σ l n m) where
  unit := h.small.le
  shrink := h.shrink_mem
  port := h.port_mem hd
  total hx := ⟨(h.step_maps n hm stage_twenty hχ).ap hx, (h.step_maps n hm stage_twenty hσ).ap hx⟩
  project hd _ hx :=
    ⟨(h.cut_maps hd 0 _).ap hx, (h.inward hd 0).extend_extend (distrib hx)⟩
  rest hd _ hx hv :=
    (h.mute hd hx).mpr (((h.mute h.zero hx).mp hv).mono (h.zone_anti 0 hd.1))
  hot hx hv := h.hotcold n hm hχ h.zero hx (by rwa [mul_zero])
  cold hd _ hx := h.hotcold n hm hσ (Ioc_subset_Icc_self hd) hx
  leak hx hv := by
    have hd' := Ioc_subset_Icc_self hd
    have hv' := h.raw_cone n hm hd' hx
      (((h.mute (Ioc_subset_Icc_self (h.port_mem hd)) hx).mp hv).mono
        (h.zone_anti _ (h.port_le hd)))
    have hx' := (h.raw_maps n hm stage_twenty.nonneg).ap hx
    rw [LinearMap.sub_apply, map_sub, step, step, LinearMap.comp_apply, LinearMap.comp_apply,
      h.cut_wall h.zero hχ hc hx', h.cut_target hd' hσ ht hx' hv', sub_self]

end OK

namespace On

omit [Fintype I] in
private lemma fixed {s t : ℝ} {U : DeckOp I}
    (hu : Maps (w s) (w t) U) : B (w s) (w t) U 1 :=
  let ⟨_,h⟩ := hu; ⟨_, .of_forall h, .const _⟩

variable [ParaAPI] [WaveWPAPI] [WaveGenAPI]
  {τ : Hy (Take θ)} {l : Hy (LCField I)} (h : D.On τ l)
  {s t : ℝ} {χ : V 3 → ℝ}
include h

omit [ParaAPI] in
lemma seam_flow (hs : 0 ≤ s) : B (w s) (w s) (D.flow l 0 D.P) 1 :=
  h.flow_ob (.of_forall (by rw [sub_zero]; exact ⟨h.P_pos.le, le_rfl⟩)) hs

lemma step_ob (n : ℕ) {m} (hm : 0 < m) (hs : Stage s) (hχ : Fence univ χ) :
    B (w s) (w s) (D.step χ l n m) 1 :=
  .of_ap_one fun _ hx => (fixed (wall_maps hχ hs)).ap_one <|
    (h.seam_flow hs.nonneg).ap_one <| (fixed (hp_maps D.st n hm s)).ap_one hx

lemma error (n : ℕ) {m} (hm : 0 < m) (hs : Stage s) (hle : s ≤ t)
    (hχ : Fence univ χ) (hc : Ev (D.Covers τ χ)) (d : Hy ℝ) (hd : Ev (d ∈ D.total)) :
    B (w s) (w t) (D.cut τ 0 d ∘ₗ (D.flow l 0 D.P - D.step χ l n m)) 1 :=
  .of_ap_one fun _ hx =>
    ((h.cut_ob hd 0 t).ap_one ((h.seam_flow (hs.nonneg.trans hle)).ap_one
      ((fixed (avg_maps D.st n hm hle)).ap_one hx))).congr (filter_all _ =>
        ((¡h.ok).error n hm ¡hd hχ ¡hc ((¡hx.fits).wmono (waveWt_mono hs.1))).symm)

lemma growth {r : ℝ} {m n : ℕ} (hm : 0 < m) (hs : Stage s) (hχ : Fence univ χ)
    (hg : Growth .base D.P r (w s) (w t)
      (wall χ ∘ₗ period D.P s (D.wave l) ∘ₗ HP D.st n m)) :
    Growth .base D.P r (w s) (w t) (D.step χ l n m) :=
  let ⟨_, hc, h'⟩ := hg
  ⟨_, hc, filter_all _ => (¡h.ok).grows n hm hχ hs ¡h'⟩

end On
end Rig

namespace Tuner

private lemma underspill (p : Hy (ℕ → Prop))
    (h : ∀ n : Hy ℕ, Ultra.Near atTop n → Ev (p n)) :
    ∀ᶠ n in atTop, Ev (p n) := by
  by_contra! hb
  have hb := frequently_atTop.mp hb
  have he k : Ev (∃ n ≥ k, ¬p n) :=
    let ⟨n,hn,hf⟩ := hb k; filter_all _ => ⟨n, hn, ¡(ev_not.mpr hf)⟩
  obtain ⟨k,hk,he⟩ := overspill _ he
  obtain ⟨n,hn⟩ := ev_exists.mp he
  have hu := h n (near_atTop.mpr fun m => filter_all _ =>
    (¡(near_atTop.mp hk m)).trans (¡hn).1)
  exact ev_not.mp (hn.mono fun h => h.2) hu

private lemma huge {n : Hy ℕ} (h : Ultra.Near atTop n) : 1 ≺ dyad n := by
  have hn : Ultra.Near atTop (dyad n) := h.map (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  intro hc
  obtain ⟨C,hc⟩ := bound_one_iff.mp hc
  obtain ⟨_,hc,hl⟩ := (hc.and (near_atTop.mp hn (C+1))).exists
  exact absurd ((le_abs_self _).trans hc) (by linarith)
omit [Fintype I] in
lemma eventual_growth {P r : ℝ} {u v : Wt I} {T : Hy (ℕ → Op I I)}
    (h : ∀ n : Hy ℕ, (1 ≺[Budget.base] dyad n) → Growth .base P r u v (T n)) :
    ∀ᶠ n in atTop, Growth .base P r u v (T n) := by
  have hh (n : Hy ℕ) (hn : Ultra.Near atTop n) :
      Ev (Grows P r u v (T n) (dyad n)) := by
    obtain ⟨C, hc, he⟩ := h n (Budget.strict_base.mpr (huge hn))
    have hu := ((Budget.bound_base.mp hc).trans_strict (huge hn)).lt
    filter_upwards [he,hu] with i he hu k
    rw [abs_of_pos (dyad_pos _)] at hu
    exact (he k).mono (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hu.le)
      (Real.exp_pos _).le)
  filter_upwards [underspill (fun n => Grows P r u v (T n) (dyad n)) hh] with n hn
  exact ⟨dyad n, .const _, hn⟩

end Tuner

namespace Rig

variable (D : Rig θ)

abbrev κ := D.s.rates.κ

def chill (q : ℕ) := -D.κ * (q + 2)

variable [Cusp.Engine] [Gear.Climate] [DecidableEq I]

/-- Renewal, plus faster cold decay on rays over the red seam position. -/
structure Toast (τ : Hy (Take θ)) (l : Hy (LCField I)) (ref : ℝ → WC 3 I)
    (k : ℕ) : Prop where
  rig : D.On τ l
  voice : Vocal D.s τ D.M
  long : 1 ≤ D.P
  mild : D.κ ∈ Ioc 0 0.1
  near : Ultra.Near (𝓝 D.κ) (τ.rates.κ)
  high : 20 ≤ k
  regular : Regular D.P ref
  medium : Medium .base D.P ref (lcWave l)
  hot (s : ℝ) (hs : k ≤ s) :
    Renew D.P ref s (inflate Gear.disk) (-D.κ - D.κ) 0 0 (lcWave l)
  cold (s : ℝ) (q : ℕ) (hs : (k : ℝ) + q ≤ s) :
    Cold D.P ref s (inflate {D.s.red.1}) (D.chill q - D.κ)

def speed := Real.exp (-D.κ * D.P)
def drift := Real.exp (0.5 * D.κ * D.P)
def amplitude := Real.exp (D.κ * D.P)

/-- Step power bounds obtained at every sufficiently high standard dyadic threshold,
for standard averaging lengths satisfying He design, with any mask in a fence. -/
def Plays (l : Hy (LCField I)) (s t r : ℝ) (V₀ : Set Sky) : Prop :=
  ∀ {χ}, Fence V₀ χ → ∀ {m}, Design D.st m D.amplitude →
    ∀ᶠ n in atTop, Growth .base D.P r (w s) (w t) (D.step χ l n m)

namespace Toast

variable {D} {τ : Hy (Take θ)} {l : Hy (LCField I)} {ref : ℝ → WC 3 I}
  {k : ℕ} (h : D.Toast τ l ref k) {s : ℝ}
include h

lemma prep : Prepared .base D.P ref (lcWave l) 0 0 D.choice :=
  ⟨h.medium, .para_const D.cfg D.cfg rfl, .inl rfl⟩

lemma matches_here : Ev (Match D.P (lcWave l) (lcWave l)) :=
  h.rig.ok.mono fun g => congrArg WC.a (by simpa using g.repeats 0)

lemma gain : 1 < D.amplitude :=
  Real.one_lt_exp_iff.mpr (mul_pos h.mild.1 h.rig.P_pos)

lemma gap : D.speed * D.drift ∈ Ioo 0 1 := by
  rw [speed, drift, ← Real.exp_add]
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  linarith [mul_pos h.mild.1 h.rig.P_pos]

lemma allowance : Ev (Real.exp (0.1 * τ.rates.κ * D.P) ≤ D.drift) :=
  (h.near.tendsto.eventually (gt_mem_nhds (show D.κ < 5*D.κ by linarith [h.mild.1]))).mono
    fun _ hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) h.rig.P_pos.le)

lemma cost (q : ℕ) : Ev (D.chill q < -D.κ + -τ.rates.κ * q) := by
  have hc : Continuous (fun x : ℝ => -D.κ + -x * q) :=
    continuous_const.add (continuous_id.neg.mul continuous_const)
  have hs : D.chill q < -D.κ + -D.κ * q := by unfold chill; linarith [h.mild.1]
  exact (hc.continuousAt.tendsto.comp h.near.tendsto).eventually (lt_mem_nhds hs)

lemma cold_price (q : ℕ) {S : Hy (DeckOp I)}
    (hg : Growth .base D.P (D.chill q) (w s) (w s) S) (n : Hy ℕ) :
    B (w s) (w s) (S^n) (D.speed^n * (shrink D τ ^ n)^q) := by
  have hc := h.cost q
  apply (hg.pow n).trans_base
  apply Bound.of_le (filter_all _ => (Real.exp_pos _).le)
  filter_upwards [hc] with i hi
  rw [speed, shrink, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right hi.le (mul_nonneg (Nat.cast_nonneg _) h.rig.P_pos.le)).trans
    (le_of_eq (by ring))

omit h [Fintype I] [DecidableEq I] [Cusp.Engine] [Gear.Climate] in
lemma hot_price {T : Hy (DeckOp I)}
    (hg : Growth .base D.P (-D.κ) (w s) (w (s-0.01)) T) (n : Hy ℕ) :
    B (w s) (w (s-0.01)) (T^n) (D.speed^n) :=
  (hg.pow n).trans_base <| Bound.of_ev_eq <| filter_all _ => by
    rw [speed, ← Real.exp_nat_mul]
    ring_nf

lemma stage_start : Stage (start k) :=
  ⟨by unfold start; exact_mod_cast (show 20 ≤ k+13 by have := h.high; omega), _, rfl⟩

lemma targets [VocalGeometryAPI] [MoldAPI] {σ : V 3 → ℝ} (hσ : Fence univ σ)
    (hc : ∀ᶠ y in 𝓝 D.s.red.1, σ y = 1) :
    ∃ d ∈ D.band, Ev (D.Targets τ σ d) := by
  obtain ⟨d, hd, he⟩ := red_mask h.voice (p := fun y => σ y = 1)
    (fun _ hx => hx.tendsto.eventually hc)
  refine ⟨d, hd, he.mono ?_⟩
  intro i he y hy hny
  obtain ⟨p,hp⟩ := mem_replicate.mp hy
  rw [dip_zero] at hp
  rw [← hσ.per y p]
  exact he _ hp (fun hy' => hny (mem_replicate.mpr ⟨p,hy'⟩))

variable [ParaAPI] [WaveWPAPI] [WaveGenAPI]

private lemma plays {t r : ℝ} {V₀ : Set Sky} (hs : Stage s)
    (he : ∀ {χ}, Fence V₀ χ → ∀ {H : Hy (DeckOp I)},
      Pass .base D.amplitude H → Growth .base D.P r (w s) (w t)
        (wall χ ∘ₗ period D.P s (D.wave l) ∘ₗ H)) :
    D.Plays l s t r V₀ := by
  intro χ hχ m hm
  have he' := eventual_growth
    (T := fun n => wall χ ∘ₗ period D.P s (D.wave l) ∘ₗ HP D.st n m)
    (fun _ hn => he hχ (.hp hm hn))
  exact he'.mono fun _ => h.rig.growth hm.1 hs (hχ.subset (subset_univ _))

variable [RenewalAPI]

lemma plays_hot (hs : Stage s) (hk : k ≤ s) :
    ∃ V₀, IsOpen V₀ ∧ inflate Gear.disk ⊆ V₀ ∧ D.Plays l s (s-0.01) (-D.κ) V₀ := by
  have hr : -2 ≤ -D.κ := by linarith [h.mild.2]
  obtain ⟨V₀,ho,hi,hp⟩ := RenewalAPI.renew h.long h.regular hr (Ioc_subset_Icc_self h.mild)
    (Law.no_damp _) (h.hot s hk)
  exact ⟨_, ho, hi, h.plays hs (fun {_} hχ {_} hH => hp (.inl rfl) h.prep h.matches_here hχ hH)⟩

lemma plays_cold (hs : Stage s) (q : ℕ) (hk : (k : ℝ) + q ≤ s) :
    ∃ V₀, IsOpen V₀ ∧ inflate {D.s.red.1} ⊆ V₀ ∧ D.Plays l s s (D.chill q) V₀ := by
  obtain ⟨V₀,ho,hi,hp⟩ := RenewalAPI.cold h.long h.regular (h.cold s q hk)
  exact ⟨_, ho, hi, h.plays hs (fun {_} hχ {_} hH =>
    hp (.inl rfl) (Law.no_damp _) h.prep h.matches_here hχ hH)⟩

variable [WavePhysicalAPI] [MoldStencilAPI] [VocalGeometryAPI] [MoldAPI]

/-- Convert the renewal conditions to the full discrete prices used in the telescope.
Everything is done with a *fixed* stencil; for each target level in the induction,
we are free to choose the dyadic threshold separately. -/
theorem ready : Ready D τ l k := by
  intro j hj q hq
  have hle : start k ≤ finish j := by
    unfold start finish
    exact_mod_cast show k+13 ≤ j+12 by omega
  have hk : k ≤ start k := by unfold start; exact_mod_cast Nat.le_add_right _ _
  have hf : Stage (finish j) := ⟨h.stage_start.1.trans hle, _, rfl⟩
  obtain ⟨U,ou,hu,pu⟩ := h.plays_hot h.stage_start hk
  obtain ⟨Y,oy,hy,py⟩ := h.plays_hot hf (hk.trans hle)
  obtain ⟨Z,oz,hz,pz⟩ := h.plays_cold hf q (by
    unfold finish; exact_mod_cast show k + q ≤ j+12 by omega)
  obtain ⟨χ,hχ,hc⟩ := exists_fence_inflate (K := Gear.disk)
    (compact_inflate (isCompact_rad_le _)).isClosed (ou.inter oy) (subset_inter hu hy)
  obtain ⟨σ,hσ,ht⟩ := exists_fence_inflate (compact_inflate isCompact_singleton).isClosed oz hz
  obtain ⟨m,hm⟩ := (RenewalAPI.design D.st h.gain).exists
  obtain ⟨n,⟨lo,hi⟩,icy⟩ :=
    (((pu (hχ.subset inter_subset_left) hm).and (py (hχ.subset inter_subset_right) hm)).and
      (pz hσ hm)).exists
  replace hχ := hχ.subset (subset_univ _)
  replace hσ := hσ.subset (subset_univ _)
  rw [nhdsSet_singleton] at ht
  obtain ⟨d,hd,ht'⟩ := h.targets hσ ht
  have hc' : Ev (D.Covers τ χ) := h.rig.ok.mono fun g =>
    g.covers hχ fun _ hx => subset_of_mem_nhdsSet hc hx
  refine ⟨D.speed, D.drift, D.step χ l n m, D.step σ l n m,
    h.gap, h.allowance, ?_, fun d hd =>
      h.rig.error n hm.1 h.stage_start hle hχ hc' d (hd.mono fun hx => Ioc_subset_Icc_self hx)⟩
  exact {
    locality := ⟨D.port d, filter_all _ => (¡h.rig.ok).locality n hm.1 hχ ¡hc' hσ hd ¡ht'⟩
    pos := Real.exp_pos _
    low := hot_price lo
    high := hot_price hi
    cold := h.cold_price q icy
    step := (h.rig.step_ob n hm.1 hf hχ).sub (h.rig.step_ob n hm.1 hf hσ)
    proj := fun _ hd =>
      let hdt := hd.mono fun hx => Ioc_subset_Icc_self hx
      ⟨h.rig.cut_ob hdt _ _, h.rig.cut_ob hdt _ _⟩
  }

end Toast
end Rig
end

/-! ## Feeding the renewal estimates from a vocal setup -/

variable {s : Show θ} {τ : Hy (Take θ)} {M : Mold} {p : Props}

section
open Branching.Gear SmoothBranching.Gear
variable [Cusp.Engine] [Climate]

/-- Load a rack and clip level, shared between renewal and seam work. -/
structure Studio (s : Show θ) (τ : Hy (Take θ)) (M : Mold) (p : Props) : Prop where
  voice : Vocal s τ M
  home : s.Home τ
  ref : Check p s.toTake
  actual : ∃ C, Ev (CheckB p τ C)
  prev : 0 < p.γ ∧ Ev (Ha.Ready (p.γ - 1) Ha.ki τ.u)

omit [Cusp.Engine] [Climate] in
lemma big_S (h : θ.Valid) : 100000 ≤ θ.S := by
  upar at h.tower

lemma rack [ClimateAPI] (h : Vocal s τ M) :
    ∃ r, s.Mellow r ∧ Ev (τ.k = 0) ∧ Ev (r.Admit θ s.P 0 τ.I) := by
  obtain ⟨r,hb,ha⟩ := h.base
  have hΛ := hb.warm.laws.large
  have hp : 0 ≤ s.P := zero_le_one.trans hb.one
  have hl : 0 ≤ θ.Λ := le_trans (by positivity) hΛ
  refine ⟨r,hb.toMellow, (ev_and.mp ha).1, ?_⟩
  filter_upwards [ha] with _ ha
  refine ⟨0,le_rfl, by rw [zero_mul]; positivity, fun _ => rfl, fun n hn => ?_⟩
  have hz : r.detune τ.I n = 0 := congrFun ha.2 ⟨n,hn⟩
  rw [hz, abs_zero]
  exact sq_nonneg _

lemma load [ClimateAPI] [FamiliarAPI] [LoaderAPI] [CabinetAPI] (h : Vocal s τ M) :
    ∃ p, Studio s τ M p := by
  have hs : s.Home τ := ⟨h.near.familiar h.valid, h.base_on.toLive.of_le le_top,
    h.on.mono fun g => g.toLive.of_le le_top⟩
  obtain ⟨r,hm,hk,ha⟩ := rack h
  obtain ⟨γ,hr,p,he,C,hp⟩ :=
    (hs.ref.ready_eventually.and
      ((tendsto_add_atTop_nat 1).eventually (hm.eventually_loaded hs.ref))).exists
  refine ⟨p,h,hs,⟨C,hp.base⟩,⟨C,hp.check hs ?_ (.inl hk)⟩,by omega,?_⟩
  · filter_upwards [ha, hk, hs.period] with _ ha hk hp
    rwa [hp,hk]
  · have eg : p.γ - 1 = γ := by omega
    rw [eg]
    exact hs.ready_actual hr

namespace Studio

variable (h : Studio s τ M p)
include h

lemma ready : Ev (Ha.Ready p.γ Ha.ki τ.u) := h.actual.choose_spec.mono fun g => g.ready

lemma reference : Ha.Ready p.γ Ha.ki s.u := h.ref.choose_spec.ready

lemma off : Ev (τ.k = 0) := by
  obtain ⟨_,_,g⟩ := h.voice.base
  exact (ev_and.mp g).1

lemma matches_clip [CabinetAPI] : Ev (Almanac.Matches τ p) :=
  filter_all _ => CabinetAPI.match_clip (¡h.home.actual).studio ¡h.ready

lemma nearκ : Ultra.Near (𝓝 s.rates.κ) τ.rates.κ := by
  have hn : Ultra.Near (𝓝 s.rates) τ.rates := by
    rw [near_nhds_iff]
    simp only [dist_eq_norm]
    exact little_one_iff.mp h.voice.near.rates
  exact hn.map continuousAt_fst

variable [HomeAPI]

lemma rotates : Ev (Rotates s.P disk τ.I (τ.mach p).w) := by
  filter_upwards [h.home.actual, h.ready, h.home.period] with _ g hr hp
  rw [← hp]
  exact g.rotates hr

lemma cone : Ev (∀ z, sp z ∈ Ha.ki → ∀ v,
    bil (waveMetric (τ.mach p).w z) v v < 0 → bil (τ.I z) v v < 0) := by
  filter_upwards [h.rotates,h.home.actual] with _ g live z hz v
  change bil (topPart _ z)⁻¹ v v < _ → _
  have hs : Sliced (τ.I z) := (Reduced.sliced_decode _).mpr (live.studio.good _ _ hz)
  obtain ⟨a,ha,eq⟩ := symbol_inv hs
  rw [g.principal z hz,eq,smul_bil]
  exact fun hn => lt_of_not_ge fun hm => hn.not_ge (mul_nonneg ha.le hm)

variable [FamiliarAPI]

lemma rig [VocalGeometryAPI] [MoldAPI] [MoldStencilAPI] :
    ∃ D : Rig θ, D.s = s ∧ D.M = M ∧ D.On τ (τ.mach p).lc := by
  obtain ⟨ε,C,g⟩ := get_shape h.voice
  obtain ⟨_,g₀⟩ := g.exists
  obtain ⟨st,_,_,hi⟩ := MoldStencilAPI.exists_roomy_stencil g₀.pos zero_lt_one
  obtain ⟨cost,_,hm⟩ := h.home.regular_machines h.ready
  have hp := zero_lt_one.trans_le h.home.ref.one
  have hk : Ev (τ.rates.κ ≤ s.rates.κ + 1) := h.nearκ (ge_mem_nhds (lt_add_one _))
  refine ⟨⟨s,M,st,ε,C,s.rates.κ + 1,200000,cost⟩,rfl,rfl,?_⟩
  filter_upwards [g,get_fans h.voice,h.rotates,h.cone,hm,hk] with _ g f r c m k
  exact ⟨g,hp,k,f.change g c,hi _,⟨m.path,m.reg,m.principal⟩,r.period⟩

end Studio

variable [ClimateAPI] [HomeAPI] [FamiliarAPI] [Ha.ThermostatAPI] [ThermalLaw]
  [EnclosureAPI] [CoolingAPI] [He.RenewalAPI]

lemma Studio.toast {D : Rig θ} (h : Studio D.s τ D.M p) (hr : D.On τ (τ.mach p).lc) :
    D.Toast τ (τ.mach p).lc (D.s.mach p).w (θ.S + 20) := by
  obtain ⟨r,hm,_,ha⟩ := rack h.voice
  have hl := hm.warm.laws
  have hb : (100000:ℝ) ≤ θ.S := by exact_mod_cast big_S hl.turf
  have hk : 0 < D.κ := hl.positive
  have ⟨h₁,h₂⟩ : θ.S - (2:ℝ) < D.κ⁻¹ ∧ D.κ⁻¹ < θ.S + (1:ℝ) := by
    have : |D.κ⁻¹ + 1/2 - (θ.S - 0.2)| < 1 :=
      hl.planned.trans (inv_lt_one_of_one_lt₀ (by linarith))
    rw [abs_lt] at this
    constructor <;> linarith
  have h₃ : D.κ ≤ 0.1 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10)
      (show 10 ≤ D.κ⁻¹ by linarith)
    rw [one_div, inv_inv] at this
    linarith
  have hu : 1 < D.κ * (θ.S + (1:ℝ)) := by
    simpa only [mul_inv_cancel₀ hk.ne'] using mul_lt_mul_of_pos_left h₂ hk
  have hrated := hm.rated h.home.ref
  have href := h.home.ref.realizes h.reference
  refine ⟨hr,h.voice,h.home.ref.one,⟨hk,h₃⟩,h.nearκ,by omega,
    ⟨univ,subset_univ _,href.region⟩,h.home.medium p,?_,?_⟩
  · intro j hj
    push_cast at hj
    have hwe := h.home.weather hm ha
    refine (hwe.renew hrated le_rfl href (h.rotates.mono fun g => g.region)
      (h.rotates.mono fun g z hz => g.principal z (interior_subset (hl.keep hz)))
      (by linarith) ?_ (He.Damp.zero_good _) (.inl (.of_forall rfl))).2
    change 1 - D.κ * _ < -D.κ - D.κ
    linarith only [hu, hk, mul_le_mul_of_nonneg_left hj hk.le]
  · intro j q hj
    push_cast at hj
    apply hm.warm.tip_cold hrated href (by linarith)
    change 1 - D.κ * _ < -D.κ * _ - D.κ
    linarith only [hu, hk, mul_le_mul_of_nonneg_left hj hk.le]

end

open Branching.Ground SmoothBranching.Ground
variable {w : Hy (Song θ)} {A : Hy (ℝ → ℝ)}

namespace TapeCost

lemma estimate {b : Budget} {lo : ℝ} (hk : Ev (θ.B * τ.rates.κ ≤ θ.gain))
    (ht : Taped b τ.rates lo (tab θ τ.P τ.rates A) w.tape)
    (ha : Steady A) (n : Hy ℤ) :
    ∃ R : ℝ, 0 < R ∧
      (Song.shift τ.P n w).tape ≲g[b, Cusp.tape θ τ.P θ.gain R] A (n * τ.P) := by
  obtain ⟨R,hr,hb⟩ := ht.box
  obtain ⟨C,hC,hpos,h⟩ := b.uniform (fun _ => True)
    (fun j => Weyl.size (θ.S^4) (w.tape j)) (fun j => tab θ τ.P τ.rates A j (n * τ.P))
    (fun j _ => ht.size (θ.S ^ 4) j (n * τ.P))
  refine ⟨R,hr,C * A (n * τ.P),?_, (b.bound_one.mpr hC).mul_left .rfl⟩
  filter_upwards [hk, hb, h, ha.pos, hpos] with _ hk hb h ha hp j
  refine ⟨(subset_tsupport _).trans (fun _ hx => (hb (j + n) hx).1), ?_⟩
  specialize h (j + n) trivial
  have ht : n * τ.P - ((j + n : ℤ) : ℝ) * τ.P = -(j * τ.P) := by
    rw [Int.cast_add, add_mul]; ring
  rw [tab, ht, abs_neg, abs_of_pos (mul_pos (ha _) (Real.exp_pos _)), ← mul_assoc] at h
  exact (le_trans (le_abs_self _) h).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk (abs_nonneg _))) (mul_pos hp (ha _)).le)

end TapeCost

namespace Studio

variable [Cusp.Engine] [Gear.Climate] (h : Studio s τ M p)
include h

lemma gain [Gear.ClimateAPI] : Ev (θ.B * τ.rates.κ ≤ θ.gain) := by
  obtain ⟨_,hm,_⟩ := h.voice.base
  have hl := hm.warm.laws
  have hb : (100000:ℝ) ≤ θ.S := by exact_mod_cast big_S hl.turf
  have hS : 0 < (θ.S : ℝ) := by linarith
  have hb' : s.rates.κ < 40 / θ.S := by
    have h₁ : θ.S / (40:ℝ) < s.rates.κ⁻¹ := by
      have hg := (abs_lt.mp hl.planned).1
      have hi := inv_lt_one_of_one_lt₀ (show (1:ℝ) < θ.S by linarith)
      unfold Turf.Splan at hg
      linarith
    have := one_div_lt_one_div_of_lt (div_pos hS (by norm_num)) h₁
    simpa only [one_div, inv_inv, inv_div] using this
  have hk : Ev (τ.rates.κ ≤ 40 / θ.S) := h.nearκ (ge_mem_nhds hb')
  refine hk.mono fun hk => ?_
  rw [Turf.gain, mul_comm 40, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)

variable [Gear.ClimateAPI]

lemma spool {b : Budget} (ht : Taped b τ.rates M.lo (tab θ τ.P τ.rates A) w.tape)
    (ha : Steady A) : Ev (τ.Spool w.tape) := by
  obtain ⟨R,hr,hc⟩ := TapeCost.estimate h.gain ht ha 0
  filter_upwards [hc.mem] with _ hc
  exact ⟨R,hr,by simpa only [Song.shift_zero] using hc⟩

end Studio

/-! ## Low estimates -/

structure Preroll (θ : Turf) (A : Hy (ℝ → ℝ)) (u c : Hy UField)
    (slots : Hy (ℝ → Cusp.Slots θ)) : Prop where
  field : OnAir (floor θ) A univ u
  per : Ev (u.Per univ)
  slot (t : Hy ℝ) : JetAt .base (floor θ) (A t) slots t
  echo : Echo θ A u c

namespace Cost

lemma transfer {E : Type} [AddCommGroup E] [Module ℝ E] {q : Gauge E}
    (hv : q.Valid) {x : E} {y : Hy E} (hx : q.mem x) (hy : y - x ≲g[.base, q] 1) :
    y ≲g[.base,q] 1 := by
  obtain ⟨_,h⟩ := hx
  simpa only [sub_add_cancel] using hv.evValid.add hy
    (show x ≲g[.base,q] 1 from ⟨_,.of_forall h,.const _⟩)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {T : Hy (Set ℝ)}

lemma iso {u : Hy (Ground E)} {a : Hy ℝ} {j k : ℕ} {z : Hy (V 4)}
    (h : u ≲g[.base,Iso k T] a) (hz : Ev (T ∈ 𝓝 (z 0))) (hk : j < k) :
    JetAt .base j a u.uncurry z :=
  Joint.cost_jet (S := {x : V 4 | x 0 ∈ T}) h
    (hz.mono fun hz => (continuous_apply 0).continuousAt hz) hk

end Cost

namespace Studio

variable [Cusp.Engine] [Gear.Climate] (h : Studio s τ M p)
include h

lemma basic : Ev τ.Basic := h.voice.on.mono fun g => g.toBasic

lemma preroll : Preroll θ 1 τ.u τ.cusp τ.slots := by
  have hb := h.voice.base_on
  have big := big_S hb.valid
  obtain ⟨a,ha,hc⟩ := h.voice.near.image
  have hcheap : a ≲[.base] 1 := Budget.bound_base.mpr (Budget.little_base.mp hc).bound

  have hu : τ.u ≲g[.base,Iso θ.sound univ] 1 :=
    Cost.transfer Iso_valid hb.sound
      ⟨_,ha.mono (fun g => Iso_of_le g.1 (by unfold Turf.sound; omega)),hcheap⟩
  have hv : τ.slots ≲g[.base,Gauge.ofNorm.cube θ.pitch univ] 1 :=
    Cost.transfer (Gauge.ofNorm_valid.cube _ _) hb.pitch
      ⟨_,ha.mono (fun g => g.2.1),hcheap⟩
  have hr : τ.rem ≲g[.base,Wave θ.crown univ] 1 :=
    Cost.transfer Wave_valid hb.crown ⟨_,ha.mono (fun g => g.2.2),hcheap⟩
  have hl : θ.mid ≤ θ.crown := by
    unfold Turf.crown Turf.mid
    have : 0 < θ.B := by upar at hb.valid.tower
    exact_mod_cast show θ.S + 50 ≤ θ.S + 6000 * θ.B from by omega
  exact ⟨fun _ _ => Cost.iso hu (.of_forall univ_mem) (by unfold floor Turf.sound; omega),
    h.basic.mono (fun g => g.per), fun _ =>
      Joint.cost_jet hv (.of_forall univ_mem)
        (by unfold floor Turf.pitch Turf.sound Turf.cash; omega),
    fun _ => hr.map (.of_forall fun _ g => Phase.gauge_of_le (WaveBall.pair g _ trivial) hl)⟩

end Studio

namespace Cost

lemma pack {T : Set ℝ} {j R : ℝ} {a : Hy ℝ} {d : Hy Drive}
    (hf : d.force ≲g[.base,DrumForce θ j T] a)
    (ht : d.tape ≲g[.base,Cusp.tape θ τ.P θ.gain R] a)
    (hr : ‖d.rates‖ ≲[.base] a) :
    d ≲g[.base,τ.vol j T R] a := by
  have ht' : EvValid (Cusp.tape θ τ.P θ.gain R) :=
    .of_forall (Cusp.tape_valid ..)
  have hv : (d.tape, d.rates) ≲g[.base,(Cusp.tape θ τ.P θ.gain R).prod Gauge.ofNorm] a :=
    (ht'.prod_iff Gauge.ofNorm_valid.evValid).mpr ⟨ht,⟨_,.of_forall le_rfl,hr⟩⟩
  have hp : EvValid ((Cusp.tape θ τ.P θ.gain R).prod
      (Gauge.ofNorm (E := Frame.Rates))) :=
    ht'.mono fun h => h.prod Gauge.ofNorm_valid
  have hd : (d.force,d.tape,d.rates) ≲g[.base,(DrumForce θ j T).prod
      ((Cusp.tape θ τ.P θ.gain R).prod Gauge.ofNorm)] a :=
    (drum_valid.evValid.prod_iff hp).mpr ⟨hf,hv⟩
  exact hd

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : Hy ℝ} {u : Hy (Ground E)} {k : ℕ} {x : Hy (V 4)}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
def jump (u : Ground E) (b : ℝ) : Ground E := fun t => u (t+b)
lemma lifted (h : JetAt .base k a u.uncurry (tx b 0 + x)) :
    JetAt .base k a (jump u b).uncurry x := by
  refine (h.comp_add_left (tx b 0)).congr (.of_forall (.of_forall fun y => ?_))
  change u (y 0 + b) (sp y) = u _ _
  have he : sp (tx b 0 + y) = sp y := by ext i; simp [sp]
  rw [he, add_comm]
  simp

lemma unlift (h : JetAt .base k a (jump u b).uncurry (tx (-b) 0 + x)) :
    JetAt .base k a u.uncurry x := by
  refine (lifted h).congr (.of_forall (.of_forall fun y => ?_))
  change u _ _ = u (y 0 + -b + b) _
  rw [neg_add_cancel_right]

variable [Tracks]

lemma drum [RegAPI] (hw : WInput .base τ M.lo w A) (n : Hy ℤ) (z : ℝ) :
    (Song.shift τ.P n w).force ≲g[.base,DrumForce θ θ.mid (Icc 0 z)] A (n * τ.P) := by
  have high : (Song.shift τ.P n w).force ≲g[.base,Iso (θ.S + 50 + 1) (Icc 0 z)] A (n * τ.P) := by
    refine Joint.cube_cost (S := {x : V 4 | x 0 ∈ Icc 0 z}) (f := ((Song.shift τ.P n w).force).uncurry)
      ?_ (fun x hx => lifted ?_)

    · apply Ev.of_forall
      intro _ x hx y hy a b ha hb he
      exact convex_Icc 0 z hx hy ha hb he

    · apply (hw.force _ _).mono
      apply Budget.bound_base.mpr
      apply hw.breath.ratio
      simp only [Pi.add_apply, tx_zero, add_sub_cancel_left]
      exact .trans (.of_le (hx.mono fun h => h.1) (hx.mono fun h => h.2)) (.const z)
  have hp : Ev ((Song.shift τ.P n w).force.Per (Icc 0 z)) := hw.per.mono fun g _ _ => g _ trivial
  exact (WS_valid.evValid.both_iff Iso_valid.evValid).mpr
    ⟨(high.iso_tri hp).tri_ws (by simp [Turf.mid]) (Nat.zero_le _),high.iso_of_le (by omega)⟩

end Cost

namespace Studio

variable [Cusp.Engine] [Gear.Climate] [Tracks] (h : Studio s τ M p)
include h

variable [Take.Loom]

lemma limit : s.Limit τ :=
  Take.Loom.limit h.voice.base_on h.ref h.voice.near h.basic h.actual.choose_spec

variable [Gear.ClimateAPI]

lemma slice_shift {b : Budget} (hf : Ev (τ.Flows w))
    (ht : Taped b τ.rates M.lo (tab θ τ.P τ.rates A) w.tape)
    (ha : Steady A) (n : Hy ℤ) :
    Ev (∀ t, τ.slice t (Song.shift τ.P n w) = τ.slice (t + n * τ.P) w) :=
  filter_all _ => (¡h.limit.priced.venue).slice_shift ¡hf ¡(h.spool ht ha) _

variable [RegAPI] [StateAPI]

open Cost

lemma estimate (hw : WInput .base τ M.lo w A) (n : Hy ℤ) {z : ℝ} (hz : 0 < z) :
    (Song.shift τ.P n w).body ≲g[.base, Body.volume θ (Icc 0 z)] A (n * τ.P) ∧
    ∀ t : Hy ℝ, Ev (t ∈ Icc 0 z) →
      τ.slice t (Song.shift τ.P n w) ≲g[.base, stGauge θ θ.mid] A (n * τ.P) := by
  obtain ⟨R,hR,ht⟩ := TapeCost.estimate h.gain hw.tape hw.breath.toSteady n
  have v := h.limit.priced
  obtain ⟨_,g⟩ := v.venue.exists
  refine v.estimate (fb := true) hz (.of_forall Take.Start.zero) g.mid ?_ hR
    (pack (drum hw n z) ht (hw.rates _)) (hw.seam n)
  filter_upwards [v.venue,hw.flows] with _ hv hw
  exact hv.restrict (hv.shift hw n) (subset_univ _) .univ (Take.Start.zero.stage)

lemma output (hw : WInput .base τ M.lo w A) (t : Hy ℝ) :
    JetAt .base (floor θ) (A t) w.slots t ∧
    (∀ z : Hy (V 4), Ev (z 0 = t) → JetAt .base (floor θ) (A t) w.u.uncurry z) ∧
    τ.slice t w ≲g[.base, stGauge θ θ.mid] A t := by
  let z := 2*s.P
  let T := Icc 0 z
  have hp := zero_lt_one.trans_le h.home.ref.one
  have hz : 0 < z := by unfold z; positivity
  have hex : Ev (∃ n : ℤ, t - n * τ.P ∈ Ioo 0 z) := by
    filter_upwards [h.home.period] with _ he
    obtain ⟨n,hn⟩ := (existsUnique_sub_zsmul_mem_Ioc hp t 0).exists
    rw [zero_add,zsmul_eq_mul] at hn
    rw [he]
    exact ⟨n,hn.1,hn.2.trans_lt (by unfold z; linarith)⟩
  obtain ⟨n,hn⟩ := ev_exists.mp hex
  have hnear : n * τ.P - t ≲ 1 := by
    have htn : t - n * τ.P ≲ 1 :=
      .trans (.of_le (hn.mono fun g => g.1.le) (hn.mono fun g => g.2.le)) (.const z)
    simpa only [neg_sub] using htn.neg
  have ratio := Budget.bound_base.mpr (hw.breath.ratio _ _ hnear)
  obtain ⟨g,v⟩ := h.estimate hw n hz
  have hT : Ev (T ∈ 𝓝 (-(n * τ.P) + t)) := by
    simpa only [← sub_eq_neg_add] using hn.mono (fun g => Icc_mem_nhds g.1 g.2)
  have := big_S h.voice.valid
  refine ⟨?_,fun x hx => ?_,?_⟩
  · have hs : (Song.shift τ.P n w).slots ≲g[.base,Gauge.ofNorm.cube (θ.S*96/100) T] A t :=
      (g.trans ratio).map (.of_forall fun _ h => h.2)
    have jet := Joint.cost_jet hs hT (show floor θ < _ by unfold floor; omega)
    refine (jet.comp_add_left _).congr (.of_forall (.of_forall fun y => ?_))
    change _ = w.slots (_ + _ + _)
    rw [add_comm _ y, neg_add_cancel_right]
  · have hu : jump w.u (n * τ.P) ≲g[.base,Iso (θ.S*97/100) T] A t :=
      (g.trans ratio).map (.of_forall fun _ h => h.1)
    apply unlift
    refine iso hu ?_ (by unfold floor; omega)
    filter_upwards [hx,hT] with _ hx ht
    rwa [Pi.add_apply,hx,tx_zero]
  · refine (((v _ (hn.mono fun g => ⟨g.1.le,g.2.le⟩)).trans ratio)).congr ?_
    filter_upwards [h.slice_shift hw.flows hw.tape hw.breath.toSteady n] with _ hs
    rw [hs,sub_add_cancel]

variable [LawAPI]
omit [RegAPI] [StateAPI] [Gear.ClimateAPI] [Take.Loom] in
lemma tune (hw : WInput .base τ M.lo w A) : Ev (τ.TuneOn true univ w) :=
  filter_all _ => (¡hw.flows).tune ¡h.basic

lemma song (hw : WInput .base τ M.lo w A) :
    Preroll θ A w.u (songCusp τ w) w.slots where
  field x _ := (h.output hw (x 0)).2.1 x (.of_forall rfl)
  per := (h.tune hw).mono fun g => g.per
  slot t := (h.output hw t).1
  echo t := by
    apply (h.output hw t).2.2.map
    filter_upwards [h.tune hw,h.basic,h.spool hw.tape hw.breath.toSteady] with _ g hb sp _ hv
    exact ((g.slice_iff hb sp .univ (mem_univ t)).mp hv).1

end Studio

namespace Load

open Branching.Ha SmoothBranching.Ha Ha.Wiring

variable [Cusp.Engine] [Gear.Climate]

local notation "blank" => Box.unit ∅

set_option synthInstance.maxSize 1024
lemma wires (h : Studio s τ M p) (k : ℕ) :
    τ.setup.wires ≲g[.base,(Setup.iso k).box blank] 1 :=
  (h.voice.wires k).const_box iso_ev _

lemma mix (h : Studio s τ M p) (k : ℕ) : Mix .base blank k s.setup τ.scene where
  dim := .const _
  keys := h.home.keys.mono fun g _ _ => g
  shape := by
    filter_upwards [h.basic] with _ g _ _
    rw [g.shrink]
    exact g.studio.setup.shape.of_le le_top
  size := .const _
  score := by
    refine (score_shrink (wires h (k+1))).congr ?_
    filter_upwards [h.basic] with _ g
    exact funext fun _ => congrArg Scene.sheet g.shrink.symm

lemma settings (h : Studio s τ M p) : WSmooth .base univ 1 τ.tip.s.uncurry :=
  fun _ _ k => Cost.iso (iso_box_iff.mp (wires h (k+1)) 0).1.of_const_box
    (.of_forall univ_mem) (Nat.lt_succ_self _)

variable {T : Hy (Set ℝ)} {a : Hy ℝ}
local notation "R" => Set.ofPred (fun z : V 4 => z 0 ∈ T)

omit [Cusp.Engine] [Gear.Climate] in
lemma touch {u : Hy UField} (hv : θ.Valid) (hu : OnAir (floor θ) A univ u)
    (h : ∀ t : Hy ℝ, Ev (t ∈ T) → A t ≲[.base] a) :
    Touch .base blank R u a := by
  have := big_S hv
  apply PointTouch.touch
  constructor
  · exact (hu.of_le (show 1 ≤ _ by unfold floor; omega)).cd.mono fun g z _ => g z trivial
  · intro z hz
    exact (Joint.joint_j2 (k := 0) ((hu.of_le (by unfold floor; omega)).all z)).fst.val.trans
      (h _ hz)

lemma main_touch (h : Studio s τ M p) : Touch .base blank R τ.u 1 :=
  touch h.voice.valid h.preroll.field (fun _ _ => .rfl)

variable [Wiring.API] [ClipAPI]

lemma ready (h : Studio s τ M p) :
    CReady (clip p.γ) blank T τ.scene R τ.u :=
  CReady.of_smooth (ClipAPI.C_cd _) Cover.full (mix h 0).envBase_safe
    (main_touch h).j1.safeValues

variable [CabinetAPI]

lemma env (h : Studio s τ M p) :
    WSmooth .base univ 1 (τ.scene.env τ.u).uncurry := by
  intro z _ k
  refine Cost.iso (k := k+1) ?_ (.of_forall (univ_mem)) (Nat.lt_succ_self _)
  exact (((mix h _).env (ready h) (main_touch h) (.of_forall Time.univ)).of_const_box).congr
    (h.matches_clip.mono fun g => g.env)

omit [Cusp.Engine] [Gear.Climate] [Wiring.API] [ClipAPI] [CabinetAPI] in
lemma listen {d : ℝ} (hp : 0 < d) (t : Hy ℝ) :
    ∃ T : Hy (Set ℝ), Ev (T ∈ 𝓝 t) ∧ Ev (Time d T) ∧
      ∀ t' : Hy ℝ, Ev (t' ∈ T) → t' - t ≲ 1 := by
  have hex : Ev (∃ n : ℤ, t - n * d ∈ Ioc 0 d) := .of_forall (by
    intro _
    simpa using (existsUnique_sub_zsmul_mem_Ioc hp t 0).exists)
  obtain ⟨n,hn⟩ := ev_exists.mp hex
  refine ⟨Icc (n * d) (t + d),
    hn.mono (fun h => Icc_mem_nhds (sub_pos.mp h.1) (lt_add_of_pos_right _ hp)),
    hn.mono (fun h => ⟨.Icc (by linarith [h.1]),.Icc hp _ _⟩), fun t' ht => ?_⟩
  refine .trans (.of_abs_le ?_) (.const d)
  filter_upwards [ht,hn] with _ ht hn
  rw [abs_of_pos hp, abs_le]
  constructor <;> linarith [ht.1,ht.2,hn.2]

lemma denv (h : Studio s τ M p) (ha : Steady A)
    (hw : OnAir (floor θ) A univ w.u) :
    WSmooth .base univ A (τ.scene.denv τ.u w.u).uncurry := by
  intro z _ k
  obtain ⟨T,hz,ht,hd⟩ := listen h.home.ref.studio.periodic.setup.span_pos (z 0)
  have hh := touch h.voice.valid hw (T := T) (fun _ hx =>
    Budget.bound_base.mpr (ha.ratio _ (z 0) (hd _ hx)))
  exact Cost.iso
    (((mix h (k+1)).denv (ready h) (main_touch h) hh ht).of_const_box.congr
      (h.matches_clip.mono fun g => congrFun g.denv _)) hz (Nat.lt_succ_self _)

end Load

namespace Local

open Branching.Ha SmoothBranching.Ha

section
variable {τ : Take θ} {z : V 4} [Cusp.Engine]
  (h : τ.Basic) (hz : sp z ∈ τ.tip.footprint τ.cut (z 0))
include h hz

lemma silent (m : Signals ℝ) : (τ.scene.act m).uncurry z = 0 := by
  obtain ⟨hr,hoff,_⟩ := h.foot _ trivial _ hz
  rw [tx_sp] at hoff
  by_contra hn
  have hq : sp z ∈ cube := by
    rw [cube, Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_rad _).trans (hr.le.trans (by norm_num))
  have hz := τ.scene.footprint_act m (mem_footprint hq hn)
  rw [h.shrink, Setup.shrink_senders] at hz
  exact hoff (τ.setup.senders_subset hz)

lemma foot : (τ.scene.env τ.u).uncurry z = τ.tip.env z := by
  refine (add_eq_left.mpr (silent h hz _)).trans ?_
  change τ.scene.envBase.uncurry z = _
  rw [h.shrink]
  change (τ.tip.s.j1.uncurry z, (Paint.basic (-1)).dell.j1.uncurry z, 0, 0) = _
  rw [Ground.uncurry_j1, Ground.uncurry_j1]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change WJ.j1 (fun _ => Pi.single 0 (2 * -1)) z = (Pi.single 0 (-2), 0)
  simp [WJ.j1]
  unfold grad
  ext
  simp [pd]

lemma foot_d (v : UField) : (τ.scene.denv τ.u v).uncurry z = 0 :=
  silent h hz _

end

lemma clipped {τ : Take θ} (h : Almanac.Matches τ p) (hk : τ.k = 0) (t : ℝ) :
    EqOn (residual τ p.γ τ.u t) (τ.F t) ki := by
  intro x hx
  rw [← h.cF _ hx, Take.cF, hk, He.Damp.op_off, add_zero,
    Doctrine.eval, Doctrine.state, h.env]
  rfl

lemma clipped_d {τ : Take θ} (h : Almanac.Matches τ p) (hk : τ.k = 0)
    (w : Song θ) (t : ℝ) :
    EqOn (dresidual τ p.γ w w.u t) (τ.linF true w.u t) ki := by
  intro x hx
  rw [← h.clinF _ _ _ hx, Take.clinF, hk, He.Damp.op_off, add_zero,
    ite_eq_left rfl, Doctrine.deval, Doctrine.devalξ, Doctrine.state, h.env]
  rw [dresidual, ← h.denv]
  rfl

end Local

namespace Studio

variable [Cusp.Engine] [Gear.Climate] [CabinetAPI] [Ha.Wiring.API] [Ha.ClipAPI]
  (h : Studio s τ M p)
include h

lemma background : Background τ p.γ where
  env := Load.env h
  settings := Load.settings h
  fieldJets := h.preroll.field.all
  slotJets := h.preroll.slot
  footprint := h.basic.mono fun g _ => Local.foot g
  safe := h.prev
  equation := by
    filter_upwards [h.matches_clip, h.off, h.voice.on] with _ hm hk g t
    exact (Local.clipped hm hk t).trans (g.eqn t)

variable [Tracks] [LawAPI] [RegAPI] [Gear.ClimateAPI] [Take.Loom] [StateAPI]

lemma variation (hw : WInput .base τ M.lo w A) : SongBackground τ p.γ A w where
  denv := Load.denv h hw.breath.toSteady (h.song hw).field
  fieldJets := (h.song hw).field.all
  slotJets := (h.song hw).slot
  law := (h.tune hw).mono fun g => g.law
  footprint := h.basic.mono fun g _ hz => Local.foot_d g hz w.u
  equation := by
    filter_upwards [h.matches_clip, h.off, h.tune hw] with _ hm hk g t
    exact (Local.clipped_d hm hk w t).trans (g.eqn t trivial)

end Studio

variable [Cusp.Engine] [Gear.Climate] [CabinetAPI] [Ha.Wiring.API] [Ha.ClipAPI]
  [Tracks] [LawAPI] [Gear.ClimateAPI] [Take.Loom] [StateAPI]
  [WaveWPAPI] [WaveGenAPI] [ParaAPI] [WavePhysicalAPI] [PhaseAPI]
  [MoldStencilAPI] [TorBoxAPI] [RegAPI] [ParaPhysAPI] [ParaNonlinearAPI]
  [LoaderAPI] [FamiliarAPI] [HomeAPI] [Ha.ThermostatAPI] [Gear.ThermalLaw] [Gear.EnclosureAPI]
  [Gear.CoolingAPI] [He.RenewalAPI] [VocalGeometryAPI] [MoldAPI]

theorem provider : BaseAPI where
  rider hv := by
    obtain ⟨p,h⟩ := load hv
    obtain ⟨D,rfl,rfl,hr⟩ := h.rig
    have tuned : Tuned D _ p.γ :=
      { big := big_S hv.valid
        regular := Ha.ClipAPI.regular _
        background := h.background
        per := h.preroll.per
        echo := h.preroll.echo
        song := fun hw => ⟨h.variation hw, (h.song hw).per, (h.song hw).echo⟩
        env_eq := h.matches_clip.mono fun g => g.env
        rig := hr
        ready := (h.toast hr).ready }
    exact ⟨_, tuned.rider⟩
  shift_slice hv _ hf _ _ ht ha n := by
    obtain ⟨p,h⟩ := load hv
    refine (h.slice_shift hf ht ha.toSteady n).mono fun g => ?_
    simpa only [zero_add] using g 0

end Branching.Wedge.Global

namespace SBAssembly
open SmoothBranching.Assembly.Main
attribute [scoped instance] Branching.Wedge.Global.provider
end SBAssembly

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
