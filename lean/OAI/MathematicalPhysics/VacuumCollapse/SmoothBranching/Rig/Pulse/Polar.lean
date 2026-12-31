module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Eye
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Panel

/-!
# Polarization and axial gain

The conormal fields carry two extra estimates on-cone:
* `Polar`: thin derivative gains e off TT;
* `Ax`: thin derivative gains σ² near axis, with the same gain for angular
  jets scaled by σ. Used for close pencil interactions; see Mk4.

Also tangential version of `Thin.pd`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix PJ Ultra.Grow

open _root_.Matrix EAlg Ultra _root_.Filter Cyl Topology
open scoped _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4

def offTT (h : Half) (f : Fabric) : Fabric :=
  fun z => (1 - tt (bearing h z)) *ᵥ pd 0 f z

structure Polar (b : Budget) (r A : Hy ℝ) (f : Hy Fabric) (z : Hy X) : Prop where
  thin : Thin b r A f z
  off ⦃h : Hy Half⦄ : Ev (OnCone h r z) → Thin b r (A / R r z) (offTT h f) z

/-- Admissible squared angular width. Use an internal range, for saturation. -/
def Aperture (h : Half) (r : ℝ) (z : X) (σ : ℝ) : Prop :=
  0 < σ ∧ σ ≤ 4 ∧ d r z ≤ σ ^ 2 * R r z ∧ rad (bearing h z - axis) ≤ σ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Ax (b : Budget) (r A : Hy ℝ) (f : Hy (X → E)) (z : Hy X) : Prop where
  thin : Thin b r A f z
  axis ⦃h : Hy Half⦄ ⦃σ : Hy ℝ⦄ : Ev (OnCone h r z) → Ev (Aperture h r z σ) →
    ThinAt b r σ (A * σ^2 / d r z) (pd 0 f) z

variable {b : Budget} {r A B σ : Hy ℝ} {z : Hy X} {h : Hy Half}

/-- Flexible variant of `Aperture`. -/
structure Opens (b : Budget) (h : Hy Half) (r : Hy ℝ) (z : Hy X) (σ : Hy ℝ) : Prop where
  pos : Ev (0 < σ)
  upper : σ ≲[b] 1
  thick : d r z ≲[b] σ ^ 2 * R r z
  axial : ‖bearing h z - axis‖ ≲[b] σ

lemma opens (b : Budget) (hs : Ev (Aperture h r z σ)) : Opens b h r z σ := by
  unfold Aperture at hs
  have le : Ev (‖bearing h z - axis‖ ≤ σ) :=
    hs.mono fun hi => (norm_le_rad _).trans hi.2.2.2
  have dn : Ev (0 ≤ d r z) := .of_forall (d_nonneg _ _)
  exact ⟨hs.mono And.left, by ugrow [hs], by ugrow [dn, hs], by ugrow [le]⟩

lemma Opens.width (hs : Opens b h r z σ) : Width b r σ z :=
  ⟨hs.pos, hs.upper, by ugrow [hs.thick, hs.upper]⟩

lemma rad_axis : rad axis = 1 := rad_eq_one.mpr unit_axis_turn

lemma Opens.aperture (hs : Opens b h r z σ) (hr : Ev (0 < r)) (hc : Ev (OnCone h r z)) :
    ∃ τ : Hy ℝ, Ev (Aperture h r z τ) ∧ τ ≲[b] σ ∧ σ ≲[b] τ := by
  refine ⟨fun [_] => Real.sqrt (d r z / R r z) + rad (bearing h z - axis) + σ/(1+σ), ?_, ?_, ?_⟩
  · filter_upwards [hr, hc, hs.pos] with i hr hc hp
    have q := Real.sqrt_pos_of_pos (div_pos (d_pos hr z) (R_pos hr z))
    have p := div_pos hp (add_pos one_pos hp)
    have a := rad_nonneg (bearing h z - axis)
    refine ⟨by linarith, ?_, ?_, by linarith⟩
    · have s := Real.sqrt_le_one.mpr ((div_le_one (R_pos hr z)).mpr (d_le_R hr z))
      have t := rad_sub_le (bearing h z) axis
      rw [hc.unit, rad_axis] at t
      have : σ/(1+σ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    · rw [← div_le_iff₀ (R_pos hr z)]
      exact (Real.sqrt_le_iff.mp (by linarith)).2
  · have ha : rad (bearing h z - axis) ≲[b] σ := by
      have g : Ev (0 ≤ rad (bearing h z - axis) ∧
           rad (bearing h z - axis) ≤ √(3:ℕ) * ‖bearing h z - axis‖) :=
        .of_forall ⟨rad_nonneg _, rad_le _⟩
      ugrow [g, hs.axial]
    ugrow [ha, hs.pos, hs.thick, sizes hr z]
  · have a : Ev (0 ≤ rad (bearing h z - axis)) := .of_forall (rad_nonneg _)
    ugrow [a, hs.upper, hs.pos, sizes hr z]

lemma reg_direction {p : V 3 → E} (hp : ∀ w : V 3, rad w = 1 → ContDiffAt ℝ ∞ p w)
    (b : Budget) (hr : Ev (0 < r)) (hc : Ev (OnCone h r z)) :
    Reg b r 1 (fun y => p (bearing h y)) z :=
  (reg_bearing b hr hc).comp_left (.of_compact (isCompact_rad_eq 1) hp (hc.mono fun c => c.unit))

lemma reg_tt (b : Budget) (hr : Ev (0 < r)) (hc : Ev (OnCone h r z)) :
    Reg b r 1 (fun y => tt (bearing h y)) z :=
  reg_direction (fun _ _ => contDiffWithinAt_univ.mp (smooth_tt contDiffWithinAt_id)) b hr hc

lemma reg_off (b : Budget) (hr : Ev (0 < r)) (hc : Ev (OnCone h r z)) :
    Reg b r 1 (fun y => 1 - tt (bearing h y)) z := by
  pjet [reg_tt b hr hc]

lemma Thin.diff {f : Hy (X → E)} (hf : Thin b r A f z) (hr : Ev (0 < r)) :
    Ev (∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y) := by
  filter_upwards [hf.cd hr 1] with i hi
  filter_upwards [hi.eventually (by simp)] with _ hy
  exact hy.differentiableAt (by simp)

lemma Reg.polar {f : Hy Fabric} (hf : Reg b r A f z) (hr : Ev (0 < r)) : Polar b r A f z where
  thin := hf.thin hr
  off {_} hc := by unfold offTT; pjet [(reg_off b hr hc).thin hr, (hf.pd hr 0).thin hr]

lemma Reg.ax {f : Hy (X → E)} (hf : Reg b r A f z) (hr : Ev (0 < r)) : Ax b r A f z where
  thin := hf.thin hr
  axis {_ _} _ hs :=
    let ho := opens b hs
    (((hf.pd hr 0).thin hr).narrow hr ho.upper).mono (by ugrow [ho.thick, sizes hr z])

namespace Polar
variable {f g : Hy Fabric}

lemma mono (hf : Polar b r A f z) (hA : A ≲[b] B) : Polar b r B f z :=
  ⟨hf.thin.mono hA, fun {_} hc => (hf.off hc).mono (by ugrow [hA])⟩

lemma mono_budget {b' : Budget} (hf : Polar b r A f z) (hb : b ≤ b') : Polar b' r A f z :=
  ⟨hf.thin.mono_budget hb, fun {_} hc => (hf.off hc).mono_budget hb⟩

lemma congr (hf : Polar b r A f z) (he : Ev (g =ᶠ[𝓝 z] f)) : Polar b r A g z where
  thin := hf.thin.congr he
  off {_} hc := by
    apply (hf.off hc).congr
    filter_upwards [he] with i eq
    change _ =ᶠ[𝓝 z] _
    filter_upwards [eq.pd 0] with y hy
    rw [offTT, offTT, hy]

lemma add (hf : Polar b r A f z) (hg : Polar b r A g z) (hr : Ev (0 < r)) :
    Polar b r A (f + g) z where
  thin := hf.thin.add hg.thin
  off {_} hc := by
    apply ((hf.off hc).add (hg.off hc)).congr
    filter_upwards [hf.thin.diff hr, hg.thin.diff hr] with i df dg
    change _ =ᶠ[𝓝 z] _
    filter_upwards [df, dg] with y dy ey
    simp only [offTT, pd_add dy ey, mulVec_add]

lemma smul (hf : Polar b r A f z) {p : Hy (X → ℝ)} (hp : Reg b r B p z)
    (hr : Ev (0 < r)) : Polar b r (B*A) (p • f) z where
  thin := (hp.thin hr).smul hf.thin
  off {h} hc := by
    have ht : Thin b r (B * A / R r z)
        (fun y => (1 - tt (bearing h y)) *ᵥ (pd 0 p y • f y) + p y • offTT h f y) z := by
      pjet [(reg_off b hr hc).thin hr, (hp.pd hr 0).thin hr, hp.thin hr, hf.thin, hf.off hc]
    apply ht.congr
    filter_upwards [hf.thin.diff hr, (hp.thin hr).diff hr] with i df dp
    change _ =ᶠ[𝓝 z] _
    filter_upwards [df, dp] with _ dy ey
    rw [offTT, offTT, pd_smul ey dy, mulVec_add, mulVec_smul, mulVec_smul]

lemma const_smul (hf : Polar b r A f z) {c : Hy ℝ} (hc : c ≲[b] B)
    (hr : Ev (0 < r)) : Polar b r (B*A) (c • f) z :=
  hf.smul (Seen.const (c := c) (by ugrow [hc])) hr

lemma neg (hf : Polar b r A f z) (hr : Ev (0 < r)) : Polar b r A (-f) z :=
  ((hf.const_smul (c := -1) (B := 1) (by ugrow []) hr).mono (by ugrow [])).congr
    (.of_forall (by simp))

lemma sub (hf : Polar b r A f z) (hg : Polar b r A g z) (hr : Ev (0 < r)) :
    Polar b r A (f - g) z :=
  (hf.add (hg.neg hr) hr).congr (.of_forall (by simp [sub_eq_add_neg]))
end Polar

namespace Ax
variable {f g : Hy (X → E)}

lemma mono (hf : Ax b r A f z) (hA : A ≲[b] B) : Ax b r B f z :=
  ⟨hf.thin.mono hA, fun {_ _} hc hs => (hf.axis hc hs).mono (by ugrow [hA])⟩

lemma mono_budget {b' : Budget} (hf : Ax b r A f z) (hb : b ≤ b') : Ax b' r A f z :=
  ⟨hf.thin.mono_budget hb, fun {_ _} hc hs => (hf.axis hc hs).mono_budget hb⟩

lemma congr (hf : Ax b r A f z) (he : Ev (g =ᶠ[𝓝 z] f)) : Ax b r A g z where
  thin := hf.thin.congr he
  axis {_ _} hc hs := by
    apply (hf.axis hc hs).congr
    filter_upwards [he] with i eq
    exact eq.pd 0

lemma add (hf : Ax b r A f z) (hg : Ax b r A g z) (hr : Ev (0 < r)) :
    Ax b r A (f + g) z where
  thin := hf.thin.add hg.thin
  axis {_ _} hc hs := by
    apply ((hf.axis hc hs).add (hg.axis hc hs)).congr
    filter_upwards [hf.thin.diff hr, hg.thin.diff hr] with i df dg
    change _ =ᶠ[𝓝 z] _
    filter_upwards [df, dg] with y dy ey
    exact pd_add dy ey

lemma smul (hf : Ax b r A f z) {p : Hy (X → ℝ)} (hp : Reg b r B p z)
    (hr : Ev (0 < r)) : Ax b r (B*A) (p • f) z where
  thin := (hp.thin hr).smul hf.thin
  axis {_ σ} hc hs := by
    have ho := opens b hs
    have ht : ThinAt b r σ (B * A * σ^2 / d r z)
        (fun y => pd 0 p y • f y + p y • pd 0 f y) z := by
      pjet [((hp.pd hr 0).thin hr).narrow hr ho.upper, (hp.thin hr).narrow hr ho.upper,
        hf.thin.narrow hr ho.upper, hf.axis hc hs, ho.thick, sizes hr z]
    apply ht.congr
    filter_upwards [hf.thin.diff hr, (hp.thin hr).diff hr] with i df dp
    change _ =ᶠ[𝓝 z] _
    filter_upwards [df, dp] with _ dy ey
    exact pd_smul ey dy

lemma const_smul (hf : Ax b r A f z) {c : Hy ℝ} (hc : c ≲[b] B)
    (hr : Ev (0 < r)) : Ax b r (B*A) (c • f) z :=
  hf.smul (Seen.const (c := c) (by ugrow [hc])) hr

lemma neg (hf : Ax b r A f z) (hr : Ev (0 < r)) : Ax b r A (-f) z :=
  ((hf.const_smul (c := -1) (B := 1) (by ugrow []) hr).mono (by ugrow [])).congr
    (.of_forall (by simp))

lemma sub (hf : Ax b r A f z) (hg : Ax b r A g z) (hr : Ev (0 < r)) :
    Ax b r A (f - g) z :=
  (hf.add (hg.neg hr) hr).congr (.of_forall (by simp [sub_eq_add_neg]))

lemma derivative (hf : Ax b r A f z) (hr : Ev (0 < r)) (hc : Ev (OnCone h r z))
    (hs : Opens b h r z σ) : ThinAt b r σ (A * σ^2 / d r z) (pd 0 f) z := by
  obtain ⟨τ, ha, hu, hl⟩ := hs.aperture hr hc
  exact ((hf.axis hc ha).narrow hr (opens b ha).pos hs.upper hl).mono (by ugrow [hu])
end Ax

/-! ## Tangential derivatives -/

private def tangentCurve (h : Half) (y v : X) (t : ℝ) : X :=
  y + t • v - (s h (y + t • v) - s h y) • e₀

private lemma tangent_zero (h : Half) (y v : X) : tangentCurve h y v 0 = y := by
  simp [tangentCurve]

private lemma tangent_space (h : Half) (y v : X) (t : ℝ) :
    sp (tangentCurve h y v t) = sp y + t • sp v := by
  simp [tangentCurve, e₀, sp_add, sp_smul, sp_sub]

private lemma tangent_s (h : Half) (y v : X) (t : ℝ) :
    s h (tangentCurve h y v t) = s h y := by
  simp only [s, ρ, tangent_space]
  simp [tangentCurve, e₀, s, ρ, sp_add, sp_smul]
  ring

private lemma tangent_deriv {h : Half} {y v : X} (hy : 0 < ρ y)
    (hv : wick (bearing h y) ⬝ᵥ v = 0) :
    HasDerivAt (tangentCurve h y v) v 0 := by
  have dc : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y)
  have ds := ((smooth_s h hy).differentiableAt (n := 1) one_ne_zero).hasFDerivAt
  have dt := ds.comp_hasDerivAt_of_eq 0 dc (by simp)
  rw [fderiv_s h hy, ← wick, hv] at dt
  simpa using! (dc.sub ((dt.sub_const (s h y)).smul_const e₀))

variable {f : Hy (X → E)}

lemma ThinAt.tangent {a : Hy ℝ} {v : Hy (X → X)}
    (hf : ThinAt b r σ A f z) (hr : Ev (0 < r)) (hs : Width b r σ z)
    (hc : Ev (OnCone h r z)) (ha : Ev (0 < a))
    (hv : Ev (∀ᶠ y in 𝓝 z, wick (bearing h y) ⬝ᵥ v y = 0))
    (hw : ThinAt b r σ (R r z) (fun y => sp (a • v y)) z)
    (ht : ThinAt b r σ (σ * R r z) (fun y => tran (sp (a • v y))) z) :
    ThinAt b r σ (A / a) (fun y => _root_.fderiv ℝ f y (v y)) z := by
  apply hf.derivative ha (by simpa [lens] using hf.cd hr hs 1)
    (fun y => tangentCurve h y (a • v y))
  · filter_upwards [hc, hv] with i c w
    change ∀ᶠ y in 𝓝 z, _
    filter_upwards [c.eventually, w] with y cy wy
    exact ⟨tangent_zero .., tangent_deriv cy.pos (by rw [dotProduct_smul, wy, smul_zero])⟩
  let p : Hy (X × ℝ → X) := fun y => (lens r σ z).go y.1
  have look : Looks b r σ z p 0 :=
    (looks_lens hr hs.upper z).compose (.of_forall rfl) (by pjet [])
  refine Looks.probes ⟨?_, ?_, ?_, ?_⟩ hr hs.pos
  · exact .of_forall ((tangent_zero ..).trans (Eye.center _))
  · simp only [tangent_space]
    pjet [look.space, hw.plot hr hs.pos look]
  · apply look.thin.congr
    filter_upwards [hc] with i c
    filter_upwards with y
    rw [tick_cone c, tangent_s, tick_cone c]
  · simp only [tangent_space, add_sub_right_comm _ _ (sp _), tran_add, tran_smul]
    pjet [look.cross, ht.plot hr hs.pos look]

/-- Tangential partial, killing the optical function. -/
def tang (h : Half) (i : Fin 4) (f : X → E) : X → E :=
  fun y => pd i f y - wick (bearing h y) i • pd 0 f y

lemma tang_add_pd (h : Half) (i : Fin 4) (f : X → E) (y : X) :
    tang h i f y + wick (bearing h y) i • pd 0 f y = pd i f y :=
  sub_add_cancel ..

lemma ThinAt.tang (hf : ThinAt b r σ A f z) (hr : Ev (0 < r)) (hs : Width b r σ z)
    (hc : Ev (OnCone h r z)) (i : Fin 4) :
    ThinAt b r σ (A / (σ * R r z)) (Pulse.tang h i f) z := by
  let v : Hy (X → X) := fun y => Pi.single i 1 - wick (bearing h y) i • Pi.single 0 1
  have ha : Ev (0 < σ * R r z) := (hs.pos.and (positive_R hr z)).mono fun h => mul_pos h.1 h.2
  unfold Pulse.tang
  simp only [SmoothBranching.pd, ← map_smul, ← map_sub]
  apply hf.tangent (v := v) hr hs hc ha
  · apply Ev.of_forall
    intro
    filter_upwards with y
    simp [v, dotProduct_sub, dotProduct_smul, wick]
  · simp only [v, sp_smul, sp_sub, ← e₀_single, e₀, sp_tx, smul_zero, sub_zero]
    apply Seen.const; simp only [norm_smul]; ugrow [hs.upper]
  · simp only [v, sp_smul, sp_sub, ← e₀_single, e₀, sp_tx, smul_zero, sub_zero, tran_smul]
    apply Seen.const; simp only [norm_smul]; ugrow []

lemma Thin.tang (hf : Thin b r A f z) (hr : Ev (0 < r))
    (hc : Ev (OnCone h r z)) (i : Fin 4) :
    Thin b r (A / R r z) (Pulse.tang h i f) z :=
  (ThinAt.tang hf hr (.one hr) hc i).mono (by ugrow [])

lemma jet_tran {g : Hy (E → V 3)} {x : Hy E} (hg : AllJetAt b A g x) :
    AllJetAt b A (fun y => tran (g y)) x := by
  unfold tran
  pjet [hg]

lemma Opens.cross (hs : Opens b h r z σ) :
    ‖tran (sp z)‖ ≲[b] σ * R r z := by
  have t : AllJetAt b σ (fun _ : ℝ => tran (bearing h z - axis)) 0 := by
    have d : AllJetAt b σ (fun _ : ℝ => bearing h z - axis) 0 := .const hs.axial
    exact jet_tran d
  have tw := t.val
  simp only [tran_sub, tran_axis, sub_zero] at tw
  have e : Ev (‖tran (sp z)‖ = |h.sign * ρ z| * ‖tran (bearing h z)‖) := by
    apply Ev.of_forall
    intro
    rw [← Real.norm_eq_abs, ← norm_smul, ← tran_smul]
    conv_lhs => rw [← put_s h z]
    rw [put, sp_tx]
  have g : Ev (0 ≤ ρ z ∧ ρ z ≤ R r z) := .of_forall ⟨ρ_nonneg _, ρ_le_R ..⟩
  ugrow [e, g, tw, sign_size h]

lemma Opens.tran_space (hs : Opens b h r z σ) :
    ThinAt b r σ (σ * R r z) (fun y => tran (sp y)) z := by
  apply ((lens_cross b r σ z).add (.const hs.cross)).congr
  apply Ev.of_forall
  intro
  filter_upwards with y
  rw [tran_sub, sub_add_cancel]

lemma Opens.tran_bearing (hs : Opens b h r z σ) (hr : Ev (0 < r)) (hc : Ev (OnCone h r z)) :
    ThinAt b r σ σ (fun y => tran (bearing h y)) z := by
  simp only [bearing, dir, tran_smul, show ∀ y, rad (sp y) = ρ y from fun _ => rfl]
  have val : Ev (ρ ((lens r σ z).go 0) = ρ z) := .of_forall (congrArg _ (Eye.center _))
  pjet [val, sign_size h, hs.tran_space, ((reg_ρ b hr hc).thin hr).narrow hr hs.upper,
    cone_sizes hr hc]

/-- Ray derivative in a specified bearing field. -/
def along (w : X → V 3) (f : X → E) : X → E :=
  fun y => fderiv ℝ f y (ray (w y))

lemma ThinAt.along (hf : ThinAt b r σ A f z) (hr : Ev (0 < r)) (hs : Opens b h r z σ)
    (hc : Ev (OnCone h r z)) :
    ThinAt b r σ (A / R r z) (Pulse.along (bearing h) f) z := by
  apply hf.tangent hr hs.width hc (positive_R hr z)
  · filter_upwards [hc] with i ci
    filter_upwards [ci.eventually] with y cy
    exact wick_ray (rad_eq_one.mp cy.unit)
  · simp only [sp_smul, ray, sp_tx]
    pjet [((reg_bearing b hr hc).thin hr).narrow hr hs.upper]
  · simp only [sp_smul, ray, sp_tx, tran_smul]
    pjet [hs.tran_bearing hr hc]

lemma Opens.one (b : Budget) (hr : Ev (0 < r)) (hc : Ev (OnCone h r z)) : Opens b h r z 1 := by
  refine ⟨.of_forall one_pos, by ugrow [], by ugrow [sizes hr z], ?_⟩
  have h : Ev (‖bearing h z - axis‖ ≤ 1+1) := by
    filter_upwards [hc] with i c
    exact (norm_le_rad _).trans ((rad_sub_le ..).trans (by rw [c.unit, rad_axis]))
  ugrow [h]

lemma Thin.along (hf : Thin b r A f z) (hr : Ev (0 < r)) (hc : Ev (OnCone h r z)) :
    Thin b r (A / R r z) (Pulse.along (bearing h) f) z :=
  ThinAt.along hf hr (.one b hr hc) hc

lemma reg_wick (b : Budget) (hr : Ev (0 < r)) (hc : Ev (OnCone h r z)) :
    Reg b r 1 (fun y => wick (bearing h y)) z :=
  reg_direction (fun _ _ => wick_cd contDiffAt_id) b hr hc

lemma Ax.pd (hf : Ax b r A f z) (hr : Ev (0 < r)) (hs : Opens b h r z σ)
    (hc : Ev (OnCone h r z)) (i : Fin 4) :
    ThinAt b r σ (A * σ^2 / d r z) (SmoothBranching.pd i f) z := by
  have ht : ThinAt b r σ (A * σ^2 / d r z)
      (fun y => tang h i f y + wick (bearing h y) i • SmoothBranching.pd 0 f y) z := by
    pjet [(hf.thin.tang hr hc i).narrow hr hs.upper, hf.derivative hr hc hs,
      ((reg_wick b hr hc).thin hr).narrow hr hs.upper, hs.thick, sizes hr z]
  simpa only [tang_add_pd] using ht

lemma Polar.pd_off {f : Hy Fabric} (hf : Polar b r A f z)
    (hr : Ev (0 < r)) (hc : Ev (OnCone h r z)) (i : Fin 4) :
    Thin b r (A / R r z) (fun y => (1 - tt (bearing h y)) *ᵥ pd i f y) z := by
  have ht : Thin b r (A / R r z)
      (fun y => (1 - tt (bearing h y)) *ᵥ tang h i f y +
        wick (bearing h y) i • offTT h f y) z := by
    pjet [hf.thin.tang hr hc i, hf.off hc, (reg_off b hr hc).thin hr, (reg_wick b hr hc).thin hr]
  simpa only [offTT, ← mulVec_smul, ← mulVec_add, tang_add_pd] using ht

/-! ## Dilations -/

def blow (a : ℝ) (f : X → E) : X → E := fun y => f (a • y)

section
variable {a : ℝ}

lemma tilt_smul (ha : 0 < a) (r : ℝ) (z : X) :
    tilt (a*r) (a • z) = tilt r z := by
  classical
  simp only [tilt]
  exact if_congr (onCone_smul ha) rfl (if_congr (onCone_smul ha) rfl rfl)

lemma tick_smul (ha : 0 < a) (r : ℝ) (z y : X) :
    tick (a*r) (a • z) (a • y) = a * tick r z y := by
  rw [tick, tick, ρ_smul, abs_of_pos ha, tilt_smul ha, Pi.smul_apply, smul_eq_mul]
  ring

lemma lens_smul (ha : 0 < a) (r σ : ℝ) (z y : X) :
    (lens (a*r) σ (a • z)).go y = a • (lens r σ z).go y := by
  apply tick_ext (r := a*r) (z := a • z)
  · rw [tick_lens, tick_smul ha, d_smul ha, tick_smul ha, tick_lens]; ring
  · rw [sp_lens, sp_smul, R_smul ha, sp_smul, sp_lens, smul_add, smul_smul]

lemma aperture_smul (ha : 0 < a) {r σ : ℝ} {h : Half} {z : X} :
    Aperture h (a*r) (a • z) σ ↔ Aperture h r z σ := by
  unfold Aperture
  rw [d_smul ha, R_smul ha, mul_left_comm _ a, mul_le_mul_iff_right₀ ha, bearing_smul ha]

lemma pd_blow (a : ℝ) (f : X → E) (y : X) (i : Fin 4) :
    pd i (blow a f) y = a • pd i f (a • y) := by
  unfold pd blow
  rw [fderiv_comp_smul]
  rfl

lemma offTT_blow (ha : 0 < a) (h : Half) (f : Fabric) (y : X) :
    offTT h (blow a f) y = a • offTT h f (a • y) := by
  rw [offTT, offTT, pd_blow, mulVec_smul, bearing_smul ha]

end

variable {a : Hy ℝ}

lemma Reg.blow (hf : Reg b (a*r) A f (a • z)) (ha : Ev (0 < a)) :
    Reg b r A (Pulse.blow a f) z := by
  apply hf.jet.congr
  filter_upwards [ha] with i ia
  filter_upwards with y
  dsimp only [Pulse.blow, disk]
  rw [smul_add, smul_smul, R_smul ia]

lemma ThinAt.blow (hf : ThinAt b (a*r) σ A f (a • z)) (ha : Ev (0 < a)) :
    ThinAt b r σ A (Pulse.blow a f) z := by
  apply hf.jet.congr
  filter_upwards [ha] with i ia
  filter_upwards with y
  rw [Pulse.blow, lens_smul ia]

lemma Thin.blow (hf : Thin b (a*r) A f (a • z)) (ha : Ev (0 < a)) :
    Thin b r A (Pulse.blow a f) z :=
  ThinAt.blow hf ha

lemma cone_smul (hc : Ev (OnCone h r z)) (ha : Ev (0 < a)) :
    Ev (OnCone h (a*r) (a • z)) :=
  (hc.and ha).mono fun t => (onCone_smul t.2).mpr t.1

lemma Polar.blow {f : Hy Fabric} (hf : Polar b (a*r) A f (a • z)) (ha : Ev (0 < a)) :
    Polar b r A (Pulse.blow a f) z where
  thin := hf.thin.blow ha
  off {h} hc := by
    have e : Ev (R (a*r) (a • z) = a * R r z) := ha.mono fun i => R_smul i _ _
    apply (((hf.off (cone_smul hc ha)).blow ha).const_smul (a := a) (W₁ := a) (by ugrow [])).mono
      (W₂ := A / R r z) (by ugrow [e, ha]) |>.congr
    filter_upwards [ha] with i ia
    filter_upwards with y
    exact offTT_blow ia h f y

lemma Ax.blow (hf : Ax b (a*r) A f (a • z)) (ha : Ev (0 < a)) :
    Ax b r A (Pulse.blow a f) z where
  thin := hf.thin.blow ha
  axis {h σ} hc hs := by
    have ht : Ev (Aperture h (a*r) (a • z) σ) := (ha.and hs).mono fun t => (aperture_smul t.1).mpr t.2
    have e : Ev (d (a*r) (a • z) = a * d r z) := ha.mono fun i => d_smul i _ _
    apply ((((hf.axis (cone_smul hc ha) ht).blow ha).const_smul (a := a) (W₁ := a)
      (by ugrow [])).mono (by ugrow [e, ha])).congr
    exact .of_forall (.of_forall (fun _ => pd_blow ..))

variable {r' : Hy ℝ} {z' : Hy X}

lemma Polar.congr_point {f : Hy Fabric} (hf : Polar b r A f z)
    (er : Ev (r = r')) (ez : Ev (z = z')) : Polar b r' A f z' where
  thin := hf.thin.congr_point er ez
  off {h} hc := by
    have c : Ev (OnCone h r z) := by
      filter_upwards [hc, er, ez] with i c ri zi; rwa [ri, zi]
    have eq : Ev (R r z = R r' z') := by
      filter_upwards [er, ez] with i ri zi; rw [ri, zi]
    exact ((hf.off c).congr_point er ez).mono (by ugrow [eq])

lemma Ax.congr_point (hf : Ax b r A f z)
    (er : Ev (r = r')) (ez : Ev (z = z')) : Ax b r' A f z' where
  thin := hf.thin.congr_point er ez
  axis {h σ} hc hs := by
    have c : Ev (OnCone h r z) := by
      filter_upwards [hc, er, ez] with i c ri zi; rwa [ri, zi]
    have hσ : Ev (Aperture h r z σ) := by
      filter_upwards [hs, er, ez] with i si ri zi; rwa [ri, zi]
    have eq : Ev (d r z = d r' z') := by
      filter_upwards [er, ez] with i ri zi; rw [ri, zi]
    exact ((hf.axis c hσ).congr_point er ez).mono (by ugrow [eq])

/-! ## Hessian bookkeeping -/

section
variable {z : X} {p : X → E}

/-- Relating the vertical derivative and `pd 0`. -/
lemma vertical_deriv (hp : DifferentiableAt ℝ p z) (h : Half) :
    HasDerivAt (fun t => p (setS h z t)) (pd 0 p z) (s h z) := by
  have g := hp.hasFDerivAt.comp_hasDerivAt_of_eq _ (deriv_setS ..)
    (setS_self h z).symm
  rwa [e₀_single] at g

lemma pd_vertical_zero (hp : DifferentiableAt ℝ p z) {h : Half}
    (he : ∀ t, p (setS h z t) = p z) : pd 0 p z = 0 := by
  have d := vertical_deriv hp h
  simp only [he] at d
  exact d.unique (hasDerivAt_const ..)

lemma pd_vertical_mulVec {n m : ℕ} (h : Half) (M : V 3 → Mat n m)
    {p : X → V m} (hp : DifferentiableAt ℝ p z)
    (hp' : DifferentiableAt ℝ (fun y => M (bearing h y) *ᵥ p y) z) :
    pd 0 (fun y => M (bearing h y) *ᵥ p y) z = M (bearing h z) *ᵥ pd 0 p z := by
  have d := vertical_deriv hp' h
  simp only [bearing_setS] at d
  exact d.unique ((M (bearing h z)).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    _ (vertical_deriv hp h))

def normal (h : Half) (i : Fin 4) : X → ℝ :=
  fun y => wick (bearing h y) i

lemma tang_eq (h : Half) (i : Fin 4) (p : X → E) :
    tang h i p = pd i p - normal h i • pd 0 p := rfl

lemma normal_cd {n : ℕ∞ω} (h : Half) (i : Fin 4) (hz : 0 < ρ z) :
    ContDiffAt ℝ n (normal h i) z :=
  contDiffAt_pi.mp (wick_cd (smooth_bearing h hz)) i

lemma pd_normal_time (h : Half) (i : Fin 4) (hz : 0 < ρ z) :
    pd 0 (normal h i) z = 0 :=
  pd_vertical_zero (h := h) ((normal_cd h i hz).differentiableAt one_ne_zero)
    (fun t => by rw [normal, normal, bearing_setS])

lemma tang_cd {n m : ℕ∞ω} (hp : ContDiffAt ℝ n p z) (hz : 0 < ρ z)
    (h : Half) (i : Fin 4) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (tang h i p) z :=
  (hp.pd i hm).sub ((normal_cd h i hz).smul (hp.pd 0 hm))

lemma pd_tang (hp : ContDiffAt ℝ 2 p z) (hz : 0 < ρ z)
    (h : Half) (i j : Fin 4) :
    pd i (tang h j p) z = pd i (pd j p) z -
      (pd i (normal h j) z • pd 0 p z + normal h j z • pd i (pd 0 p) z) := by
  have hk := (normal_cd h j hz).differentiableAt one_ne_zero
  have d (k : Fin 4) := (hp.pd k (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [tang_eq, pd_sub (d j) (hk.smul (d 0)), pd_smul hk (d 0)]

lemma pd_tang_time (hp : ContDiffAt ℝ 2 p z) (hz : 0 < ρ z)
    (h : Half) (i : Fin 4) :
    pd 0 (tang h i p) z = tang h i (pd 0 p) z := by
  rw [pd_tang hp hz, pd_normal_time h i hz, pd_comm hp, zero_smul, zero_add]
  rfl

lemma hessian_split (hp : ContDiffAt ℝ 2 p z) (hz : 0 < ρ z)
    (h : Half) (i j : Fin 4) :
    pd i (pd j p) z =
      (normal h i z * normal h j z) • pd 0 (pd 0 p) z +
      (normal h i z • tang h j (pd 0 p) z + normal h j z • tang h i (pd 0 p) z +
        pd i (normal h j) z • pd 0 p z) +
      tang h i (tang h j p) z := by
  conv_rhs => rhs; rw [tang, pd_tang_time hp hz, pd_tang hp hz]
  rw [mul_comm, mul_smul]
  simp only [tang, normal, smul_sub]
  abel

end

lemma Polar.pd0_off {f : Hy Fabric} (hf : Polar b r A f z)
    (hr : Ev (0 < r)) (hc : Ev (OnCone h r z)) :
    Thin b r (A / R r z / d r z)
      (fun y => (1 - tt (bearing h y)) *ᵥ pd 0 (pd 0 f) y) z := by
  apply ((hf.off hc).pd hr 0).congr
  filter_upwards [(hf.off hc).diff hr, (hf.thin.pd hr 0).diff hr] with i e d
  change _ =ᶠ[𝓝 z] _
  filter_upwards [d,e] with y dy ey
  exact (pd_vertical_mulVec h (fun w => 1 - tt w) dy ey).symm

lemma reg_normal (b : Budget) (hr : Ev (0 < r)) (hc : Ev (OnCone h r z)) (i : Fin 4) :
    Reg b r 1 (normal h i) z :=
  (reg_wick b hr hc).apply i

/-- Paying just the TT-valued rank-one conormal term leaves a Hessian
one order better in d/R. -/
lemma Polar.debited {f : Hy Fabric} (hf : Polar b r A f z)
    (hr : Ev (0 < r)) (hc : Ev (OnCone h r z)) (i j : Fin 4) :
    Thin b r (A / R r z / d r z)
      (fun y => pd i (pd j f) y -
        (normal h i y * normal h j y) • (tt (bearing h y) *ᵥ pd 0 (pd 0 f) y)) z := by
  have ht : Thin b r (A / R r z / d r z)
      (fun y => tang h i (pd j f) y + normal h i y • tang h j (pd 0 f) y +
        (normal h i y * normal h j y) • ((1 - tt (bearing h y)) *ᵥ pd 0 (pd 0 f) y)) z := by
    pjet [(hf.thin.pd hr j).tang hr hc i, (hf.thin.pd hr 0).tang hr hc j,
      hf.pd0_off hr hc, (reg_normal b hr hc i).thin hr, (reg_normal b hr hc j).thin hr]
  apply ht.congr
  filter_upwards [hf.thin.cd hr 2] with i hi
  change _ =ᶠ[𝓝 z] _
  filter_upwards [hi.eventually (by simp)] with y dy
  simp only [normal, tang, sub_mulVec, one_mulVec, mul_smul, smul_sub]
  rw [pd_comm dy 0 j]
  abel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse
