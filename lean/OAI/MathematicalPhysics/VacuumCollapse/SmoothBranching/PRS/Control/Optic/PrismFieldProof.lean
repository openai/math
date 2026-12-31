module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPrismField
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPlot

/-!
# Exterior field costs

Implementation of `FieldAPI`, by fundamental tiles for the chamber coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic

set_option autoImplicit false

noncomputable section

section
namespace FieldProof
open scoped Ultra.Grow

open Cyl Ultra Real Set Filter
open scoped ContDiff Topology FastInstances FastInstances.Normed

variable {B : Budget} {A : Hy ℝ}

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

public theorem fixSide (b : Hy Bool) : ∃ c : Bool, Ev (b = c) := by
  by_cases h : Ev (b = true)
  · exact ⟨_, h⟩
  · exact ⟨false, (ev_not.mpr h).mono (Bool.not_eq_true _).mp⟩

theorem via_compact {s : Set E} (hs : IsCompact s) {f : Bool → E → F}
    (hf : ∀ c x, x ∈ s → ContDiffAt ℝ ∞ (f c) x)
    (c : Hy Bool) {x : Hy E} (hx : Ev (x ∈ s)) : SmoothJetAt B 1 (f c) x := by
  obtain ⟨b, e⟩ := fixSide c
  exact (JAt.of_compact hs (hf b) hx).congr (e.mono fun e => by rw [e])

public theorem jet_diff (x : Hy E) : SmoothJetAt B 1 (fun u => u - x) x := by
  simp_rw [sub_eq_neg_add]
  exact .comp_add_left _ (.id (by simp; ugrow []))

end

/-! ## Normalized charts

Centering and scaling: for the chart at y, use the map Z, the chamber
embedding into Cartesian variables scaled down by the basepoint radius;
Y for the inverse. Translating the basepoint in chamber time changes
neither jet (except for an irrelevant constant of Y), so we're down
to prices on a compact transverse slice.
-/

section

variable (c : Bool)

def τ (y : V 4) : V 4 := tx (-(y 0)) 0

def φ (y : V 4) : V 4 := τ y + y

theorem compact_mem {y : V 4} (hy : rad (sp y) ≤ 0.14) : rad (φ y) ≤ 0.14 := by
  rw [← tx_sp (φ y), φ, sp_add, τ, sp_tx, Pi.add_apply, tx_zero, neg_add_cancel, zero_add]
  simpa [rad_tx, Real.sqrt_sq (rad_nonneg _)]

theorem putφ (y : V 4) : putAt c (φ y) = exp (-(y 0)) • putAt c y := by
  rw [φ, add_comm, τ, putAt_shift]

theorem radφ (y : V 4) : rad (putAt c (φ y)) = exp (-(y 0)) * rad (putAt c y) := by
  rw [putφ, rad_smul, abs_of_pos (exp_pos _)]

theorem dirφ (y : V 4) : dir (putAt c (φ y)) = dir (putAt c y) := by
  rw [putφ, dir_smul (exp_pos _)]

def Z (y v : V 4) : V 4 := (rad (putAt c y))⁻¹ • putAt c v

def Y (y z : V 4) : V 4 := getAt c (rad (putAt c y) • z)

theorem Ydir (y : V 4) : Y c y (dir (putAt c y)) = y := by
  rw [Y, rad_smul_dir, getAt_putAt]

theorem Zφ (y v : V 4) : Z c (φ y) (τ y + v) = Z c y v := by
  rw [Z, radφ, add_comm, τ, putAt_shift, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (exp_pos _).ne', mul_one, Z]

theorem rad_ne (y : V 4) : rad (putAt c y) ≠ 0 :=
  rad_eq_zero.not.mpr (putAt_ne _ _)

theorem port_nhd (y : V 4) : ∀ᶠ z in 𝓝 (dir (putAt c y)), rad (putAt c y) • z ∈ port c :=
  ((continuous_id'.const_smul (rad (putAt c y))).continuousAt)
    ((isOpen_port _).mem_nhds (by rw [Pi.smul_apply, rad_smul_dir]; exact putAt_mem ..))

theorem Yφ (y : V 4) :
    ∀ᶠ z in 𝓝 (dir (putAt c y)), Y c y z - y = Y c (φ y) z - φ y := by
  filter_upwards [port_nhd c y] with z hz
  rw [Y, Y, radφ, ← smul_smul, getAt_exp_smul hz, φ, τ, add_comm _ y, add_sub_add_right_eq_sub]

end

section
open scoped Ultra.JGrow

variable (c : Hy Bool) {y : Hy (V 4)} (hy : Ev (rad (sp y) ≤ 0.14))
include hy

public theorem jet_Z :
    SmoothJetAt B 1 (fun v => (rad (putAt c y))⁻¹ • putAt c v) y := by
  have hm := hy.mono compact_mem
  have h₁ : SmoothJetAt B 1 (putAt c) (φ y) :=
    via_compact (isCompact_rad_le _) (fun c _ _ => (contDiff_putAt c).contDiffAt) c hm
  have h₂ : SmoothJetAt B 1 (fun v => (rad (putAt c v))⁻¹) (φ y) :=
    via_compact (isCompact_rad_le _) (f := fun c v => (rad (putAt c v))⁻¹)
      (fun c v _ => ((contDiffAt_rad (putAt_ne c v)).comp v
        (contDiff_putAt c).contDiffAt).inv (rad_ne c v)) c hm
  have h : SmoothJetAt B 1 (Z c (φ y)) (φ y) := by
    unfold Z; jgrow [h₁, h₂.val]
  simpa only [Zφ] using! h.comp_add_left (τ y)

theorem jet_Y : SmoothJetAt B 1 (fun z => Y c y z - y) (dir (putAt c y)) := by
  have hm := hy.mono compact_mem
  have hr : SmoothJetAt B 1 (fun v => rad (putAt c v)) (φ y) :=
    via_compact (isCompact_rad_le _) (f := fun c v => rad (putAt c v))
      (fun c v _ => (contDiffAt_rad (putAt_ne c v)).comp v (contDiff_putAt c).contDiffAt) c hm
  have hg : SmoothJetAt B 1 (getAt c) (putAt c (φ y)) := by
    obtain ⟨b, e⟩ := fixSide c
    refine (JAt.of_compact ((isCompact_rad_le 0.14).image (contDiff_putAt b).continuous)
      (f := getAt b) ?_ ?_).congr (e.mono fun e => by rw [e])
    · rintro _ ⟨_, -, rfl⟩; exact contDiffAt_getAt (putAt_mem ..)
    · filter_upwards [e, hm] with _ e hm
      exact ⟨_, hm, by rw [e]⟩
  have hd : ‖dir (putAt c (φ y))‖ ≲[B] 1 :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall ((norm_le_rad _).trans_eq
      (rad_dir (putAt_ne _ _))))
  have h : SmoothJetAt B 1 (Y c (φ y)) (dir (putAt c (φ y))) := by
    unfold Y
    exact JAt.comp_left (by jgrow [hr.val, hd]) (by simpa)
  have h' := h.sub (.const h.val)
  simp only [↓Ydir, dirφ] at h'
  exact h'.congr (.of_forall (Yφ c y))

variable {c} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cj_put {f : Hy (V 4 → E)} :
    CJ B A f (putAt c y) ↔ SmoothJetAt B A (f ∘ putAt c) y := by
  constructor
  · intro h
    have t := (jet_Z c hy).comp_left h
    simpa only [smul_inv_smul₀ (rad_ne _ _)] using! t
  · intro h
    refine (JAt.comp_centered (f := Y c y) (g := f ∘ putAt c)
      (by simpa only [Ydir]) (by simpa only [Ydir] using jet_Y c hy)).congr ?_
    refine .of_forall ((port_nhd c y).mono fun z hz => ?_)
    simp only [Function.comp_apply, Y, putAt_getAt hz]

omit hy in
theorem jet_fast (f : Hy (V 4 → V 4)) {x : Hy (V 4)}
    (h : SmoothJetAt B 1 (fun v => f v - f x) x) (θ : Hy ℝ) :
    SmoothJetAt B 1 (fun z => (f z.1, z.2) - (f x, θ)) (x, θ) :=
  (JAt.comp_centered h (f := Prod.fst) (jet_diff (x, θ)).fst).prodMk (jet_diff (x, θ)).snd

omit hy in
theorem comp_fast (f : Hy (V 4 → V 4)) {x : Hy (V 4)} {θ : Hy ℝ} {g : Hy (V 4 × ℝ → E)}
    (hg : SmoothJetAt B A g (f x, θ)) (hf : SmoothJetAt B 1 (fun v => f v - f x) x) :
    SmoothJetAt B A (fun z => g (f z.1, z.2)) (x, θ) :=
  JAt.comp_centered (x := (x, θ)) (f := fun z : V 4 × ℝ => (f z.1, z.2)) hg (jet_fast f hf θ)

theorem cjfast_put {f : Hy (V 4 × ℝ → E)} {θ : Hy ℝ} :
    CJfast B A f (putAt c y) θ ↔ SmoothJetAt B A (fun z => f (putAt c z.1, z.2)) (y, θ) := by
  constructor
  · intro h
    have hZ : SmoothJetAt B 1 (Z c y) y := jet_Z c hy
    have t := comp_fast (Z c y) (x := y) h (hZ.sub (.const hZ.val))
    simpa only [Z, smul_inv_smul₀ (rad_ne _ _)] using t
  · intro h
    refine (comp_fast (Y c y) (x := dir (putAt c y)) (θ := θ)
      (g := fun z => f (putAt c z.1, z.2)) (by simpa only [Ydir])
      (by simpa only [Ydir] using jet_Y c hy)).congr ?_
    refine .of_forall ?_; intro
    have hd : ContinuousAt Prod.fst (dir (putAt c y), θ) := continuous_fst.continuousAt
    exact (hd.eventually (port_nhd c y)).mono fun z hz => by simp only [Y, putAt_getAt hz]

end

/-! ## Twist weights -/

theorem weight_dy {s : Site} (hs : 2 ≤ s.ticks) {z : ℂ} (hz : z ≠ 0)
    (k : ℤ) {x : V 4} (hx : x ≠ 0) :
    s.weight z (dy (k * s.ticks) x) = ‖z ^ k‖ * s.weight z x := by
  have hp : 0 < shift s.ticks := shift_pos (by omega)
  rw [← exp_log (norm_pos_iff.mpr (zpow_ne_zero k hz)), norm_zpow, log_zpow,
    Site.weight, Site.weight, ← exp_add, ell_dy hx, shift_mul, Site.bias, Site.period]
  congr 1
  field_simp
  ring

local notation "L" => Budget.level 1

theorem exp_upper {X Y : Hy ℝ} (h : X - Y ≲[L] 1) : exp X ≲[L] exp Y := by
  obtain ⟨C, hC, -, h⟩ := Budget.bound_level_iff.mp h
  refine Budget.bound_level_iff.mpr ⟨exp C, hC.map exp, .of_forall (exp_pos _), ?_⟩
  filter_upwards [h] with _ h
  rw [abs_of_pos (exp_pos _), abs_of_pos (exp_pos _), ← exp_add, exp_le_exp, ← sub_le_iff_le_add]
  rw [abs_one, mul_one] at h
  exact (le_abs_self _).trans h

theorem exp_same {X Y : Hy ℝ} (h : X - Y ≲[L] 1) : exp X ≐[L] exp Y :=
  ⟨exp_upper h, exp_upper (by
    have h' : -(X - Y) ≲[L] 1 := by ugrow [h]
    simpa only [neg_sub] using h')⟩

variable {w : Theater} {r : Ask} (h : Wind w r)
include h

theorem bias_nonneg : Ev (0 ≤ w.site.bias r.z) := by
  filter_upwards [h.lower, h.fair.regular] with _ hz hw
  exact div_nonneg (log_nonneg hz) (zero_le_one.trans hw.one_le_period)

theorem bias : w.site.bias r.z ≲[L] 1 := by
  refine Budget.Bound.trans (.of_le (bias_nonneg h) ?_) h.upper
  filter_upwards [h.lower, h.fair.regular] with _ hz hw
  exact (div_le_self (log_nonneg hz) hw.one_le_period).trans (log_le_self (norm_nonneg _))

theorem weight_put {c : Hy Bool} {y : Hy (V 4)} (hy : Ev (rad (sp y) ≤ 0.14)) :
    w.site.weight r.z (putAt c y) ≐[L] exp (w.site.bias r.z * y 0) := by
  have hj := via_compact (B := L) (isCompact_rad_le _) (f := fun c v => ell (putAt c v))
    (fun c v _ => (contDiffAt_ell (putAt_ne c v)).comp v (contDiff_putAt c).contDiffAt)
    c (hy.mono compact_mem)
  apply exp_same
  have eq (b : Bool) (v : V 4) : ell (putAt b v) - v 0 = ell (putAt b (φ v)) := by
    rw [ell, ell, radφ, log_mul (exp_pos _).ne' (rad_ne _ _), log_exp, sub_eq_neg_add]
  simp only [← mul_sub, eq]
  ugrow [bias h, hj.val]

theorem weight_tile {c : Hy Bool} {y : Hy (V 4)} (hy : Ev (rad (sp y) ≤ 0.14))
    (ht : Ev (y 0 ∈ Icc 0 w.site.period)) :
    w.site.weight r.z (putAt c y) ≐[w.scale.sub] 1 := by
  refine ((weight_put h (c := c) hy).trans ?_).mono w.level_le_sub
  have hp : Std 1 w.site.period := h.fair.ticks.map (fun n => shift n)
  have ht' : y 0 ≲[L] w.site.period := .of_le ht.left ht.right
  simpa only [exp_zero] using exp_same (X := w.site.bias r.z * y 0) (Y := 0)
    (by ugrow [hp.level_bound, ht', bias h])

/-! ## Fundamental tiles -/

omit h

theorem in_tile {c : Bool} {s : Site} (hs : s.Regular)
    {x : V 4} {ρ : ℝ} (hx : x ∈ zone c ρ) :
    ∃ (y : V 4) (k : ℤ), rad (sp y) ≤ ρ ∧ y 0 ∈ Icc 0 s.period ∧
      x = dy (k * s.ticks) (putAt c y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  have hp := one_pos.trans_le hs.one_le_period
  obtain ⟨k, hk⟩ := (existsUnique_sub_zsmul_mem_Ico hp (u 0) 0).exists
  rw [zsmul_eq_mul, zero_add] at hk
  refine ⟨u - tx (shift (k * s.ticks)) 0, k, ?_, ?_, ?_⟩
  · rwa [sp_sub, sp_tx, sub_zero]
  · rw [Pi.sub_apply, tx_zero, shift_mul]
    exact Ico_subset_Icc_self hk
  · rw [← putAt_dy, sub_add_cancel]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem rotate_jet {g : Hy (Duo (V 4 → E))} {x : Hy (V 4)}
    (hg : ∀ b : Bool, SmoothJetAt B A (g b) x) (z : Hy ℂ) (b : Bool) :
    SmoothJetAt B (‖z‖ * A) (fun y => rotate z (fun d => g d y) b) x := by
  refine ((JAt.const ?_).smul (hg false)).sub ((JAt.const ?_).smul (hg true))
  · exact .of_le (.of_forall (norm_nonneg _)) (.of_forall ((Complex.abs_re_le_norm _).trans_eq
      (by rw [norm_mul, Replay.norm_probe, one_mul])))
  · exact .of_le (.of_forall (norm_nonneg _)) (.of_forall ((Complex.abs_im_le_norm _).trans_eq
      (by rw [norm_mul, Replay.norm_probe, one_mul])))

variable {f : Hy (Duo (V 4 → E))} {c : Bool} {ρ : ℝ}
include h

theorem fromTile (hb : w.scale.sub ≤ B) (hρ : ρ ≤ 0.14) (hf : Ev (Twist w.site r.z X f))
    (ht : ∀ (b : Bool) (y : Hy (V 4)), Ev (rad (sp y) ≤ ρ) → Ev (y 0 ∈ Icc 0 w.site.period) →
      CJ B A (f b) (putAt c y))
    (b : Bool) {x : Hy (V 4)} (hx : Ev (x ∈ zone c ρ)) :
    CJ B (A * w.site.weight r.z x) (f b) x := by
  obtain ⟨y, hy⟩ := ev_exists.mp ((h.fair.regular.and hx).mono fun h => in_tile h.1 h.2)
  obtain ⟨k, hk⟩ := ev_exists.mp hy
  have e := hk.right.right
  have hw := (weight_tile h (c := c) (hk.left.mono fun hy => hy.trans hρ) hk.right.left).mono hb
  have eq : Ev (w.site.weight r.z x = ‖r.z ^ k‖ * w.site.weight r.z (putAt c y)) := by
    filter_upwards [h.fair.regular, h.ne, e] with _ hs hz e
    rw [e, weight_dy hs.ticks hz k (putAt_ne _ _)]
  have gj := rotate_jet (g := fun d z => f d (rad (putAt c y) • z))
    (fun d => ht d y hk.left hk.right.left) (r.z ^ k) b
  refine ((gj.mono (by ugrow [hw, eq])).congr_point (e.mono fun e => by simp only [e, dir_dy])).congr ?_
  filter_upwards [h.ne, hf, e] with _ hz hf e
  simp only [e, rad_dy, dir_dy, ← smul_smul]
  filter_upwards [port_nhd c y] with z hz'
  exact hf.power hz (dy_eq_zero _).not k (port_subset _ hz') b

theorem toTile (hp : Price w r X A f) (c b : Bool) {y : Hy (V 4)}
    (hy : Ev (rad (sp y) ≤ 0.14)) (ht : Ev (y 0 ∈ Icc 0 w.site.period)) :
    CJ w.scale.sub A (f b) (putAt c y) :=
  (hp b _ (.of_forall (putAt_ne _ _))).mono (by ugrow [weight_tile h (c := c) hy ht])

public theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Wind.price_tiles (hb : w.scale.sub ≤ B)
    (hf : Ev (Twist w.site r.z X f))
    (ht : ∀ (c b : Bool) (y : Hy (V 4)), Ev (rad (sp y) ≤ 0.125) → Ev (y 0 ∈ Icc 0 w.site.period) →
      CJ B A (f b) (putAt c y))
    (b : Bool) (x : Hy (V 4)) (hx : Ev (x ≠ 0)) :
    CJ B (A * w.site.weight r.z x) (f b) x := by
  obtain ⟨c, hc⟩ := fixSide (chart x)
  exact fromTile h hb (by norm_num) hf (ht c) b ((hx.and hc).mono fun t => t.2 ▸ chart_zone t.1)

theorem price_all (hf : Ev (Twist w.site r.z X f)) :
    Price w r X A f ↔ ∀ (c b : Bool) (y : Hy (V 4)),
      Ev (rad (sp y) ≤ 0.125) → Ev (y 0 ∈ Icc 0 w.site.period) →
        CJ w.scale.sub A (f b) (putAt c y) := by
  have hρ : (0.125 : ℝ) ≤ 0.14 := by norm_num
  constructor
  · exact fun hp c b _ hy => toTile h hp c b (hy.mono fun hy => hy.trans hρ)
  · exact h.price_tiles le_rfl hf

theorem price_zone (hρ : ρ ≤ 0.14) (hs : Ev (∀ x ∈ X, x ∉ zone c ρ → ∀ b, f b x = 0))
    (hf : Ev (Twist w.site r.z X f)) :
    Price w r X A f ↔ ∀ (b : Bool) (y : Hy (V 4)),
      Ev (rad (sp y) ≤ ρ) → Ev (y 0 ∈ Icc 0 w.site.period) →
        SmoothJetAt w.scale.sub A (f b ∘ putAt c) y := by
  constructor
  · intro hp b y hy ht
    have hy' := hy.mono fun hy => hy.trans hρ
    exact (cj_put hy').mp (toTile h hp c b hy' ht)
  · intro ht b x hx
    by_cases hz : Ev (x ∈ zone c ρ)
    · exact fromTile h le_rfl hρ hf (fun b y hy hyt =>
        (cj_put (hy.mono fun hy => hy.trans hρ)).mpr (ht b y hy hyt)) b hz
    · refine CJ.change (f := fun _ => 0) JAt.zero ?_
      filter_upwards [hx, ev_not.mpr hz, hs] with _ hx hz hs
      filter_upwards [(isOpen_diff_zone c ρ).mem_nhds ⟨hx, hz⟩] with v hv
      exact hs v hv.1 hv.2 b

omit h

public theorem api : FieldAPI where
  cj_put hy := cj_put hy
  cjfast_put hy := cjfast_put hy
  weight_dy := weight_dy
  bias_nonneg := bias_nonneg
  bias := bias
  weight_put h := weight_put h
  weight_tile h := weight_tile h
  price_all h _ := price_all h
  price_zone h _ _ _ := price_zone h

end FieldProof
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Optic.FieldProof.api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic
