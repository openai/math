module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticDeck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardPlaceFacts

/-!
# Cylindrical field costs in either chamber

* The two chambers cover dilation space using even the closed radius
  0.125; thus `Optic.chart` always places us in such a zone.
* The cylindrical jet predicate `CJ` can be checked in chambers by
  ordinary jet bounds. Neither change of variables costs any growth.
* `Wind` is a small hypothesis on the twist. Under it we can look at
  ordinary tiles instead of the whole punctured space to verify a price.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Ultra Cyl Control
open scoped Topology ContDiff FastInstances FastInstances.Normed

theorem Site.weight_pos (s : Site) (z : ℂ) (x : V 4) : 0 < s.weight z x :=
  Real.exp_pos _

theorem Site.weight_unit (s : Site) {z : ℂ} (hz : ‖z‖ = 1) (x : V 4) :
    s.weight z x = 1 := by
  simp [weight, bias, hz]

namespace Control.Optic

section
variable {x : V 4}

theorem chart_zone (hx : x ≠ 0) : x ∈ zone (chart x) 0.125 :=
  Classical.epsilon_spec (zone_cover hx)

theorem chart_put (hx : x ≠ 0) : putAt (chart x) (getAt (chart x) x) = x :=
  putAt_getAt (zone_port (chart_zone hx))

theorem chart_radius (hx : x ≠ 0) : rad (sp (getAt (chart x) x)) ≤ 0.125 :=
  (mem_zone.mp (chart_zone hx)).2

theorem chart_field (hx : x ≠ 0) : getAt (chart x) x ∈ Way.field :=
  lt_of_le_of_lt (chart_radius hx) (by norm_num)

theorem chart_eq {b : Bool} (h : x ∈ zone b 0.12) : chart x = b := by
  have t := chart_zone (zone_subset h)
  by_contra hn
  have e : chart x = !b := by
    exact (show ∀ u v : Bool, u ≠ v → u = !v by decide) _ _ hn
  rw [e] at t
  obtain ⟨y, hy, rfl⟩ := h
  rw [zone_other (by constructor <;> norm_num)] at t
  exact (not_le_of_gt (by norm_num : (0.12 : ℝ) < _)) (le_trans t hy)

end

structure Wind (w : Theater) (r : Ask) : Prop where
  fair : w.Fair
  lower : Ev (1 ≤ ‖r.z‖)
  upper : ‖r.z‖ ≲[Budget.level 1] 1

theorem Wind.ne {w : Theater} {r : Ask} (h : Wind w r) : Ev (r.z ≠ 0) :=
  h.lower.mono fun hz => norm_pos_iff.mp (one_pos.trans_le hz)

/-! ## Low consequences of jet costs -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Budget} {A : Hy ℝ} {f g : Hy (V 4 → E)}
  {u v : Hy (V 4 × ℝ → E)} {x : Hy (V 4)} {θ : Hy ℝ}

local notation "Cd" => ContDiffAt ℝ ∞

theorem CJ.value (h : CJ B A f x) : ‖f x‖ ≲[B] A := by
  simpa only [rad_smul_dir] using h.val

theorem CJfast.value (h : CJfast B A u x θ) : ‖u (x, θ)‖ ≲[B] A := by
  simpa only [rad_smul_dir] using h.val

theorem CJ.cd (h : CJ B A f x) (hx : Ev (x ≠ 0)) : Ev (Cd f x) := by
  filter_upwards [h.sm, hx] with _ hh hx
  simpa only [Function.comp_def, smul_inv_smul₀ (rad_pos_iff.mpr hx).ne'] using
    hh.comp x (f := fun y => (rad x)⁻¹ • y) (contDiffAt_id.const_smul ((rad x)⁻¹))

theorem CJfast.cd (h : CJfast B A u x θ) (hx : Ev (x ≠ 0)) : Ev (Cd u (x, θ)) := by
  filter_upwards [h.sm, hx] with _ hh hx
  simpa only [Function.comp_def, smul_inv_smul₀ (rad_pos_iff.mpr hx).ne'] using
    hh.comp (x, θ) (f := fun z => ((rad x)⁻¹ • z.1, z.2))
      ((contDiffAt_fst.const_smul ((rad x)⁻¹)).prodMk contDiffAt_snd)

theorem CJ.change (h : CJ B A f x) (e : Ev (g =ᶠ[𝓝 x] f)) : CJ B A g x :=
  h.congr (e.mono fun h => h.comp_tendsto (by
    have t : ContinuousAt (fun y => rad x • y) (dir x) :=
      (continuous_id'.const_smul (rad x)).continuousAt
    simpa only [ContinuousAt, rad_smul_dir] using t))

theorem CJfast.change (h : CJfast B A u x θ) (e : Ev (v =ᶠ[𝓝 (x, θ)] u)) :
    CJfast B A v x θ :=
  h.congr (e.mono fun h => h.comp_tendsto (by
    have t : ContinuousAt (fun z : V 4 × ℝ => (rad x • z.1, z.2)) (dir x, θ) :=
      ((continuous_fst.const_smul (rad x)).prodMk continuous_snd).continuousAt
    simpa only [ContinuousAt, rad_smul_dir] using t))

theorem cj_iff (hx : Ev (x ≠ 0)) :
    CJ B A f x ↔ Ev (Cd f x) ∧ ∀ n : ℕ, cnorm n f x ≲[B] A := by
  refine ⟨fun h => ⟨h.cd hx, fun n => (h.jet n).bound⟩, ?_⟩
  rintro ⟨hc, hb⟩
  have t : Ev (Cd (fun y => f (rad x • y)) (dir x)) := hc.mono fun h =>
    ContDiffAt.comp (dir x) (g := f) (f := fun y => rad x • y)
      (by rwa [rad_smul_dir]) (contDiffAt_id.const_smul (rad x))
  exact ⟨fun n => ⟨t.mono fun h => h.of_le (by exact_mod_cast le_top), hb n⟩, fun _ => t⟩

variable {w : Theater} {r : Ask} {Ω : Hy (Set (V 4))}

theorem Sound.sm {f : Hy (Duo (V 4 → E))} (h : Sound w r Ω f) :
    Ev (∀ x ∈ Ω, x ≠ 0 → ∀ b, Cd (f b) x) :=
  ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun hx' =>
    Filter.eventually_all.mpr fun b => (h.jets b x hx).cd hx'

theorem SoundFast.sm {f : Hy (Duo (V 4 × ℝ → E))} (h : SoundFast w r Ω f) :
    Ev (∀ x ∈ Ω, x ≠ 0 → ∀ b θ, Cd (f b) (x, θ)) :=
  ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun hx' =>
    Filter.eventually_all.mpr fun b => ev_forall.mpr fun θ => (h.jets b x θ hx).cd hx'

end

/-! ## Contract -/

class FieldAPI : Prop where
  cj_put {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {B : Budget} {A : Hy ℝ} {f : Hy (V 4 → E)}
      {c : Hy Bool} {y : Hy (V 4)} (hy : Ev (rad (sp y) ≤ 0.14)) :
    CJ B A f (putAt c y) ↔ SmoothJetAt B A (f ∘ putAt c) y
  cjfast_put {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {B : Budget} {A : Hy ℝ} {f : Hy (V 4 × ℝ → E)} {θ : Hy ℝ}
      {c : Hy Bool} {y : Hy (V 4)} (hy : Ev (rad (sp y) ≤ 0.14)) :
    CJfast B A f (putAt c y) θ ↔ SmoothJetAt B A (fun z => f (putAt c z.1, z.2)) (y, θ)
  weight_dy {s : Site} (hs : 2 ≤ s.ticks) {z : ℂ} (hz : z ≠ 0)
      (k : ℤ) {x : V 4} (hx : x ≠ 0) :
    s.weight z (dy (k * s.ticks) x) = ‖z ^ k‖ * s.weight z x
  bias_nonneg {w : Theater} {r : Ask} (h : Wind w r) : Ev (0 ≤ w.site.bias r.z)
  bias {w : Theater} {r : Ask} (h : Wind w r) : w.site.bias r.z ≲[Budget.level 1] 1
  weight_put {w : Theater} {r : Ask} (h : Wind w r)
      {c : Hy Bool} {y : Hy (V 4)} (hy : Ev (rad (sp y) ≤ 0.14)) :
    w.site.weight r.z (putAt c y) ≐[Budget.level 1] Real.exp (w.site.bias r.z * y 0)
  weight_tile {w : Theater} {r : Ask} (h : Wind w r)
      {c : Hy Bool} {y : Hy (V 4)} (hy : Ev (rad (sp y) ≤ 0.14))
      (ht : Ev (y 0 ∈ Set.Icc 0 w.site.period)) :
    w.site.weight r.z (putAt c y) ≐[w.scale.sub] 1
  price_all {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {w : Theater} {r : Ask} (h : Wind w r) {A : Hy ℝ} {f : Hy (Duo (V 4 → E))}
      (hf : Ev (Twist w.site r.z X f)) :
    Price w r X A f ↔ ∀ (c b : Bool) (y : Hy (V 4)),
      Ev (rad (sp y) ≤ 0.125) → Ev (y 0 ∈ Set.Icc 0 w.site.period) →
        CJ w.scale.sub A (f b) (putAt c y)
  price_zone {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {w : Theater} {r : Ask} (h : Wind w r) {A : Hy ℝ} {f : Hy (Duo (V 4 → E))}
      (side : Bool) {ρ : ℝ} (hρ : ρ ≤ 0.14)
      (hs : Ev (∀ x ∈ X, x ∉ zone side ρ → ∀ b, f b x = 0))
      (hf : Ev (Twist w.site r.z X f)) :
    Price w r X A f ↔ ∀ (b : Bool) (y : Hy (V 4)),
      Ev (rad (sp y) ≤ ρ) → Ev (y 0 ∈ Set.Icc 0 w.site.period) →
        SmoothJetAt w.scale.sub A (f b ∘ putAt side) y

export FieldAPI (cj_put cjfast_put weight_dy)
namespace Wind
export FieldAPI (bias_nonneg bias weight_put weight_tile price_all price_zone)
end Wind
end Control.Optic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
