module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankSpot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Pattern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Radii
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Gate.Score
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Camera
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Level
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPrismFocus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Stage.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through.View
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.RimJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardHouseTiny
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps

/-!
# Evaluation of laser snapshots

* A snapshot combines an exterior `Film` with a family of zoom
  `State`s. Slots indexed like the wave packets (we'll use the
  home slots and derive the other packet data from those).
* Assemble its raw physical field (`image`) from exterior and zoom
  pieces. Their agreement on overlaps comes from `Face`.
* We also assemble the first variation with twist echo.

For use when combining through-focus fields with the exterior expansion
(PRS III). All estimates have the tame loss of the laser regime.

* Two estimates: jets bounded at wavelength scale (`Fast`),
  and *better* first derivatives (with cost depending on radius) in
  `Reach`. Neither is a solution estimate here; these are size
  estimates for fields and we include some calculus to use with
  them, for instance how exterior wave bounds before sampling give
  bounds after sampling. And consequences like bounds on the
  cylindrical norm (`Shell`).
* `Clear`: exterior bounds from regularity of the WKB histories. Also
  stability under high order changes of history.
* `Exposed`: exterior criterion for focusing bounds (`Pattern.Edge`).
  Uses also the leading amplitudes and their parity precision (two
  extra powers of the small parameter up to the odd correction, and
  another one until the even wave).
* `capture`, `captureD`: connections and certificates that give
  well-defined assemblies from exterior and through-focus snapshots.
  `Mirror` covers the slot estimates with exact overlap that we
  need from the games. Geometric assumptions organized in
  `Studio`, obtained by `studio`.
* Then the bounds on assembled fields. For instance,
  `Capture.printing` (including `Reach` estimates), `line_tile`
  (polynomial estimates also for the linear assembly), `close`
  (stability of the decoded metric under high-order changes).
* Compare PRS III.E.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rest.Gallery

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Stab Stab.Laser
open Filter EAlg WJ Stab.Laser.GlobalK Stab.Laser.Ray Stab.Laser.Polar Stab.Laser.Polar.Reef Cyl Optic
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Reach -/

section
open ContinuousLinearMap

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- All scaled jet components (including the value) bounded up to the laser loss. -/
def Fast (s : Scale) (A : Hy ℝ) (f : Hy (E → F)) (x : Hy E) : Prop :=
  SmoothJetAt s.sub A (fun z => f (x + s.K⁻¹ • z)) 0

private lemma toward (k : ℝ) (x : E) :
    Tendsto (fun z => x + k • z) (𝓝 0) (𝓝 x) := by
  have c : Continuous (fun z => x + k • z) :=
    continuous_const.add (continuous_const.smul continuous_id)
  simpa only [smul_zero, add_zero] using c.tendsto 0

private lemma sub_jet {B : Budget} (x : Hy E) :
    SmoothJetAt B 1 (fun z => z - x) x := by
  simp only [sub_eq_neg_add]
  exact JAt.comp_add_left (-x) (JAt.id (by simp only [neg_add_cancel]; exact .const _))

namespace Fast

variable {s : Scale} {A B : Hy ℝ} {f g : Hy (E → F)} {x : Hy E}

lemma value (h : Fast s A f x) : ‖f x‖ ≲[s.sub] A := by
  simpa only [smul_zero, add_zero] using JAt.val h

lemma mono (h : Fast s A f x) (hA : A ≲[s.sub] B) : Fast s B f x :=
  JAt.mono h hA

lemma cong (h : Fast s A f x) (he : Ev (g =ᶠ[𝓝 x] f)) : Fast s A g x := by
  apply JAt.congr h
  filter_upwards [he] with _ he
  exact (toward _ x).eventually he

lemma cd (h : Fast s A f x) : Ev (ContDiffAt ℝ ∞ f x) := by
  filter_upwards [s.K_pos, JAt.sm h] with _ hp h
  let k : E → E := fun z => s.K • (z - x)
  rw [show (0 : E) = k x by simp [k]] at h
  simpa only [k, inv_smul_smul₀ hp.ne', add_sub_cancel] using
    h.fun_comp x (contDiffAt_const.smul (contDiffAt_id.sub contDiffAt_const))

private lemma rescale {k : ℕ} {K : ℝ} (hK : 1 < K) {x : E} {f : E → F}
    (h : ContDiffAt ℝ k (fun z => f (x + K⁻¹ • z)) 0) :
    jnorm k f x ≤ K ^ k * jnorm k (fun z => f (x + K⁻¹ • z)) 0 := by
  let L := K • ContinuousLinearMap.id ℝ E
  have hp := lt_trans one_pos hK
  have hl : ‖L‖ ≤ K := by
    rw [show ‖L‖ = _ from norm_smul .., Real.norm_eq_abs, abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le norm_id_le
  have hm := jnorm_comp_clm (k := k) (y := 0) (f := fun z => f (x + K⁻¹ • z))
    L (by rwa [map_zero])
  rw [map_zero] at hm
  simp only [L, smul_apply, id_apply, inv_smul_smul₀ hp.ne', jnorm_comp_add_left,
    add_zero] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) (max_le hK.le hl) _)
    (jnorm_nonneg ..))

lemma unscaled (h : Fast s A f x) (k : ℕ) :
    JetAt s.sub k (s.K ^ k * A) f x := by
  have t := JAt.jet h k
  apply JetAt.of_bound ((Budget.Bound.refl (s.K ^ k)).mul t.bound)
  filter_upwards [s.huge.one_lt, t.cd, h.cd] with _ hk ht hc
  exact ⟨hc.of_le (WithTop.coe_le_coe.mpr le_top), rescale hk ht⟩

lemma poly (h : Fast s A f x) : SmoothJetAt s.poly A f x := by
  refine ⟨fun k => ((h.unscaled k).mono_budget s.sub_le).mono ?_, fun _ => h.cd⟩
  exact (.mul_left (by simpa only [one_pow] using s.K_poly.1.pow k) .rfl)

lemma of_jet (h : SmoothJetAt s.sub A f x) : Fast s A f x := by
  have t : SmoothJetAt s.sub A (fun z => f (x + z)) (s.K⁻¹ • (0 : E)) :=
    JAt.comp_add_left x (by simpa only [smul_zero, add_zero])
  refine JAt.comp_left (f := fun z => s.K⁻¹ • z) ?_ t
  have hi : ‖s.K⁻¹‖ ≲[s.sub] 1 := by ugrow [s.K_sub]
  simpa only [mul_one] using (JAt.const hi).smul (JAt.id (.const ‖(0 : E)‖))

lemma add (hf : Fast s A f x) (hg : Fast s A g x) :
    Fast s A (fun z => f z + g z) x :=
  JAt.add hf hg

lemma prod {g : Hy (E → G)} (hf : Fast s A f x) (hg : Fast s A g x) :
    Fast s A (fun z => (f z, g z)) x :=
  JAt.prodMk hf hg

lemma comp_jet {g : Hy (F → G)} (hf : Fast s 1 f x)
    (hg : SmoothJetAt s.sub A g (f x)) : Fast s A (fun z => g (f z)) x :=
  JAt.comp_left hf (by simpa only [smul_zero, add_zero])

lemma comp_centered {g : Hy (F → G)}
    (hf : Fast s 1 (fun z => f z - f x) x)
    (hg : SmoothJetAt s.sub A g (f x)) : Fast s A (fun z => g (f z)) x :=
  JAt.comp_centered (g := g) (f := fun z => f (x + s.K⁻¹ • z))
    (by simpa only [smul_zero, add_zero])
    (by simp only [smul_zero, add_zero]; exact hf)

lemma bilinear {g : Hy (E → G)} (L : F →L[ℝ] G →L[ℝ] H)
    (hf : Fast s A f x) (hg : Fast s B g x) :
    Fast s (A * B) (fun z => L (f z) (g z)) x :=
  JAt.bilinear L hf hg

private lemma deriv {x : E} {f : E → F} {k : ℝ} (hk : k ≠ 0)
    (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ z in 𝓝 (0 : E), HasFDerivAt (fun t => k • (f (x + k⁻¹ • t) - f x))
      (fderiv ℝ f (x + k⁻¹ • z)) z := by
  have l : ContDiffAt ℝ 1 f x := h.of_le (by simp)
  filter_upwards [(toward k⁻¹ x).eventually (l.eventually (by simp))] with z hz
  have I : HasFDerivAt (fun t => x + k⁻¹ • t) (k⁻¹ • ContinuousLinearMap.id ℝ E) z :=
    ((hasFDerivAt_id z).const_smul _).const_add _
  have j := (((hz.differentiableAt one_ne_zero).hasFDerivAt.comp z I).sub_const (f x)).const_smul k
  rw [comp_smul, comp_id, smul_inv_smul₀ hk] at j
  exact j

/-- For a slow function the variation gets an extra inverse K after rescaling. -/
lemma delta (hf : SmoothJetAt s.sub A f x) :
    Fast s A (fun z => s.K • (f z - f x)) x := by
  refine ⟨fun k => ?_, fun _ => ?_⟩
  · refine (JetAt.of_hasFDerivAt (JAt.jet (of_jet hf.fderiv) k) ?_ ?_).of_le
      (.of_forall (Nat.le_succ _))
    · simp only [smul_zero, add_zero, sub_self, norm_zero]
      exact .zero
    · filter_upwards [hf.sm, s.K_pos] with _ h hp
      exact deriv hp.ne' h
  · filter_upwards [JAt.sm (of_jet hf)] with _ h
    exact contDiffAt_const.smul (h.sub contDiffAt_const)

lemma pre {g : Hy (F → G)} (hf : SmoothJetAt s.sub 1 f x)
    (hg : Fast s A g (f x)) :
    Fast s A (fun z => g (f z)) x := by
  have h := JAt.comp_left (delta hf)
    (JAt.congr_point hg (.of_forall (by intro; simp only [smul_zero, add_zero, sub_self])))
  refine JAt.congr h ?_
  filter_upwards [s.K_pos] with _ hp
  exact .of_forall fun _ => by simp only [inv_smul_smul₀ hp.ne', add_sub_cancel]

end Fast

/-- Small at wavelength scale; also, small first derivative weighted by a
radius (given as a bound at the point, not differentiated). -/
structure Reach (s : Scale) (r : Hy ℝ) (f : Hy (E → F)) (x : Hy E) : Prop where
  fast : Fast s s.a f x
  first : JetAt s.sub 1 (s.a / r) f x

namespace Reach

variable {s : Scale} {r t : Hy ℝ} {f g : Hy (E → F)} {x : Hy E}

lemma make (h : Fast s s.a f x)
    (hb : r * jnorm 1 f x ≲[s.sub] s.a) (hp : Ev (0 < r)) :
    Reach s r f x :=
  ⟨h, (h.unscaled 1).cd, by ugrow [hb, hp]⟩

lemma mono (h : Reach s r f x) (hp : Ev (0 < t)) (ht : t ≲[s.sub] r) :
    Reach s t f x :=
  ⟨h.fast, h.first.mono (by ugrow [ht, hp])⟩

lemma cong (h : Reach s r f x) (he : Ev (g =ᶠ[𝓝 x] f)) : Reach s r g x :=
  ⟨h.fast.cong he, h.first.congr he⟩

lemma add (hf : Reach s r f x) (hg : Reach s r g x) :
    Reach s r (fun z => f z + g z) x :=
  ⟨hf.fast.add hg.fast, hf.first.add hg.first⟩

lemma of_jet (h : SmoothJetAt s.sub s.a f x) :
    Reach s 1 f x :=
  ⟨Fast.of_jet h, by simpa only [div_one] using h.jet 1⟩

lemma pre {g : Hy (F → G)} (hf : SmoothJetAt s.sub 1 f x)
    (hg : Reach s r g (f x)) :
    Reach s r (fun z => g (f z)) x :=
  ⟨Fast.pre hf hg.fast, (hf.jet 1).comp_left hg.first (.const _)⟩

lemma bilinear {g : Hy (E → G)} (L : F →L[ℝ] G →L[ℝ] H)
    (hf : SmoothJetAt s.sub 1 f x) (hg : Reach s r g x) :
    Reach s r (fun z => L (f z) (g z)) x := by
  constructor
  · simpa only [one_mul] using Fast.bilinear L (Fast.of_jet hf) hg.fast
  · simpa only [one_mul] using JetAt.bilinear L (hf.jet 1) hg.first (.const _)

lemma of_small (hf : Fast s (s.K⁻¹ * s.a) f x) :
    Reach s 1 f x :=
  ⟨hf.mono (by ugrow [s.K_sub]), (hf.unscaled 1).mono (by ugrow [])⟩

end Reach

namespace Fast

/-- Evaluation of a profile on the physical oscillating phase. -/
lemma sample {s : Scale} {A : Hy ℝ} {f : Hy (E × ℝ → F)}
    {φ : Hy (E → ℝ)} {x : Hy E}
    (hf : SmoothJetAt s.sub A f (x, s.K * φ x))
    (hp : SmoothJetAt s.sub 1 φ x) :
    Fast s A (fun z => f (z, s.K * φ z)) x := by
  apply Fast.comp_centered (f := fun z => (z, s.K * φ z)) _ hf
  have hθ : Fast s 1 (fun z => s.K * φ z - s.K * φ x) x := by
    simpa only [smul_eq_mul, mul_sub] using delta hp
  exact (of_jet (sub_jet x)).prod hθ

end Fast

end

/-! ## Exterior estimates -/

section

variable {w : Theater} {u : Hy Film}

/-- Enough of exterior regularity for gluing and estimation. -/
structure Clear (w : Theater) (Γ : Hy WaveFn) (u : Hy Film) : Prop where
  level : Level w .run Γ (fun _ => u)
  seed : Roll w .run (fun _ => Γ)
  carrier : Slow w .run (fun _ => w.site.carrier)

lemma run_weight (s : Site) (x) : s.weight 1 x = 1 :=
  s.weight_unit (by simp) x

namespace Clear

variable {Γ : Hy WaveFn}

lemma mean (h : Clear w Γ u) {x : Hy (V 4)} (hx : Ev (x ∈ w.site.exterior)) :
    CJ w.scale.sub (w.scale.a ^ 2) u.g x := by
  simpa only [Ask.z, run_weight, mul_one] using! h.level.slow.g false x hx

lemma phase (h : Clear w Γ u) {x : Hy (V 4)} (hx : Ev (x ∈ w.site.exterior)) :
    CJ w.scale.sub 1 (w.site.carrier + u.p) x := by
  simpa only [Ask.z, run_weight] using!
    (h.carrier.jets false x hx).add (h.level.p.jets false x hx)

lemma wave (h : Clear w Γ u) {x : Hy (V 4)} (hx : Ev (x ∈ w.site.exterior)) (θ : Hy ℝ) :
    CJfast w.scale.sub w.scale.a u.v x θ := by
  have hw : CJfast w.scale.sub (w.scale.a ^ 3) (u.v - w.scale.a • Γ) x θ := by
    simpa only [Ask.z, run_weight, mul_one] using! h.level.nonlinear (by decide) false x θ hx
  have hg : CJfast w.scale.sub w.scale.a (w.scale.a • Γ) x θ := by
    have ha : ‖w.scale.a‖ ≲[w.scale.sub] w.scale.a := by ugrow []
    simpa only [Ask.z, run_weight, mul_one] using! (JAt.const ha).smul (h.seed.jets false x θ hx)
  simpa using (hw.mono (by ugrow [w.scale.a_sub])).add hg

variable {b : Bool} {y : Hy (V 4)}

/-- Exterior estimate through either chamber. -/
lemma reach [FieldAPI] (h : Clear w Γ u)
    (hy : Ev (rad (sp y) ≤ 0.14)) (hx : Ev (putAt b y ∈ w.site.exterior)) :
    Reach w.scale 1 (cam w.site u ∘ putAt b) y := by
  apply (Reach.of_jet (((cj_put hy).mp (h.mean hx)).mono (by ugrow [w.scale.a_sub]))).add
  apply Reach.of_small
  have hk : ‖w.site.K⁻¹‖ ≲[w.scale.sub] w.scale.K⁻¹ := by
    change ‖w.scale.K⁻¹‖ ≲[w.scale.sub] _
    ugrow []
  have hv := (cjfast_put hy).mp (h.wave hx (Optic.angle w.site u (putAt b y)))
  have hp := (cj_put hy).mp (h.phase hx)
  exact (JAt.const hk).smul (Fast.sample (φ := (w.site.carrier + u.p) ∘ putAt b) hv hp)

lemma lip (h : Clear w Γ u) {x : Hy (V 4)} (hx : Ev (x ∈ w.site.exterior))
    (θ η : Hy ℝ) :
    ‖u.v (x, θ) - u.v (x, η)‖ ≲[w.scale.sub] w.scale.a * ‖θ - η‖ := by
  apply Polar.Reef.jet_jump (f := fun z => u.v (x, z))
  intro z _
  have hv := h.wave hx z
  have ht := JAt.comp_centered (f := fun t => (dir x, t)) hv
  simp only [Prod.mk_sub_mk, sub_self, rad_smul_dir] at ht
  exact ht (.prodMk .zero (sub_jet z))

/-- Stability under a high-order change. Angle differences can cost the
frequency but the metric wave itself contains inverse frequency. -/
lemma stable (h : Clear w Γ u) {x : Hy (V 4)} (hx : Ev (x ∈ w.site.exterior))
    {n : ℕ} {v : Hy Film}
    (d : ShiftFilm w .run n (fun _ => u - v)) :
    ‖cam w.site u x - cam w.site v x‖ ≲[w.scale.sub] w.scale.a ^ n := by
  have ha : w.scale.a ^ evenUp n ≲[w.scale.sub] w.scale.a ^ n := by
    simp only [evenUp, pow_add]
    exact (.mul_right .rfl (by simpa only [one_pow] using w.scale.a_sub.bound.pow (n % 2)))
  have hg := (d.slow.g false x hx).value
  have hp := (d.slow.p false x hx).value
  have hv := (d.wave false x (Optic.angle w.site v x) hx).value
  simp only [map_sub, Pi.sub_apply, Ask.z, run_weight, mul_one] at hg hp hv
  unfold cam
  simp only [add_sub_add_comm]
  apply (hg.trans ha).norm_add
  apply Budget.Bound.norm_gap_trans (g := w.site.K⁻¹ • u.v (x, Optic.angle w.site v x))
  · simp only [← smul_sub, norm_smul]
    apply Budget.Bound.trans (.mul .rfl (h.lip hx _ _))
    simp only [Optic.angle, ← mul_sub, add_sub_add_left_eq_sub]
    change ‖w.scale.K⁻¹‖ * (w.scale.a * ‖w.scale.K * _‖) ≲[_] _
    ugrow [hp.trans ha, w.scale.a_sub]
  · simp only [← smul_sub, norm_smul]
    change ‖w.scale.K⁻¹‖ * _ ≲[_] _
    ugrow [w.scale.K_sub, hv]

variable {r : Ask} {v : Hy (Duo Film)}

lemma dfast [FieldAPI] {b : Bool} {y : Hy (V 4)}
    (h : Clear w Γ u) (dv : Level w r Γ v) (i : Bool)
    (hy : Ev (rad (sp y) ≤ 0.14)) (hx : Ev (putAt b y ∈ w.site.exterior)) :
    Fast w.scale (w.site.weight r.z (putAt b y))
      (dcam w.site u (v i) ∘ putAt b) y := by
  have hp := (cj_put hy).mp (h.phase hx)
  have sample {a : Hy ℝ} {v : Hy WaveFn}
      (hv : ∀ θ : Hy ℝ, CJfast w.scale.sub a v (putAt b y) θ) :
      Fast w.scale a (fun z => v (putAt b z, Optic.angle w.site u (putAt b z))) y :=
    Fast.sample (φ := (w.site.carrier + u.p) ∘ putAt b)
      ((cjfast_put hy).mp (hv (Optic.angle w.site u (putAt b y)))) hp
  have hg := Fast.of_jet ((cj_put hy).mp (dv.g.jets i _ hx))
  have hv := sample fun θ => dv.roll.jets i _ θ hx
  have hk : ‖w.site.K⁻¹‖ ≲[w.scale.sub] 1 := by
    change ‖w.scale.K⁻¹‖ ≲[_] _
    ugrow [w.scale.K_sub]
  have ht := sample fun θ => (h.wave hx θ).dTheta (.of_forall (putAt_ne _ _))
  have hq := Fast.of_jet ((cj_put hy).mp (dv.p.jets i _ hx))
  refine Fast.add (hg.add ?_) ?_
  · simpa only [one_mul] using! (JAt.const hk).smul hv
  · exact (JAt.smul hq ht).mono (.mul_right .rfl w.scale.a_sub.bound)

end Clear
end

/-! ## From chamber bounds to cylindrical ones -/

section
open Render

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Bool} {y : Hy (V 4)} {f : Hy (V 4 → E)}

/-- Single jet version of the change of coordinates. -/
lemma cyl_jet [FieldAPI] {B : Budget} {A : Hy ℝ} {k : ℕ}
    (hf : JetAt B k A (f ∘ putAt b) y) (hy : Ev (rad (sp y) ≤ 0.14)) :
    JetAt B k A (fun z => f (rad (putAt b y) • z)) (dir (putAt b y)) := by
  have h : CJ B 1 (fun z => getAt b z - y) (putAt b y) := by
    apply (cj_put hy).mpr
    simp only [Function.comp_def, getAt_putAt]
    exact sub_jet _
  refine JetAt.congr (JetAt.comp_centered (g := f ∘ putAt b)
    (f := fun z => getAt b (rad (putAt b y) • z)) ?_ ?_ (.const _)) ?_
  · simpa only [rad_smul_dir, getAt_putAt]
  · simp only [rad_smul_dir, getAt_putAt]
    exact h.jet k
  · apply Eventually.of_forall
    intro
    have c : Continuous (fun z : V 4 => rad (putAt b y) • z) :=
      continuous_id'.const_smul (rad (putAt b y))
    have t := c.tendsto (dir (putAt b y))
    simp only [rad_smul_dir] at t
    filter_upwards [t.eventually ((isOpen_port b).mem_nhds (putAt_mem ..))]
    exact fun _ hz => congrArg f (putAt_getAt hz).symm

lemma rj1_le (f : V 4 → E) (x : V 4) : ‖rj1 f x‖ ≤ cnorm 1 f x := by
  let g (z : V 4) := f (rad x • z)
  have e : rj1 f x = WJ.j1 g (dir x) := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · exact (congrArg f (rad_smul_dir x)).symm
    · change _ = pd i (fun z => f (rad x • z)) (dir x)
      rw [pd, fderiv_comp_smul, rad_smul_dir]
      rfl
  rw [e]
  change max ‖g (dir x)‖ ‖fun i => pd i g (dir x)‖ ≤ jnorm 1 g (dir x)
  refine max_le (norm_le_jnorm ..) ((pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr fun i =>
    (norm_pd_le i g (dir x)).trans ?_)
  rw [← norm_iteratedFDeriv_one]
  exact jnorm_le_iff.mp le_rfl _ le_rfl

lemma Reach.radjet [FieldAPI] {s : Scale} {r : Hy ℝ}
    (h : Reach s r (f ∘ putAt b) y) (hy : Ev (rad (sp y) ≤ 0.14)) :
    r * ‖rj1 f (putAt b y)‖ ≲[s.sub] s.a := by
  have ht : ‖rj1 f (putAt b y)‖ ≲[s.sub] s.a / r :=
    .norm_of_le (.of_forall (rj1_le ..)) (cyl_jet h.first hy).bound
  ugrow [ht]

/-- Use chamber coordinates to cover an arbitrary Cartesian point. -/
lemma lift_chart {x : Hy (V 4)} (hx : Ev (x ≠ 0)) :
    ∃ (b : Bool) (y : Hy (V 4)), Ev (putAt b y = x) ∧ Ev (rad (sp y) ≤ 0.139) := by
  obtain ⟨b, hb⟩ : ∃ b : Bool, Ev (chart x = b) := by
    rcases ev_or.mp (Ev.of_forall (Bool.eq_false_or_eq_true (chart x))) with h|h <;> exact ⟨_, h⟩
  exact ⟨b, getAt (chart x) x,
    (hx.and hb).mono fun ⟨hx, hb⟩ => hb ▸ chart_put hx,
    hx.mono fun hx => (chart_radius hx).trans (by norm_num)⟩

lemma within {y : Hy (V 4)} (hy : Ev (rad (sp y) ≤ 0.139)) :
    Ev (rad (sp y) ≤ 0.14) :=
  hy.mono fun h => h.trans (by norm_num)

/-- Smooth cylinder bounds at wavelength scale in each chamber. -/
structure Shell (s : Scale) (A : Hy ℝ) (f : Hy (V 4 → E)) : Prop where
  void : Ev (f 0 = 0)
  at_chamber (b : Bool) {y : Hy (V 4)} (hy : Ev (rad (sp y) ≤ 0.139)) :
    Fast s A (f ∘ putAt b) y

namespace Shell

variable {s : Scale} {A : Hy ℝ}

lemma mono {C : Hy ℝ} (h : Shell s A f) (hc : A ≲[s.sub] C) :
    Shell s C f :=
  ⟨h.void, fun b _ hy => (h.at_chamber b hy).mono hc⟩

lemma value (h : Shell s A f) (x : Hy (V 4)) : ‖f x‖ ≲[s.sub] A := by
  by_cases hx : Ev (x = 0)
  · exact .trans (.norm_ev_eq ((h.void.and hx).mono fun ⟨hf, hx⟩ =>
      (congrArg f hx).trans hf))
      (by simp only [norm_zero]; exact .zero)
  obtain ⟨b, y, e, hy⟩ := lift_chart (ev_not.mpr hx)
  exact .trans (.norm_ev_eq (e.mono fun he => congrArg f he.symm)) (h.at_chamber b hy).value

variable [FieldAPI]

lemma cd (h : Shell s A f) : Ev (IsCd ∞ f) := by
  have hc : Ev (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨b, y, e, hy⟩ := lift_chart hx
    have t := ((cj_put (within hy)).mpr (h.at_chamber b hy).poly).cd
      (.of_forall (putAt_ne _ _))
    filter_upwards [e, t] with _ e t using e ▸ t
  exact (h.void.and hc).mono fun ⟨h0, hc⟩ => ⟨h0, fun hx => hc _ hx⟩

lemma cost (h : Shell s A f) (j : ℕ) {x : Hy (V 4)} (hx : Ev (x ≠ 0)) :
    cnorm j f x ≲[s.sub] s.K ^ j * A := by
  obtain ⟨b, y, e, hy⟩ := lift_chart hx
  exact .trans (.of_ev_eq (e.mono fun he => congrArg (cnorm j f) he.symm))
    (cyl_jet ((h.at_chamber b hy).unscaled j) (within hy)).bound

lemma ball (h : Shell s 1 f) (j : ℕ) {m : ℕ} (hm : j < m) :
    Ev (CdBall j f (s.K ^ m)) := by
  have hc : Ev (∀ x, x ≠ 0 → cnorm j f x ≤ s.K ^ m) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    filter_upwards [s.huge.one_lt, s.sub_iff.mp (h.cost j hx) 1 one_pos] with _ hk hu
    rw [Real.rpow_one, mul_one, abs_of_pos (pow_pos (one_pos.trans hk) _),
      ← pow_succ'] at hu
    exact (le_abs_self _).trans (hu.trans (pow_le_pow_right₀ hk.le hm))
  filter_upwards [s.K_pos, h.cd, hc] with _ hk hd hc
  refine ⟨⟨hd.at_zero, fun hx => (hd.contDiffAt hx).of_le ?_⟩,
    pow_nonneg hk.le m, fun hx => hc _ hx⟩
  exact WithTop.coe_le_coe.mpr le_top

lemma poly (h : Shell s 1 f) : CdPoly s.K f := by
  intro j
  exact ⟨_, h.ball j (Nat.lt_succ_self _),
    by simpa only [one_pow] using s.K_poly.1.pow (j + 1)⟩

end Shell

end

/-! ## Exterior estimates for the focusing representation -/

section
open Forward
open scoped Real

/-- Exterior field with a phase translation. -/
def shot (s : Site) (u : Film) (x : V 4) (θ : ℝ) : Ten ℝ :=
  u.g x + s.K⁻¹ • u.v (x, Optic.angle s u x + θ)

def sample (Γ : WaveFn) (x : V 4) : Ten ℝ × Ten ℝ :=
  (Γ (x, 0), Γ (x, π/2))

/-- Exterior description of a chamber pattern. -/
structure Shown (s : Site) (Γ : WaveFn) (u : Film) (b : Bool) (P : Pattern) (y : V 4) :
    Prop where
  U (θ) : P.U (y, θ) = shot s u (putAt b y) θ
  mean : P.V y = u.g (putAt b y)
  A : P.A y = sample Γ (putAt b y)
  Φ : P.Φ y = s.carrier (putAt b y) + u.p (putAt b y)

namespace Shown

lemma carrier_form {Γ : WaveFn} {x : V 4} {c : Ten ℂ}
    (h : ∀ θ, Γ (x, θ) = carrier 1 c θ) (θ : ℝ) :
    Focus.wavelet (sample Γ x) θ = Γ (x, θ) := by
  simp only [Focus.wavelet, sample, h]
  funext i
  simp [carrier, oscK, Complex.exp_re, Complex.exp_im]
  ring

section

variable {s : Site} {Γ : WaveFn} {u : Film} {b : Bool} {P : Pattern} {y : V 4}

def both (u : Film) (z : V 4 × ℝ) : Ten ℝ :=
  (1 / 2 : ℝ) • (u.v z + u.v (z.1, z.2 + π))

lemma odd (h : Shown s Γ u b P y) (a θ : ℝ)
    (hΓ : Focus.wavelet (sample Γ (putAt b y)) θ = Γ (putAt b y, θ)) :
    P.oddFluc y (θ - s.K * P.Φ y) - (a / s.K) • Focus.wavelet (P.A y) θ =
    s.K⁻¹ • (u.v (putAt b y, θ) - a • Γ (putAt b y, θ) - both u (putAt b y, θ)) := by
  simp only [Pattern.oddFluc, h.U, shot, Optic.angle, h.Φ, h.A, hΓ, both, ← add_assoc,
    add_sub_cancel, div_eq_mul_inv]
  module

lemma even (h : Shown s Γ u b P y) (θ : ℝ) :
    P.evenFluc y (θ - s.K * P.Φ y) = s.K⁻¹ • both u (putAt b y, θ) := by
  simp only [Pattern.evenFluc, h.U, shot, Optic.angle, h.Φ, h.mean, both, ← add_assoc,
    add_sub_cancel]
  module

end

end Shown

/-- Hypotheses at an exterior point in a chamber, to derive the pattern
properties. Size of the aperture eikonal error is a separate hypothesis. -/
structure Exposed (w : Theater) (Γ : Hy WaveFn) (u : Hy Film)
    (b : Bool) (P : Hy Pattern) (y : Hy (V 4)) : Prop extends Clear w Γ u where
  ext : Ev (putAt b y ∈ w.site.exterior)
  radius : Ev (rad (sp y) ≤ 0.14)
  shown : Ev (∀ᶠ z in 𝓝 y, Shown w.site Γ u b P z)
  tone : Ev (∀ᶠ z in 𝓝 y, ∀ θ,
    Focus.wavelet (sample Γ (putAt b z)) θ = Γ (putAt b z, θ))
  quiet : Ev (¬ Active w.site b y → putAt b y ∉ w.site.beam 4)
  aperture : Ev (Aperture w.site b y → w.site.carrier ∘ putAt b =ᶠ[𝓝 y] w.site.way.phase b)

namespace Exposed

variable {w : Theater} {Γ : Hy WaveFn} {u : Hy Film}
    {b : Bool} {P : Hy Pattern} {y : Hy (V 4)}
    (h : Exposed w Γ u b P y)
include h

private lemma hush (hn : Ev (¬ Active w.site b y)) :
    Ev (P.A =ᶠ[𝓝 y] 0 ∧ ∀ᶠ z in 𝓝 y, ∀ θ, P.U (z, θ) = P.V z) := by
  filter_upwards [h.shown, h.level.roll.lane 4 (by norm_num),
    h.seed.lane 4 (by norm_num), h.ext, h.quiet, hn] with _ hs hv hg hx hq hn
  have t := (contDiff_putAt b).continuous.tendsto y
  constructor
  · filter_upwards [hs, t.eventually (hg _ hx (hq hn))] with z hs hg
    simp only [hs.A, sample, hg false]
    rfl
  · filter_upwards [hs, t.eventually (hv _ hx (hq hn))] with z hs hv θ
    simp only [hs.U, hs.mean, shot, hv false, smul_zero, add_zero]

private lemma per :
    Ev (∀ θ, P.U (y, θ + 2 * π) = P.U (y, θ)) := by
  filter_upwards [h.shown, h.level.periodic, h.ext] with _ hs hp hx θ
  simp only [hs.self_of_nhds.U, shot, ← add_assoc, (hp _ hx false).1 _]

variable [FieldAPI]

private lemma phase (ha : Ev (Aperture w.site b y)) :
    SmoothJetAt w.scale.sub (w.scale.a ^ 2) (fun z => P.Φ z - w.site.way.phase b z) y := by
  have hp : SmoothJetAt w.scale.sub (w.scale.a ^ 2) (u.p ∘ putAt b) y :=
    (cj_put h.radius).mp (by
      simpa only [Ask.z, run_weight, mul_one] using! h.level.slow.p false _ h.ext)
  apply hp.congr
  filter_upwards [h.shown, h.aperture, ha] with _ hs hq ha
  filter_upwards [hs, hq ha] with z hs hq
  rw [hs.Φ, ← hq]
  exact add_sub_cancel_left ..

omit [FieldAPI] in
private lemma smooth : Ev (∀ θ, ContDiffAt ℝ ∞ P.U (y, θ)) := by
  filter_upwards [h.shown, h.ext, h.level.g.sm, h.level.p.sm, h.carrier.sm, h.level.roll.sm]
    with _ hs hx hg hp hc hv θ
  have a : ContDiffAt ℝ ∞ (fun z : V 4 × ℝ => putAt b z.1) (y, θ) :=
    (contDiff_putAt b).contDiffAt.fun_comp _ contDiffAt_fst
  have ht : ContDiffAt ℝ ∞ (fun z : V 4 × ℝ => Optic.angle w.site u (putAt b z.1) + z.2) (y, θ) :=
    ((contDiffAt_const.mul ((hc _ hx (putAt_ne _ _) false).add
      (hp _ hx (putAt_ne _ _) false))).fun_comp (y, θ) a).add contDiffAt_snd
  have t : ContDiffAt ℝ ∞ (fun z : V 4 × ℝ => shot w.site u (putAt b z.1) z.2) (y, θ) :=
    ((hg _ hx (putAt_ne _ _) false).fun_comp (y, θ) a).add
      (((hv _ hx (putAt_ne _ _) false _).fun_comp (y, θ) (a.prodMk ht)).const_smul w.site.K⁻¹)
  apply t.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually hs] with z hz
  exact hz.U _

private lemma amplitude : SmoothJetAt w.scale.sub 1 P.A y := by
  have hΓ (θ : Hy ℝ) : SmoothJetAt w.scale.sub 1 (fun z => Γ (putAt b z, θ)) y := by
    have ht : CJfast w.scale.sub 1 Γ (putAt b y) θ := by
      simpa only [Ask.z, run_weight] using! h.seed.jets false _ θ h.ext
    exact (cj_put h.radius).mp ht.slice
  exact ((hΓ 0).prodMk (hΓ (π/2))).congr
    (h.shown.mono fun hs => hs.mono fun _ hs => hs.A)

private lemma leading :
    Pattern.Match w.toLoc P id y (w.scale.a ^ 2 / w.scale.K) := by
  have he (θ : Hy ℝ) : SmoothJetAt w.scale.sub (w.scale.a ^ 4)
      (fun z => Shown.both u (putAt b z.1, z.2)) (y, θ) := by
    have ht := (cjfast_put h.radius).mp (h.level.even false _ θ h.ext)
    have hk : ‖(1 / 2 : ℝ)‖ ≲[w.scale.sub] 1 := .const _
    simpa only [Ask.z, run_weight, mul_one, one_mul] using! (JAt.const hk).smul ht
  have hk : ‖w.scale.K⁻¹‖ ≲[w.scale.sub] w.scale.K⁻¹ := by ugrow []
  constructor
  · intro θ
    have hodd : SmoothJetAt w.scale.sub (w.scale.a ^ 3)
        (fun z => u.v (putAt b z.1, z.2) - w.scale.a • Γ (putAt b z.1, z.2)) (y, θ) := by
      simpa only [Ask.z, run_weight, mul_one] using!
        (cjfast_put h.radius).mp (h.level.nonlinear (by decide) false _ θ h.ext)
    have ht := (JAt.const hk).smul (hodd.sub ((he θ).mono (by ugrow [w.scale.a_sub])))
    refine (ht.mono ?_).congr ?_
    · ugrow []
    · filter_upwards [h.shown, h.tone] with _ hs hΓ
      filter_upwards [continuousAt_fst.eventually (hs.and hΓ)] with z hz
      exact hz.1.odd _ _ (hz.2 _)
  · intro θ
    refine (((JAt.const hk).smul (he θ)).mono ?_).congr ?_
    · ugrow []
    · filter_upwards [h.shown] with _ hs
      filter_upwards [continuousAt_fst.eventually hs] with z hz
      exact hz.even _

lemma edge {G : Hy (V 4 → Mat 4 4)} (eik : Ev (Aperture w.site b y) →
    WJ.symb (G y) (grad P.Φ y) ≲[w.scale.sub] w.scale.a ^ 2 / w.scale.K) :
    Pattern.Edge w.toLoc b 0 G P y := by
  refine ⟨h.smooth, h.per, fun _ => ⟨?_, h.hush, fun ha =>
    ⟨h.phase ha, eik ha, h.amplitude, h.leading⟩⟩⟩
  apply ((cj_put h.radius).mp (h.mean h.ext)).congr
  simp only [Pi.zero_apply, sub_zero]
  exact h.shown.mono fun hs => hs.mono fun _ hs => hs.mean

end Exposed

end

/-! ## Geometry for packets -/

/- Snapshot: fields (in through-focus slots and on exterior)
at one value of the history parameter. A.k.a. `Stage.Book`.
Thus history is represented as `ℝ → Book` or,
in ultras, `Hist Book`. -/

local notation "Book" => (UnitID → Polar.Shop.State) × Film

section

/-- Radius used for all the estimates on assembled snapshots.
Synchronized across use of nonlinear and linear histories.
The games are played to radius ≥ 12 L, leaving room to shrink for a
response; and 8 L suffices to cover physical space. -/
def reach : ℝ := 11 * Way.L

lemma reach_range : Reef.RangeOf Way.L reach := by
  constructor <;> norm_num [reach, Way.L]

lemma reach_le : reach ≤ Way.maxT := by norm_num [reach, Way.L, Way.maxT]

def small (s : Site) := s.K ^ (-1 / 4 : ℝ)

/-- Zoom invariances for moving from one packet diamond to the same
diamond, an echoed diamond, or one retained in an inheritance. -/
structure Twin (s : Site) (i : UnitID) (t : Site) (j : UnitID) (step : ℤ) : Prop where
  inlet : t.inlet j = s.inlet i
  lamp : t.lamp j = s.lamp i
  here (z) : t.way.here j z = dy step (s.way.here i z)
  link {z} : ‖z‖ < 1 → t.way.link j z = s.way.link i z

structure Position (s : Site) : Prop extends s.Focused where
  good : s.way.Good
  positive : 0 < s.K
  pow : small s ^ 4 = s.K⁻¹
  twin {i} : s.has i → ∀ k : ℤ, Twin s i s (i.shift (k * s.ticks)) (k * s.ticks)
  laws {i} (hi : s.has i) {z} (hz : z ∈ (s.inlet i).c.diamond Way.maxT) :
    s.way.ZoomLaws s.T i z

/-- Geometric assets once a theater is online (`studio`). -/
structure Studio (w : Theater) : Prop where
  online : w.Online
  pos : Ev (Position w.site)
  core {i : Hy UnitID} : Ev (w.site.has i) → (w.venue.harbor i).Core
  carrier : Slow w .run (fun _ => w.site.carrier)
  safe : Bank.Safe w.site.mint w.site.ticks
  seat {i : Hy UnitID} : Ev (w.site.has i) → Bank.Seat w.site.way w.site.T i

variable {s t : Site} {i j : UnitID} {step : ℤ}

/-! ## Repeating agreements -/

abbrev Align (s : Site) (i : UnitID) (T : ℝ) (u : Polar.Shop.State) (f : Film) :=
  Games.Face (s.inlet i) T (Through.view (s.inlet i) u) (s.eView i f)

lemma Twin.align (e : Twin s i t j step) (P : Position s) (hi : s.has i)
    {T : ℝ} (r : T ≤ Way.maxT) {u : Polar.Shop.State} {f g : Film}
    (h : Align s i T u f)
    (mean : ∀ x ∈ s.exterior ∩ s.diamond i T, f.g x = g.g (dy step x))
    (phase : ∀ x ∈ s.aperture ∩ s.diamond i T, f.p x = g.p (dy step x))
    (wave : ∀ x ∈ s.exterior ∩ s.diamond i T, ∀ θ, f.v (x, θ) = g.v (dy step x, θ)) :
    Align t j T u g := by
  rw [Align, e.inlet]
  apply h.trans
  have info z (hz : z ∈ (s.inlet i).overlap T) :
      t.way.link j z = s.way.link i z ∧ s.way.here i z ∈ s.exterior ∩ s.diamond i T :=
    ⟨e.link (P.zoom_small hi ((s.inlet i).overlap_mono r hz).1),
      (P.zoom_overlap hi r hz.1).mp hz, P.zoom_diamond hi r hz.1⟩
  constructor
  · intro z hz
    change s.way.liftU i f.g z = t.way.liftU j g.g z
    rw [Way.liftU, Way.liftU, (info z hz).1, mean _ (info z hz).2, e.here]
  · intro z hz
    change f.p _ = g.p (t.way.here j z)
    rw [e.here]
    exact phase _ ⟨(P.zoom_aperture hi ((s.inlet i).overlap_mono r hz.1)).mpr hz.2,
      (info z hz.1).2.2⟩
  · rintro ⟨z, θ⟩ hz
    change s.way.liftV i f.v (z, θ) = t.way.liftV j g.v (z, θ)
    simp only [Way.liftV]
    rw [(info z hz).1, wave _ (info z hz).2, e.here]

/-- Repetition of exterior fields (the visible parts). -/
structure Copies (s : Site) (f : Film) : Prop where
  repeats {x} : x ∈ s.exterior → ∀ k : ℤ,
    let y := dy (k * s.ticks) x
    f.g x = f.g y ∧ f.p x = f.p y ∧ ∀ θ, f.v (x, θ) = f.v (y, θ)

lemma Position.twin_reduce (P : Position s) (hi : s.has i) :
    Twin s (i.reduce s.ticks) s i (i.epoch s.ticks * s.ticks) := by
  have h := P.twin (P.reduce_home hi).1 (i.epoch s.ticks)
  rwa [i.shift_reduce] at h

lemma Position.align (P : Position s) (hi : s.has i)
    {f u} {T : ℝ} (r : T ≤ Way.maxT) (c : Copies s f) (h : Align s (i.reduce s.ticks) T u f) :
    Align s i T u f :=
  (P.twin_reduce hi).align P (P.reduce_home hi).1 r h
    (fun _ hx => (c.repeats hx.1 _).1)
    (fun _ hx => (c.repeats hx.1.1 _).2.1)
    (fun _ hx => (c.repeats hx.1 _).2.2)

lemma copies (P : Position s) {g : Duo Film}
    (m : Twist s 1 s.exterior (fun i => (g i).g))
    (p : Twist s 1 s.exterior (fun i => (g i).p))
    (v : ∀ θ, Twist s 1 s.exterior (fun i x => (g i).v (x, θ))) (i : Bool) :
    Copies s (g i) where
  repeats hx k := by
    refine ⟨?_, ?_, fun θ => ?_⟩
    · simpa only [one_zpow, rotate_one] using (m.power one_ne_zero P.dy_exterior k hx i).symm
    · simpa only [one_zpow, rotate_one] using (p.power one_ne_zero P.dy_exterior k hx i).symm
    · simpa only [one_zpow, rotate_one] using
        ((v θ).power one_ne_zero P.dy_exterior k hx i).symm

/-! ## Physical fields in snapshot evaluation -/

def spot (s : Site) (i : UnitID) (x : V 4) :=
  s.way.zoom i (getAt i.origin x)

/-- Pull a zoom amplitude over to physical coordinates (appropriate on the tile). -/
def filmAt (s : Site) (i : UnitID) (f : Fabric) : Fabric :=
  fun x => (s.way.link i (spot s i x))⁻¹ *ᵥ f (spot s i x)

/-- Physical value in a zoom, relative to the base point. -/
def inset (s : Site) (i : UnitID) (u : Polar.Shop.State) : Fabric :=
  (s.inlet i).c.cam (small s) u 0 - (s.inlet i).c.base

def variation (s : Site) (i : UnitID) (u h : Polar.Shop.State) : Fabric :=
  (s.inlet i).c.camD (small s) u h 0

/-- Evaluate by quilting the exterior camera and the zoom cameras. -/
def image (s : Site) (u : Book) : Fabric :=
  quilt s Ask.run.cue 1 (fun _ => cam s u.2) (fun i _ => filmAt s i (inset s i (u.1 i))) false

/-- Decoded metric. -/
def photo (s : Site) (u : Book) : Fabric :=
  s.mint.metric (image s u)

def dinset (s : Site) (u : Book) (h : Duo Book) (i : UnitID) (b : Bool) : Fabric :=
  filmAt s i (variation s i (u.1 i) ((h b).1 i))

/-- Physical variation, with twist echo. -/
def dimage (s : Site) (c : Optic.Cue) (z : ℂ) (u : Book) (h : Duo Book) : Duo Fabric :=
  quilt s c z (fun b => dcam s u.2 (h b).2) (dinset s u h)

lemma image_exterior (u : Book) {x} (hx : x ∈ s.exterior) :
    image s u x = cam s u.2 x :=
  quilt_exterior _ _ _ _ _ hx _

lemma dimage_exterior (c : Optic.Cue) (z : ℂ) (u : Book) (h : Duo Book)
    {x} (hx : x ∈ s.exterior) (b : Bool) :
    dimage s c z u h b x = dcam s u.2 (h b).2 x :=
  quilt_exterior _ _ _ _ _ hx _

namespace Position

variable (P : Position s) (hi : s.has i)
include P hi

lemma spot_here (z : V 4) : spot s i (s.way.here i z) = z := by
  rw [spot, Way.here, getAt_putAt, P.good.zoom_blow hi]

lemma film_here (f : Fabric) (z : V 4) :
    filmAt s i f (s.way.here i z) = (s.way.link i z)⁻¹ *ᵥ f z := by
  rw [filmAt, P.spot_here hi]

lemma film_lift {f g : Fabric} {z} (hz : z ∈ (s.inlet i).c.diamond reach) :
    filmAt s i g (s.way.here i z) = f (s.way.here i z) ↔ g z = s.way.liftU i f z := by
  have hd := isUnit_iff_ne_zero.mpr (P.laws hi ((s.inlet i).c.diamond_mono reach_le hz)).link_det
  rw [P.film_here hi, Way.liftU]
  constructor
  · intro h
    rw [← h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
  · intro h
    rw [h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec]

lemma film_agree {f g : Fabric} (h : Set.EqOn g (s.way.liftU i f) ((s.inlet i).overlap reach))
    {x} (hx : x ∈ s.diamond i reach) (he : x ∈ s.exterior) :
    filmAt s i g x = f x := by
  rw [← P.zoom_image hi reach_le] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  exact (P.film_lift hi hz).mpr (h ((P.zoom_overlap hi reach_le hz).mpr he))

end Position

def copy (s : Site) (u : Book) (i : UnitID) : Polar.Shop.State :=
  u.1 (i.reduce s.ticks)

/-- Physical fields recovered the same way on *every* packet. -/
structure Developed (s : Site) (u : Book) : Prop where
  echo : Echo s.ticks (image s u)
  void : image s u 0 = 0
  zoom {i : UnitID} : s.has i →
    Set.EqOn (inset s i (copy s u i)) (s.way.liftU i (image s u)) ((s.inlet i).c.diamond reach)

/-- Physical variation. Recovery on used diamonds (in home tile);
other values follow by support, twist, and exterior recovery. -/
structure DevelopedD (s : Site) (c : Optic.Cue) (z : ℂ) (u : Book) (h : Duo Book) : Prop where
  shape (b x) : x ∉ c.shape → dimage s c z u h b x = 0
  twist : Twist s z Cyl.X (dimage s c z u h)
  void (b) : dimage s c z u h b 0 = 0
  zoom {i : UnitID} : c.uses s i → ∀ b,
    Set.EqOn (variation s i (u.1 i) ((h b).1 i))
      (s.way.liftU i (dimage s c z u h b)) ((s.inlet i).c.diamond reach)

lemma copy_home (hi : s.home i) (u : Book) : copy s u i = u.1 i := by
  rw [copy, UnitID.reduce_eq hi.2]

lemma Position.cam_twist (P : Position s) {f : Film} (c : Copies s f) :
    Twist s 1 s.exterior (fun _ => cam s f) := by
  intro x hx b
  rw [rotate_one]
  have e := P.carrier_echo (k := 1) hx
  obtain ⟨m, p, v⟩ := c.repeats hx 1
  rw [one_mul] at m p v e
  change cam s f (dy _ x) = cam s f x
  unfold cam Optic.angle
  rw [e, m, p, v]

lemma Position.develop (P : Position s) {u : Book} (c : Copies s u.2)
    (m : ∀ i, s.home i →
      Set.EqOn (inset s i (u.1 i)) (s.way.liftU i (cam s u.2)) ((s.inlet i).overlap reach)) :
    Developed s u := by
  have a : Sewn s Ask.run.cue 1 reach (fun _ => cam s u.2)
      (fun i _ => filmAt s i (inset s i (u.1 i))) :=
    sew P.toPlotted one_ne_zero ⟨reach_range.1, reach_le⟩ (P.cam_twist c)
      (fun _ _ hn => (hn trivial).elim)
      fun i hi _ hx he _ => P.film_agree hi.home.1 (m _ hi.home) hx he
  have e : Echo s.ticks (image s u) := by
    intro x
    obtain rfl | h := eq_or_ne x 0
    · simp
    exact (a.twist x h false).trans (congrFun (rotate_one _) false)
  refine ⟨e, a.void false, ?_⟩
  intro i hi z hz
  have t := P.twin_reduce hi
  have hr := P.reduce_home hi
  rw [t.inlet] at hz
  have he := (P.film_lift hr.1 (f := image s u) hz).mp
    (a.diamond (show Ask.run.cue.uses _ _ from hr) (P.zoom_diamond hr.1 reach_le hz) false).symm
  rw [inset, copy, t.inlet, Way.liftU, t.link, t.here, e.int_mul]
  · exact he
  exact P.zoom_small hr.1 ((_ : Cove).diamond_mono reach_le hz)

lemma cam_null (s : Site) : cam s 0 = 0 := by
  funext x
  change 0 + s.K⁻¹ • (0 : Ten ℝ) = 0
  rw [smul_zero, add_zero]

lemma inset_null (s : Site) (i : UnitID) : inset s i 0 = 0 := by
  funext x
  change ((s.inlet i).c.base x + 0 + small s ^ 4 • 0) - (s.inlet i).c.base x = 0
  rw [smul_zero, add_zero, add_zero, sub_self]

lemma Position.image_zero (P : Position s) : image s 0 = 0 := by
  have d : Developed s 0 := by
    refine P.develop ⟨fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩⟩ fun i _ z _ => ?_
    change inset s i 0 z = s.way.link i z *ᵥ cam s 0 _
    rw [inset_null, cam_null, Pi.zero_apply, Pi.zero_apply, Matrix.mulVec_zero]
  funext x
  obtain rfl | hx := eq_or_ne x 0
  · exact d.void
  obtain he | ⟨i, hi, hx⟩ := P.cover hx
  · exact (image_exterior _ he).trans (congrFun (cam_null s) _)
  obtain ⟨z, hz, rfl⟩ := (P.zoom_image hi reach_le).symm ▸ s.diamond_mono i reach_range.1 hx
  rw [← (P.film_lift hi hz).mpr (d.zoom hi hz), P.film_here hi,
    show copy s 0 i = 0 from rfl, inset_null, Pi.zero_apply, Matrix.mulVec_zero]
  rfl

structure CopiesDiff (s : Site) (f : Film) : Prop extends Copies s f where
  diff {x} : x ∈ s.exterior → ∀ θ, DifferentiableAt ℝ f.v (x, θ)

structure CopiesD (s : Site) (c : Optic.Cue) (z : ℂ) (g : Duo Film) : Prop where
  mean : Twist s z s.exterior (fun b => (g b).g)
  phase : Twist s z s.exterior (fun b => (g b).p)
  wave : ∀ θ, Twist s z s.exterior (fun b x => (g b).v (x, θ))
  support {x} : x ∈ s.exterior → x ∉ c.shape → ∀ b,
    (g b).g x = 0 ∧ (g b).p x = 0 ∧ ∀ θ, (g b).v (x, θ) = 0

private lemma twist_sum (z : ℂ) (b : Bool) (m v : Duo (Ten ℝ)) (p : Duo ℝ) (k : ℝ) (t : Ten ℝ) :
    rotate z m b + k • rotate z v b + rotate z p b • t =
      rotate z (fun i => m i + k • v i + p i • t) b := by
  unfold rotate
  rw [sub_smul, smul_eq_mul, smul_eq_mul]
  module

lemma Position.dcam_twist (P : Position s) {f : Film} {g : Duo Film} {c : Optic.Cue} {z : ℂ}
    (a : CopiesDiff s f) (d : CopiesD s c z g) :
    Twist s z s.exterior (fun b => dcam s f (g b)) := by
  intro x hx b
  have e := P.carrier_echo (k := 1) hx
  obtain ⟨_, p, v⟩ := a.repeats hx 1
  rw [one_mul] at p v e
  have l : Optic.angle s f (dy s.ticks x) = Optic.angle s f x := by unfold Optic.angle; rw [e, p]
  have t (θ) : dTheta f.v (dy s.ticks x, θ) = dTheta f.v (x, θ) := by
    rw [← (dTheta_slice (a.diff hx θ)).deriv, ← (dTheta_slice (a.diff (P.dy_tick.mpr hx) θ)).deriv]
    exact congrArg (fun g => deriv g θ) (funext v).symm
  dsimp only [dcam]
  have m := d.mean x hx b
  have p := d.phase x hx b
  have w := d.wave (Optic.angle s f x) x hx b
  dsimp only at m p w
  rw [m, p, l, w, t, twist_sum]

lemma Position.developD (P : Position s) {c : Optic.Cue} {z : ℂ} (nz : z ≠ 0)
    {u : Book} {h : Duo Book}
    (a : CopiesDiff s u.2) (d : CopiesD s c z (fun b => (h b).2))
    (m : ∀ i, c.uses s i → ∀ b, Set.EqOn (variation s i (u.1 i) ((h b).1 i))
      (s.way.liftU i (dcam s u.2 (h b).2)) ((s.inlet i).overlap reach)) :
    DevelopedD s c z u h := by
  have r : Sewn s c z reach (fun b => dcam s u.2 (h b).2) (dinset s u h) := by
    refine sew P.toPlotted nz ⟨reach_range.1, reach_le⟩ (P.dcam_twist a d) ?_
      (fun _ hi _ hx he b => P.film_agree hi.home.1 (m _ hi b) hx he)
    intro x hx hn b
    obtain ⟨l, p, v⟩ := d.support hx hn b
    rw [dcam, l, p, v, zero_smul, smul_zero, add_zero, add_zero]
  exact ⟨r.shape, r.twist, r.void,
    fun hi b _ hz => (P.film_lift hi.home.1 hz).mp
      (r.diamond hi (P.zoom_diamond hi.home.1 reach_le hz) b).symm⟩

variable {w : Theater} {Γ : Hy WaveFn}

lemma copies_diff (G : Studio w)
    {f : Hy Film} (l : Level w .run Γ (fun _ => f)) : Ev (CopiesDiff w.site f) := by
  filter_upwards [G.pos, l.roll.sm, l.g.twist, l.p.twist, l.roll.twist] with _ P h m p v
  exact ⟨copies P (g := fun _ => f) m p v false, fun hx θ =>
    (h _ hx (P.exterior_X hx) false θ).differentiableAt (by decide)⟩

lemma copiesD {r : Ask} {g : Hy (Duo Film)} (l : Level w r Γ g) :
    Ev (CopiesD w.site r.cue r.z g) := by
  filter_upwards [l.g.twist, l.p.twist, l.roll.twist, l.g.support, l.p.support, l.roll.support]
    with _ m p v h d a
  exact ⟨m, p, v, fun hx hn b => ⟨h _ hx hn b, d _ hx hn b, a _ hx hn b⟩⟩

/-- Repetition also in histories, at every value of the expansion parameter.
Used when keeping packets in an inheritance. -/
lemma copies_shift (G : Studio w) {u : Hist (Duo Film)} (h : Shift w .run 1 @u) :
    Ev (∀ b, Copies w.site (u b false)) := by
  induction h with
  | zero => exact .of_forall fun _ => ⟨fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩⟩
  | @mono _ _ _ g _ _ r =>
    filter_upwards [G.pos, r.g.twist, r.p.twist, r.v.twist] with _ P m p v b
    refine ⟨fun hx k => ?_⟩
    obtain ⟨e, h, u⟩ := (copies P (g := g) m p v false).repeats hx k
    simp only [Pi.smul_apply, map_smul, e, h, u]
    simp
  | add _ _ a c =>
    filter_upwards [a, c] with _ a c b
    refine ⟨fun hx k => ?_⟩
    obtain ⟨e, h, u⟩ := (a b).repeats hx k
    obtain ⟨e', h', u'⟩ := (c b).repeats hx k
    simp only [Pi.add_apply, map_add, e, h, u, e', h', u']
    simp
  | congr _ e a =>
    filter_upwards [a, e] with _ a e b
    rw [← e]
    exact a b

/-! ## Agreement of camera formulas -/

/-- Conditions at a point of overlap giving agreement of
the physical field and of the variation. On aperture we have equality
through the angles and their bends. Off aperture angle information
isn't needed: wave functions vanish. -/
structure Match (s : Site) (i : UnitID) (u : Shop.State) (f : Film) (z : V 4) : Prop where
  slow : (s.inlet i).c.slow u z = s.way.link i z *ᵥ f.g (s.way.here i z)
  wave (θ) : (s.inlet i).c.wave u (z, θ) = s.way.link i z *ᵥ f.v (s.way.here i z, θ)
  diff (θ) : DifferentiableAt ℝ (fun t => (s.inlet i).c.wave u (z, t)) θ
  phase : s.way.here i z ∈ s.aperture → (s.inlet i).c.phase (small s) u z =
    s.carrier (s.way.here i z) + f.p (s.way.here i z)
  bend : s.way.here i z ∈ s.aperture → (s.inlet i).c.bend (small s) u z = f.p (s.way.here i z)
  off : s.way.here i z ∉ s.aperture → ∀ θ, (s.inlet i).c.wave u (z, θ) = 0

namespace Match

variable {u v : Shop.State} {f g : Film} {z : V 4}

/-- On-lane angle is exact. -/
lemma angle (m : Match s i u f z) (P : Position s) (ha : s.way.here i z ∈ s.aperture) :
    (s.inlet i).c.phase (small s) u z / small s ^ 4 = Optic.angle s f (s.way.here i z) := by
  rw [m.phase ha, P.pow, div_eq_mul_inv, inv_inv, mul_comm, Optic.angle]

/-- Shift from slot angle to exterior angle also works off aperture: both waves vanish. -/
lemma shift (m : Match s i u f z) (d : Match s i v g z) (P : Position s) (θ : ℝ) :
    (s.inlet i).c.wave v (z, (s.inlet i).c.phase (small s) u z / small s ^ 4 + θ) =
      s.way.link i z *ᵥ g.v (s.way.here i z, Optic.angle s f (s.way.here i z) + θ) := by
  rw [← d.wave]
  by_cases ha : s.way.here i z ∈ s.aperture
  · rw [m.angle P ha]
  rw [d.off ha, d.off ha]

lemma shot (m : Match s i u f z) (P : Position s) (θ : ℝ) :
    (s.inlet i).c.cam (small s) u θ z - (s.inlet i).c.base z =
      s.way.link i z *ᵥ (f.g (s.way.here i z) +
        s.K⁻¹ • f.v (s.way.here i z, Optic.angle s f (s.way.here i z) + θ)) := by
  rw [Cove.cam, Cove.media_eq, Pi.add_apply, add_assoc, add_sub_cancel_left, m.slow, m.shift m P,
    P.pow, Matrix.mulVec_add, Matrix.mulVec_smul]

lemma cam_eq (m : Match s i u f z) (P : Position s) :
    inset s i u z = s.way.liftU i (cam s f) z := by
  rw [inset, Pi.sub_apply, m.shot P, add_zero, Way.liftU, cam]

lemma dTheta_eq (m : Match s i u f z) {θ : ℝ} (h : DifferentiableAt ℝ f.v (s.way.here i z, θ)) :
    s.way.link i z *ᵥ dTheta f.v (s.way.here i z, θ) =
      deriv (fun t => (s.inlet i).c.wave u (z, t)) θ := by
  rw [funext m.wave]
  exact ((s.way.link i z).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    _ (dTheta_slice h)).deriv.symm

lemma dshot (m : Match s i u f z) (d : Match s i v g z) (P : Position s)
    (h : ∀ θ, DifferentiableAt ℝ f.v (s.way.here i z, θ)) :
    variation s i u v z = s.way.liftU i (dcam s f g) z := by
  rw [variation, Cove.camD_apply (b := small s) (Real.rpow_pos_of_pos P.positive _).ne'
      (m.diff _) (d.diff _), d.slow, m.shift d P, add_zero,
    add_right_comm, Way.liftU, dcam, Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, m.dTheta_eq (h _)]
  congr 1
  · rw [P.pow, add_zero]
  by_cases ha : s.way.here i z ∈ s.aperture
  · rw [m.angle P ha, d.bend ha]
  rw [funext (m.off ha), deriv_const, deriv_const, smul_zero, smul_zero]

end Match

/-! ## Snapshot mirror predicate -/

abbrev quay (w : Theater) (i : Hy UnitID) : Pier :=
  (w.venue.harbor i).pier

/-- Zoom estimates with exact overlap for snapshots. -/
def Mirror (w : Theater) (c : Optic.Cue) (n : ℕ) (u : Hy Book) : Prop :=
  ∀ i : Hy UnitID, Ev (c.uses w.site i) →
    (quay w i).Stamp reach n (u.1 i) ∧ Ev (Align w.site i reach (u.1 i) u.2)

abbrev Base (w : Theater) (u : Hy Book) := Mirror w Ask.run.cue 2 u

lemma over {α β : Type} (uses : Hy (β → Prop)) {p : Hy α → Hy β → Prop}
    (h : Plateau (fun z : Hy (α × β) => p z.1 z.2)) :
    Plateau (fun x : Hy α => ∀ y : Hy β, Ev (uses y) → p @x @y) :=
  .all (.imp ((Plateau.ev (fun z : α × β => ¬ uses z.2)).congr fun _ => ev_not) h)

lemma Mirror.plateau (w : Theater) (c : Optic.Cue) (n : ℕ) : Plateau (Mirror w c n) := by
  unfold Mirror
  apply over (c.uses w.site)
  apply Plateau.and
  · exact Pier.Stamp.plateau w.scale Way.L reach n
      (fun z : Book × UnitID => (w.site.inlet z.2).c)
      (fun z => (w.site.inlet z.2).spread)
      (fun z => z.1.1 z.2)
  · exact Plateau.ev (fun z : Book × UnitID => Align w.site z.2 reach (z.1.1 z.2) z.1.2)

variable {u : Hy Book}

lemma Studio.home (G : Studio w) {i : Hy UnitID} (hi : Ev (w.site.has i)) :
    Ev (w.site.home (i.reduce w.site.ticks)) :=
  (G.pos.and hi).mono fun ⟨p, hi⟩ => p.reduce_home hi

lemma Studio.echo_inlet (G : Studio w) {i : Hy UnitID} (hi : Ev (w.site.has i)) :
    Ev (w.site.inlet (i.reduce w.site.ticks) = w.site.inlet i) :=
  (G.pos.and hi).mono fun ⟨p, hi⟩ => (p.twin_reduce hi).inlet.symm

lemma Base.stamp (h : Base w u) (G : Studio w) {i : Hy UnitID} (hi : Ev (w.site.has i)) :
    (quay w i).Stamp reach 2 (copy w.site u i) :=
  ((Pier.Stamp.plateau w.scale Way.L reach 2 Inlet.c Inlet.spread
    (fun _ => copy w.site u i)).ev_congr (G.echo_inlet hi)).mp (h _ (G.home hi)).1

lemma Base.align (h : Base w u) (G : Studio w) (c : Ev (Copies w.site u.2))
    {i : Hy UnitID} (hi : Ev (w.site.has i)) :
    Ev (Align w.site i reach (copy w.site u i) u.2) := by
  filter_upwards [G.pos, hi, c, (h _ (G.home hi)).2] with _ p hi c r
  exact p.align hi reach_le c r

lemma Position.match_on (p : Position s) (hi : s.has i) {u : Shop.State} {f : Film}
    (a : Align s i reach u f) (k : Through.FaceEq (s.inlet i) (small s) reach u)
    (z : V 4) (hz : z ∈ (s.inlet i).overlap reach) :
    Match s i u f z := by
  have hz' := (s.inlet i).overlap_mono reach_le hz
  refine ⟨a.mean hz, fun θ => a.wave (x := (z, θ)) hz, k.diff z hz, ?_, ?_, ?_⟩
  · intro ha
    obtain ⟨h, hl⟩ := (p.zoom_aperture hi hz').mp ha
    rw [k.phase z h hz hl,
      (p.zoom_carrier hi hz' ((s.inlet i).lane_mono h (by norm_num) hl)).self_of_nhds,
      a.phase ⟨hz, h, hl⟩]
    rfl
  · intro ha
    obtain ⟨h, hl⟩ := (p.zoom_aperture hi hz').mp ha
    exact (k.bend z h hz hl).trans (a.phase ⟨hz, h, hl⟩)
  · exact fun ha => k.hush z hz fun h hl => ha ((p.zoom_aperture hi hz').mpr ⟨h, hl⟩)

lemma Studio.match_on [Through.Kinetics] (G : Studio w) {i : Hy UnitID} (hi : Ev (w.site.has i))
    {n : ℕ} {u : Hy Shop.State} {f : Hy Film}
    (st : (quay w i).Stamp reach n u) (a : Ev (Align w.site i reach u f)) :
    Ev (∀ z ∈ (w.site.inlet i).overlap reach, Match w.site i u f z) := by
  filter_upwards [G.pos, hi, a, Through.Kinetics.face (G.core hi) reach_range st]
    with _ p hi a k using p.match_on hi a k

/-- A regular snapshot with its evaluation certificate.
WKB bounds in exterior and interiors and their exact agreement;
no accuracy for wave equations is needed yet. -/
structure Capture (w : Theater) (Γ : Hy WaveFn) (u : Hy Book) : Prop
    extends Clear w Γ u.2 where
  stamp {i : Hy UnitID} : Ev (w.site.has i) →
    (quay w i).Stamp reach 2 (copy w.site u i)
  overlap : Ev (∀ i, w.site.has i → ∀ z ∈ (w.site.inlet i).overlap reach,
    Match w.site i (copy w.site u i) u.2 z)
  developed : Ev (Developed w.site u)

lemma capture [Through.Kinetics] (G : Studio w) (c : Clear w Γ u.2) (b : Base w u) :
    Capture w Γ u := by
  have t : Ev (Copies w.site u.2) := (copies_diff G c.level).mono fun h => h.toCopies
  have m : Ev (∀ i, w.site.has i → ∀ z ∈ (w.site.inlet i).overlap reach,
      Match w.site i (copy w.site u i) u.2 z) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hi => G.match_on hi (b.stamp G hi) (b.align G t hi)
  refine ⟨c, b.stamp G, m, ?_⟩
  filter_upwards [G.pos, t, m] with _ p t m
  refine p.develop t fun i hi z hz => ?_
  rw [← copy_home hi]
  exact (m i hi.1 z hz).cam_eq p

structure CaptureD (w : Theater) (Γ : Hy WaveFn) (r : Ask) (u : Hy Book) (v : Hy (Duo Book))
    : Prop extends Capture w Γ u where
  line : Level w r Γ (fun b => (v b).2)
  line_stamp {i : Hy UnitID} : Ev (r.cue.uses w.site i) → ∀ b : Bool,
    (quay w i).Stamp reach 0 ((v b).1 i)
  line_developed : Ev (DevelopedD w.site r.cue r.z u v)

lemma captureD [Through.Kinetics] (G : Studio w) (d : Capture w Γ u)
    {r : Ask} (nz : Ev (r.z ≠ 0)) {v : Hy (Duo Book)}
    (l : Level w r Γ (fun b => (v b).2)) (m : ∀ b : Bool, Mirror w r.cue 0 (v b)) :
    CaptureD w Γ r u v := by
  refine ⟨d, l, fun hi b => (m b _ hi).1, ?_⟩
  have h : Ev (∀ b i, r.cue.uses w.site i → ∀ z ∈ (w.site.inlet i).overlap reach,
      Match w.site i ((v b).1 i) (v b).2 z) :=
    eventually_all.mpr fun b => ev_forall.mpr fun i => ev_imp.mpr fun hi =>
      G.match_on (hi.mono fun h => h.home.1) (m b i hi).1 (m b i hi).2
  filter_upwards [G.pos, nz, copies_diff G d.level, copiesD l, d.overlap, h] with _ p nz a v x h
  refine p.developD nz a v fun i hi b z hz => ?_
  rw [← copy_home hi.home]
  exact (x i hi.home.1 z hz).dshot (h b i hi z hz) p
    (a.diff ((p.zoom_overlap hi.home.1 reach_le hz.1).mp hz))

end

/-! ## Estimates on the assembled field -/

variable {w : Theater} {i : Hy UnitID} {b : Bool} {y : Hy (V 4)}

/-- A covered point in a zoom diamond. -/
structure Cell (w : Theater) (i : Hy UnitID) (b : Bool) (y : Hy (V 4)) : Prop extends Studio w where
  has : Ev (w.site.has i)
  origin : Ev (b = i.origin)
  at_y : Ev (y ∈ w.site.way.diamond i reach)

lemma Studio.cover (s : Studio w) (b : Bool) (hy : Ev (rad (sp y) ≤ 0.14)) :
    Ev (putAt b y ∈ w.site.exterior) ∨ ∃ i : Hy UnitID, Cell w i b y := by
  rcases ev_or.mp ((s.pos.and hy).mono fun ⟨p, hy⟩ => p.chamber_cover (b := b) hy) with h|h
  · exact .inl h
  obtain ⟨i, hi⟩ := ev_exists.mp h
  obtain ⟨a, d⟩ := ev_and.mp hi
  exact .inr ⟨i, s, a, (ev_and.mp d).1, d.mono fun h =>
    w.site.way.diamond_mono i reach_range.1 h.2⟩

namespace Cell

variable (h : Cell w i b y)
include h

lemma home (ht : Ev (y 0 ∈ Set.Icc 0 w.site.period)) : Ev (w.site.home i) := by
  filter_upwards [h.pos, h.has, h.at_y, ht] with _ p hi hy ht
  exact (p.diamond_home hi reach_le hy).mpr ht

lemma zoom : Ev (w.site.way.zoom i y ∈ (w.site.inlet i).c.diamond reach) := by
  filter_upwards [h.pos, h.has, h.at_y] with _ p hi hy
  exact (p.good.inlet_diamond hi _ reach_le _).mpr hy

lemma zoom_max : Ev (w.site.way.zoom i y ∈ (w.site.inlet i).c.diamond Way.maxT) :=
  h.zoom.mono fun hx => (_ : Cove).diamond_mono reach_le hx

lemma small : Ev (‖w.site.way.zoom i y‖ < 1) := by
  filter_upwards [h.pos, h.has, h.zoom_max] with _ p hi hx using p.zoom_small hi hx

lemma blow : Ev (w.site.way.blow i (w.site.way.zoom i y) = y) := by
  filter_upwards [h.pos, h.has] with _ p hi using p.good.blow_zoom hi y

lemma zoom_cost : SmoothJetAt w.scale.sub 1 (w.site.way.zoom i) y := by
  have f := h.online.climate.rig.fare h.has
  have t := (f.blow (.of_le (.of_forall (norm_nonneg _)) (h.small.mono fun h => h.le))).val
  refine (f.zoom (.trans (.of_ev_eq ?_) t)).mono_budget w.level_le_sub
  filter_upwards [h.blow] with _ e
  rw [e]

lemma inv_cost :
    SmoothJetAt w.scale.sub 1 (fun z => (w.site.way.link i z)⁻¹) (w.site.way.zoom i y) :=
  ((h.seat h.has).linkInv h.small).mono_budget w.level_le_sub

lemma center : Ev (w.site.way.chart i
    ((w.site.inlet i).c.toChart (w.site.way.zoom i y)) = y) := by
  filter_upwards [h.pos, h.has, h.at_y] with _ p hi hy
  rw [Site.inlet, p.good.inlet_toChart hi _ (w.site.way.diamond_mono i reach_le hy)]
  exact (p.good.diamond_loc hi reach_le y hy).2

end Cell

lemma Cell.germ (h : Cell w i b y) {f g : Hy Fabric}
    (eq : Ev (Set.EqOn g (w.site.way.liftU i f) ((w.site.inlet i).c.diamond reach))) :
    Ev (f ∘ putAt b =ᶠ[𝓝 y] (fun z => (w.site.way.link i z)⁻¹ *ᵥ g z) ∘ w.site.way.zoom i) := by
  filter_upwards [h.pos, h.has, h.at_y, h.origin, eq] with _ p hi hy hb eq
  filter_upwards [(p.good.diamond_open hi reach_le).mem_nhds hy] with v hv
  have hx : w.site.way.zoom i v ∈ (w.site.inlet i).c.diamond reach :=
    (p.good.inlet_diamond hi _ reach_le v).mpr hv
  have e := (p.film_lift hi hx).mpr (eq hx)
  rw [p.film_here hi, Way.here, p.good.blow_zoom hi, ← hb] at e
  exact e.symm

lemma Studio.germ (g : Studio w) (hx : Ev (putAt b y ∈ w.site.exterior)) :
    Ev (∀ᶠ z in 𝓝 y, putAt b z ∈ w.site.exterior) := by
  filter_upwards [g.pos, hx] with _ p hx using (contDiff_putAt b).continuous.continuousAt
    (p.open_exterior.mem_nhds hx)

/-! ## Radius comparison -/

lemma radius_pos (w : Theater) (b : Bool) (y : Hy (V 4)) : Ev (0 < w.radius b y) :=
  w.scale.K_pos.mono fun hp => (inv_pos.mpr hp).trans_le (w.site.inv_le_radius b y)

lemma Studio.radius [Forward.Radii] (g : Studio w) (b : Bool) (y : Hy (V 4)) :
    w.radius b y ≲[w.scale.sub] 1 :=
  ((Forward.Radii.ok w g.online).bound b y).mono w.level_le_sub

lemma rr_bound (s : Scale) (z : Hy (V 4)) : Focus.rr s.K z ≲[s.sub] rho s.a z := by
  refine .trans (.of_le (s.K_pos.mono fun hp => (Focus.rr_pos hp _).le)
    (s.K_pos.mono fun hp => (Focus.rr_bounds hp _).2.2)) (.add ?_ ?_)
  · exact .of_le (.of_forall (rz_nonneg _)) (.of_forall (rz_le_rho ..))
  · refine .of_le (s.K_pos.mono fun hp => (inv_pos.mpr hp).le) ?_
    filter_upwards [s.a_pow] with _ h
    rw [← h]
    exact le_rho ..

/-- Cost of the global radius in zoom coordinates, seen at
a point `z` in the final through-focus chart. Away from the
small center box it's enough that the radius is bounded and, if in
the small time slab, the chart radius bounded below. -/
lemma Cell.price [Forward.Radii] (h : Cell w i b y) (z : Hy (V 4))
    (hz : Ev (w.site.way.chart i z = y)) :
    w.radius b y ≲[w.scale.sub]
      (if |z 0| ≤ Way.L / 10 then rho w.scale.a z else 1) := by
  have hr := h.toStudio.radius b y
  by_cases ht : Ev (|z 0| ≤ Way.L / 10)
  · refine .trans ?_ (.of_ev_eq (ht.mono fun ht => (ite_eq_left ht).symm))
    by_cases hx : Ev (rz z ≤ Way.L / 4)
    · have hz' : Ev (‖z‖ ≤ Way.L / 4) := (ht.and hx).mono fun ⟨ht, hx⟩ => by
        rw [← tx_sp z, norm_tx, Real.norm_eq_abs]
        exact max_le (ht.trans (by norm_num [Way.L])) ((norm_le_rad _).trans hx)
      exact .trans (.of_ev_eq (hz.mono fun e => congrArg (w.radius b) e.symm))
        (((Forward.Radii.box w.toLoc h.online.climate b i z
          (h.has.and (h.origin.and hz'))).1.mono w.level_le_sub).trans (rr_bound w.scale z))
    · refine hr.trans (.trans ?_ (.of_le (ev_const.mpr (by norm_num [Way.L] : 0 ≤ Way.L / 4))
        ((ev_not.mpr hx).mono fun h => (le_of_not_ge h).trans (rz_le_rho ..))))
      unfold Way.L
      ugrow []
  · exact hr.trans (.of_ev_eq ((ev_not.mpr ht).mono fun ht => (ite_eq_right ht).symm))

/-! ## Nonlinear estimate -/

def mv : Mat 10 10 →L[ℝ] Ten ℝ →L[ℝ] Ten ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (Matrix.mulVecBilin ℝ ℝ)).toContinuousLinearMap

lemma Studio.hall (g : Studio w) (hi : Ev (w.site.has i)) :
    (quay w i).Hall reach :=
  ⟨(g.core hi).pier, reach_range⟩

variable {Γ : Hy WaveFn} {u : Hy Book} {r : Ask} {v : Hy (Duo Book)}

lemma Cell.reach_bound [Through.Kinetics] [Forward.Radii]
    (h : Cell w i b y) (c : Capture w Γ u) :
    Reach w.scale (w.radius b y) (image w.site u ∘ putAt b) y := by
  have k := h.toStudio.hall h.has
  have d := c.stamp h.has
  have t : Reach w.scale (w.radius b y)
      (inset w.site i (copy w.site u i)) (w.site.way.zoom i y) :=
    .make (Through.Kinetics.load k d h.zoom 0)
      (.trans ((h.price _ h.center).mul .rfl) (Through.Kinetics.speed k d h.zoom 0))
      (radius_pos ..)
  refine (Reach.pre h.zoom_cost (Reach.bilinear mv h.inv_cost t)).cong (h.germ ?_)
  filter_upwards [c.developed, h.has] with _ d hi using d.zoom hi

lemma zoom_rate [Through.Kinetics] [Forward.Radii] [FieldAPI]
    (s : Studio w) (c : Capture w Γ u)
    (b : Bool) (hy : Ev (rad (sp y) ≤ 0.14)) :
    Reach w.scale (w.radius b y) (image w.site u ∘ putAt b) y := by
  rcases s.cover b hy with he | ⟨i, hi⟩
  · refine ((c.toClear.reach hy he).mono (radius_pos ..) (s.radius b y)).cong ?_
    exact (s.germ he).mono fun h => h.mono fun _ hz => image_exterior _ hz
  exact hi.reach_bound c

lemma Capture.stamp_home (c : Capture w Γ u) (hi : Ev (w.site.home i)) :
    (quay w i).Stamp reach 2 (u.1 i) :=
  ((Pier.Stamp.plateau w.scale Way.L reach 2 (fun _ => (w.site.inlet i).c)
    (fun _ => (w.site.inlet i).spread) id).ev_congr
      (hi.mono fun h => copy_home h u)).mp (c.stamp (hi.mono fun h => h.1))

/-! ## Linear estimate -/

abbrev branch (w : Theater) (r : Ask) (u : Hy Book) (v : Hy (Duo Book)) : Hy (Duo Fabric) :=
  dimage w.site r.cue r.z u v

lemma Cell.line_bound [Through.Kinetics]
    (h : Cell w i b y) (c : CaptureD w Γ r u v)
    (hi : Ev (w.site.home i)) (e : Bool) :
    SmoothJetAt w.scale.poly 1 (branch w r u v e ∘ putAt b) y := by
  by_cases a : Ev (r.cue.uses w.site i)
  · have t : SmoothJetAt w.scale.poly 1
        (variation w.site i (u.1 i) ((v e).1 i)) (w.site.way.zoom i y) :=
      (Through.Kinetics.loadD (h.toStudio.hall h.has) (c.stamp_home hi)
        (c.line_stamp a e) h.zoom 0).1
    have m := JAt.bilinear mv (h.inv_cost.mono_budget w.scale.sub_le) t
    simp only [mul_one] at m
    refine ((h.zoom_cost.mono_budget w.scale.sub_le).comp_left m).congr (h.germ ?_)
    filter_upwards [c.line_developed, a] with _ d a using d.zoom a e
  apply JAt.zero.congr
  filter_upwards [h.pos, hi, h.origin, h.at_y, ev_not.mpr a, c.line_developed]
    with _ p hi hb hy ha d
  filter_upwards [(p.good.diamond_open hi.1 reach_le).mem_nhds hy] with z hz
  have hx : putAt b z ∈ w.site.diamond i reach := ⟨z, hz, by rw [hb]⟩
  exact d.shape e _ fun hg => ha ((p.diamond_shape hi reach_le hx r.cue).mp hg)

lemma line_tile [Through.Kinetics] [FieldAPI] (s : Studio w) (c : CaptureD w Γ r u v)
    (r_ok : Wind w r) (b e : Bool)
    (hy : Ev (rad (sp y) ≤ 0.14)) (ht : Ev (y 0 ∈ Set.Icc 0 w.site.period)) :
    CJ w.scale.poly 1 (branch w r u v e) (putAt b y) := by
  apply (cj_put hy).mpr
  rcases s.cover b hy with he | ⟨i, hi⟩
  · have h := c.toClear.dfast c.line e hy he
    refine (h.mono (r_ok.weight_tile hy ht).1).poly.congr ?_
    exact (s.germ he).mono fun g => g.mono fun _ hz => dimage_exterior _ _ _ _ hz _
  exact hi.line_bound c (hi.home ht) e

/-! ## Stability of the evaluation -/

/-- High-order shift in all snapshot components, in particular in the
slot phase and wave with their radial factors (`Nick`). -/
structure Blur (w : Theater) (n : ℕ) (u : Hy Book) : Prop where
  exterior : ShiftFilm w .run n (fun _ => u.2)
  nick {i : Hy UnitID} : Ev (w.site.home i) → (quay w i).Nick reach n (u.1 i)

lemma Blur.copy_nick {n : ℕ} (m : Blur w n u) (g : Studio w) (hi : Ev (w.site.has i)) :
    (quay w i).Nick reach n (copy w.site u i) :=
  ((Pier.Nick.plateau w.scale Way.L reach n Inlet.c Inlet.spread
    (fun _ => copy w.site u i)).ev_congr (g.echo_inlet hi)).mp (m.nick (g.home hi))

lemma Cell.normal (h : Cell w i b y) : Ev (Polar.diamond reach
    ((w.site.inlet i).c.toChart (w.site.way.zoom i y))) := by
  filter_upwards [h.pos, h.has, h.at_y] with _ p hi hy
  rw [Site.inlet, p.good.inlet_toChart hi _ (w.site.way.diamond_mono i reach_le hy)]
  exact (p.good.diamond_loc hi reach_le y hy).1

lemma Cell.eval (h : Cell w i b y) (d : Ev (Developed w.site u)) :
    Ev (image w.site u (putAt b y) = (w.site.way.link i (w.site.way.zoom i y))⁻¹ *ᵥ
      inset w.site i (copy w.site u i) (w.site.way.zoom i y)) :=
  (h.germ ((h.has.and d).mono fun ⟨hi, d⟩ => d.zoom hi)).mono fun e => e.self_of_nhds

lemma mv_bound {L : Hy (Mat 10 10)} {f : Hy (Ten ℝ)} {B : Budget} {a : Hy ℝ}
    (h : ‖L‖ ≲[B] 1) (p : ‖f‖ ≲[B] a) : ‖L *ᵥ f‖ ≲[B] a := by
  simpa only [one_mul] using!
    (JAt.bilinear (s := True) (E := ℝ) (x := 0) mv (.const h) (.const p)).val

lemma Cell.blur {u' : Hy Book} {n : ℕ} (h : Cell w i b y) (c : Capture w Γ u)
    (d : Ev (Developed w.site u')) (m : Blur w n (u - u')) :
    ‖image w.site u (putAt b y) - image w.site u' (putAt b y)‖ ≲[w.scale.sub] w.scale.a ^ n := by
  have nick : (quay w i).Nick reach n (copy w.site u i - copy w.site u' i) :=
    m.copy_nick h.toStudio h.has
  refine .trans (.norm_ev_eq ?_) (mv_bound h.inv_cost.val (nick.cam (c.stamp h.has) h.normal 0))
  filter_upwards [h.eval c.developed, h.eval d] with _ e e'
  rw [e, e', ← Matrix.mulVec_sub, inset, inset, Pi.sub_apply, Pi.sub_apply,
    sub_sub_sub_cancel_right]
  rfl

lemma gap_image {u' : Hy Book} {n : ℕ} (s : Studio w) (c : Capture w Γ u)
    (d : Ev (Developed w.site u')) (m : Blur w n (u - u'))
    (x : Hy (V 4)) (hx : Ev (x ≠ 0)) :
    ‖image w.site u x - image w.site u' x‖ ≲[w.scale.sub] w.scale.a ^ n := by
  obtain ⟨b, y, e, hy⟩ := lift_chart hx
  rcases s.cover b (within hy) with he | ⟨i, hi⟩
  · refine .trans (.norm_ev_eq ?_)
      (c.toClear.stable (v := u'.2) he m.exterior)
    filter_upwards [e, he] with _ e he
    rw [← e, image_exterior _ he, image_exterior _ he]
  · exact .trans (.norm_ev_eq (e.mono fun e => by rw [e])) (hi.blur c d m)

/-! ## Decoding and polynomial bounds -/

/-- Estimates on the assembled field: enough to decode,
estimate the result, and compare decodings. -/
structure Printing (w : Theater) (u : Hy Book) : Prop extends Studio w where
  void : Ev (image w.site u 0 = 0)
  echo : Ev (Echo w.site.ticks (image w.site u))
  fast (b : Bool) {y : Hy (V 4)} (hy : Ev (rad (sp y) ≤ 0.14)) :
    Reach w.scale (w.radius b y) (image w.site u ∘ putAt b) y

lemma Capture.printing [Through.Kinetics] [Forward.Radii] [FieldAPI]
    (c : Capture w Γ u) (s : Studio w) : Printing w u :=
  ⟨s, c.developed.mono (fun h => h.void), c.developed.mono (fun h => h.echo), fun b _ hy =>
    zoom_rate s c b hy⟩

local notation "L₁" => Budget.level 1

lemma photo_eq (s : Site) (a : Book) {x} (hx : x ≠ 0) :
    photo s a x = Bank.decode (s.mint.cell x) (image s a x) :=
  by simp [photo, Bank.Mint.metric, puncture, hx]

namespace Printing

variable (p : Printing w u)
include p

lemma shell : Shell w.scale w.scale.a (image w.site u) :=
  ⟨p.void, fun b _ hy => (p.fast b (within hy)).fast⟩

lemma small (x : Hy (V 4)) : ‖image w.site u x‖ ≺[w.scale.sub] 1 := by
  ugrow [p.shell.value x, w.scale.a_sub]

lemma low (x : Hy (V 4)) : ‖image w.site u x‖ ≺[L₁] 1 :=
  fun h => p.small x (h.mono w.level_le_sub)

lemma decoded : Shell w.scale 1 (photo w.site u) := by
  refine ⟨.of_forall (by intro; simp [photo, Bank.Mint.metric, puncture]), ?_⟩
  intro b y hy
  have q := p.safe.chamber b hy
  have h := (Fast.of_jet (q.frame.fst.mono_budget w.level_le_sub)).prod
    ((p.shell.at_chamber b hy).mono w.scale.a_sub.bound)
  refine (h.comp_jet ((q.margin (p.low (putAt b y))).decoding.mono_budget w.level_le_sub)).cong ?_
  exact .of_forall (.of_forall fun _ => photo_eq _ _ (putAt_ne _ _))

lemma loop [Bank.API] : Ev (Echo w.site.ticks (photo w.site u)) := by
  filter_upwards [p.safe.echo, p.echo] with _ m h x
  obtain rfl | hx := eq_or_ne x 0
  · simp
  have dz : dy w.site.ticks x ≠ 0 := by simp [dy, hx]
  rw [photo_eq _ _ dz, photo_eq _ _ hx, m.echoes.cell x, h x]

lemma stamp [FieldAPI] [Bank.API] : Gate.Stamp w.scale w.site.ticks (photo w.site u) :=
  ⟨p.loop, p.decoded.cd, fun j => p.decoded.ball j
    ((show j < 100 * j + 100 by omega).trans_le (Nat.le_self_pow (by omega) _))⟩

lemma gust [Bank.SafeAPI] [FieldAPI] [Forward.Radii] : w.desk.Gust (photo w.site u) w.radius := by
  refine Bank.SafeAPI.gust p.online.cert.toRawOK (Forward.Radii.ok w p.online).cover
    (p.shell.mono w.scale.a_sub.bound).poly p.echo p.small ?_
  intro b y hy
  change _ ≺[w.scale.sub] _
  ugrow [(p.fast b (within hy)).radjet (within hy), w.scale.a_sub]

end Printing

lemma Studio.empty (s : Studio w) : Printing w 0 := by
  have e := s.pos.mono (fun p => p.image_zero)
  refine ⟨s, e.mono (fun e => by rw [e]; rfl),
    e.mono (fun e => by rw [e]; exact fun _ => rfl), fun b y _ => ?_⟩
  have t : Reach w.scale (w.radius b y) (fun _ => (0 : Ten ℝ)) y :=
    ⟨JAt.zero, JetAt.zero⟩
  exact t.cong (e.mono fun e => by rw [e]; rfl)

lemma Studio.basement [Bank.API] (s : Studio w) : Ev (photo w.site 0 = w.site.g) := by
  filter_upwards [s.pos, s.safe.domain] with _ p m
  rw [photo, p.image_zero, m.metric_zero]
  rfl

lemma Studio.raw [Bank.API] [FieldAPI] (s : Studio w) :
    Gate.Stamp w.scale w.site.ticks w.site.g :=
  s.empty.stamp.congr s.basement

/-! ## Stability of decoding -/

/-- Decoding at level-bounded inputs is Lipschitz with level loss. -/
private lemma decode_jump [Bank.API] {x y : Hy (Bank.Cell × Ten ℝ)}
    (hx : ‖x‖ ≲[L₁] 1) (hy : ‖y‖ ≲[L₁] 1) :
    ‖Bank.decode x.1 x.2 - Bank.decode y.1 y.2‖ ≲[L₁] ‖x - y‖ := by
  suffices ‖Bank.decode x.1 x.2 - Bank.decode y.1 y.2‖ ≲[L₁] 1 * ‖x - y‖ by
    simpa only [one_mul]
  refine jet_jump (f := Function.uncurry Bank.decode) fun z hz => ?_
  have h : ‖z‖ ≲[L₁] 1 := by
    refine .norm_of_le ?_ (hx.max hy)
    filter_upwards [hz] with _ hz
    rw [← dist_zero_right, ← Metric.mem_closedBall]
    exact (convex_closedBall _ _).segment_subset (by simp) (by simp) hz
  obtain ⟨_, t⟩ := NearStd.of_bounded h
  exact ⟨fun n => (t.nearJet (.const n) (.const (Function.uncurry Bank.decode))
      (.of_forall (Bank.API.decode_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)))).jet,
    fun _ => .of_forall Bank.API.decode_cd.contDiffAt⟩

namespace Printing

lemma cell (p : Printing w u) (x : Hy (V 4)) :
    ‖(w.site.mint.cell x, image w.site u x)‖ ≲[L₁] 1 :=
  ((p.safe.cell 0).tiny_eval x).max (p.low x).bound

variable [Bank.API] {n : ℕ} {u' : Hy Book} {w' : Theater}

lemma similar (p : Printing w u) (q : Printing w' u')
    (cells : ∀ x : Hy (V 4), ‖w.site.mint.cell x - w'.site.mint.cell x‖ ≺[w.scale.poly] 1)
    (h : Gate.Close w.scale n (image w.site u) (image w'.site u')) :
    Gate.Close w.scale n (photo w.site u) (photo w'.site u') := by
  intro x hx
  refine .trans (.norm_ev_eq ?_)
    (((decode_jump (p.cell x) (q.cell x)).mono w.level_le_sub).trans
      ((Gate.slow (cells x) _).max (h x hx)))
  filter_upwards [hx] with _ hx
  rw [photo_eq _ _ hx, photo_eq _ _ hx]

lemma inherits (p : Printing w u) (q : Printing w' u') (t : w.Inherits w' b)
    (h : Gate.Close w.scale n (image w.site u) (image w'.site u')) :
    Gate.Close w.scale n (photo w.site u) (photo w'.site u') :=
  p.similar q (CdNegl.eval (q.safe.fade (m' := w.site.mint)
    (w.level_le_sub.trans w.scale.sub_le) t.base t.tilt).cell) h

end Printing

lemma close [Bank.API] [Through.Kinetics] [Forward.Radii] [FieldAPI]
    {u' : Hy Book} {n : ℕ} {Γ' : Hy WaveFn}
    (s : Studio w) (c : Capture w Γ u) (d : Capture w Γ' u')
    (m : Blur w (n - 20) (u - u')) :
    Gate.Close w.scale n (photo w.site u) (photo w.site u') := by
  refine (c.printing s).similar (d.printing s) (fun x => ?_) (gap_image s c d.developed m)
  simp only [sub_self, norm_zero]
  ugrow []

/-! ## Setup -/

lemma studio [Stage.Setup] [Bank.ZoomAPI] [Bank.SpotAPI] [Bank.SafeAPI]
    [SightAPI] [FocusAPI] (h : w.Online) : Studio w := by
  have f := FocusAPI.focused h
  refine ⟨h, ?_, Stage.Setup.core h, ?_, h.safe, h.seat⟩
  · filter_upwards [f, h.climate.rig.good, w.scale.K_pos, w.scale.a_pow,
      Stage.Setup.echo h, h.equipped] with _ f g p e t q
    exact ⟨f, g, p, e,
      fun hi k => ⟨(t _ hi k).1, (t _ hi k).2, q.here_echo hi k,
        fun _ => congrFun (q.link_echo hi k) _⟩,
      fun hi _ hz => (q.effective hi).laws (f.zoom_small hi hz)⟩
  · constructor
    · filter_upwards [f] with _ f x hx b
      have e := f.carrier_echo (k := 1) hx
      simp only [Ask.z, rotate_one]
      rwa [one_mul] at e
    · exact .of_forall fun _ _ hn => (hn trivial).elim
    · intro _ _ hx
      simpa only [Ask.z, run_weight] using SightAPI.carrier_cj h hx

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rest.Gallery
