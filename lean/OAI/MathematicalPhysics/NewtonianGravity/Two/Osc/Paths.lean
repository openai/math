module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Osc.Physical
import OAI.MathematicalPhysics.NewtonianGravity.Triple
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.Join
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.Oscillator
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import Mathlib.Analysis.InnerProductSpace.Calculus
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegArc
import OAI.MathematicalPhysics.NewtonianGravity.Two.Escape
import OAI.MathematicalPhysics.NewtonianGravity.Triple.BasicProps
import OAI.MathematicalPhysics.NewtonianGravity.Coordinates
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Osc
open Set Filter Triple Geographic Symp NC
open scoped RealInnerProductSpace Topology Real FastNormed FastBox FastCoord FastExterior

-- For bilinear-form rewrites.
set_option maxSynthPendingDepth 3

-- Treat several substantial formulas through their API; avoid unfolding
-- them when comparing by definitional equality during elaboration.
attribute [local irreducible] Osc.rays Kepler.osc Kepler.Point.dilate RegSys.join Split.changeQ

/-! ### Outer polar coordinates -/

namespace Outer
variable {d : ℕ}

variable {E : Type} [FastBox E] {x : E}

private lemma inner_const {f g : E → V d} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) {c : ℝ} (h : ∀ᶠ y in 𝓝 x, ⟪f y, g y⟫ = c)
    (u : E) : ⟪f x, fderiv ℝ g x u⟫ + ⟪fderiv ℝ f x u, g x⟫ = 0 := by
  change (fun y => ⟪f y, g y⟫) =ᶠ[𝓝 x] (fun _ => c) at h
  rw [← fderiv_inner_apply ℝ hf hg, h.fderiv_eq, fderiv_const_apply]
  rfl

variable {r p : E → ℝ} {ν lam : E → V d}
  (hr : DifferentiableAt ℝ r x) (hp : DifferentiableAt ℝ p x)
  (hn : DifferentiableAt ℝ ν x) (hl : DifferentiableAt ℝ lam x)
  (hr0 : r x ≠ 0)

include hr hp hn hl hr0

lemma polar_pull (hv : ∀ᶠ y in 𝓝 x, IsRay (ν y, lam y)) :
    pull (canon _) (fderiv ℝ (fun y => polar (r y) (p y) (ν y) (lam y)) x) =
      wedge1 (fderiv ℝ r x) (fderiv ℝ p x) +
      pull (canon _) (fderiv ℝ (fun y => (ν y, lam y)) x) := by
  refine bil_ext fun u v => ?_
  rw [add_apply, add_apply, wedge1_apply,
    pull_apply, pull_apply, canon_apply, canon_apply]
  have ha : ∀ᶠ y in 𝓝 x, ⟪ν y, ν y⟫ = 1 := hv.mono fun y hy => by
    have he : ‖ν y‖ = 1 := hy.1
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hb : ∀ᶠ y in 𝓝 x, ⟪ν y, lam y⟫ = 0 := hv.mono fun _ hy => hy.2
  unfold polar
  fd [hr, hp, hn, hl]
  · dsimp only
    vector [hr0, ha.self_of_nhds, hb.self_of_nhds,
      inner_const hn hn ha u, inner_const hn hn ha v,
      inner_const hn hl hb u, inner_const hn hl hb v]
  · exact hr0

end Outer

/-! ### Cancellation

Write D for the dilation moment acting in the binary, e for the
Kepler Hamiltonian acting on the outer pair. Cancellation requires
`e+b = a²/2`, `D = -τ a²`, as identities of the **functions**. -/

private lemma cancel {E : Type} [FastBox E] {x : E} {e b t D τ a : E → ℝ}
    (ht : DifferentiableAt ℝ t x) (hb : DifferentiableAt ℝ b x)
    (ha : DifferentiableAt ℝ a x) (hτ : DifferentiableAt ℝ τ x)
    (hn : a x ≠ 0)
    (he : e =ᶠ[𝓝 x] fun y => a y * a y / 2 - b y)
    (hD : D =ᶠ[𝓝 x] fun y => -(τ y * (a y * a y))) :
    wedge1 (fderiv ℝ τ x) (fderiv ℝ e x) +
      (a x)⁻¹ • wedge1 (fderiv ℝ D x) (fderiv ℝ a x) +
      wedge1 (fderiv ℝ (fun y => t y + τ y) x) (fderiv ℝ b x) =
      wedge1 (fderiv ℝ t x) (fderiv ℝ b x) := by
  rw [he.fderiv_eq, hD.fderiv_eq]
  refine bil_ext fun u v => ?_
  simp only [add_apply, smul_apply, wedge1_apply, smul_eq_mul]
  fd [ha, hτ, hb, ht]
  est [hn]

/-! ### Small pullback helpers -/

section Helpers
variable {E F G : Type} [FastBox E] [FastBox F] [FastBox G]
variable {Ω : Bil E} {ω : Bil F} {η : Bil G} {x : E}

lemma pull_pair {f : E → F × G} (hf : DifferentiableAt ℝ f x) :
    pull (prodForm ω η) (fderiv ℝ f x) =
      pull ω (fderiv ℝ (fun y => (f y).1) x) +
      pull η (fderiv ℝ (fun y => (f y).2) x) := by
  rw [fderiv.fst hf, fderiv.snd hf]
  exact bil_ext fun _ _ => rfl

lemma pull_plane {f : E → Pair} (hf : DifferentiableAt ℝ f x) :
    pull (canon ℝ) (fderiv ℝ f x) =
      wedge1 (fderiv ℝ (fun y => (f y).1) x) (fderiv ℝ (fun y => (f y).2) x) := by
  rw [fderiv.fst hf, fderiv.snd hf]
  exact bil_ext fun _ _ => canon_real_apply ..

/-- Differentiable and canonical at a point (forms given there). -/
structure Canon (Ω : Bil E) (ω : Bil F) (f : E → F) (x : E) : Prop where
  diff : DifferentiableAt ℝ f x
  preserves : Preserves Ω ω (fderiv ℝ f x)

namespace Canon

variable {f : E → F}

lemma post {g : F → G} (hf : Canon Ω ω f x) (hg : Canon ω η g (f x)) :
    Canon Ω η (g ∘ f) x where
  diff := hg.diff.comp x hf.diff
  preserves := by rw [fderiv_comp x hg.diff hf.diff]; exact hg.preserves.comp hf.preserves

lemma pull_post {g : F → G} (hg : Canon ω η g (f x)) (hf : DifferentiableAt ℝ f x) :
    pull η (fderiv ℝ (g ∘ f) x) = pull ω (fderiv ℝ f x) := by
  rw [fderiv_comp x hg.diff hf, pull_comp, hg.preserves.pull_eq]

lemma extended {a b : E → ℝ}
    (hf : DifferentiableAt ℝ f x) (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (he : pull ω (fderiv ℝ f x) + wedge1 (fderiv ℝ a x) (fderiv ℝ b x) = Ω) :
    Canon Ω (prodForm ω (canon ℝ)) (fun y => (f y, a y, b y)) x := by
  have hp := ha.prodMk hb
  have hd := hf.prodMk hp
  refine ⟨hd, preserves_iff.mpr ?_⟩
  exact (pull_pair hd).trans ((congrArg (_ + ·) (pull_plane hp)).trans he)

lemma discard {g : E → F × Pair} {b : ℝ} (h : Canon Ω (prodForm ω (canon ℝ)) g x)
    (hb : ∀ᶠ y in 𝓝 x, (g y).2.2 = b) :
    Canon Ω ω (fun y => (g y).1) x where
  diff := h.diff.fst
  preserves := by
    change (fun y => (g y).2.2) =ᶠ[𝓝 x] (fun _ => b) at hb
    rw [preserves_iff, ← h.preserves.pull_eq, pull_pair h.diff, pull_plane h.diff.snd,
      hb.fderiv_eq, fderiv_const_apply, wedge1_zero_right, add_zero]

lemma append_const (Ω : Bil E) (a : F) (x : E) :
    Canon Ω (prodForm Ω ω) (fun y => (y, a)) x := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const a x)
  refine ⟨hd.differentiableAt, ?_⟩
  dsimp only [id] at hd
  rw [hd.fderiv]
  exact preserves_inl Ω ω

/-- A canonical map identifying constraints up to a factor also carries the
vector fields, on shell and up to reparametrization. -/
private lemma push (hp : Canon Ω ω f x) (hΩ : IsSymp Ω) (hω : IsSymp ω)
    (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    {K a : E → ℝ} {H : F → ℝ} {X : E} {Y : F}
    (ha : DifferentiableAt ℝ a x)
    (hK : Ω X = fderiv ℝ K x)
    (hH : HasFDerivAt H (ω Y) (f x))
    (hz : H (f x) = 0)
    (he : K =ᶠ[𝓝 x] a * (H ∘ f)) :
    fderiv ℝ f x X = a x • Y := by
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    hd (f := (fderiv ℝ f x).toLinearMap)).mp (hp.preserves.injective hΩ)
  refine hω.ext_right fun w => ?_
  obtain ⟨u, rfl⟩ := hs w
  change ω _ (fderiv ℝ f x u) = _
  rw [hp.preserves, hK, he.fderiv_eq,
    (ha.hasFDerivAt.mul (hH.comp x hp.diff.hasFDerivAt)).fderiv,
    Function.comp_apply, hz, zero_smul, add_zero, map_smul]
  rfl

private lemma push_extended {t b : E → ℝ}
    (hp : Canon Ω (prodForm ω (canon ℝ)) (fun y => (f y, t y, b y)) x)
    (hΩ : IsSymp Ω) (hω : IsSymp ω)
    (hd : Module.finrank ℝ E = Module.finrank ℝ (F × Pair))
    {K a : E → ℝ} {H : F → ℝ} {X : E} {Y : F}
    (ha : DifferentiableAt ℝ a x)
    (hK : Ω X = fderiv ℝ K x)
    (hH : HasFDerivAt H (ω Y) (f x))
    (hz : H (f x) + b x = 0)
    (he : K =ᶠ[𝓝 x] fun y => a y * (H (f y) + b y)) :
    fderiv ℝ f x X = a x • Y ∧ fderiv ℝ t x X = a x := by
  have hc : HasFDerivAt (fun u => H u.1 + u.2.2)
      (prodForm ω (canon ℝ) (Y, 1, 0)) (f x, t x, b x) := by
    have hi := hasFDerivAt_id (𝕜 := ℝ) (f x, t x, b x)
    refine ((hH.comp (f := Prod.fst) (f x, t x, b x) hi.fst).add hi.snd.snd).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w => ?_
    rw [prodForm_apply, canon_real_apply, one_mul, mul_zero, sub_zero]
    rfl
  have h := hp.push hΩ (hω.prodForm (isSymp_canon _)) hd ha hK hc hz he
  have hf : DifferentiableAt ℝ f x := hp.diff.fst
  have ht : DifferentiableAt ℝ t x := hp.diff.snd.fst
  have hb : DifferentiableAt ℝ b x := hp.diff.snd.snd
  rw [(hf.hasFDerivAt.prodMk (ht.hasFDerivAt.prodMk hb.hasFDerivAt)).fderiv] at h
  exact ⟨congrArg Prod.fst h, (congrArg (fun p => p.2.1) h).trans (mul_one _)⟩

end Canon

lemma Gauge.canon {x : ℝ × E} {K τ : F → ℝ} {f : ℝ × E → F} {v : E}
    (h : Gauge Ω ω K τ f x v) : Canon Ω ω (fun y => f (x.1, y)) x.2 where
  diff := diff_uncurry (f := Function.curry f) h.diff
  preserves := h.preserves

end Helpers

/-! ### Pullback computation -/

namespace Raw

variable {s : Split} {m : M} {y : Raw}

private def tau (s : Split) (m : M) := Core.tau s ∘ toCore m
private def scale (s : Split) (m : M) := Core.a s ∘ toCore m
private def D (y : Raw) := y.osc.D
private def rayOut (y : Raw) := (rays y.z).1
private def rayIn (y : Raw) := (rays y.z).2

namespace Good

variable (hy : Good s m y)
include hy

lemma diff_decode : DifferentiableAt ℝ (decode s m) y :=
  diff_uncurry hy.analytic_decode.differentiableAt

lemma diff_clock : DifferentiableAt ℝ (clock s m) y := diff_uncurry hy.nc_clock.oscDiff

lemma diff_state (hr : 0 < (y.binary s m).radius) : DifferentiableAt ℝ (state s m) y :=
  diff_uncurry (hy.nc_state hr).oscDiff

private lemma diff_tau : DifferentiableAt ℝ (tau s m) y :=
  hy.valid.nc_tau.oscDiff.comp _ hy.diff_toCore

private lemma diff_scale : DifferentiableAt ℝ (scale s m) y :=
  hy.valid.nc_a.oscDiff.comp _ hy.diff_toCore

private lemma diff_direct : DifferentiableAt ℝ direct y := by
  unfold direct Outer.polar
  have h := hy.nc_rays.oscFst
  exact (nc_r.oscDiff.smul h.oscFst.oscDiff).prodMk
    ((nc_p.oscDiff.smul h.oscFst.oscDiff).add
      ((nc_r.oscDiff.inv hy.pos.ne').smul h.oscSnd.oscDiff))

local notation "d[" f "]" => fderiv ℝ f y

private lemma direct_pull :
    pull (canon _) d[direct] = wedge1 d[r] d[p] + pull (canon _) d[rayOut] := by
  have h := hy.nc_rays.oscFst
  exact Outer.polar_pull nc_r.oscDiff nc_p.oscDiff h.oscFst.oscDiff h.oscSnd.oscDiff hy.pos.ne'
    (Eventually.of_forall fun y => (rays_valid y.z).1)

private lemma outer_pull :
    pull (canon _) d[outer s m] =
      (wedge1 d[r] d[p] + pull (canon _) d[rayOut]) +
      wedge1 d[tau s m] d[Outer.energy (s.kappa m) ∘ direct] := by
  have he : outer s m =ᶠ[𝓝 y] fun z =>
      (Outer.grav (s.kappa m)).flow (tau s m z) z.direct :=
    hy.eventually.mono fun _ hz => hz.outer_flow.2
  rw [he.fderiv_eq, ← hy.direct_pull]
  exact pull2_time_flow_hamilton (Outer.grav (s.kappa m)) (Ω := fun _ => canon (V 3))
    (fun z _ => isClosedAt_const (isSymp_canon _).skew z)
    (Outer.energy_ham _) hy.diff_tau hy.diff_direct hy.outer_flow.1

private lemma osc_pull :
    pull (Kepler.Point.form _) d[osc] =
      wedge1 d[θ] d[L] + pull (canon _) d[rayIn] := by
  have h := hy.nc_rays.oscSnd
  exact Kepler.pull_osc nc_θ.oscDiff nc_L.oscDiff h.oscFst.oscDiff h.oscSnd.oscDiff
    (hy.eventually.mono fun _ hz => hz.valid.elem)

private lemma binary_pull :
    pull (Kepler.Point.form _) d[binary s m] =
      (wedge1 d[θ] d[L] + pull (canon _) d[rayIn]) +
      (scale s m y)⁻¹ • wedge1 d[D] d[scale s m] := by
  rw [← hy.osc_pull]
  exact Kepler.Point.pull_dilate hy.diff_scale hy.nc_osc.oscDiff hy.valid.a_pos
    (hy.eventually.mono fun _ hz => hz.osc_valid)

private lemma rays_pull :
    pull (canon _) d[rayOut] + pull (canon _) d[rayIn] = pull Osc.form d[z] := by
  have hr : Canon Osc.form (prodForm (canon _) (canon _)) rays y.z :=
    ⟨hy.valid.lat.nc_rays.oscDiff, hy.valid.lat.preserves⟩
  exact (pull_pair hy.nc_rays.oscDiff).symm.trans (hr.pull_post nc_z.oscDiff)

omit hy in
private lemma vacant_canon (hm : m.Pos) (s : Split) (o : Outer.Pair 3) :
    Canon (canon _) (Triple.form 3)
      (fun x => s.change .A m ((x.1, 0), (x.2, 0))) o := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) o
  have hz := hasFDerivAt_const (𝕜 := ℝ) (0 : V 3) o
  have hd := (s.change .A m).hasFDerivAt.comp o ((hi.fst.prodMk hz).prodMk (hi.snd.prodMk hz))
  dsimp only [Function.comp_def, id] at hd
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  intro u v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    s.form_change _ hm, form_outer_binary]
  change canon _ u v + canon (V 3) 0 0 = _
  rw [map_zero, add_zero]

private lemma decode_pull :
    pull (regForm 3 (y.decode s m)) d[decode s m] =
      pull (canon _) d[outer s m] + pull (Kepler.Point.form _) d[binary s m] := by
  have he : pull (Triple.form 3) d[vacant s m] = pull (canon _) d[outer s m] :=
    (vacant_canon hy.mass s _).pull_post (diff_uncurry hy.nc_outer.oscDiff)
  have hp := hy.sys_valid.pull2_join (Split.A.compatible m 3)
    (diff_uncurry hy.nc_vacant.oscDiff) (diff_uncurry hy.nc_binary.oscDiff) hy.joinDom
    (hy.eventually.mono fun _ hz => hz.binary_valid)
  simp only [rest_vacant _ _ _ hy.mass] at hp
  rw [← he]
  exact hp

private lemma cancellation :
    wedge1 d[tau s m] d[Outer.energy (s.kappa m) ∘ direct] +
      (scale s m y)⁻¹ • wedge1 d[D] d[scale s m] +
      wedge1 d[clock s m] d[b] = wedge1 d[t] d[b] := by
  apply cancel nc_t.oscDiff nc_b.oscDiff hy.diff_scale hy.diff_tau hy.valid.a_pos.ne'
  · filter_upwards [hy.eventually] with x hx
    simp only [Function.comp_apply, scale]
    rw [← sq, hx.valid.a_sq, ← hx.energy_direct]
    est
  · filter_upwards [hy.eventually] with x hx
    simp only [D, osc_D (m := m), scale, tau, Function.comp_apply, Core.tau]
    rw [show (x.toCore m).d = Real.sin x.θ from rfl]
    est [hx.valid.a_pos]

omit hy in
private lemma form_sum (y' : Raw) :
    wedge1 (fderiv ℝ r y') (fderiv ℝ p y') +
      ((wedge1 (fderiv ℝ θ y') (fderiv ℝ L y') + pull Osc.form (fderiv ℝ z y')) +
        wedge1 (fderiv ℝ t y') (fderiv ℝ b y')) = form := by
  refine bil_ext fun u v => ?_
  simp only [add_apply, wedge1_apply, pull_apply, form,
    Peel.extForm, Peel.stateForm, prodForm_apply, canon_real_apply]
  unfold r p θ L z t b
  fd

omit hy in
private lemma shuffle {A : Type} [AddCommSemigroup A] (a b c d e f g : A) :
    a + b + c + (d + e + f) + g = a + ((d + (b + e)) + (c + f + g)) := by
  ac_rfl

attribute [local irreducible] Symp.pull

lemma decode_form :
    pull (regForm 3 (y.decode s m)) d[decode s m] +
      wedge1 d[clock s m] d[b] = form := by
  rw [hy.decode_pull, hy.outer_pull, hy.binary_pull,
    shuffle, hy.rays_pull, hy.cancellation]
  exact form_sum y

/-- Canonicity of the oscillator, including through binary contact. -/
theorem decode_canon :
    Canon form (prodForm (regForm 3 (y.decode s m)) (canon ℝ))
      (fun x => (x.decode s m, x.clock s m, x.b)) y :=
  .extended hy.diff_decode hy.diff_clock nc_b.oscDiff hy.decode_form

lemma state_form (hr : 0 < (y.binary s m).radius) :
    pull (Triple.form 3) d[state s m] +
      wedge1 d[clock s m] d[b] = form := by
  have ho : Canon (Triple.form 3) (regForm 3 (s.ord m (y.state s m)))
      (s.ord m) (y.state s m) :=
    ⟨(s.analyticAt_ord hy.mass (hy.state_mem hr)).differentiableAt,
      preserves_iff.mpr (s.pull2_ord hy.mass (hy.state_mem hr))⟩
  have he : s.ord m ∘ state s m =ᶠ[𝓝 y] decode s m := by
    filter_upwards [hy.eventually, hy.open_radius hr] with x hx h
    exact hx.ord_state h
  rw [← ho.pull_post (hy.diff_state hr), he.fderiv_eq, hy.ord_state hr]
  exact hy.decode_form

/-- Ordinary version (decoded state in split s). -/
theorem state_canon (hr : 0 < (y.binary s m).radius) :
    Canon form (prodForm (Triple.form 3) (canon ℝ))
      (fun x => (x.state s m, x.clock s m, x.b)) y :=
  .extended (hy.diff_state hr) hy.diff_clock nc_b.oscDiff (hy.state_form hr)

end Good

/-! ### Carrying the dynamics at ordinary points -/

def rate (s : Split) (m : M) (y : Raw) :=
  (y.toCore m).factor s * (y.toCore m).rho s

private lemma dimension : Module.finrank ℝ Raw = Module.finrank ℝ (Pt 3 × Pair) := by
  have hc : Module.finrank ℝ (Center 3) = 4 := by
    change Module.finrank ℝ (Pair × Pair) = 4
    simp [Pair]
  simp [Raw, Pair, Peel.Ext, Peel.State, Z, hc, Pt, V]

namespace Good
variable (hy : Good s m y)
include hy

lemma rate_pos (hr : 0 < (y.binary s m).radius) : 0 < y.rate s m := by
  rw [rate, ← hy.binary_radius]
  exact mul_pos hy.valid.factor_pos hr

private lemma diff_rate : DifferentiableAt ℝ (rate s m) y :=
  (hy.valid.nc_factor.oscDiff.mul hy.valid.nc_rho.oscDiff).comp _ hy.diff_toCore

/-- The normalized-constraint field induces a positive multiple of
the ordinary dynamics (including unit clock speed). -/
theorem push (hK : y.K s m = 0) (hr : 0 < (y.binary s m).radius) :
    fderiv ℝ (state s m) y (y.field s m) = y.rate s m • s.vec m (y.state s m) ∧
    fderiv ℝ (clock s m) y (y.field s m) = y.rate s m := by
  refine (hy.state_canon hr).push_extended symp (Triple.isSymp_form _) dimension
    hy.diff_rate form_field (s.hasFDerivAt_H hy.mass (hy.state_mem hr)) ?_ ?_
  · rw [(hy.energy_iff hr).mpr hK, neg_add_cancel]
  · filter_upwards [hy.eventually, hy.open_radius hr] with x hx h
    exact hx.K_state h

end Good
end Raw

/-!
## Apocenter identification, paths and escapes

Completing the shared oscillator machinery, we give trajectory interpretations.

The peel and wave constructions use different parameters (respectively p
and θ) for paths in `Raw`. The criterion here shows such a path gives real
physical passage. Besides the canonical calculation, we need strict
monotonicity of the clock. This is where monotonicity of the oscillator
phase is useful, to exclude resting at contact.
-/

/-! ### Apocenter sign -/

private def moment (p : Pt 3) := ⟪p.1.2, p.2.2⟫

private lemma moment_diff (p : Pt 3) : DifferentiableAt ℝ moment p :=
  differentiableAt_id.fst.snd.inner ℝ differentiableAt_id.snd.snd

private lemma apo_strict (s : Split) (m : M) (p : Pt 3) (hp : p ∈ s.dom m)
    (hz : moment p = 0) :
    s.IsApo m p ↔ fderiv ℝ moment p (s.vec m p) < 0 := by
  unfold moment
  rw [fderiv_inner_apply]
  · fd
    rw [add_comm]
    exact ⟨fun h => h.strict, fun h => ⟨hp, hz, h⟩⟩
  · cd
  · cd

private lemma sin_deriv {E : Type} [FastBox E] {y : E} {d θ : E → ℝ}
    (hd : DifferentiableAt ℝ d y) (hθ : DifferentiableAt ℝ θ y)
    (hs : Real.sin (θ y) = 0) (v : E) :
    fderiv ℝ (fun x => -(d x * Real.sin (θ x))) y v =
      -(d y * (Real.cos (θ y) * fderiv ℝ θ y v)) := by
  rw [(hd.hasFDerivAt.fun_mul hθ.hasFDerivAt.sin).fun_neg.fderiv, hs, zero_smul, add_zero]
  rfl

namespace Raw
variable {s : Split} {m : M} {y : Raw}

lemma dθ (y v : Raw) : fderiv ℝ θ y v = v.θ := by unfold θ; fd

namespace Good
variable (hy : Good s m y)
include hy

private lemma stop : moment (y.state s m) = 0 ↔ Real.sin y.θ = 0 := by
  rw [moment, hy.radial_moment, neg_eq_zero, mul_eq_zero,
    or_iff_right hy.valid.delta_pos.ne']

/-- Apocenters are exactly the apse phase. Differentiate the dilation
moment: at stationarity, all terms drop but the oscillator-angle term.
Positivity of angle speed then orients the crossing. -/
lemma apo_iff (hK : y.K s m = 0) (hr : 0 < (y.binary s m).radius) :
    s.IsApo m (y.state s m) ↔ Real.cos y.θ = 1 := by
  by_cases hs : Real.sin y.θ = 0
  · have he : moment ∘ state s m =ᶠ[𝓝 y]
        fun x => -((Core.delta ∘ toCore m) x * Real.sin x.θ) :=
      hy.eventually.mono fun _ hx => hx.radial_moment
    have hd := hy.valid.nc_delta.oscDiff.comp _ hy.diff_toCore
    rw [apo_strict s m _ (hy.state_mem hr) (hy.stop.mpr hs),
      ← mul_lt_mul_iff_right₀ (hy.rate_pos hr), mul_zero, ← smul_eq_mul, ← map_smul,
      ← (hy.push hK hr).1, ← ContinuousLinearMap.comp_apply,
      ← fderiv_comp y (moment_diff _) (hy.diff_state hr),
      he.fderiv_eq, sin_deriv hd nc_θ.oscDiff hs, dθ, Function.comp_apply]
    constructor <;> intro h <;>
      est [hs, h, Real.sin_sq_add_cos_sq y.θ, hy.valid.delta_pos, hy.θ_pos]
  · exact iff_of_false (fun h => hs (hy.stop.mp h.stop)) (fun h => hs (sin_eq_zero h))

lemma apo (hK : y.K s m = 0) (hc : Real.cos y.θ = 1) : s.IsApo m (y.state s m) :=
  (hy.apo_iff hK (hy.radius_pos_apse hc)).mpr hc

lemma outer_of_apo (hK : y.K s m = 0) {p : Pt 3}
    (hp : s.IsApo m p) (he : s.ord m p = y.decode s m) : outerRad p = y.1 := by
  obtain ⟨hr, rfl⟩ := hy.eq_of_ord hp.dom he
  exact hy.apse_outer ((hy.apo_iff hK hr).mp hp)

end Good
end Raw

/-! ### Positive derivative except at isolated points -/

private lemma strict_of_punctured {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ}
    (hf : ContinuousOn f I)
    (hpos : ∀ t ∈ I, ∀ᶠ u in 𝓝[>] t, u ∈ I → 0 < deriv f u) :
    StrictMonoOn f I := by
  intro a ha b hb hab
  have hsub := hI.out ha hb
  have h (t) (ha' : a ≤ t) (hb' : t < b) : ¬ IsMaxOn f (Icc a b) t := by
    intro hx
    obtain ⟨u, hu, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
      ((hpos t (hsub ⟨ha', hb'.le⟩)).and (Ioc_mem_nhdsGT hb'))
    have hub := (h (right_mem_Ioc.mpr hu)).2.2
    have hs := (Icc_subset_Icc ha' hub).trans hsub
    have hm : StrictMonoOn f (Icc t u) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..) (hf.mono hs)
      rw [interior_Icc]
      intro x hx
      exact (h ⟨hx.1, hx.2.le⟩).1 (hs ⟨hx.1.le, hx.2.le⟩)
    exact (hm (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hu).not_ge
      (hx ⟨ha'.trans hu.le, hub⟩)
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) (hf.mono hsub)
  obtain rfl := ht.2.eq_or_lt.resolve_right (fun he => h t ht.1 he hm)
  exact lt_of_not_ge fun he => h a le_rfl hab (fun _ hx => (hm hx).trans he)

/-! ### Raw path criterion -/

namespace Raw

/-- Valid point on the constraint at a specified energy `h`. -/
structure Shell (s : Split) (m : M) (h : ℝ) (y : Raw) : Prop where
  good : Good s m y
  constraint : y.K s m = 0
  energy : -y.b = h

variable {s : Split} {m : M} {h : ℝ} {y : Raw}

lemma Shell.physical (hy : Shell s m h y) : (sys m 3).Good h (y.decode s m) :=
  hy.energy ▸ hy.good.good_iff.mpr hy.constraint

/-- A path on the constraint. The sign of ξ gives the desired direction:
forward (positive), backward (negative). -/
structure Path (s : Split) (m : M) (h ξ : ℝ) (I : Set ℝ) (y : ℝ → Raw) : Prop where
  interval : I.OrdConnected
  shell ⦃t⦄ : t ∈ I → Shell s m h (y t)
  tangent ⦃t⦄ : t ∈ I → ∃ v : ℝ, 0 < ξ * v ∧ HasDerivAt y (v • (y t).field s m) t

lemma Good.read (hy : Good s m y) (hr : 0 < (y.binary s m).radius) :
    (y.decode s m).read none = s.change .A m (y.state s m) := by
  rw [← hy.ord_state hr, s.read_ord hy.mass (hy.state_mem hr)]

namespace Path
variable {ξ : ℝ} {I : Set ℝ} {p : ℝ → Raw} {t : ℝ}
variable (hp : Path s m h ξ I p)
include hp

lemma continuous (ht : t ∈ I) : ContinuousAt p t := by
  obtain ⟨_, _, hd⟩ := hp.tangent ht
  exact hd.continuousAt

lemma continuous_decode : ContinuousOn (decode s m ∘ p) I :=
  fun _ ht => ((hp.shell ht).good.diff_decode.continuousAt.comp
    (hp.continuous ht)).continuousWithinAt

lemma continuous_clock : ContinuousOn (clock s m ∘ p) I :=
  fun _ ht => ((hp.shell ht).good.diff_clock.continuousAt.comp
    (hp.continuous ht)).continuousWithinAt

lemma continuous_θ : ContinuousOn (θ ∘ p) I :=
  fun _ ht => (nc_θ.oscDiff.continuousAt.comp (hp.continuous ht)).continuousWithinAt

lemma punctured (ht : t ∈ I) :
    ∀ᶠ u in 𝓝[≠] t, ((p u).decode s m).Ordinary := by
  have hy := (hp.shell ht).good
  obtain ⟨v, hv, hd⟩ := hp.tangent ht
  have d := deriv_post hd nc_θ.oscDiff rfl
  rw [map_smul, dθ, smul_eq_mul] at d
  have hn : v * ((p t).field s m).θ ≠ 0 := by est [hv, hy.θ_pos]
  have hs : ∀ᶠ u in 𝓝[≠] t, Real.sin ((θ ∘ p) u) ≠ 0 := by
    by_cases hs : Real.sin ((θ ∘ p) t) = 0
    · apply d.sin.eventually_ne
      est [hn, hs, Real.sin_sq_add_cos_sq ((θ ∘ p) t)]
    · exact (d.sin.continuousAt.eventually_ne hs).filter_mono nhdsWithin_le_nhds
  have he := hd.continuousAt.eventually hy.eventually
  filter_upwards [hs, he.filter_mono nhdsWithin_le_nhds] with u h hg
  exact hg.ordinary.mpr (hg.radius_pos_sin h)

private lemma physical (ht : t ∈ I) (ho : ((p t).decode s m).Ordinary) :
    ∃ v, 0 < ξ * v ∧ HasDerivAt (clock s m ∘ p) v t ∧
      HasDerivAt (fun u => ((p u).decode s m).read none)
        (v • (sys m 3).vec (((p t).decode s m).read none)) t := by
  have hy := (hp.shell ht).good
  have hr := hy.ordinary.mp ho
  obtain ⟨hs, hc⟩ := hy.push (hp.shell ht).constraint hr
  obtain ⟨v, hv, hd⟩ := hp.tangent ht
  refine ⟨v * (p t).rate s m, by est [hv, hy.rate_pos hr], ?_, ?_⟩
  · have h := deriv_post hd hy.diff_clock rfl
    rwa [map_smul, hc] at h
  have h := deriv_post hd (hy.diff_state hr) rfl
  rw [map_smul, hs, smul_smul] at h
  have hb := (s.change .A m).hasFDerivAt.comp_hasDerivAt t h
  rw [map_smul, ← s.vec_change _ hy.mass] at hb
  have hz := (s.change_mem_dom .A hy.mass).mpr (hy.state_mem hr)
  rw [hy.read hr, sys, Split.A.reg_vec hy.mass hz]
  apply hb.congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually (hy.eventually.and (hy.open_radius hr))]
    with _ ⟨h₁, h₂⟩
  exact h₁.read h₂

lemma strict : StrictMonoOn (fun u => ξ * (p u).clock s m) I := by
  refine strict_of_punctured hp.interval (continuousOn_const.mul hp.continuous_clock) ?_
  intro t ht
  filter_upwards [(hp.punctured ht).filter_mono (nhdsGT_le_nhdsNE _)] with u ho
  intro hu
  obtain ⟨v, hv, h, _⟩ := hp.physical hu ho
  exact ((h.const_mul ξ).deriv).symm ▸ hv

/-- Physical passage along a path. This uses regularized state continuity,
contact isolation, a strictly monotone clock and ordinary dynamics; no
symplectic pushforward argument *at* contact is needed. -/
theorem pass {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    Pass m h ((p a).decode s m) ((p b).decode s m)
      ((p b).clock s m - (p a).clock s m) := by
  refine RegSys.pass_of_reparam hp.interval hp.continuous_clock ?_ hp.continuous_decode
    (fun _ ht => (hp.shell ht).physical) ?_ ?_ ha hb
  · exact fun _ hx _ hy he => hp.strict.injOn hx hy (congrArg (ξ * ·) he)
  · intro t ht
    exact (eventually_nhdsWithin_iff.mp (hp.punctured ht)).filter_mono nhdsWithin_le_nhds
  · intro t ht ho
    obtain ⟨v, hv, hc, hd⟩ := hp.physical ht ho
    exact ⟨v, by est [hv], hc.hasDerivWithinAt, hd.hasDerivWithinAt⟩

omit hp in
lemma forward (hp : Path s m h 1 I p) : StrictMonoOn (clock s m ∘ p) I := by
  simpa only [Function.comp_def, one_mul] using hp.strict

omit hp in
lemma backward (hp : Path s m h (-1) I p) : StrictAntiOn (clock s m ∘ p) I := by
  intro a ha b hb hab
  simpa only [Function.comp_def, neg_one_mul, neg_lt_neg_iff] using hp.strict ha hb hab

end Path
end Raw

/-! ### Compact phase and edge convergence -/

/-- For compactness, even independent formal pairs of trig values will do. -/
def phaseBox : Set Pair := Icc (-1) 1 ×ˢ Icc (-1) 1

lemma compact_phaseBox : IsCompact phaseBox :=
  isCompact_Icc.prod isCompact_Icc

lemma phaseBox_trig (θ : ℝ) : trig θ ∈ phaseBox :=
  ⟨⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩, ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩⟩

namespace Raw

def shape (m : M) (y : Raw) : Shape := (m, y.p, y.L, y.z, y.b)

/-- An escape criterion. For fixed limiting shape x and reference point z,
taking Raw readings `p a` in a filter on a, with associated times `T a`. We
require coverage of all late times, and cofinality of apse phases. -/
structure Sweep (s : Split) (x : Shape) (z : RPt 3)
    {α : Type} (l : Filter α) (p : α → Raw) (T : α → ℝ) : Prop where
  shape : Tendsto (fun a => (p a).shape x.m) l (𝓝 x)
  sigma : Tendsto (fun a => (p a).r⁻¹) l (𝓝 0)
  live : ∀ᶠ a in l, Shell s x.m (-x.b) (p a) ∧ Pass x.m (-x.b) z ((p a).decode s x.m) (T a)
  covers {P : α → Prop} : (∀ᶠ a in l, P a) → ∀ᶠ t in atTop, ∃ a, P a ∧ T a = t
  apse (t) : ∃ᶠ a in l, t ≤ T a ∧ Real.cos (p a).θ = 1

namespace Sweep

variable {s : Split} {x : Shape} {z : RPt 3} {α : Type}
  {l : Filter α} {p : α → Raw} {T : α → ℝ}
variable (h : Sweep s x z l p T)

include h

lemma edge {P : Core → Prop} (hP : ∀ v, ∀ᶠ u in 𝓝 (x.edge v), P u) :
    ∀ᶠ a in l, P ((p a).toCore x.m) := by
  have h₁ : ∀ᶠ b in 𝓝 ((0 : ℝ), x), ∀ v ∈ phaseBox, P (b.1, b.2, v) := by
    refine compact_phaseBox.eventually_forall_of_forall_eventually fun v _ => ?_
    exact (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)).continuousAt.eventually
      (hP v)
  exact ((h.sigma.prodMk_nhds h.shape).eventually h₁).mono fun a ha =>
    ha _ (phaseBox_trig (p a).θ)

lemma neBot : (apoFilter s x.m (-x.b) z .future).NeBot := by
  rw [apoFilter_neBot]
  intro t
  obtain ⟨a, ⟨ht, hc⟩, hs, hp⟩ := ((h.apse t).and_eventually h.live).exists
  refine ⟨T a, ht, _, hs.good.apo hs.constraint hc, ?_⟩
  rw [hs.good.ord_state (hs.good.radius_pos_apse hc)]
  exact hp

lemma tail {P : Pt 3 → Prop} (Q : Core → Prop)
    (hedge : ∀ v, ∀ᶠ u in 𝓝 (x.edge v), Q u)
    (he : ∀ y, Shell s x.m (-x.b) y → 0 < (y.binary s x.m).radius →
      Q (y.toCore x.m) → P (y.state s x.m)) :
    ∀ᶠ q in tailFilter s x.m (-x.b) z .future, P q := by
  rw [eventually_tailFilter]
  filter_upwards [h.covers (h.live.and (h.edge hedge))]
  rintro _ ⟨a, ⟨⟨hs, hp⟩, ha⟩, rfl⟩ q hq hpass
  obtain ⟨hr, rfl⟩ := hs.good.eq_of_ord hq (hpass.unique hp hs.good.mass)
  exact he _ hs hr ha

variable {E : Type} [TopologicalSpace E] {f : Pt 3 → E} {q : E}

lemma tail_limit (g : Core → E)
    (hedge : ∀ v, Tendsto g (𝓝 (x.edge v)) (𝓝 q))
    (he : ∀ y, Shell s x.m (-x.b) y → 0 < (y.binary s x.m).radius →
      f (y.state s x.m) = g (y.toCore x.m)) :
    Tendsto f (tailFilter s x.m (-x.b) z .future) (𝓝 q) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun S hS =>
    h.tail (fun u => g u ∈ S) (fun v => hedge v hS) ?_
  exact fun y hs hr hu => (he y hs hr).symm ▸ hu

lemma apo_limit (g : Core → E)
    (hedge : ∀ v, Tendsto g (𝓝 (x.edge v)) (𝓝 q))
    (he : ∀ y, Good s x.m y → Real.cos y.θ = 1 →
      f (y.state s x.m) = g (y.toCore x.m)) :
    Tendsto f (apoFilter s x.m (-x.b) z .future) (𝓝 q) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun S hS => ?_
  rw [apoFilter, eventually_inf_principal]
  refine h.tail (fun u => g u ∈ S) (fun v => hedge v hS) ?_
  intro y hs hr hu ha
  rw [he y hs.good ((hs.good.apo_iff hs.constraint hr).mp ha)]
  exact hu

end Sweep
end Raw

/-! ### Compact observables -/

private def Core.outerRay (s : Split) (u : Core) : Ray 3 :=
  let d := unitDir (u.scaled s)
  (d, spin (wedge u.ν u.lam) d)

private lemma Raw.Good.outerRay {s : Split} {m : M} {y : Raw} (hy : Good s m y) :
    outerRay (y.state s m) = (y.toCore m).outerRay s := by
  change ray (y.outer s m).1 (y.outer s m).2 = _
  have hn := norm_pos_iff.mp (zero_lt_one.trans hy.outer_far)
  unfold Core.outerRay
  rw [← hy.outer_scaled, unitDir_smul hy.σ_pos, ← hy.wedge_outer, ← wedge_ray]
  exact Prod.ext rfl (Escape.spin_ray (isRay_ray hn _)).symm

namespace Core.Valid
variable {s : Split} {u : Core}
variable (hu : Valid s u)
include hu

private lemma cont_outerRay : ContinuousAt (Core.outerRay s) u := by
  have hc := hu.nc_scaled.continuousAt
  have hd : ContinuousAt (fun u => unitDir (u.scaled s)) u :=
    (hc.norm.inv₀ (norm_ne_zero_iff.mpr hu.scaled)).smul hc
  have hw := (wedge.continuous.continuousAt.comp hu.nc_ν.continuousAt).clm_apply
    hu.nc_lam.continuousAt
  exact hd.prodMk ((spin.continuous.continuousAt.comp hw).clm_apply hd)

omit hu in
private lemma edge_outerRay (hσ : u.σ = 0) :
    u.outerRay s = (u.ν, u.lam) := by
  unfold outerRay
  rw [scaled_zero hσ, unitDir_eq_self u.ray.1]
  exact Prod.ext rfl (Escape.spin_ray u.ray)

lemma cont_innerEnergy : ContinuousAt (innerEnergy s) u :=
  (((hu.nc_a.continuousAt.pow 2).neg).div_const 2).sub
    ((nc_σ.continuousAt.pow 3).mul hu.nc_tide.continuousAt)

lemma cont_innerEcc : ContinuousAt (innerEcc s) u :=
  (hu.nc_k.continuousAt.inv₀ hu.k_pos.ne').smul
    (((hu.cont_innerEnergy.add ((hu.nc_a.continuousAt.pow 2).div_const 2)).smul
      hu.nc_q.continuousAt).sub
      ((hu.nc_a.continuousAt.mul hu.nc_delta.continuousAt).smul hu.nc_g.continuousAt))

end Core.Valid

/-! ### Escape from a sweep -/

lemma Shape.Limit.valid {s : Split} {x : Shape} (hx : x.Limit s) (v : Pair) :
    (x.edge v).Valid s := (hx.toValid.nice s v).toValid

namespace Raw.Sweep

variable {s : Split} {x : Shape} {z : RPt 3} {α : Type}
  {l : Filter α} {p : α → Raw} {T : α → ℝ}

variable (h : Sweep s x z l p T) (hx : x.Limit s)
include h hx

private lemma outer_radius :
    Tendsto (fun q => ‖q.1.1‖) (tailFilter s x.m (-x.b) z .future) atTop := by
  refine tendsto_atTop.2 fun r =>
    h.tail (fun u => u.σ * r < ‖u.scaled s‖) ?_ ?_
  · intro v
    have hc := (hx.valid v).nc_scaled.continuousAt.norm
    apply (Core.nc_σ.continuousAt.mul continuousAt_const).eventually_lt hc
    change 0 * r < _
    rw [zero_mul]
    exact norm_pos_iff.mpr (hx.valid v).scaled
  · intro y hs _ hy
    rw [← hs.good.outer_scaled, norm_smul,
      Real.norm_of_nonneg hs.good.σ_pos.le, mul_lt_mul_iff_right₀ hs.good.σ_pos] at hy
    exact hy.le

private lemma apo_radius :
    Tendsto (fun q => ‖q.1.2‖) (apoFilter s x.m (-x.b) z .future)
      (𝓝 (Kepler.apo (s.k x.m) x.e x.l)) := by
  refine h.apo_limit (fun u => (u.L + u.delta) / u.a s) ?_ ?_
  · intro v
    rw [hx.apo v]
    have hu := hx.valid v
    exact (Core.nc_L.continuousAt.add hu.nc_delta.continuousAt).tendsto.div
      hu.nc_a.continuousAt.tendsto hu.a_pos.ne'
  · intro y hy hc
    rw [hy.apse_state hc]
    have hr := hy.radius_pos_apse hc
    change ‖(y.binary s x.m).radius • (rays y.z).2.1‖ = _
    have hn : ‖(rays y.z).2.1‖ = 1 := (rays_valid y.z).2.1
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hr.le, hy.apse_radius hc]
    rfl

omit h hx in
private lemma tendsto_of_cont {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} {a : A} {b : B} (hc : ContinuousAt f a) (he : f a = b) :
    Tendsto f (𝓝 a) (𝓝 b) := he ▸ hc

/-- Escape with the physical end data read from a sweep having a valid
limiting shape and nonnegative speed parameter. -/
theorem escape (hw : 0 ≤ x.w) :
    Escape s x.m (-x.b) z .future x.w (rays x.z) where
  mass := hx.mass
  nonneg := hw
  bound := hx.bound
  rays := rays_valid x.z
  noncirc := hx.noncirc
  outer_radius := h.outer_radius hx
  outer_vel := by
    refine h.tail_limit (fun u => (u.corr s).2) ?_ ?_
    · intro v
      refine tendsto_of_cont (hx.valid v).nc_corr.oscSnd.continuousAt ?_
      rw [Core.corr_zero rfl, Core.vel_zero rfl]
      rfl
    · exact fun _ _ _ => zero_add _
  outer_ray := h.tail_limit (Core.outerRay s)
    (fun v => tendsto_of_cont (hx.valid v).cont_outerRay (Core.Valid.edge_outerRay rfl))
    (fun _ hs _ => hs.good.outerRay)
  energy := h.tail_limit (Core.innerEnergy s)
    (fun v => tendsto_of_cont (hx.valid v).cont_innerEnergy (hx.innerEnergy v))
    (fun _ hs hr => hs.good.binary_energy hs.constraint hr)
  ecc := h.tail_limit (Core.innerEcc s)
    (fun v => tendsto_of_cont (hx.valid v).cont_innerEcc (hx.innerEcc v))
    (fun _ hs hr => hs.good.binary_ecc hs.constraint hr)
  apo := h.neBot
  apo_ray := h.apo_limit (fun u => (rays u.z).2)
    (fun v => (hx.valid v).nc_rays.oscSnd.continuousAt)
    (fun _ hy hc => congrArg Prod.snd (hy.apse_rays hc))
  apo_radius := h.apo_radius hx

end Raw.Sweep

/-! ### Escape from one path -/

private lemma covers_right {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioc a b)) (hf : Tendsto f (𝓝[>] a) atTop)
    {P : ℝ → Prop} (hP : ∀ᶠ u in 𝓝[>] a, P u) :
    ∀ᶠ t in atTop, ∃ u, P u ∧ f u = t := by
  obtain ⟨c, hac, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hP.and (Ioc_mem_nhdsGT hab))
  filter_upwards [eventually_ge_atTop (f c)] with t ht
  obtain ⟨d, hd, hf⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hac)).and
    (hf.eventually (eventually_ge_atTop t))).exists
  have hs : Icc d c ⊆ Ioc a c := Icc_subset_Ioc_left hd.1
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' hd.2
    (hc.mono (fun _ hu => (h (hs hu)).2)) (show t ∈ Icc _ _ from ⟨ht, hf⟩)
  exact ⟨u, (h (hs hu)).1, he⟩

private lemma apse_frequent : ∃ᶠ θ in atTop, Real.cos θ = 1 := by
  rw [frequently_atTop]
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt (t / (2 * π))
  exact ⟨_, ((div_lt_iff₀ (by positivity : 0 < 2 * π)).mp hn).le,
    Real.cos_nat_mul_two_pi _⟩

namespace Raw

theorem Path.escape {s : Split} {x : Shape} {a b ξ : ℝ} {p : ℝ → Raw}
    (hp : Path s x.m (-x.b) ξ (Ioc a b) p) (hab : a < b)
    (hx : x.Limit s) (hw : 0 ≤ x.w)
    (ht : Tendsto (clock s x.m ∘ p) (𝓝[>] a) atTop)
    (hθ : Tendsto (θ ∘ p) (𝓝[>] a) atTop)
    (hs : Tendsto (fun u => (p u).shape x.m) (𝓝[>] a) (𝓝 x))
    (hσ : Tendsto (fun u => (p u).r⁻¹) (𝓝[>] a) (𝓝 0)) :
    Escape s x.m (-x.b) ((p b).decode s x.m) .future x.w (rays x.z) := by
  let T := fun u => (p u).clock s x.m - (p b).clock s x.m
  have hT : Tendsto T (𝓝[>] a) atTop := tendsto_atTop_add_const_right _ _ ht
  apply Sweep.escape (l := 𝓝[>] a) (p := p) (T := T) _ hx hw
  refine ⟨hs, hσ, ?_, ?_, ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT hab] with u hu
    exact ⟨hp.shell hu, hp.pass (right_mem_Ioc.mpr hab) hu⟩
  · exact fun he => covers_right hab (hp.continuous_clock.sub continuousOn_const) hT he
  · intro t he
    obtain ⟨_, hc, u, ⟨hu, ht⟩, rfl⟩ := (apse_frequent.and_eventually
      (covers_right hab hp.continuous_θ hθ (he.and (hT.eventually (eventually_ge_atTop t))))).exists
    exact hu ⟨ht, hc⟩

/-! ### A chain of paths -/

/-- Paths with consecutive endpoints, starting at apse phases. -/
structure Chain (s : Split) (x : Shape) (d : ℝ) (p : ℕ → ℝ → Raw) : Prop where
  edge : x.Limit s
  nonneg : 0 ≤ x.w
  pos : 0 < d
  path (n) : Path s x.m (-x.b) 1 (Icc 0 d) (p n)
  next (n) : p n d = p (n + 1) 0
  apse (n) : Real.cos (p n 0).θ = 1
  shape : Tendsto (fun a : ℕ × ℝ => (p a.1 a.2).shape x.m)
    (atTop ×ˢ 𝓟 (Icc 0 d)) (𝓝 x)
  sigma : Tendsto (fun a : ℕ × ℝ => (p a.1 a.2).r⁻¹)
    (atTop ×ˢ 𝓟 (Icc 0 d)) (𝓝 0)
  late : Tendsto (fun n => (p n 0).clock s x.m) atTop atTop

namespace Chain

variable {s : Split} {x : Shape} {d : ℝ} {p : ℕ → ℝ → Raw}
variable (h : Chain s x d p)

/-- Time elapsed since the first endpoint. -/
def time (_ : Chain s x d p) (n : ℕ) (u : ℝ) :=
  (p n u).clock s x.m - (p 0 0).clock s x.m

include h

lemma late_time : Tendsto (fun n => h.time n 0) atTop atTop :=
  tendsto_atTop_add_const_right _ _ h.late

lemma left : 0 ∈ Icc 0 d := ⟨le_rfl, h.pos.le⟩
lemma right : d ∈ Icc 0 d := ⟨h.pos.le, le_rfl⟩

lemma shell (n) : Shell s x.m (-x.b) (p n 0) := (h.path n).shell h.left

lemma time_zero : h.time 0 0 = 0 := sub_self _

lemma time_strict : StrictMono (fun n => h.time n 0) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [time, time, ← h.next]
  exact sub_lt_sub_right ((h.path n).forward h.left h.right h.pos) _

lemma time_nonneg (n) : 0 ≤ h.time n 0 := by
  nth_rw 1 [← h.time_zero]
  exact h.time_strict.monotone (Nat.zero_le n)

lemma time_pos {n : ℕ} (hn : 0 < n) : 0 < h.time n 0 := by
  nth_rw 1 [← h.time_zero]
  exact h.time_strict hn

private lemma extend {n} {u}
    (hp : Pass x.m (-x.b) ((p 0 0).decode s x.m) ((p n 0).decode s x.m) (h.time n 0))
    (hu : u ∈ Icc 0 d) :
    Pass x.m (-x.b) ((p 0 0).decode s x.m) ((p n u).decode s x.m) (h.time n u) := by
  have Hp := hp.trans ((h.path n).pass h.left hu) h.edge.mass
  rw [time, add_comm, sub_add_sub_cancel] at Hp
  exact Hp

lemma pass (n) :
    Pass x.m (-x.b) ((p 0 0).decode s x.m) ((p n 0).decode s x.m) (h.time n 0) := by
  induction n with
  | zero => rw [h.time_zero]; exact .refl (h.shell 0).physical
  | succ n ih => rw [time, ← h.next]; exact h.extend ih h.right

private lemma hit {N : ℕ} {t : ℝ} (ht : h.time N 0 ≤ t) :
    ∃ n ≥ N, ∃ u ∈ Icc 0 d, h.time n u = t := by
  by_contra hn
  have claim (n) (hN : N ≤ n) : h.time n 0 ≤ t := by
    induction n, hN using Nat.le_induction with
    | base => exact ht
    | succ n hN ih =>
      rw [time, ← h.next]
      by_contra! he
      have hc : ContinuousOn (h.time n) (Icc 0 d) :=
        (h.path n).continuous_clock.sub continuousOn_const
      exact hn ⟨n, hN, intermediate_value_Icc h.pos.le hc (show t ∈ Icc _ _ from ⟨ih, he.le⟩)⟩
  obtain ⟨n, hN, hn⟩ := ((eventually_ge_atTop N).and (h.late_time.eventually
    (eventually_gt_atTop t))).exists
  exact hn.not_ge (claim n hN)

lemma remote {t} {y} (ht : 0 ≤ t)
    (hp : Pass x.m (-x.b) ((p 0 0).decode s x.m) y t) : Remote s x.m y := by
  obtain ⟨n, -, u, hu, rfl⟩ := h.hit (h.time_zero.trans_le ht)
  rw [hp.unique (h.extend (h.pass n) hu) h.edge.mass]
  exact ((h.path n).shell hu).good.remote

lemma sweep :
    Sweep s x ((p 0 0).decode s x.m)
      (atTop ×ˢ 𝓟 (Icc 0 d)) (Function.uncurry p) (Function.uncurry h.time) where
  shape := h.shape
  sigma := h.sigma
  live := eventually_prod_principal_iff.mpr <| Eventually.of_forall fun n _ hu =>
    ⟨(h.path n).shell hu, h.extend (h.pass n) hu⟩
  covers hp := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_prod_principal_iff.mp hp)
    filter_upwards [eventually_ge_atTop (h.time N 0)] with t ht
    obtain ⟨n, hn, u, hu, he⟩ := h.hit ht
    exact ⟨(n, u), hN n hn u hu, he⟩
  apse t := by
    intro he
    obtain ⟨n, hn, ht⟩ := ((eventually_prod_principal_iff.mp he).and
      (h.late_time.eventually (eventually_ge_atTop t))).exists
    exact hn 0 h.left ⟨ht, h.apse n⟩

lemma escape :
    Escape s x.m (-x.b) ((p 0 0).decode s x.m) .future x.w (rays x.z) :=
  h.sweep.escape h.edge h.nonneg

lemma angular (n) : J ((p n 0).state s x.m) = mom x.z := by
  have hs := h.shell n
  rw [hs.good.angular_state, ← hs.good.angular hs.constraint, (h.pass n).angular h.edge.mass]
  exact h.escape.regJ_data.trans (totalJ_rays _)

end Chain
end Raw
end OAI.MathematicalPhysics.NewtonianGravity.Two.Osc
