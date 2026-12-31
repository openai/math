module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.StabPlayTailTangent
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Press
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.StabLaserFastJet
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

/-!
# First variation rules for exterior residuals

Work at a physical point, away from any question of the moving chart.
First variation here includes joint differentiability and the variation
everywhere in a germ, so we may commute with differential operators. All
paths are tested at parameter zero.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Stab.Laser.Next

section
variable {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Varies (x : X) (f : ℝ → X → E) (v : X → E) : Prop where
  cd : ContDiffAt ℝ ∞ (Function.uncurry f) (0, x)
  line : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => f s y) (v y) 0

namespace Varies

variable {x : X} {f : ℝ → X → E} {v : X → E}

lemma here (h : Varies x f v) : HasDerivAt (fun s => f s x) (v x) 0 :=
  h.line.self_of_nhds

lemma center (h : Varies x f v) : ContDiffAt ℝ ∞ (f 0) x :=
  h.cd.comp x (f := fun y => (0, y)) (contDiffAt_const.prodMk contDiffAt_id)

omit [NormedSpace ℝ X] in
private lemma lift : Tendsto (fun y => ((0:ℝ), y)) (𝓝 x) (𝓝 (0, x)) :=
  tendsto_const_nhds.prodMk_nhds tendsto_id

lemma cdThree (h : Varies x f v) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 (Function.uncurry f) (0,y) :=
  lift.eventually ((h.cd.of_le (by decide)).eventually (by decide))

lemma jet {op : (X → E) → X → F} (h : Varies x f v) (hJ : ReadsJet op) :
    Varies x (fun s => op (f s)) (op v) where
  cd := hJ.family.cd (h.cd.of_le (by decide))
  line := by
    filter_upwards [h.cdThree, eventually_eventually_nhds.2 h.line] with _ hf hv
    exact hJ.variation hf hv

lemma germ {g : X → E} (h : Varies x f v) (e : g =ᶠ[𝓝 x] v) :
    Varies x f g :=
  ⟨h.cd, e.mp (h.line.mono fun _ hy er => er.symm ▸ hy)⟩

lemma prodMk {g : ℝ → X → F} {w : X → F} (h : Varies x f v) (k : Varies x g w) :
    Varies x (fun s y => (f s y, g s y)) (fun y => (v y, w y)) :=
  ⟨h.cd.prodMk k.cd, (h.line.and k.line).mono fun _ H => H.1.prodMk H.2⟩

lemma add {g : ℝ → X → E} {w : X → E} (h : Varies x f v) (k : Varies x g w) :
    Varies x (fun s y => f s y + g s y) (v + w) :=
  ⟨h.cd.add k.cd, (h.line.and k.line).mono fun _ H => H.1.add H.2⟩

lemma sub {g : ℝ → X → E} {w : X → E} (h : Varies x f v) (k : Varies x g w) :
    Varies x (fun s y => f s y - g s y) (v - w) :=
  ⟨h.cd.sub k.cd, (h.line.and k.line).mono fun _ H => H.1.sub H.2⟩

lemma smul (h : Varies x f v) (a : ℝ) :
    Varies x (fun s y => a • f s y) (a • v) :=
  ⟨contDiffAt_const.smul h.cd, h.line.mono fun _ H => H.const_smul a⟩

lemma still {g : X → E} (hg : ContDiffAt ℝ ∞ g x) :
    Varies x (fun _ => g) 0 :=
  ⟨hg.comp (0,x) (f := Prod.snd) contDiffAt_snd, .of_forall fun _ => hasDerivAt_const ..⟩

lemma origin (hv : ContDiffAt ℝ ∞ v x) :
    Varies x (fun s => s • v) v :=
  ⟨contDiffAt_fst.smul (still hv).cd, .of_forall fun y => by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const (v y)⟩

lemma affine {g : X → E} (hg : ContDiffAt ℝ ∞ g x) (hv : ContDiffAt ℝ ∞ v x) :
    Varies x (fun s => g + s • v) v := by
  simpa only [zero_add] using! (still hg).add (origin hv)

open SmoothBranching.Wedge

private lemma step {y : ℝ → X} {dy : X}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (0, y 0))
    {b : E} (hv : HasDerivAt (fun s => f s (y 0)) b 0)
    (hy : HasDerivAt y dy 0) :
    HasDerivAt (fun s => f s (y s)) (b + fderiv ℝ (f 0) (y 0) dy) 0 := by
  have H := delta_apply hf hy.differentiableAt
  have e : delta f (y 0) = b := hv.deriv
  rwa [e, hy.deriv] at H

lemma walk {y : ℝ → X} {dy : X} (h : Varies (y 0) f v) (hy : HasDerivAt y dy 0) :
    HasDerivAt (fun s => f s (y s)) (v (y 0) + fderiv ℝ (f 0) (y 0) dy) 0 :=
  step (h.cd.differentiableAt (by decide)) h.here hy

lemma walk_sub {y : ℝ → X} {dy : X} {q : X → E}
    (h : Varies (y 0) f v) (hy : HasDerivAt y dy 0) (hq : ContDiffAt ℝ ∞ q (y 0)) :
    HasDerivAt (fun s => f s (y s) - s • q (y s))
      ((v - q) (y 0) + fderiv ℝ (f 0) (y 0) dy) 0 := by
  simpa using (h.sub (origin hq)).walk hy

lemma comp {g : ℝ → E → F} {w : E → F} (h : Varies x f v) (k : Varies (f 0 x) g w) :
    Varies x (fun s y => g s (f s y))
      (fun y => w (f 0 y) + fderiv ℝ (g 0) (f 0 y) (v y)) where
  cd := k.cd.comp (0, x) (f := fun z => (z.1, f z.1 z.2))
    (contDiffAt_fst.prodMk h.cd)
  line := by
    have hn := h.center.continuousAt.tendsto
    filter_upwards [hn.eventually k.cdThree, hn.eventually k.line, h.line] with y cd hg hf
    exact step (y := fun s => f s y) (cd.differentiableAt (by decide)) hg hf

lemma map {g : E → F} (h : Varies x f v) (hg : ContDiffAt ℝ ∞ g (f 0 x)) :
    Varies x (fun s y => g (f s y)) (fun y => fderiv ℝ g (f 0 y) (v y)) := by
  simpa only [Pi.zero_apply, zero_add] using h.comp (still hg)

lemma pre {u : F → X} {y : F} (h : Varies (u y) f v) (hu : ContDiffAt ℝ ∞ u y) :
    Varies y (fun s z => f s (u z)) (fun z => v (u z)) := by
  simpa using (still hu).comp h

end Varies
end

lemma Varies.ress {x : Sp} {m : ℝ → EnvFn} {dm : EnvFn} {u : ℝ → TenField} {du : TenField}
    (h : Varies x m dm) (k : Varies x u du) (hg : Reduced.Good (u 0 x)) :
    Varies x (fun s => ress (m s) (u s)) (dRess (m 0) dm (u 0) du) := by
  have H := h.prodMk (k.jet reads_j2)
  exact H.map (g := Reduced.form.resid) (Reduced.form_resid_cd contDiffAt_id hg)

/-- Joint smoothness and variation at one physical point and one angle. -/
structure Performs (y : Pad) (m : ℝ → EnvFn) (dm : EnvFn)
    (r : ℝ → Rep) (dr : Rep) : Prop where
  settings : Varies y.1 m dm
  field : Varies y.1 (fun s => (r s).g) dr.g
  amp : Varies y (fun s => (r s).amp) dr.amp
  phase : Varies y.1 (fun s => (r s).φ) dr.φ

namespace Performs

variable {y : Pad} {m : ℝ → EnvFn} {dm : EnvFn} {r : ℝ → Rep} {dr : Rep}

lemma args (h : Performs y m dm r dr) (p : ℝ) :
    Varies y (fun s => delArgs p (m s) (r s)) (delArgs 0 dm dr) := by
  have hp : Varies y.1 (fun _ _ => p) 0 := .still contDiffAt_const
  have hu := hp.prodMk (h.settings.prodMk (h.field.jet reads_j2))
  have hk := h.phase.jet reads_jCov
  have hv := h.amp.jet reads_jFast
  exact (hu.pre (y := y) (u := Prod.fst) contDiffAt_fst).prodMk
    ((hk.pre (y := y) (u := Prod.fst) contDiffAt_fst).prodMk hv)

lemma del (h : Performs y m dm r dr) (p : ℝ)
    (h0 : Reduced.Good ((r 0).g y.1))
    (h1 : Reduced.Good ((r 0).g y.1 + p • (r 0).amp y)) :
    Varies y (fun s => del p (m s) (r s)) (dDel p (m 0) dm (r 0) dr) := by
  refine (h.args p).map (g := Reduced.qform.Del) ?_
  exact Reduced.qform.cd_Del _ _ _ _ (Reduced.qform_smooth h0) (Reduced.qform_smooth h1)

lemma phaseArgs (h : Performs y m dm r dr) :
    Varies y.1 (fun s => eikArgs (r s)) (eikArgs dr) := by
  have hJ : ReadsJet (grad (n := 4) (E := ℝ)) :=
    ReadsJet.pi fun i => ReadsJet.first (Pi.single i 1)
  exact h.field.prodMk (h.phase.jet hJ)

lemma eik (h : Performs y m dm r dr) (h0 : Reduced.Good ((r 0).g y.1)) :
    Varies y.1 (fun s => eik (r s)) (dEik (r 0) dr) :=
  h.phaseArgs.map (g := GlobalK.eik) (GlobalK.eik_cd h0)

lemma eval {x : Sp} {K : ℝ}
    (h : Performs (WJ.angle (r 0).φ K⁻¹ x) m dm r dr) (hK : K ≠ 0) :
    Varies x (fun s => (r s).eval K) (dEval K (r 0) dr) := by
  let p := K⁻¹
  have hangle : Varies x (fun s => WJ.angle (r s).φ p) (fun z => (0, p⁻¹ * dr.φ z)) :=
    (Varies.still contDiffAt_id).prodMk (h.phase.smul p⁻¹)
  refine (h.field.add ((hangle.comp h.amp).smul p)).germ (.of_forall fun z => ?_)
  let y := WJ.angle (r 0).φ p z
  let f := fderiv ℝ (r 0).amp y
  change dr.g z + (p • dr.amp y + dr.φ z • f (0, 1)) =
    dr.g z + p • (dr.amp y + f (0, p⁻¹ * dr.φ z))
  rw [smul_add, ← map_smul, ← map_smul]
  have e : p • ((0, p⁻¹ * dr.φ z) : Pad) = dr.φ z • (0, 1) := by
    rw [Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero, smul_eq_mul, smul_eq_mul,
      mul_inv_cancel_left₀ (inv_ne_zero hK), mul_one]
  rw [e]

end Performs

/-! ## The zero variation -/

variable {θ : Turf}

def muteParade : Parade θ := ⟨⟨0, ⟨0, 0⟩⟩, ⟨0, 0, 0⟩⟩

lemma follow_mute {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : Lilt θ) (f : Sp → E) : l.follow muteParade.l f 0 = 0 := by
  funext x
  change 0 + (fderiv ℝ f _ : Sp →L[ℝ] E) 0 = 0
  simp

lemma followA_mute {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : Lilt θ) (f : Pad → E) : l.followA muteParade.l f 0 = 0 := by
  funext x
  change 0 + (fderiv ℝ f _ : Pad →L[ℝ] E) 0 = 0
  simp

lemma mute_rep : (muteParade (θ := θ)).toScroll.rep = 0 := rfl

lemma dink_mute (r : Scroll θ) (p : ℝ) (m : EnvFn) :
    r.dink muteParade.toScroll p m 0 0 = 0 := by
  have b : dDel p m 0 r.rep 0 = 0 := by
    funext y
    rw [dDel, show delArgs 0 0 0 y = 0 by
      simp [delArgs]
      exact ⟨reads_j2.zero _, reads_jCov.zero _, reads_jFast.zero _⟩]
    exact ContinuousLinearMap.map_zero _
  have c : dEik r.rep 0 = 0 := by
    funext x
    rw [dEik, show eikArgs 0 x = 0 by
      simp [eikArgs]
      exact congrArg Prod.fst (reads_jCov.zero x)]
    simp
  rw [Scroll.dink, mute_rep, b, c, show (0 : TenField) ∘ Prod.fst = (0 : Carrier) from rfl,
    sub_zero, follow_mute, followA_mute]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
