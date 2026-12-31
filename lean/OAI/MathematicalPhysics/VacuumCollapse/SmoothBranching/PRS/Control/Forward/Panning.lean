module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Obi
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo

/-!
# Two-scale jets in moving charts

For the interaction calculation (III.G). Similar to the panning
technology in `Focus.Stage`, here keeping track of both scales of
differentiation (K and inverse-radius), in curved charts, on a function
of spacetime and *angle shift*.

`Obi` sets the local chart and reference phase; `Pan` estimates on jets
after demodulation (`scene`). The key lemmas are:

* `Pan.d_theta`, `Pan.gradient`, `Pan.jet_cost`: angle, spacetime
  gradient and spacetime two-jet, at scale K
* `Pan.geometric`: jet almost exactly the 'plane wave' jet.

This lets us use parity under the half turn at every stage of
differentiation (and without losses tied to any harmonic decompositions).

* `Obi.Flash.cancel` is a key cancellation argument applied to such
  angle-dependent jets;
* `Still` and its lemmas are used in Taylor expansion of
  coefficients, at points in level-one halos.
* `Obi.Flash` tracks leading (odd) oscillations and remainder
  weights through nonlinear evaluation and taking jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Grow
open Ultra Stab.Laser Stab.Laser.Focus WJ _root_.Filter
open scoped Real Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {W : Scale} {A B : Hy ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Room := X × ℝ
def freeze (f : Room → E) (θ : ℝ) : X → E := fun x => f (x,θ)
def spin (f : Room → E) : Room → E :=
  fun p => deriv (fun θ => f (p.1,θ)) p.2

def readJet (K : ℝ) (f : Room → E) : Room → Jet2 E :=
  fun p => scaleJ K⁻¹ (j2 (freeze f p.2) p.1)
/-! ## Panning -/

structure Obi (W : Scale) where
  x : Hy X
  r : Hy ℝ
  σ : Hy (X → X)
  β : Hy (X → X)
  φ : Hy (X → ℝ)
  ok : Stand W x r σ φ β

def Mount.obi {x : Hy X} {r : Hy ℝ} {σ : Hy (X → X)} {φ : Hy (X → ℝ)}
    (h : Mount W x r σ φ) : Obi W :=
  ⟨x,r,σ,h.choose,φ,h.choose_spec⟩

namespace Obi

variable (o : Obi W)

abbrev Mag (B : Hy ℝ) (f : Hy (X → E)) :=
  SmoothJetAt W.sub B (fun y => f (o.σ y)) 0

def scene : Hy (ℝ → Room → Room) :=
  fun θ y => (o.σ y.1, θ + y.2 - W.K * (o.φ (o.σ y.1) - o.φ o.x))

private def back : Hy (ℝ → Room → Room) :=
  fun θ y => (o.β y.1, y.2 - θ + W.K * (o.φ y.1 - o.φ o.x))

abbrev Pan (θ B : Hy ℝ) (f : Hy (Room → E)) :=
  SmoothJetAt W.sub B (fun y => f (o.scene θ y)) 0

lemma smooth : Ev (ContDiffAt ℝ ∞ o.σ 0) :=
  o.ok.offset.sm.mono fun h => by simpa only [sub_add_cancel] using h.add (contDiffAt_const (c := o.x))

lemma tendsto : Ev (Tendsto o.σ (𝓝 0) (𝓝 o.x)) := by
  filter_upwards [o.ok.center, o.smooth] with i e h
  rw [← e]
  exact h.continuousAt

variable (θ : Hy ℝ)

lemma scene_zero : Ev (o.scene θ 0 = (o.x,θ)) :=
  o.ok.center.mono fun e => by simp [scene, e]

lemma scene_tendsto : Ev (Tendsto (o.scene θ) (𝓝 0) (𝓝 (o.x,θ))) := by
  filter_upwards [o.scene_zero θ, o.ok.center, o.smooth, o.ok.phase] with i e c h d
  rw [← e]
  rw [← c] at d
  have s := h.continuousAt.comp (f := Prod.fst) (continuous_fst.continuousAt (x := (0 : Room)))
  have p := d.continuousAt.comp (f := o.σ ∘ Prod.fst) (x := (0:Room)) s
  exact s.prodMk_nhds ((tendsto_const_nhds.add (continuous_snd.tendsto _)).sub
    (tendsto_const_nhds.mul (p.sub continuousAt_const)))

private lemma back_left : Ev (o.back θ ∘ (o.scene θ) =ᶠ[𝓝 0] id) := by
  filter_upwards [o.ok.left] with i e
  refine ((continuous_fst.tendsto (0 : Room)).eventually e).mono fun y h => Prod.ext h ?_
  dsimp only [back,scene,id,Function.comp]
  abel

private lemma back_right : Ev (o.scene θ ∘ o.back θ =ᶠ[𝓝 (o.x,θ)] id) := by
  filter_upwards [o.ok.right] with i e
  refine ((continuous_fst.tendsto (o.x,θ)).eventually e).mono fun y h => Prod.ext h ?_
  dsimp only [back, scene, id, Function.comp] at *
  rw [h]
  abel

variable {o θ} {f : Hy (Room → E)}

lemma Pan.value (h : o.Pan θ A f) : ‖f (o.x,θ)‖ ≲[W.sub] A := by
  have e : Ev (f (o.x,θ) = f (o.scene θ 0)) := (o.scene_zero θ).mono fun e => by rw [e]
  vgrow [e,h.val]

lemma Pan.joint {g : Hy (Room → E)} (h : o.Pan θ A f)
    (he : Ev (g =ᶠ[𝓝 (o.x,θ)] f)) : o.Pan θ A g := by
  refine h.congr ?_
  filter_upwards [he,o.scene_tendsto θ] with i e t
  exact t.eventually e

lemma Pan.cd (h : o.Pan θ A f) : Ev (ContDiffAt ℝ ∞ f (o.x,θ)) := by
  filter_upwards [h.sm,o.scene_zero θ,o.back_left θ,o.back_right θ,o.ok.smooth,o.ok.phase]
    with i h c l r b p
  have z : o.back θ (o.x,θ) = 0 := by rw [← c]; exact l.self_of_nhds
  have hb : ContDiffAt ℝ ∞ (o.back θ) (o.x,θ) :=
    (b.comp (o.x,θ) (f := Prod.fst) contDiffAt_fst).prodMk ((contDiffAt_snd.sub contDiffAt_const).add
      (contDiffAt_const.mul ((p.comp (o.x,θ) (f := Prod.fst) contDiffAt_fst).sub contDiffAt_const)))
  rw [← z] at h
  exact (h.comp _ hb).congr_of_eventuallyEq (r.symm.fun_comp _)

lemma Pan.shift (δ : Hy ℝ) (h : o.Pan (θ+δ) A f) :
    o.Pan θ A (fun p => f (p.1,p.2+δ)) :=
  h.congr (.of_forall (.of_forall fun _ => by
    dsimp only [scene]
    refine congrArg f (Prod.ext rfl ?_)
    dsimp
    abel))

/-! ### Differentiating the scene -/

private lemma diff_near {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {z : G} {g : G → E} (hg : ContDiffAt ℝ ∞ g z) :
    ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ g t := by
  filter_upwards [(hg.of_le (m := 1) (by decide)).eventually (by decide)] with t h
  exact h.differentiableAt one_ne_zero

private lemma back_pd [UIdx] {x : X} (b : DifferentiableAt ℝ o.β x)
    (p : DifferentiableAt ℝ o.φ x) (t : ℝ) :
    DifferentiableAt ℝ (freeze (o.back θ) t) x ∧
    ∀ j, pd j (freeze (o.back θ) t) x = (grad o.β x j, W.K * grad o.φ x j) := by
  have c := differentiableAt_const (o.φ o.x) (x := x) (𝕜 := ℝ)
  have k := differentiableAt_const W.K (x := x) (𝕜 := ℝ)
  have s := differentiableAt_const (t-θ) (x := x) (𝕜 := ℝ)
  have d := k.fun_mul (p.fun_sub c)
  refine ⟨b.prodMk (s.fun_add d), fun j => ?_⟩
  unfold freeze back
  rw [pd_prodMk b (s.fun_add d), pd_fun_add s d, pd_const, zero_add, pd_fun_mul k (p.fun_sub c),
    pd_const, zero_mul, zero_add, pd_fun_sub p c, pd_const, sub_zero]
  rfl

private lemma Pan.rule (h : o.Pan θ A f) :
    Ev (∀ᶠ y in 𝓝 (0 : Room),
      let z := o.scene θ y
      let d := fderiv ℝ (fun y => f (o.scene θ y)) y
      spin f z = d (0,1) ∧
      ∀ j, pd j (freeze f z.2) z.1 = d (grad o.β z.1 j, W.K * grad o.φ z.1 j)) := by
  filter_upwards [o.scene_tendsto θ,o.back_left θ,o.back_right θ,
    o.ok.smooth,o.ok.phase,h.sm] with i t l r b p h
  have eq : f =ᶠ[𝓝 (o.x,θ)] (fun y => f (o.scene θ y)) ∘ o.back θ :=
    r.symm.fun_comp f
  filter_upwards [((continuous_fst.tendsto _).comp t).eventually (diff_near b),
    ((continuous_fst.tendsto _).comp t).eventually (diff_near p),
    l, t.eventually eq.eventuallyEq_nhds, diff_near h] with y b p l eq d
  intro z
  change o.back θ z = y at l
  constructor
  · have hb : HasDerivAt (fun u => o.back θ (z.1,u)) (0,1) z.2 := by
      unfold back
      exact (hasDerivAt_const z.2 (o.β z.1)).prodMk
        (((hasDerivAt_id z.2).sub_const θ).add_const (W.K * (o.φ z.1 - o.φ o.x)))
    have h := eq.comp_tendsto (tendsto_const_nhds (x := z.1) |>.prodMk_nhds
      (continuous_id.tendsto z.2))
    have hd : HasFDerivAt (fun y => f (o.scene θ y))
        (fderiv ℝ (fun y => f (o.scene θ y)) y) (o.back θ z) := by
      rw [l]
      exact d.hasFDerivAt
    exact h.deriv_eq.trans
      (hd.comp_hasDerivAt z.2 (f := fun u => o.back θ (z.1,u)) hb).deriv
  · intro j
    have h := eq.comp_tendsto ((continuous_id.tendsto z.1).prodMk_nhds
      (tendsto_const_nhds (x := z.2)))
    refine (h.pd j).self_of_nhds.trans ?_
    obtain ⟨hb, pd⟩ := back_pd (x := z.1) (θ := θ) b p z.2
    have e : freeze (o.back θ) z.2 z.1 = y := l
    have hd : DifferentiableAt ℝ (fun y => f (o.scene θ y)) (freeze (o.back θ) z.2 z.1) := by
      rw [e]; exact d
    exact (pd_comp hd hb).trans (by rw [pd, e])

lemma Pan.d_theta (h : o.Pan θ A f) : o.Pan θ A (spin f) := by
  refine ((h.fderiv.clm_apply
    (show SmoothJetAt W.sub 1 (fun _ : Room => ((0,1):Room)) 0 by fjgrow [])).mono
      (by ugrow [])).congr ?_
  exact h.rule.mono fun e => e.mono fun _ h => h.1

variable {g : Hy (X → E)}

lemma Mag.still (h : o.Mag A g) (θ : Hy ℝ) : o.Pan θ A (fun p => g p.1) :=
  ((sj_id_zero Room).mono_budget (Budget.base_le _)).fst.comp_left h

lemma Pan.gradient (h : o.Pan θ A f) {k : Hy ℝ} (hk : W.K ≲[W.sub] k)
    (hr : o.r⁻¹ ≲[W.sub] k) :
    o.Pan θ (A*k) (fun z => grad (freeze f z.2) z.1) := by
  refine .pi fun j => ?_
  have hp : o.Mag 1 (grad o.φ) := o.ok.slope
  have hb : o.Mag o.r⁻¹ (grad o.β) := o.ok.inv
  refine (h.fderiv.clm_apply
    (show o.Pan θ k (fun z => (grad o.β z.1 j, W.K * grad o.φ z.1 j)) by
      fjgrow [hb.still θ,hp.still θ,hk,hr])).congr ?_
  exact h.rule.mono fun e => e.mono fun _ h => h.2 j

lemma Pan.pd_diff (h : o.Pan θ A f) (j : Fin 4) :
    o.Pan θ (A * o.r⁻¹) (fun z => pd j (freeze f z.2) z.1 -
      (W.K * grad o.φ z.1 j) • spin f z) := by
  have hb : o.Mag o.r⁻¹ (grad o.β) := o.ok.inv
  refine (h.fderiv.clm_apply
    (show o.Pan θ o.r⁻¹ (fun z => (grad o.β z.1 j, (0:ℝ))) by fjgrow [hb.still θ])).congr ?_
  filter_upwards [h.rule] with i e
  refine e.mono fun y h => ?_
  dsimp only
  rw [h.1, h.2, ← map_smul, ← map_sub, Prod.smul_mk, smul_zero, smul_eq_mul,
    mul_one, Prod.mk_sub_mk, sub_zero, sub_self]

lemma Pan.pd (h : o.Pan θ A f) {k : Hy ℝ} (hk : W.K ≲[W.sub] k)
    (hr : o.r⁻¹ ≲[W.sub] k) (j : Fin 4) :
    o.Pan θ (A*k) (fun z => pd j (freeze f z.2) z.1) :=
  (h.gradient hk hr).apply j

lemma Pan.hess (h : o.Pan θ A f) {k : Hy ℝ} (hk : W.K ≲[W.sub] k)
    (hr : o.r⁻¹ ≲[W.sub] k) :
    o.Pan θ (A*k*k) (fun z => hess (freeze f z.2) z.1) :=
  .pi fun i => .pi fun j => (h.pd hk hr j).pd hk hr i

lemma Pan.jetted (h : o.Pan θ A f) {k : Hy ℝ} (hk : W.K ≲[W.sub] k)
    (hr : o.r⁻¹ ≲[W.sub] k) :
    o.Pan θ A (readJet k f) := by
  have s : o.Pan θ A (fun z => freeze f z.2 z.1) := h
  unfold readJet scaleJ j2 j1
  fjgrow [s,h.gradient hk hr,h.hess hk hr]

lemma inv (o : Obi W) : o.r⁻¹ ≲[W.sub] W.K := by
  ugrow [o.ok.normal,W.K_pos]

lemma Pan.jet_cost (h : o.Pan θ A f) :
    o.Pan θ A (readJet W.K f) :=
  h.jetted .rfl o.inv

lemma Pan.no_angle (h : o.Pan θ A (fun z => g z.1)) : o.Mag A g :=
  JAt.comp_left (g := fun v : Room => g (o.σ v.1)) (f := fun y => (y,0))
    (((sj_id_zero X).mono_budget (Budget.base_le _)).prodMk JAt.zero) h

lemma Mag.gradient (h : o.Mag A g) :
    o.Mag (A * o.r⁻¹) (grad g) := by
  refine .pi fun j => ?_
  refine Pan.no_angle (θ := 0) ((((h.still 0).pd_diff j)).joint ?_)
  exact .of_forall (.of_forall fun z => by
    dsimp only [spin]
    rw [deriv_const, smul_zero, sub_zero]
    rfl)

lemma Mag.cd (h : o.Mag A g) : Ev (ContDiffAt ℝ ∞ g o.x) :=
  (h.still 0).cd.mono fun d => d.comp _ (f := fun y => (y,0)) (contDiffAt_id.prodMk contDiffAt_const)

lemma Mag.value (h : o.Mag A g) : ‖g o.x‖ ≲[W.sub] A := (h.still 0).value

lemma Mag.near {g' : Hy (X → E)} (h : o.Mag A g) (hg : Ev (g' =ᶠ[𝓝 o.x] g)) :
    o.Mag A g' := h.congr ((hg.and o.tendsto).mono fun h => h.2.eventually h.1)

end Obi

/-! ## Commutation with angle shifts -/

section
variable {p : Room} {u : Room → E}

private def row (u : Room → E) (j : Fin 4) (p : Room) : E :=
  pd j (freeze u p.2) p.1

lemma spin_eq (h : DifferentiableAt ℝ u p) :
    spin u p = fderiv ℝ u p (0,1) :=
  (dTheta_slice h).deriv

lemma has_spin (h : DifferentiableAt ℝ u p) :
    HasDerivAt (fun t => u (p.1,t)) (spin u p) p.2 := by
  rw [spin_eq h]
  exact dTheta_slice h

private lemma row_eq (h : DifferentiableAt ℝ u p) (j : Fin 4) :
    row u j p = fderiv ℝ u p (Pi.single j 1,0) :=
  (dSpace_slice h j).symm

private lemma spin_germ {n : ℕ∞ω} (h : ContDiffAt ℝ (n+1) u p) :
    spin u =ᶠ[𝓝 p] fun z => fderiv ℝ u z (0,1) := by
  filter_upwards [(h.of_le (m := 1) (by simp)).eventually (by decide)] with y h
  exact spin_eq (h.differentiableAt one_ne_zero)

lemma spin_cd {n : ℕ∞ω} (h : ContDiffAt ℝ (n+1) u p) :
    ContDiffAt ℝ n (spin u) p :=
  ((h.fderiv_right le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq (spin_germ h)

private lemma row_germ {n : ℕ∞ω} (h : ContDiffAt ℝ (n+1) u p) (j : Fin 4) :
    row u j =ᶠ[𝓝 p] fun z => fderiv ℝ u z (Pi.single j 1,0) := by
  filter_upwards [(h.of_le (m := 1) (by simp)).eventually (by decide)] with y h
  exact row_eq (h.differentiableAt one_ne_zero) j

private lemma row_cd {n : ℕ∞ω} (h : ContDiffAt ℝ (n+1) u p) (j : Fin 4) :
    ContDiffAt ℝ n (row u j) p :=
  ((h.fderiv_right le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq (row_germ h j)

private lemma spin_comm (h : ContDiffAt ℝ 2 u p) (j : Fin 4) :
    spin (row u j) p = row (spin u) j p := by
  change ContDiffAt ℝ (1+1) u p at h
  rw [spin_eq ((row_cd h j).differentiableAt one_ne_zero),
    row_eq ((spin_cd h).differentiableAt one_ne_zero),
    (row_germ h j).fderiv_eq, (spin_germ h).fderiv_eq]
  exact dTheta_dSpace h j

private lemma row_congr {v : Room → E} (h : u =ᶠ[𝓝 p] v) (j : Fin 4) :
    row u j p = row v j p :=
  ((h.comp_tendsto ((continuous_id.tendsto p.1).prodMk_nhds
    (tendsto_const_nhds (x := p.2)))).pd j).self_of_nhds

private lemma spin_row (h : ContDiffAt ℝ 2 u p) (j : Fin 4) :
    HasDerivAt (fun t => row u j (p.1,t)) (row (spin u) j p) p.2 := by
  rw [← spin_comm h]
  exact has_spin ((row_cd (n := 1) h j).differentiableAt one_ne_zero)

lemma readJet_angle (K : ℝ) (h : ContDiffAt ℝ ∞ u p) :
    HasDerivAt (fun t => readJet K u (p.1,t)) (readJet K (spin u) p) p.2 := by
  unfold readJet scaleJ j2 j1
  have h₂ : ContDiffAt ℝ 2 u p := h.of_le (by decide)
  have g : HasDerivAt (fun t j => row u j (p.1,t)) (fun j => row (spin u) j p) p.2 :=
    hasDerivAt_pi.mpr (spin_row h₂)
  have g₂ : HasDerivAt (fun t i j => row (row u j) i (p.1,t))
      (fun i j => row (row (spin u) j) i p) p.2 := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    have e : row (spin u) j =ᶠ[𝓝 p] spin (row u j) :=
      (h₂.eventually (by decide)).mono fun _ h => (spin_comm h j).symm
    rw [row_congr e]
    exact spin_row (row_cd (h.of_le (by decide)) j) i
  exact ((has_spin (h.differentiableAt (by decide))).prodMk (g.const_smul K⁻¹)).prodMk
    (g₂.const_smul (K⁻¹^2))

lemma readJet_cd (K : ℝ) (h : ContDiffAt ℝ ∞ u p) :
    ContDiffAt ℝ ∞ (readJet K u) p := by
  have q (j) : ContDiffAt ℝ ∞ (row u j) p := row_cd h j
  have g : ContDiffAt ℝ ∞ (fun z j => row u j z) p := contDiffAt_pi.mpr q
  have g₂ : ContDiffAt ℝ ∞ (fun z i j => row (row u j) i z) p :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => row_cd (q j) i
  exact (h.prodMk (g.const_smul K⁻¹)).prodMk (g₂.const_smul (K⁻¹^2))

end

/-! ## Geometric optics approximation -/

def leaned (q : X) (u : Room → E) (z : Room) : Jet2 E :=
  ((u z, modGrad q (spin u z)), topHess q (spin (spin u) z))

namespace Obi
variable {o : Obi W} {θ : Hy ℝ} {f : Hy (Room → E)}

lemma slope (o : Obi W) (θ : Hy ℝ) :
    o.Pan θ 1 (fun z => grad o.φ z.1) := Mag.still o.ok.slope θ

private lemma Pan.row_bound (h : o.Pan θ A f) (j : Fin 4) :
    o.Pan θ (A*W.K) (row f j) :=
  h.pd .rfl o.inv j

lemma Pan.geometric (h : o.Pan θ A f) :
    o.Pan θ (A * (W.K * o.r)⁻¹) (fun z =>
      readJet W.K f z - leaned (grad o.φ z.1) f z) := by
  let err : Hy ((Room → E) → Fin 4 → Room → E) :=
    fun g j z => row g j z - (W.K * grad o.φ z.1 j) • spin g z
  unfold readJet scaleJ j2 j1 leaned
  simp only [Prod.mk_sub_mk]
  refine .prodMk (.prodMk ?_ (.pi fun j => ?_)) (.pi fun i => .pi fun j => ?_)
  · simp only [freeze, sub_self]; exact JAt.zero
  · have b : o.Pan θ (A * o.r⁻¹) (err f j) := h.pd_diff j
    have c : o.Pan θ (A * (W.K * o.r)⁻¹) (fun z => W.K⁻¹ • err f j z) := by fjgrow [b]
    refine c.joint (g := fun z => W.K⁻¹ • row f j z - grad o.φ z.1 j • spin f z) ?_
    filter_upwards [W.K_pos] with t k
    refine Eventually.of_forall fun z => ?_
    dsimp only [err]
    rw [smul_sub, mul_smul, inv_smul_smul₀ k.ne']
  · have b : o.Pan θ (A*W.K * o.r⁻¹) (err (row f j) i) := (h.row_bound j).pd_diff i
    have a : o.Pan θ (A * o.r⁻¹) (err (spin f) j) := h.d_theta.pd_diff j
    have c : o.Pan θ (A * (W.K * o.r)⁻¹) (fun z => W.K⁻¹^2 •
        (err (row f j) i z + (W.K * grad o.φ z.1 i) • err (spin f) j z)) := by
      fjgrow [a,b,o.slope θ]
    refine c.joint (g := fun z => W.K⁻¹^2 • row (row f j) i z -
      (grad o.φ z.1 i * grad o.φ z.1 j) • spin (spin f) z) ?_
    filter_upwards [W.K_pos,h.cd] with t k d
    filter_upwards [(d.of_le (m := 2) (by decide)).eventually (by decide)] with z dz
    dsimp only [err]
    rw [spin_comm dz, smul_sub, sub_add_sub_cancel, smul_sub, smul_smul, smul_smul]
    simp only [sub_right_inj]
    congr 1
    field_simp

end Obi

/-! ### Some cost arithmetic -/

namespace Tally
variable {b : Budget} {C : Hy ℝ} {x y : Hy E}
omit [NormedSpace ℝ E] in
lemma cong (h : ‖x‖ ≲[b] A) (e : Ev (y = x)) : ‖y‖ ≲[b] A :=
  .trans (.norm_ev_eq e) h

omit [NormedSpace ℝ E] in
lemma neg (h : ‖x‖ ≲[b] A) : ‖-x‖ ≲[b] A :=
  .trans (.of_ev_eq (.of_forall (norm_neg _))) h

lemma dilate (h : ‖x‖ ≲[b] A) (hc : C ≲[b] B) : ‖C • x‖ ≲[b] A*B :=
  .trans (.of_ev_eq (.of_forall ((norm_smul ..).trans (mul_comm ..)))) (h.mul hc.abs)

lemma shrink (h : ‖C • x‖ ≲[b] C*A) (hc : Ev (C ≠ 0)) : ‖x‖ ≲[b] A := by
  refine Budget.Bound.cancel_left ?_ hc
  refine Budget.Bound.trans ?_ h
  exact ((Budget.SameOrder.abs_self C).2.mul (.rfl (x := ‖x‖))).trans
    (.of_ev_eq (.of_forall (norm_smul C x).symm))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma pair {y : Hy F} (h : ‖x‖ ≲[b] A) (k : ‖y‖ ≲[b] A) : ‖(x,y)‖ ≲[b] A :=
  .norm_of_le (.of_forall (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _)))) (h.add k)

lemma app {L : Hy (E →L[ℝ] F)}
    (k : ‖L‖ ≲[b] B) (h : ‖x‖ ≲[b] A) : ‖L x‖ ≲[b] A*B :=
  .norm_of_le (.of_forall ((L.le_opNorm x).trans_eq (mul_comm ..))) (h.mul k)

lemma map (L : E →L[ℝ] F)
    (h : ‖x‖ ≲[b] A) : ‖L x‖ ≲[b] A :=
  (app (show ‖L‖ ≲[b] 1 by ugrow []) h).trans (.of_ev_eq (.of_forall (mul_one _)))

omit [NormedSpace ℝ E] in
lemma unit {x : Hy E} (h : ‖x‖ ≲[b] A*1) : ‖x‖ ≲[b] A :=
  h.trans (.of_ev_eq (.of_forall (mul_one _)))

lemma resid {I : Type} [Fintype I] {l : Hy (LC I ℝ)} {j : Hy (Jet2 (I → ℝ))}
    (k : ‖l‖ ≲[b] B) (h : ‖j‖ ≲[b] A) : ‖l.resid j‖ ≲[b] A*B :=
  app (map FCalc.resid k) h

omit [NormedSpace ℝ E] in
lemma close (h : ‖x-y‖ ≲[b] A) (k : ‖y‖ ≲[b] A) : ‖x‖ ≲[b] A :=
  cong (h.norm_add k) (.of_forall (sub_add_cancel ..).symm)

lemma half (h : ‖x‖ ≲[b] A) : ‖(2:ℝ)⁻¹ • x‖ ≲[b] A :=
  unit (dilate h (by ugrow []))

lemma tiny (h : A ≺[W.poly] 1) (k : 1 ≲[W.poly] B) : A ≲[W.sub] B :=
  ((h.trans_bound k).antitone W.sub_le).bound

lemma scale (c : Hy ℝ) (h : ‖x‖ ≲[b] A) : ‖c • x‖ ≲[b] c*A :=
  (dilate h .rfl).trans (.of_ev_eq (.of_forall (mul_comm ..)))

end Tally

namespace Obi
variable {o : Obi W} {θ : Hy ℝ}

/-- Eikonal gain on any panning-controlled amplitude. Here l is
already scaled (`scaleLC K⁻¹`). -/
lemma Pan.resonant {I : Type} [Fintype I] {f : Hy (Room → I → ℝ)}
    (h : o.Pan θ A f) {l : Hy (LC I ℝ)}
    (ha : ‖l.a‖ ≲[W.sub] 1) (hl : ‖l.2‖ ≲[W.sub] (W.K*o.r)⁻¹)
    (hs : symb l.a (grad o.φ o.x) ≲[W.sub] (W.K*o.r)⁻¹) :
    ‖l.resid (readJet W.K f (o.x,θ))‖ ≲[W.sub] A * (W.K*o.r)⁻¹ := by
  let q : Hy X := grad o.φ o.x
  let j : Hy (Jet2 (I → ℝ)) := readJet W.K f (o.x,θ)
  let k : Hy (Jet2 (I → ℝ)) := leaned q f (o.x,θ)
  let p : Hy (LC I ℝ) := (l.a,0)
  let b : Hy (LC I ℝ) := (0,l.2)
  have e : Ev (l.resid j = b.resid j + p.resid (j-k) +
      -(symb l.a q • spin (spin f) (o.x,θ))) := by
    refine .of_forall fun [UIdx] => ?_
    have d : p.resid k = -(symb l.a q • spin (spin f) (o.x,θ)) := by
      simp [LC.resid, LC.lower, LC.a, LC.b, LC.c, p, k, leaned,boxJet_topHess]
    rw [← d, add_assoc, FCalc.r_res p (j-k), FCalc.r_res p k, ← map_add, sub_add_cancel]
    have bp : b + p = l := Prod.ext (zero_add _) (add_zero _)
    exact (congrArg (fun r => FCalc.resid r j) bp.symm).trans
      (congrArg (fun (T : Jet2 (I → ℝ) →L[ℝ] (I → ℝ)) => T j)
        (map_add FCalc.resid b p))
  have hp : ‖p‖ ≲[W.sub] 1 := Tally.pair ha .norm_zero_bound
  have hb : ‖b‖ ≲[W.sub] (W.K * o.r)⁻¹ := Tally.pair .norm_zero_bound hl
  refine Tally.cong (.norm_add (.norm_add ?_ ?_) ?_) e
  · exact Tally.resid hb h.jet_cost.value
  · exact Tally.unit (Tally.resid hp h.geometric.value)
  · exact Tally.neg (Tally.dilate h.d_theta.d_theta.value hs)

end Obi

/-! ## Specialization to a first harmonic -/

def solo (K : ℝ) (φ : X → ℝ) (a : X → E × E) : Room → E :=
  fun p => wavelet (a p.1) (p.2 + K * φ p.1)

lemma spin_solo (K : ℝ) (φ : X → ℝ) (a : X → E × E) (p : Room) :
    spin (solo K φ a) p = wavelet (a p.1) (p.2 + K * φ p.1 + π/2) := by
  unfold spin solo
  dsimp
  rw [deriv_comp_add_const, (hasDerivAt_wavelet _ _).deriv]

lemma leaned_solo (K : ℝ) (φ : X → ℝ) (a : X → E × E) (q : X) (p : Room) :
    leaned q (solo K φ a) p = carrier q (a p.1) (p.2 + K * φ p.1) := by
  have e : spin (spin (solo K φ a)) p = -solo K φ a p := by
    rw [spin]
    simp only [spin_solo, add_assoc]
    rw [deriv_comp_add_const, (hasDerivAt_wavelet _ _).deriv]
    unfold solo
    rw [add_assoc, add_assoc, add_halves, ← add_assoc, wavelet_add_pi]
  unfold leaned carrier
  rw [e, spin_solo]
  rfl

namespace Obi
variable {o : Obi W}

lemma Mag.solo {a : Hy (X → E × E)} (h : o.Mag A a) (θ : Hy ℝ) :
    o.Pan θ A (solo W.K o.φ a) := by
  refine sj_wavelet (h.still θ) ?_
  refine ((sj_id_zero Room).snd.mono_budget (Budget.base_le _)).congr ?_
  exact .of_forall (.of_forall fun _ => by
    dsimp only [scene, Prod.snd_zero]
    rw [mul_sub,mul_sub]
    abel)

end Obi

lemma freeze_cd {u : Room → E} {p : Room} {n : ℕ∞ω} (h : ContDiffAt ℝ n u p) :
    ContDiffAt ℝ n (freeze u p.2) p.1 :=
  h.comp p.1 (f := fun y => (y,p.2)) (contDiffAt_id.prodMk contDiffAt_const)

lemma readJet_sub {u v : Room → E} {p : Room} (K : ℝ)
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    readJet K (u-v) p = readJet K u p - readJet K v p := by
  unfold readJet
  rw [show freeze (u-v) p.2 = freeze u p.2 - freeze v p.2 from rfl,
    j2_sub (freeze_cd hu) (freeze_cd hv), scaleJ_sub]

lemma readJet_smul (u : Room → E) (K c : ℝ) (p : Room) :
    readJet K (c • u) p = c • readJet K u p := by
  unfold readJet
  rw [show freeze (c • u) p.2 = c • freeze u p.2 from rfl,
    j2_const_smul, scaleJ_smul]

lemma Obi.Pan.read_diff {o : Obi W} {θ : Hy ℝ} {u v : Hy (Room → E)}
    (h : o.Pan θ A (fun p => u p - v p))
    (d : Ev (ContDiffAt ℝ ∞ v (o.x,θ))) :
    o.Pan θ A (fun p => readJet W.K u p - readJet W.K v p) := by
  -- We need only two derivatives nearby.
  apply (h.jet_cost).joint
  filter_upwards [h.cd,d] with i a b
  have c : ContDiffAt ℝ 2 u (o.x,θ) := by
    simpa only [sub_add_cancel] using (a.add b).of_le (m := 2) (by decide)
  filter_upwards [c.eventually (by decide),
    (b.of_le (m := 2) (by decide)).eventually (by decide)] with z hu hv
  exact (readJet_sub _ hu hv).symm

/-! ## Interaction cancellation

We isolate an argument underlying the cost in the outer wave zone.
Suppose we differentiate the approximate solution in angle. Write

* ve/vo for the even/odd parts of this derivative;
* l for the scaled slow reference operator;
* e and h for the even and odd interaction coefficients, with
  normalization such that the actual scaled linearization is
  `l + (a/K) • (e+h)`.

The even and odd equations yield both an improved slow wave estimate
on the leading carrier and cancellation of h against its leaned jet.
This is where the geometric optics structure enters for the
*linearized* wave, but deduced here just from the differentiated wave.
-/

namespace Obi

def loss (o : Obi W) : Hy ℝ := (W.K * o.r)⁻¹
def gap (o : Obi W) : Hy ℝ := o.loss + W.a^2

lemma stock (o : Obi W) :
    (o.r ≲[W.sub] 1) ∧ (W.K⁻¹ ≲[W.sub] o.r) ∧
    (W.a ≺[W.sub] 1) ∧
    Ev (0 < o.r ∧ 0 < W.K ∧ 0 < W.a ∧ W.a^4 = W.K⁻¹ ∧
      o.loss = (W.K * o.r)⁻¹ ∧ o.gap = o.loss + W.a^2) :=
  ⟨o.ok.cost, o.ok.normal, W.a_sub, o.ok.pos.and (W.K_pos.and (W.a_pos.and
    (W.a_pow.and (.of_forall ⟨rfl,rfl⟩))))⟩

lemma prices (o : Obi W) :
    Ev (o.loss = (W.K*o.r)⁻¹ ∧ W.K ≠ 0 ∧ W.a ≠ 0 ∧ o.r ≠ 0 ∧ o.gap ≠ 0) ∧
    o.loss ≲[W.sub] o.gap ∧ W.a^2 ≲[W.sub] o.gap ∧ o.gap ≲[W.sub] 1 := by
  ugrow [o.stock]

variable {I : Type} [Fintype I] {o : Obi W}

private lemma swap (l e h : LC I ℝ) (c : ℝ) (j k : Jet2 (I → ℝ)) :
    let f := (l + c • (e+h)).resid (j+k)
    let g := (l + c • (e-h)).resid (j-k)
    l.resid j + c • (e.resid j + h.resid k) = (2:ℝ)⁻¹ • (f+g) ∧
    l.resid k + c • (e.resid k + h.resid j) = (2:ℝ)⁻¹ • (f-g) := by
  simp only [FCalc.r_res, map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply,
    smul_add c, smul_sub c]
  constructor <;> rw [eq_comm, inv_smul_eq_iff₀ (by norm_num : (2:ℝ) ≠ 0), two_smul] <;> abel

private lemma cancel
    {ve vo m : Hy (Room → I → ℝ)} {θ : Hy ℝ}
    (even : o.Pan θ (W.a^2 * o.loss * o.gap) ve)
    (main : o.Pan θ o.r⁻¹ m)
    (odd : o.Pan θ (W.a * o.loss * o.gap) (fun z => vo z - (W.a/W.K) • m z))
    {l e h : Hy (LC I ℝ)}
    (ha : ‖l.a‖ ≲[W.sub] 1) (hl : ‖l.2‖ ≲[W.sub] o.loss)
    (hs : symb l.a (grad o.φ o.x) ≲[W.sub] o.loss)
    (he : ‖e‖ ≲[W.sub] W.a / o.r)
    (hh : ‖h‖ ≲[W.sub] o.r⁻¹) :
    let j : Hy (Jet2 (I → ℝ)) := readJet W.K ve (o.x,θ)
    let k : Hy (Jet2 (I → ℝ)) := readJet W.K vo (o.x,θ)
    ‖(l + (W.a/W.K) • (e+h)).resid (j+k)‖ ≺[W.poly] 1 →
    ‖(l + (W.a/W.K) • (e-h)).resid (j-k)‖ ≺[W.poly] 1 →
    ‖h.resid (leaned (grad o.φ o.x) m (o.x,θ))‖ ≲[W.sub] o.gap / o.r^2 ∧
    ‖l.resid (readJet W.K m (o.x,θ))‖ ≲[W.sub] o.loss * o.gap / o.r := by
  intro j k hp hn
  let c : Hy ℝ := W.a / W.K
  let V : Hy (I → ℝ) := l.resid j + c • (e.resid j + h.resid k)
  let Z : Hy (I → ℝ) := l.resid k + c • (e.resid k + h.resid j)
  let u : Hy (Jet2 (I → ℝ)) := readJet W.K m (o.x,θ)
  let v : Hy (Jet2 (I → ℝ)) := leaned (grad o.φ o.x) m (o.x,θ)
  have cheap : 1 ≲[W.poly] c*(c*(o.gap / o.r^2)) := by
    unfold c; ugrow [W.sub_le,W.a_poly,o.stock]
  have e₁ : ‖V‖ ≲[W.sub] c*(c*(o.gap / o.r^2)) := Tally.cong
    (Tally.half ((Tally.tiny hp cheap).norm_add (Tally.tiny hn cheap)))
    (.of_forall (fun [UIdx] => (swap l e h c j k).1))
  have e₂ : ‖Z‖ ≲[W.sub] c*(c*(o.gap / o.r^2)) := Tally.cong
    (Tally.half ((Tally.tiny hp cheap).norm_sub (Tally.tiny hn cheap)))
    (.of_forall (fun [UIdx] => (swap l e h c j k).2))
  have j₀ : ‖j‖ ≲[W.sub] W.a^2 * o.loss * o.gap := (even.jet_cost).value
  have u₀ : ‖u‖ ≲[W.sub] o.r⁻¹ := (main.jet_cost).value
  have uv : ‖u-v‖ ≲[W.sub] o.r⁻¹ * o.loss := (main.geometric).value
  have id : Ev (k - c • u = readJet W.K (vo - c • m) (o.x,θ)) := by
    filter_upwards [odd.cd,main.cd] with i d b
    have b' : ContDiffAt ℝ ∞ (c • m) (o.x,θ) := b.const_smul c
    have v' : ContDiffAt ℝ ∞ vo (o.x,θ) := by
      simpa only [sub_add_cancel,Pi.smul_apply,c] using d.add b'
    rw [readJet_sub W.K (v'.of_le (by decide)) (b'.of_le (by decide)), readJet_smul]
  have ku : ‖k - c • u‖ ≲[W.sub] W.a * o.loss * o.gap := Tally.cong odd.jet_cost.value id
  have nz : Ev (c ≠ 0) := (W.a_pos.and W.K_pos).mono fun h => (div_pos h.1 h.2).ne'
  constructor
  · have e₁' : ‖e.resid j + h.resid (k - c • v)‖ ≲[W.sub] c*(o.gap / o.r^2) := by
      have kv := ku.norm_gap_trans (Tally.cong ((Tally.dilate uv (C := c) .rfl).trans
        (by unfold c; ugrow [o.prices])) (.of_forall (smul_sub ..).symm))
      exact .norm_add ((Tally.resid he j₀).trans (by unfold c; ugrow [o.prices]))
        ((Tally.resid hh kv).trans (by unfold c; ugrow [o.prices]))
    refine Tally.shrink (Tally.shrink (Tally.cong
      ((e₁.norm_sub ((even.resonant ha hl hs).trans ?_)).norm_sub (Tally.scale c e₁')) ?_) nz) nz
    · change _ ≲[W.sub] c*_
      unfold loss c; ugrow []
    · refine .of_forall fun [UIdx] => ?_
      unfold V
      simp only [FCalc.r_res,map_sub,map_smul]
      simp only [smul_add,smul_sub]
      abel
  · have k₀ : ‖k‖ ≲[W.sub] W.a * o.loss :=
      Tally.close (ku.trans (by ugrow [o.prices]))
        ((Tally.dilate u₀ .rfl).trans (by unfold c; ugrow [o.prices]))
    have po : ‖e.resid k + h.resid j‖ ≲[W.sub] o.loss * o.gap / o.r :=
      .norm_add ((Tally.resid he k₀).trans (by ugrow [o.prices]))
        ((Tally.resid hh j₀).trans (by ugrow [o.prices]))
    have lk : ‖l.resid (k - c • u)‖ ≲[W.sub] c*(o.loss*o.gap/o.r) :=
      Tally.cong ((odd.resonant ha hl hs).trans (by unfold loss c; ugrow []))
        (id.mono fun d => congrArg _ d)
    refine Tally.shrink (Tally.cong (.norm_sub (.norm_sub (e₂.trans ?_) (Tally.scale c po)) lk) ?_) nz
    · unfold c; ugrow [o.prices]
    · refine .of_forall fun [UIdx] => ?_
      unfold Z
      rw [add_sub_cancel_right]
      simp only [FCalc.r_res,map_sub,map_smul,sub_sub_cancel]
      rfl

end Obi

/-! ## Smooth evaluation and Taylor bounds -/

variable {F G H : Type}
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {s : Prop} {b : Budget}
variable {x : Hy E} {y : Hy F}
variable {u v : Hy (E → F)}

namespace Tally

lemma via (h : JAt s b A (fun z => u z - v z) x) (hv : JAt s b A v x) :
    JAt s b A u x :=
  (h.add hv).congr (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

lemma through {w : Hy (E → F)}
    (h : JAt s b A (fun z => u z - v z) x)
    (k : JAt s b A (fun z => v z - w z) x) :
    JAt s b A (fun z => u z - w z) x :=
  (h.add k).congr (.of_forall (.of_forall fun _ => (sub_add_sub_cancel ..).symm))

lemma symm (h : JAt s b A (fun z => u z - v z) x) :
    JAt s b A (fun z => v z - u z) x :=
  h.neg.congr (.of_forall (.of_forall fun _ => (neg_sub ..).symm))

lemma smul (c : Hy ℝ) (h : JAt s b A u x) : JAt s b (c*A) (fun z => c • u z) x :=
  (JAt.const (show ‖c‖ ≲[b] c from Budget.Bound.rfl.abs)).smul h

lemma left (h : JAt s b (1*A) u x) : JAt s b A u x :=
  h.mono (.of_ev_eq (.of_forall (one_mul ..)))

lemma right (h : JAt s b (A*1) u x) : JAt s b A u x :=
  h.mono (.of_ev_eq (.of_forall (mul_one ..)))

lemma divide (c : Hy ℝ) (hc : Ev (c ≠ 0)) (h : JAt s b (c*A) (fun z => c • u z) x) :
    JAt s b A u x :=
  let h' := (smul (c⁻¹) h).mono (show c⁻¹ * (c*A) ≲[b] A by ugrow [])
  h'.congr (hc.mono fun n => .of_forall fun _ => (inv_smul_smul₀ n _).symm)

end Tally

def Calm (y : Hy F) (f : F → G) : Prop :=
  Ev (∀ᶠ v in 𝓝 y, ContDiffAt ℝ ∞ f v)

/-- In the halo of y and smooth at budget b (with or without internal
smoothness, as in `JAt`). -/
structure Still (s : Prop) (b : Budget) (y : Hy F) (u : Hy (E → F)) (x : Hy E) : Prop where
  le : Budget.level 1 ≤ b
  near : NearStd 1 y (u x)
  safe : JAt s b 1 u x

variable {f : F → G}

lemma Calm.center (hf : Calm y f) : Ev (ContDiffAt ℝ ∞ f y) :=
  hf.mono fun h => h.self_of_nhds

lemma Calm.jet (hf : Calm y f) {z : Hy F} (hz : NearStd 1 y z) :
    JAt s (Budget.level 1) 1 f z :=
  ⟨fun j => (hz.nearJet (.const j) (.const f)
      (hf.center.mono fun d => d.of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)))).jet,
    fun _ => hz.ev (.const _) hf⟩

lemma Calm.derivative (hf : Calm y f) : Calm y (fderiv ℝ f) :=
  hf.mono fun h => h.mono fun _ h => h.fderiv_right (by decide)

lemma Calm.chord (hf : Calm y f) : Calm (y,y) (chord f) := by
  refine hf.mono fun h => ?_
  obtain ⟨r,rp,hr⟩ := Metric.eventually_nhds_iff.mp h
  have h := Metric.ball_mem_nhds y rp
  filter_upwards [(continuous_fst.tendsto (y,y)) h,(continuous_snd.tendsto (y,y)) h]
    with v hv hw
  exact contDiffAt_chord (fun z hz => hr ((convex_ball ..).segment_subset hv hw hz)) (by decide)

namespace Still

lemma through (h : Still s b y u x) (hf : Calm y f) :
    Still s b (f y) (fun z => f (u z)) x :=
  ⟨h.le, h.near.map (.const f) (hf.center.mono fun d => d.continuousAt),
    h.safe.comp_left ((hf.jet h.near).mono_budget h.le)⟩

lemma pair {w : Hy G} {v : Hy (E → G)}
    (h : Still s b y u x) (k : Still s b w v x) :
    Still s b (y,w) (fun z => (u z, v z)) x :=
  ⟨h.le, h.near.prod k.near, h.safe.prodMk k.safe⟩

lemma move (h : Still s b y u x)
    (hv : JAt s b A (fun z => v z - u z) x) (small : A ≺[b] 1) :
    Still s b y v x := by
  refine ⟨h.le, h.near.of_close ?_, Tally.via (hv.mono small.bound) h.safe⟩
  simpa only [dist_eq_norm] using (hv.val.trans_strict small).antitone h.le

lemma before {x' : Hy H} {w : Hy (H → E)}
    (h : Still s b y u x) (hw : JAt s b 1 w x') (e : Ev (w x' = x)) :
    Still s b y (fun z => u (w z)) x' :=
  ⟨h.le, h.near.congr (e.mono fun e => congrArg _ e.symm),
    hw.comp_left (h.safe.congr_point (e.mono Eq.symm))⟩

lemma slope (h : Still s b y u x) (hf : Calm y f) :
    JAt s b 1 (fun z => fderiv ℝ f (u z)) x :=
  (h.through hf.derivative).safe

variable [CompleteSpace G]

private lemma chord_id (h : Still s b y u x) (k : Still s b y v x) (hf : Calm y f) :
    Ev (∀ᶠ z in 𝓝 x, chord f (u z, v z) (u z - v z) = f (u z) - f (v z)) := by
  have e := (h.pair k).near.ev (.const _) (hf.center.mono fun d =>
    (eventually_chord_apply_sub (x := y) (y := y) (by
      rw [segment_same]
      rintro _ rfl
      exact d.of_le (by decide))).eventually_nhds)
  filter_upwards [e,((h.pair k).safe.jet 0).cd] with i e d
  exact d.continuousAt.eventually e

lemma gap (h : Still s b y u x) (k : Still s b y v x)
    (hf : Calm y f) (huv : JAt s b A (fun z => u z - v z) x) :
    JAt s b A (fun z => f (u z) - f (v z)) x :=
  (Tally.left (((h.pair k).through hf.chord).safe.clm_apply huv)).congr
    ((h.chord_id k hf).mono fun e => e.mono fun _ d => d.symm)

lemma taylor_at {w : Hy (E → F)}
    (h : Still s b y u x) (k : Still s b y v x) (l : Still s b y w x)
    (hf : Calm y f)
    (huv : JAt s b A (fun z => u z - v z) x)
    (huw : JAt s b B (fun z => u z - w z) x)
    (hvw : JAt s b B (fun z => v z - w z) x) :
    JAt s b (B*A) (fun z => f (u z) - f (v z) - fderiv ℝ f (w z) (u z - v z)) x := by
  have d := (h.pair k).gap (l.pair l) hf.chord (huw.prodMk hvw)
  refine (d.clm_apply huv).congr ?_
  refine (h.chord_id k hf).mono fun e => e.mono fun z e => ?_
  dsimp
  rw [chord_diag, sub_apply, e]

lemma taylor (h : Still s b y u x) (k : Still s b y v x)
    (hf : Calm y f) (huv : JAt s b A (fun z => u z - v z) x) :
    JAt s b (A*A) (fun z => f (u z) - f (v z) - fderiv ℝ f (v z) (u z - v z)) x :=
  h.taylor_at k k hf huv huv (by simp only [sub_self]; exact JAt.zero)

end Still

/-! ## Half-turn parity and harmonic approximation -/

def flip (p : Room) : Room := (p.1,p.2 + π)

def oddPart (f : Room → E) (p : Room) := (1/2:ℝ) • (f p - f (flip p))
def evenPart (f : Room → E) (p : Room) := (1/2:ℝ) • (f p + f (flip p))

lemma split_half (f : Room → E) (p : Room) :
    evenPart f p + oddPart f p = f p := by
  unfold evenPart oddPart
  rw [← smul_add,show _ + _ = (2:ℝ) • f p by rw [two_smul]; abel,
    smul_smul,div_mul_cancel₀ _ (by norm_num),one_smul]

lemma split_turn (f : Room → E) (p : Room) :
    evenPart f p - oddPart f p = f (flip p) := by
  unfold evenPart oddPart
  rw [← smul_sub,show _ - _ = (2:ℝ) • f (flip p) by rw [two_smul]; abel,
    smul_smul,div_mul_cancel₀ _ (by norm_num),one_smul]

lemma parity_half {f : Room → E} {p : Room}
    (e : f (p.1,p.2 + 2*π) = f p) :
    oddPart f (flip p) = - oddPart f p ∧ evenPart f (flip p) = evenPart f p := by
  unfold oddPart evenPart
  have h : f (flip (flip p)) = f p := by
    simp only [flip,add_assoc,← two_mul,e]
  rw [h, ← smul_neg, neg_sub, add_comm]
  exact ⟨rfl,rfl⟩

namespace Obi

/-- The harmonic-approximation estimates we propagate through nonlinear
evaluation. `f` is the full field, `μ` the slow part, `(a/K) • m` models
the leading oscillation. -/
structure Flash (o : Obi W) (f : Hy (Room → E)) (μ : Hy (X → E)) (m : Hy (Room → E)) :
    Prop where
  main (θ : Hy ℝ) : o.Pan θ o.r⁻¹ m
  odd (θ : Hy ℝ) :
    o.Pan θ (W.a * o.loss * o.gap) (fun z => oddPart f z - (W.a/W.K) • m z)
  even (θ : Hy ℝ) :
    o.Pan θ (W.a^2 * o.loss * o.gap) (fun z => evenPart f z - μ z.1)

variable {o : Obi W} {θ : Hy ℝ}

lemma Pan.times (c : Hy ℝ) {f : Hy (Room → E)} (h : o.Pan θ A f) :
    o.Pan θ (c*A) (fun z => c • f z) :=
  Tally.smul c h

variable {f g m m' : Hy (Room → E)} {μ : Hy (X → E)}

lemma Pan.lower (h : o.Pan θ A f) (a : A ≲[W.sub] B) : o.Pan θ B f :=
  h.mono a
lemma Pan.plus (h : o.Pan θ A f) (k : o.Pan θ A g) :
    o.Pan θ A (fun z => f z + g z) := h.add k
lemma Pan.minus (h : o.Pan θ A f) (k : o.Pan θ A g) :
    o.Pan θ A (fun z => f z - g z) := h.sub k
lemma Pan.half (h : o.Pan θ A f) : o.Pan θ A (fun z => (1/2:ℝ) • f z) :=
  (h.times _).mono (by ugrow [])

lemma Pan.turn (h : o.Pan (θ+π) A f) : o.Pan θ A (fun z => f (flip z)) :=
  h.shift π

lemma Pan.odd (h : o.Pan θ A f) (k : o.Pan (θ+π) A f) :
    o.Pan θ A (oddPart f) :=
  (h.minus k.turn).half
lemma Pan.even (h : o.Pan θ A f) (k : o.Pan (θ+π) A f) :
    o.Pan θ A (evenPart f) :=
  (h.plus k.turn).half

namespace Flash
variable (h : o.Flash f μ m)
include h

lemma odd_cost (θ : Hy ℝ) : o.Pan θ (W.a * o.loss) (oddPart f) :=
  Tally.via ((h.odd θ).mono (by ugrow [o.prices]))
    (((h.main θ).times _).mono (by ugrow [o.prices]))

lemma change_model
    (e : ∀ θ : Hy ℝ, o.Pan θ (o.r⁻¹ * o.gap) (fun z => m z - m' z)) :
    o.Flash f μ m' where
  main θ := Tally.via (Tally.symm ((e θ).mono (by ugrow [o.prices]))) (h.main θ)
  even := h.even
  odd θ := ((h.odd θ).plus (((e θ).times (W.a/W.K)).lower
    (by ugrow [o.prices]))).joint (.of_forall (.of_forall fun _ => by
      dsimp; rw [smul_sub,sub_add_sub_cancel]))

lemma change_germ {f' : Hy (Room → E)} {μ' : Hy (X → E)}
    (e : ∀ θ : Hy ℝ, Ev (f' =ᶠ[𝓝 (o.x,θ)] f)) (u : Ev (μ' =ᶠ[𝓝 o.x] μ)) :
    o.Flash f' μ' m := by
  have germ (θ : Hy ℝ) : Ev
      (∀ᶠ z in 𝓝 (o.x,θ), oddPart f' z = oddPart f z ∧
        evenPart f' z = evenPart f z ∧ μ' z.1 = μ z.1) := by
    filter_upwards [e θ,e (θ+π),u] with i e v w
    have t : Tendsto flip (𝓝 (o.x,θ)) (𝓝 (o.x,θ+π)) :=
      (continuous_fst.prodMk (continuous_snd.add continuous_const)).tendsto _
    filter_upwards [e,t.eventually v,(continuous_fst.tendsto _).eventually w] with z e k u
    exact ⟨by rw [oddPart,e,k]; rfl, by rw [evenPart,e,k]; rfl, u⟩
  exact ⟨h.main, fun θ => (h.odd θ).joint ((germ θ).mono fun g => g.mono fun _ r =>
    congrArg₂ _ r.1 rfl), fun θ => (h.even θ).joint
      ((germ θ).mono fun g => g.mono fun _ r => congrArg₂ _ r.2.1 r.2.2)⟩

lemma total (θ : Hy ℝ) : o.Pan θ (W.a * o.loss) (fun z => f z - μ z.1) := by
  refine (((h.even θ).lower ?_).plus (h.odd_cost θ)).joint
    (.of_forall (.of_forall fun _ => by dsimp; rw [sub_add_eq_add_sub,split_half]))
  ugrow [o.prices]

lemma whole (hu : o.Mag 1 μ) (θ : Hy ℝ) : o.Pan θ 1 f :=
  Tally.via ((h.total θ).mono (by ugrow [o.prices])) (hu.still θ)

lemma pair_shift (ν : Hy (X → F)) :
    o.Flash (fun z => (ν z.1, f z)) (fun x => (ν x, μ x)) (fun z => (0,m z)) where
  main θ := JAt.prodMk JAt.zero (h.main θ)
  odd θ := by
    unfold oddPart
    simp only [flip, Prod.mk_sub_mk, Prod.smul_mk, smul_zero, sub_self]
    exact JAt.prodMk JAt.zero (h.odd θ)
  even θ := by
    unfold evenPart
    simp only [flip, Prod.mk_add_mk, Prod.smul_mk, Prod.mk_sub_mk]
    refine JAt.prodMk (JAt.zero.congr (.of_forall (.of_forall fun _ => ?_))) (h.even θ)
    dsimp
    rw [← two_smul ℝ, smul_smul, div_mul_cancel₀ _ (by norm_num), one_smul, sub_self]

end Flash

abbrev Frame (o : Obi W) (a : Hy E) (u : Hy (X → E)) :=
  Still True W.sub a (fun z => u (o.σ z)) 0

abbrev SetUp (o : Obi W) (a : Hy E) (θ : Hy ℝ) (f : Hy (Room → E)) :=
  Still True W.sub a (fun z => f (o.scene θ z)) 0

variable {a : Hy E}

lemma Frame.mag (h : o.Frame a μ) : o.Mag 1 μ := h.safe

lemma Frame.on (h : o.Frame a μ) : NearStd 1 a (μ o.x) :=
  h.near.congr (o.ok.center.mono fun e => congrArg _ e)

lemma Frame.init (le : Budget.level 1 ≤ W.sub) (hm : o.Mag 1 μ) (hn : NearStd 1 a (μ o.x)) :
    o.Frame a μ :=
  ⟨le, hn.congr (o.ok.center.mono fun e => congrArg _ e.symm), hm⟩

lemma Frame.still (h : o.Frame a μ) (θ : Hy ℝ) :
    o.SetUp a θ (fun z => μ z.1) :=
  ⟨h.le, h.near, h.mag.still θ⟩

lemma SetUp.on (h : o.SetUp a θ f) : NearStd 1 a (f (o.x,θ)) :=
  h.near.congr ((o.scene_zero θ).mono fun e => congrArg _ e)

lemma SetUp.pan (h : o.SetUp a θ f) : o.Pan θ 1 f := h.safe

namespace Flash

lemma setup (h : o.Flash f μ m) (k : o.Frame a μ) (θ : Hy ℝ) :
    o.SetUp a θ f :=
  (k.still θ).move (h.total θ) (by ugrow [o.prices,W.a_sub])

private lemma parity_algebra (F₁ F₂ M μ : F) (x y z : E)
    (d : E →L[ℝ] F) (m : E) (c : ℝ) (em : d m = M) :
    let e := F₁ - μ - d (x-z)
    let e' := F₂ - μ - d (y-z)
    let h : ℝ := 1/2
    h • (F₁ + F₂) - μ = d (h • (x+y) - z) + h • (e+e') ∧
      h • (F₁ - F₂) - c • M = d (h • (x-y) - c • m) + h • (e-e') := by
  simp only [map_add,map_smul,map_sub,em]
  constructor <;> module

lemma through [CompleteSpace F] (h : o.Flash f μ m) (k : o.Frame a μ)
    {g : E → F} (hg : Calm a g) :
    o.Flash (fun z => g (f z)) (fun x => g (μ x))
      (fun z => fderiv ℝ g (μ z.1) (m z)) := by
  let d : Hy (X → E →L[ℝ] F) := fun x => fderiv ℝ g (μ x)
  let rem : Hy (Room → F) := fun z => g (f z) - g (μ z.1) - d z.1 (f z - μ z.1)
  have remainder (θ : Hy ℝ) :
      o.Pan θ ((W.a * o.loss)*(W.a * o.loss)) rem :=
    (h.setup k θ).taylor (k.still θ) hg (h.total θ)
  have app {θ A : Hy ℝ} {u : Hy (Room → E)} (j : o.Pan θ A u) :
      o.Pan θ A (fun z => d z.1 (u z)) :=
    Tally.left (((k.still θ).slope hg).clm_apply j)
  refine ⟨fun θ => app (h.main θ), fun θ => ?_, fun θ => ?_⟩
  · refine ((app (h.odd θ)).plus (((remainder θ).odd (remainder _)).lower
      (by ugrow [o.prices]))).joint ?_
    exact .of_forall (.of_forall fun z =>
      (parity_algebra _ _ _ _ _ _ _ _ _ _ rfl).2)
  · refine ((app (h.even θ)).plus (((remainder θ).even (remainder _)).lower
      (by ugrow [o.prices]))).joint ?_
    exact .of_forall (.of_forall fun z =>
      (parity_algebra _ _ _ _ _ _ _ (d z.1) 0 0 rfl).1)

end Flash

section ReadParity

private lemma readJet_half (K : ℝ) {f : Room → E} {z : Room}
    (h : ContDiffAt ℝ 2 f z) (ht : ContDiffAt ℝ 2 f (flip z)) :
    readJet K (oddPart f) z = oddPart (readJet K f) z ∧
    readJet K (evenPart f) z = evenPart (readJet K f) z := by
  unfold oddPart evenPart readJet
  have a := freeze_cd h
  have b : ContDiffAt ℝ 2 (freeze f (z.2 + π)) z.1 := freeze_cd ht
  constructor
  · change scaleJ _ (j2 ((1/2:ℝ) • (freeze f z.2 - freeze f (z.2 + π))) _) = _
    rw [j2_const_smul,scaleJ_smul,j2_sub a b,scaleJ_sub]
    rfl
  · change scaleJ _ (j2 ((1/2:ℝ) • (freeze f z.2 + freeze f (z.2 + π))) _) = _
    rw [j2_const_smul,scaleJ_smul,j2_add a b,scaleJ_add]
    rfl

lemma Flash.read (h : o.Flash f μ m) (hm : o.Mag 1 μ) :
    o.Flash (readJet W.K f) (fun x => scaleJ W.K⁻¹ (j2 μ x))
      (fun z => leaned (grad o.φ z.1) m z) := by
  refine change_model (m := readJet W.K m) ?_
    (fun θ => ((h.main θ).geometric).mono ?_)
  swap
  · exact .mul .rfl o.prices.2.1
  have p (θ : Hy ℝ) : Ev
      (∀ᶠ z in 𝓝 (o.x,θ),
        readJet W.K (oddPart f) z = oddPart (readJet W.K f) z ∧
        readJet W.K (evenPart f) z = evenPart (readJet W.K f) z) := by
    filter_upwards [(h.whole hm θ).cd,(h.whole hm (θ+π)).cd] with i d d'
    have t : Tendsto flip (𝓝 (o.x,θ)) (𝓝 (o.x,θ+π)) :=
      (continuous_fst.prodMk (continuous_snd.add continuous_const)).tendsto _
    filter_upwards [(d.of_le (m := 2) (by decide)).eventually (by decide),
      t.eventually ((d'.of_le (m := 2) (by decide)).eventually (by decide))] with z j k
    exact readJet_half _ j k
  refine ⟨fun θ => (h.main θ).jet_cost, fun θ => ?_, fun θ => ?_⟩
  · refine ((h.odd θ).read_diff ((h.main θ).times _).cd).joint ?_
    refine (p θ).mono fun e => e.mono fun z r => ?_
    exact congrArg₂ _ r.1.symm (readJet_smul _ _ _ _).symm
  · refine ((h.even θ).read_diff (hm.still θ).cd).joint ?_
    exact (p θ).mono fun e => e.mono fun _ r => congrArg₂ _ r.2.symm rfl

lemma Flash.spun (h : o.Flash f μ m) (hm : o.Mag 1 μ) (θ : Hy ℝ) :
    o.Pan θ (W.a^2 * o.loss * o.gap) (evenPart (spin f)) ∧
    o.Pan θ (W.a * o.loss * o.gap)
      (fun z => oddPart (spin f) z - (W.a/W.K) • spin m z) := by
  let ve : Hy (Room → E) := fun z => evenPart f z - μ z.1
  let vo : Hy (Room → E) := fun z => oddPart f z - (W.a/W.K) • m z
  suffices g : Ev (∀ᶠ z in 𝓝 (o.x,θ), spin ve z = evenPart (spin f) z ∧
      spin vo z = oddPart (spin f) z - (W.a/W.K) • spin m z) from
    ⟨(h.even θ).d_theta.joint (g.mono fun g => g.mono fun _ e => e.1.symm),
      (h.odd θ).d_theta.joint (g.mono fun g => g.mono fun _ e => e.2.symm)⟩
  filter_upwards [(h.whole hm θ).cd,(h.whole hm (θ+π)).cd,(h.main θ).cd] with i d d' u
  have t : Tendsto flip (𝓝 (o.x,θ)) (𝓝 (o.x,θ+π)) :=
    (continuous_fst.prodMk (continuous_snd.add continuous_const)).tendsto _
  filter_upwards [diff_near d,t.eventually (diff_near d'),diff_near u] with z d d' u
  have p : HasDerivAt (fun α => f (z.1,α+π)) (spin f (flip z)) z.2 :=
    (has_spin d').comp_add_const _ π
  exact ⟨((((has_spin d).add p).const_smul (1/2:ℝ)).sub_const (μ z.1)).deriv,
    ((((has_spin d).sub p).const_smul (1/2:ℝ)).sub ((has_spin u).const_smul (W.a/W.K))).deriv⟩

end ReadParity

lemma Flash.cancel
    {I : Type} [Fintype I]
    {f m : Hy (Room → I → ℝ)} {μ : Hy (X → I → ℝ)}
    (g : o.Flash f μ m) (hm : o.Mag 1 μ)
    {l e h : Hy (LC I ℝ)}
    (ha : ‖l.a‖ ≲[W.sub] 1) (hl : ‖l.2‖ ≲[W.sub] o.loss)
    (hs : symb l.a (grad o.φ o.x) ≲[W.sub] o.loss)
    (he : ‖e‖ ≲[W.sub] W.a / o.r)
    (hh : ‖h‖ ≲[W.sub] o.r⁻¹) :
    let d : Hy (Room → Jet2 (I → ℝ)) := readJet W.K (spin f)
    ‖(l + (W.a/W.K) • (e+h)).resid (d (o.x,θ))‖ ≺[W.poly] 1 →
    ‖(l + (W.a/W.K) • (e-h)).resid (d (flip (o.x,θ)))‖ ≺[W.poly] 1 →
    ‖h.resid (leaned (grad o.φ o.x) (spin m) (o.x,θ))‖ ≲[W.sub] o.gap / o.r^2 ∧
    ‖l.resid (readJet W.K (spin m) (o.x,θ))‖ ≲[W.sub] o.loss * o.gap / o.r := by
  intro d p n
  obtain ⟨ge,go⟩ := g.spun hm θ
  have d₂ (θ : Hy ℝ) :=
    (g.whole hm θ).d_theta.cd.mono fun v => v.of_le (m := 2) (by decide)
  have id := ((d₂ θ).and (d₂ (θ+π))).mono fun v => readJet_half W.K v.1 v.2
  apply Obi.cancel ge (g.main θ).d_theta go ha hl hs he hh
  · refine Budget.Bound.trans_strict (.norm_ev_eq ?_) p
    exact id.mono fun r => congrArg _ ((congrArg₂ (· + ·) r.2 r.1).trans (split_half ..))
  · refine Budget.Bound.trans_strict (.norm_ev_eq ?_) n
    exact id.mono fun r => congrArg _ ((congrArg₂ (· - ·) r.2 r.1).trans (split_turn ..))

end Obi

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward
