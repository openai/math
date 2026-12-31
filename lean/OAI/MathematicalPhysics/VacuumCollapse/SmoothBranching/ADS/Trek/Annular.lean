module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.ToolChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord

/-!
# The leg: annular cost

* Annular estimates (`AJ`): jets after scaling spacetime at a point
  by its time scale. Includes estimates for the wave gauge vector and
  Ricci tensor of quiet metrics, with control of differences in Ricci.
  (We can estimate such differences in the scaled coordinates by
  ordinary smooth dependence for operations on jets.)
* Application to a fill and exterior smoothly blended on annuli:
  `reference`, the background metric for the dispersive argument.
  In shifted core units it has a quiet deviation on scale m·t + 1/t;
  defect bounded by 1/t³; difference from the fill bounded by 1/t.
  See `Hub.ref_quiet`, `Hub.ref_defect`, `Hub.ref_gap`. These estimates
  use the budget of polynomial losses in 1/h throughout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

open scoped RealLinear Ultra.Auction Ultra.JPrice

open Set Filter Ultra Past Align Exit
open Past.LR (t)
open Launch (bh)
open Coord (christ ricci)
open scoped ContDiff Real Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ### Homogeneity -/

def affine (a : V 4) (s : ℝ) (z : V 4) := a + s • z

theorem pd_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : V 4) (s : ℝ) (f : V 4 → E) (i : Fin 4) (z : V 4) :
    pd i (f ∘ affine a s) z = s • pd i f (affine a s z) := by
  let g := fun q => f (a + q)
  unfold pd
  change fderiv ℝ (fun x ↦ g (s • x)) z _ = _
  rw [fderiv_comp_smul]
  dsimp only [g]
  rw [fderiv_comp_add_left]
  rfl

theorem grad_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : V 4) (s : ℝ) (f : V 4 → E) (z : V 4) :
    grad (f ∘ affine a s) z = s • grad f (affine a s z) :=
  funext fun i => pd_affine a s f i z

theorem H_affine (a : V 4) (s : ℝ) (g : Rep) (z : V 4) :
    LR.H (g ∘ affine a s) z = s • LR.H g (affine a s z) := by
  rw [LR.H, grad_affine, LR.H]
  funext i
  simp only [PDE.Ein.gaugePrincipal, Function.comp_apply, Pi.smul_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_div_assoc, ← mul_sub, mul_left_comm]

private theorem christ_affine (a : V 4) (s : ℝ) (g : Rep) :
    christ (g ∘ affine a s) = s • (christ g ∘ affine a s) := by
  funext z i j k
  simp only [christ, Function.comp_apply, pd_affine, Pi.smul_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [mul_left_comm s, Finset.mul_sum _ _ s]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_add, ← mul_sub, mul_left_comm]

theorem ricci_affine (a : V 4) (s : ℝ) (g : Rep) (z : V 4) :
    ricci (g ∘ affine a s) z = s ^ 2 • ricci g (affine a s z) := by
  ext j l
  simp only [ricci, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Coord.riemannUp, christ_affine, pd_const_smul, pd_affine, Pi.smul_apply,
    Function.comp_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun u _ => ?_)
  · rw [sq, mul_sub, ← mul_assoc, ← mul_assoc]
  · rw [sq, mul_sub, mul_mul_mul_comm s _ s, mul_mul_mul_comm s _ s]

theorem rise_affine [Request] [Design] [Moment] (b : Band) :
    rise b = affine (m • tx (-b.shift) 0) m := by
  funext q
  rw [rise, tag, Band.unshifted, smul_add, add_comm]
  rfl

theorem ricci_rise [Request] [Design] [Moment] (b : Band) (g : Rep) (p : V 4) :
    ricci (g ∘ rise b) p = m ^ 2 • ricci g (rise b p) := by
  rw [rise_affine, ricci_affine]

/-! ### Small deviations, and comparing two perturbations -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Budget} {a d : Hy ℝ}
  {c : E} {f g : Hy (V 4 → E)} {c' : F} {f' g' : Hy (V 4 → F)}

/-- A small perturbation of a constant in jets at zero. -/
private structure Pert (B : Budget) (a : Hy ℝ) (c : E) (f : Hy (V 4 → E)) : Prop where
  tiny : a ≺[B] 1
  dev : AllJetAt B a (fun z => f z - c) 0

namespace Pert

private theorem small (hf : Pert B a c f) : AllJetAt B 1 f 0 := by
  simpa only [sub_add_cancel] using
    (show AllJetAt B 1 (fun z => (f z - c) + c) 0 by ajprice [hf.dev, hf.tiny])

private theorem near (hf : Pert B a c f) : Near (𝓝 c) (f 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  simp only [dist_eq_norm]
  change Ev (‖f 0 - c‖ < ε)
  aprice [(hf.dev 0).val, hf.tiny, he]

private theorem prod (hf : Pert B a c f) (hf' : Pert B a c' f') :
    Pert B a (c, c') (fun z => (f z, f' z)) :=
  ⟨hf.tiny, hf.dev.prodMk hf'.dev⟩

private theorem post [CompleteSpace F] {φ : E → F} (hf : Pert B a c f)
    (hc : ContDiffAt ℝ ∞ φ c) :
    Pert B a (φ c) (φ ∘ f) :=
  ⟨hf.tiny, hf.dev.comp_sub_of_near (g := fun _ => c) hf.small (by ajprice []) hc
    hf.near tendsto_const_nhds⟩

private theorem grad_zero (hf : Pert B a c f) : Pert B a 0 (grad f) := by
  refine ⟨hf.tiny, ?_⟩
  simp only [sub_zero]
  apply AllJetAt.pi
  intro i
  apply (hf.dev.pd i).congr
  exact .of_forall (.of_forall (fun _ => (pd_sub_const c).symm))

end Pert

/-- Two small perturbations with a bound on their difference. We
allow separate sizes on the two sides. -/
private structure Couple (B : Budget) (a a' d : Hy ℝ) (c : E) (f g : Hy (V 4 → E)) : Prop where
  left : Pert B a c f
  right : Pert B a' c g
  gap : AllJetAt B d (fun z => f z - g z) 0

namespace Couple

variable {a' : Hy ℝ}

private theorem prod (h : Couple B a a' d c f g) (h' : Couple B a a' d c' f' g') :
    Couple B a a' d (c, c') (fun z => (f z, f' z)) (fun z => (g z, g' z)) :=
  ⟨h.left.prod h'.left, h.right.prod h'.right, h.gap.prodMk h'.gap⟩

private theorem post [CompleteSpace F] {φ : E → F} (h : Couple B a a' d c f g)
    (hc : ContDiffAt ℝ ∞ φ c) :
    Couple B a a' d (φ c) (φ ∘ f) (φ ∘ g) :=
  ⟨h.left.post hc, h.right.post hc,
    h.gap.comp_sub_of_near h.left.small h.right.small hc h.left.near h.right.near⟩

private theorem grad_zero (h : Couple B a a' d c f g) :
    Couple B a a' d 0 (grad f) (grad g) := by
  refine ⟨h.left.grad_zero, h.right.grad_zero, ?_⟩
  apply AllJetAt.pi
  intro i
  apply (h.gap.pd i).congr
  filter_upwards [(h.left.small 1).cd, (h.right.small 1).cd] with j hf hg
  simp only [Nat.cast_one] at hf hg
  filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with z hz hz'
  exact (pd_fun_sub (hz.differentiableAt one_ne_zero) (hz'.differentiableAt one_ne_zero)).symm

end Couple

end

section

private def christRule (p : Mat 4 4 × (Fin 4 → Mat 4 4)) : T3 4 :=
  fun i j k => 2⁻¹ * ∑ l, p.1⁻¹ i l * (p.2 j k l + p.2 k j l - p.2 l j k)

private theorem christ_cd : ContDiffAt ℝ ∞ christRule (eta 4, 0) := by
  have hi := (contDiffAt_matrix_inv (k := ∞) (sliced_eta 4).det_ne)
  unfold christRule
  fun_prop

private def ricciRule (p : T3 4 × (Fin 4 → T3 4)) : Mat 4 4 :=
  Matrix.of fun j l => ∑ i, (p.2 i i l j - p.2 l i i j +
    ∑ a, (p.1 i i a * p.1 a l j - p.1 i l a * p.1 a i j))

private theorem ricci_cd : ContDiff ℝ ∞ ricciRule := by
  refine contDiff_matrix.mpr fun i j => ?_
  simp only [ricciRule, Matrix.of_apply]
  fun_prop

variable {B : Budget} {a a' d : Hy ℝ} {f g : Hy Rep}

private theorem Couple.ricci_gap (h : Couple B a a' d (eta 4) f g) :
    AllJetAt B d (ricci f - ricci g) 0 := by
  have hx : Couple B a a' d _ (christ f) (christ g) :=
    (h.prod h.grad_zero).post christ_cd
  exact ((hx.prod hx.grad_zero).post ricci_cd.contDiffAt).gap

private theorem Pert.gauge (h : Pert B a (eta 4) f) :
    AllJetAt B a (LR.H f) 0 := by
  let Φ : Mat 4 4 × (Fin 4 → Mat 4 4) → V 4 := fun p => PDE.Ein.gaugePrincipal p.1 p.2
  have cd : ContDiffAt ℝ ∞ Φ (eta 4, 0) := by
    have hi := (contDiffAt_matrix_inv (k := ∞) (sliced_eta 4).det_ne)
    unfold Φ PDE.Ein.gaugePrincipal
    fun_prop
  have he : Φ (eta 4, 0) = 0 := by funext i; simp [Φ, PDE.Ein.gaugePrincipal]
  have hx : Pert B a (Φ (eta 4, 0)) (LR.H f) := (h.prod h.grad_zero).post cd
  simpa only [he, sub_zero] using hx.dev

end

/-! ### Annular estimates -/

def patch (p : V 4) : V 4 → V 4 := affine p (t p)

theorem patch_zero (p : V 4) : patch p 0 = p := by
  rw [patch, affine, smul_zero, add_zero]

theorem patch_tendsto (p : V 4) : Tendsto (patch p) (𝓝 0) (𝓝 p) := by
  have hc : Continuous (patch p) := by unfold patch affine; fun_prop
  simpa only [patch_zero] using hc.tendsto 0

variable [Request] [Design] [Scene]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Hy (V 4)} {a a' d : Hy ℝ}

/-- Annular cost (budget `bh`). -/
def AJ (a : Hy ℝ) (f : Hy (V 4 → E)) (p : Hy (V 4)) :=
  AllJetAt bh a (f ∘ patch p) 0

namespace AJ

variable {f g : Hy (V 4 → E)}

theorem jets (hf : AJ a f p) : AllJetAt bh a (f ∘ patch p) 0 := hf

theorem mono (hf : AJ a f p) (ha : a ≲[bh] a') : AJ a' f p :=
  hf.jets.mono ha

theorem congr (hf : AJ a f p) (he : Ev (g =ᶠ[𝓝 p] f)) : AJ a g p :=
  hf.jets.congr (he.mono fun h => h.comp_tendsto (patch_tendsto _))

theorem val (hf : AJ a f p) : ‖f p‖ ≲[bh] a := by
  simpa only [Function.comp_apply, patch_zero] using (hf.jets 0).val

protected theorem grad (hf : AJ a f p) (ht : Ev (0 < t p)) :
    AJ (a / t p) (grad f) p := by
  have h : AllJetAt bh a (grad (f ∘ patch p)) 0 :=
    AllJetAt.pi fun i => hf.jets.pd i
  have h' : AllJetAt bh (a / t p) (fun z => (t p)⁻¹ • grad (f ∘ patch p) z) 0 := by
    ajprice [h]
  apply h'.congr
  refine ht.mono fun ht => .of_forall fun z => ?_
  dsimp only
  rw [patch, grad_affine, inv_smul_smul₀ ht.ne']
  rfl

protected theorem pd (hf : AJ a f p) (ht : Ev (0 < t p)) (i : Fin 4) :
    AJ (a / t p) (pd i f) p :=
  (hf.grad ht).jets.apply i

theorem cj (hf : AJ a f p) (hp : LR.Good p) (n : ℕ) : CJ bh n a f p := by
  have hp' : ‖p‖ ≲ t p := (hp.j_id (k := 0)).val hp
  let v : Hy (V 4 → V 4) := fun q => (t p)⁻¹ • (q - p)
  have hv : CJ bh n 1 v p := by
    unfold v; ajprice [hp.j_id (k := n), hp', hp.t_pos]
  have he : Ev (v (LR.chart p 0) = 0) :=
    hp.ev.mono fun h => by rw [h.chart_zero]; simp [v]
  have h : CJ bh n a ((f ∘ patch p) ∘ v) p := by
    exact hv.jet.comp_left ((hf.jets n).congr_point (he.mono Eq.symm)) (.const n)
  refine h.congr hp (hp.t_pos.mono fun ht => .of_forall fun q => ?_)
  change f q = f (p + t p • (t p)⁻¹ • (q - p))
  rw [smul_inv_smul₀ ht.ne', add_sub_cancel]

end AJ

/-- A quiet metric near the point: smooth, symmetric, near
Minkowski in annular jets. -/
structure Quiet (a : Hy ℝ) (g : Hy Rep) (p : Hy (V 4)) : Prop where
  pos : Ev (0 < t p)
  tiny : a ≺[bh] 1
  dev : AJ a (LR.dev g) p
  reg : Ev (ContDiffAt ℝ ∞ g p ∧ ∀ᶠ q in 𝓝 p, (g q).IsSymm)

namespace Quiet
open SmoothBranching.Extensions

variable {f g : Hy Rep}

theorem congr (hf : Quiet a f p) (he : Ev (g =ᶠ[𝓝 p] f)) : Quiet a g p where
  pos := hf.pos
  tiny := hf.tiny
  dev := hf.dev.congr (he.mono fun h => h.mono fun _ hq => congrArg (· - eta 4) hq)
  reg := by
    filter_upwards [hf.reg, he] with i hi hg
    refine ⟨hi.1.congr_of_eventuallyEq hg, ?_⟩
    filter_upwards [hi.2, hg] with q hq hq'
    rwa [hq']

theorem mono (hf : Quiet a f p) (ha : a ≲[bh] a') (ha' : a' ≺[bh] 1) :
    Quiet a' f p :=
  ⟨hf.pos, ha', hf.dev.mono ha, hf.reg⟩

private theorem pert (hf : Quiet a f p) : Pert bh a (eta 4) (f ∘ patch p) :=
  ⟨hf.tiny, hf.dev⟩

theorem near (hf : Quiet a f p) : Near (𝓝 (eta 4)) (f p) := by
  simpa only [Function.comp_apply, patch_zero] using hf.pert.near

theorem sliced (hf : Quiet a f p) : Ev (Sliced (f p)) :=
  hf.near.eventually_sliced (sliced_eta 4) (hf.reg.mono fun h => h.2.self_of_nhds)

theorem metric (hf : Quiet a f p) : Ev (Coord.IsMetricAt ∞ f p) := by
  filter_upwards [hf.reg, hf.sliced] with i hi hs
  exact ⟨hi.1, hi.2, hs.det_ne⟩

theorem small (hf : Quiet a f p) : AJ 1 f p :=
  hf.pert.small

theorem inv_dev (hf : Quiet a f p) :
    AJ a (fun q => (f q)⁻¹ - eta 4) p := by
  have h := (hf.pert.post (contDiffAt_matrix_inv (sliced_eta 4).det_ne)).dev
  simpa only [inv_eta] using! h

theorem inverse (hf : Quiet a f p) : AJ 1 (fun q => (f q)⁻¹) p :=
  (hf.pert.post (contDiffAt_matrix_inv (sliced_eta 4).det_ne)).small

protected theorem grad (hf : Quiet a f p) : AJ (a / t p) (grad f) p :=
  (hf.dev.grad hf.pos).congr (.of_forall (.of_forall fun _ => funext fun _ =>
    (pd_sub_const _).symm))

protected theorem pd (hf : Quiet a f p) (i : Fin 4) : AJ (a / t p) (pd i f) p :=
  hf.grad.jets.apply i

theorem gauge (hf : Quiet a f p) : AJ (a / t p) (LR.H f) p := by
  have h : AllJetAt bh (a / t p) (fun z => (t p)⁻¹ • LR.H (f ∘ patch p) z) 0 := by
    ajprice [hf.pert.gauge]
  apply h.congr
  refine hf.pos.mono fun ht => .of_forall fun z => ?_
  dsimp only
  rw [patch, H_affine, inv_smul_smul₀ ht.ne']
  rfl

theorem ricci_gap (hf : Quiet a f p) (hg : Quiet a' g p) (h : AJ d (f - g) p) :
    AJ (d / t p ^ 2) (ricci f - ricci g) p := by
  have hc : Couple bh a a' d (eta 4) (f ∘ patch p) (g ∘ patch p) :=
    ⟨hf.pert, hg.pert, h⟩
  have hr : AllJetAt bh (d / t p ^ 2) (fun z => (t p ^ 2)⁻¹ •
      (ricci (f ∘ patch p) - ricci (g ∘ patch p)) z) 0 := by
    ajprice [hc.ricci_gap]
  apply hr.congr
  refine hf.pos.mono fun ht => .of_forall fun z => ?_
  dsimp only
  rw [Pi.sub_apply, patch, ricci_affine, ricci_affine, ← smul_sub,
    inv_smul_smul₀ (pow_ne_zero _ ht.ne')]
  rfl

end Quiet

/-! ## The background on the leg

In shifted core coordinates. Towards the center use the fill; on
an annulus about the outgoing cone use the exterior; interpolate
between.
-/

open Canvas (emptyMetric factor phys)

def taper (p : V 4) : ℝ :=
  Real.smoothTransition (10 * (r p / t p) - 6)

section

variable [Moment]

def inner (b : Band) (u : Use) (a : Arena) := inCore b (a.orientedFill u)
def outer (b : Band) (u : Use) (a : Arena) := inCore b (a.ext u)

/-- Scalar in the Gauss identity. -/
def color (b : Band) (u : Use) (a : Arena) := a.orientedGauss u ∘ rise b

/-- The reference metric. -/
def reference (b : Band) (u : Use) (a : Arena) : Rep :=
  inner b u a + taper • (outer b u a - inner b u a)

def lambda : ℝ := -3 * m ^ 2

def defect (g : Rep) (q : V 4) := ricci g q - lambda • g q

end

/-- Intermediate time, in a wide cone. -/
structure Hub (p : Hy (V 4)) : Prop where
  time : Medium (t p)
  cap : Ev (r p ≤ 2 * t p)

/-- Intermediate time, in a wide annulus. -/
structure Rim (p : Hy (V 4)) : Prop extends Hub p where
  lo : Ev (t p / 2 ≤ r p)

theorem hub_inside (ht : Medium (t p)) (hp : LR.Good p) : Hub p :=
  ⟨ht, by aprice [costs hp]⟩

theorem Hub.rim (hp : Hub p) (hu : ret p ≲ 1) : Rim p := by
  have he : Ev (ret p = t p - r p) := .of_forall rfl
  exact ⟨hp, by aprice [hp.time, hu, he]⟩

theorem Hub.pos (hp : Hub p) : Ev (0 < t p) := hp.time.2.mono (·.1)

theorem Rim.r_pos (hp : Rim p) : Ev (0 < r p) := by aprice [hp.pos, hp.lo]

omit [Request] [Design] [Scene] in
private theorem norm_le (q : V 4) : ‖q‖ ≤ max |t q| (r q) :=
  calc
    _ = _ := (congrArg _ (tx_sp q).symm).trans (norm_tx _ _)
    _ ≤ _ := max_le_max le_rfl (norm_le_rad _)

theorem Hub.norm (hp : Hub p) : ‖p‖ ≲ t p := by
  have : Ev (‖p‖ ≤ 2 * t p) := by
    filter_upwards [hp.pos, hp.cap] with i hi hr
    rlinear [norm_le p, hi, hr]
  aprice [this]

theorem Hub.self (hp : Hub p) : AJ (t p) (fun q => q) p := by
  unfold AJ patch affine
  ajprice [hp.norm]

variable [Sparse]

theorem Hub.rise_jet (hp : Hub p) (b : Band) : AJ (m * t p) (rise b) p := by
  unfold rise tag Band.unshifted
  ajprice [hp.self, hp.time.brief]

/-! ### Central region (macro units) -/

private theorem near_central (hz : Ev (p ∈ central)) : Near (𝓝 0) p := by
  rw [near_nhds_iff]
  simp only [dist_zero_right]
  have he : Ev (‖p‖ ≤ 10^6 * r0) :=
    hz.mono fun h => (norm_le p).trans (max_le h.1 h.2)
  aprice [he, r_gap]

private theorem central_clear :
    Ev (∀ q ∈ central, q ∈ short ∧ 1 * r q < π / 2) := by
  have he : Ev (10^6 * r0 < π / 2) := by aprice [r_gap, Real.pi_pos]
  refine he.mono fun h q hq => ?_
  have hr := hq.2.trans_lt h
  rw [one_mul]
  exact ⟨⟨hq.1, hr.le⟩, hr⟩

theorem Hub.rise_size (hp : Hub p) (b : Band) :
    Ev (m * t p * 0.9 ≤ t (rise b p) ∧ t (rise b p) ≤ m * t p * 1.1 ∧
      r (rise b p) = m * r p) := by
  have e : Ev (t (rise b p) = m * (t p - b.shift) ∧ r (rise b p) = m * r p) :=
    .of_forall ⟨t_rise .., r_rise ..⟩
  aprice [e, hp.time.brief]

theorem Hub.central_near (hp : Hub p) (b : Band) :
    Ev (∀ᶠ q in 𝓝 p, rise b q ∈ central) := by
  have e : Ev (|t (rise b p)| < 10^6 * r0 ∧ r (rise b p) < 10^6 * r0) := by
    aprice [hp.rise_size b, hp.cap, hp.time.2, scales.1]
  refine e.mono fun he => ?_
  have ht : Continuous (fun q => |t (rise b q)|) := ((continuous_apply 0).comp (rise_cont b)).abs
  have hr : Continuous (fun q => r (rise b q)) :=
    (continuous_rad.comp continuous_sp).comp (rise_cont b)
  filter_upwards [ht.continuousAt.eventually (ge_mem_nhds he.1),
    hr.continuousAt.eventually (ge_mem_nhds he.2)] with q h1 h2 using ⟨h1, h2⟩

theorem Hub.central_mem (hp : Hub p) (b : Band) : Ev (rise b p ∈ central) :=
  (hp.central_near b).mono Eventually.self_of_nhds

omit [Scene] [Sparse] in
private theorem segment_central [Moment] {q : V 4} (hq : q ∈ central) :
    segment ℝ q 0 ⊆ central := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have ha' : |a| ≤ 1 := by rlinear [ha, hb, hab]
  rw [smul_zero, add_zero]
  constructor
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans hq.1
  · rw [sp_smul, rad_smul]
    exact (mul_le_of_le_one_left (rad_nonneg _) ha').trans hq.2

private theorem Hub.rise_unit (hp : Hub p) (b : Band) : AJ 1 (rise b) p :=
  (hp.rise_jet b).mono (by aprice [hp.time.brief])

private theorem Hub.from_center {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : Hy (V 4 → F)} {v : F}
    (hp : Hub p) (b : Band) (hv : Ev (f 0 = v))
    (hf : ∀ z : Hy (V 4), Ev (z ∈ central) → AllJetAt bh 1 f z) :
    AJ (m * t p) (fun q => f (rise b q) - v) p := by
  have h : AJ (1 * (m * t p)) (fun q => f (rise b q) - f 0) p := by
    refine AllJetAt.comp_sub (g := fun _ => 0) ?_ (hp.rise_unit b).jets
      (by ajprice []) (fun z hz => hf z ?_)
    · simp only [sub_zero]
      exact hp.rise_jet b
    · simp only [patch_zero] at hz
      exact ((hp.central_mem b).and hz).mono fun h => segment_central h.1 h.2
  simp only [one_mul] at h
  exact h.congr (hv.mono fun h => .of_forall fun q => congrArg (_ - ·) h.symm)

/-! ### Fill estimates -/

variable [Arenas] [ArenaAPI]

theorem Hub.color_est (hp : Hub p) (b : Band) (u : Use) :
    AJ (m * t p) (fun q => color b u arena q - 1) p :=
  hp.from_center (f := arena.orientedGauss u) b
    ((ArenaAPI.alignment u).centered.mono (·.base_b))
    (fun _ hz => ((ArenaAPI.alignment u).gauss_cost hz).mono_budget bh.base_le)

variable [Canvas.API]

omit [Arenas] [ArenaAPI] in
private theorem physical_reg (hp : Hub p) (b : Band) (g : Hy Rep)
    (hg : Ev (∀ᶠ q in 𝓝 p, Canvas.Basic 1 ∞ g (rise b q))) :
    Ev (ContDiffAt ℝ ∞ (inCore b g) p ∧ ∀ᶠ q in 𝓝 p, (inCore b g q).IsSymm) := by
  filter_upwards [hp.central_near b, hg, central_clear] with i hi hg hc
  have hr : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (phys 1 g) (rise b q) ∧ Sliced (inCore b g q) := by
    filter_upwards [hi, hg] with q h1 h2 using Canvas.API.phys_regular h2 (hc _ h1).2
  exact ⟨hr.self_of_nhds.1.comp p (cd_rise b).contDiffAt, hr.mono fun _ h => h.2.isSymm⟩

section

variable [Canvas.EmptyAPI]

private theorem fill_central (u : Use) (hp : Ev (p ∈ central)) :
    AllJetAt bh 1 (phys 1 (arena.orientedFill u)) p := by
  have h0 : AllJetAt bh 1 emptyMetric p :=
    .of_near Canvas.EmptyAPI.smooth.contDiffAt (near_central hp)
  have h1 : AllJetAt bh 1 (arena.orientedFill u - emptyMetric) p :=
    (((ArenaAPI.alignment u).fill_close ((central_clear.and hp).mono fun h =>
      (h.1 _ h.2).1)).mono (by price [])).mono_budget bh.base_le
  have h2 : AllJetAt bh 1 (arena.orientedFill u) p := by
    simpa only [Pi.sub_apply, sub_add_cancel] using h1.add h0
  have h3 : AllJetAt bh 1 (fun q => (factor 1 q ^ 2)⁻¹) p := by
    have hf : ContDiffAt ℝ ∞ (factor 1) 0 :=
      (Canvas.API.smooth_factor.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
    exact .of_near ((hf.pow 2).inv (by simp [factor])) (near_central hp)
  unfold phys
  ajprice [h2, h3]

theorem Hub.inner_quiet (hp : Hub p) (b : Band) (u : Use) :
    Quiet (m * t p) (inner b u arena) p where
  pos := hp.pos
  tiny := hp.time.brief.2.2
  dev := hp.from_center b ((ArenaAPI.alignment u).centered.mono (·.base))
    (fun _ hz => fill_central u hz)
  reg := by
    apply physical_reg hp b
    filter_upwards [hp.central_near b, (ArenaAPI.alignment u).fill_basic, central_clear]
      with i hi hf hc
    exact hi.mono fun q h => hf _ (hc _ h).1

end

omit [Canvas.API] in
private theorem inner_defect (hp : Hub p) (b : Band) (u : Use) :
    AJ ((t p)⁻¹ ^ 3) (defect (inner b u arena)) p := by
  let g : Hy Rep := phys 1 (arena.orientedFill u)
  have h : AJ m (fun q => ricci g (rise b q) + (3 : ℝ) • g (rise b q)) p := by
    apply (hp.rise_unit b).jets.comp_left
      (g := fun z => ricci g z + (3 : ℝ) • g z)
    simp only [Function.comp_apply, patch_zero]
    exact (ArenaAPI.alignment u).residual (hp.central_mem b)
  have h' : AJ ((t p)⁻¹ ^ 3)
      (fun q => m ^ 2 • (ricci g (rise b q) + (3 : ℝ) • g (rise b q))) p := by
    ajprice [h, hp.time.brief]
  apply h'.congr
  refine .of_forall (.of_forall fun q => ?_)
  change ricci (g ∘ rise b) q - lambda • g (rise b q) = _
  dsimp only
  rw [ricci_rise, lambda, neg_mul, neg_smul, sub_neg_eq_add,
    smul_add, smul_smul, mul_comm (3 : ℝ)]

/-! ### Exterior estimates -/

private theorem quiet_from_gap [Canvas.EmptyAPI] {b : Band} {u : Use} {g : Hy Rep}
    (hp : Hub p) (hg : AJ (t p)⁻¹ (g - inner b u arena) p)
    (hr : Ev (ContDiffAt ℝ ∞ g p ∧ ∀ᶠ q in 𝓝 p, (g q).IsSymm)) :
    Quiet (m * t p + (t p)⁻¹) g p where
  pos := hp.pos
  tiny := by aprice [hp.time.brief]
  dev := by
    have h : AJ (m * t p + (t p)⁻¹)
        (fun q => (g - inner b u arena) q + LR.dev (inner b u arena) q) p := by
      ajprice [hg, (hp.inner_quiet b u).dev, hp.time.brief]
    exact h.congr (.of_forall (.of_forall fun _ => (sub_add_sub_cancel _ _ _).symm))
  reg := hr

namespace Rim

section

omit [Arenas] [ArenaAPI] [Canvas.API]

private theorem ann (hp : Rim p) (b : Band) :
    Ev (rise b p ∈ central ∧ |t (rise b p)| ≤ 10 ^ 9 * r (rise b p)) ∧
      m ≺[bh] r (rise b p) := by
  have he : Ev (|t (rise b p)| ≤ 10 ^ 9 * r (rise b p)) ∧ m ≺[bh] r (rise b p) := by
    aprice [hp.rise_size b, hp.lo, hp.time.brief]
  exact ⟨(hp.central_mem b).and he.1, he.2⟩

private theorem win_transfer (hp : Rim p) (b : Band) (g : Hy Rep)
    (hg : AllJetAt bh a (g ∘ win (rise b p)) 0) :
    AJ a (g ∘ rise b) p := by
  let v : Hy (V 4 → V 4) := fun q =>
    (r (rise b p))⁻¹ • (rise b q - rise b p)
  have h : AJ 1 v p := by
    have h := hp.rise_jet b
    unfold v
    ajprice [h, h.val, (hp.rise_size b), hp.lo, hp.time.brief]
  have he : Ev ((v ∘ patch p) 0 = 0) :=
    .of_forall (by simp [v, patch_zero])
  have hv : AJ a ((g ∘ win (rise b p)) ∘ v) p :=
    h.jets.comp_left (hg.congr_point (he.mono Eq.symm))
  refine hv.congr ?_
  have hr : Ev (0 < r (rise b p)) := by
    aprice [hp.rise_size b, hp.r_pos, hp.time.brief]
  refine hr.mono fun hr => .of_forall fun q => ?_
  change g (rise b q) =
    g (rise b p + r (rise b p) • (r (rise b p))⁻¹ • (rise b q - rise b p))
  rw [smul_inv_smul₀ hr.ne', add_sub_cancel]

end

omit [Canvas.API] in
theorem outer_gap (hp : Rim p) (b : Band) (u : Use) :
    AJ (t p)⁻¹ (outer b u arena - inner b u arena) p := by
  have ha := hp.ann b
  apply (hp.win_transfer b _ ((ArenaAPI.alignment u).annular ha.1 ha.2)).mono
  aprice [hp.rise_size b, hp.lo, hp.time.brief]

omit [Canvas.API] in
theorem mass_gap (hp : Rim p) (hg : LR.Good p) (b : Band) (u : Use) :
    AJ (m + (t p)⁻¹ ^ 2)
      ((outer b u arena - inner b u arena) - massFront arena.mass ∘ rise b) p := by
  have ha := hp.ann b
  have hl : Ev (r (rise b p) / 2 ≤ t (rise b p)) := by
    aprice [hp.rise_size b, costs hg, hp.time.brief]
  have he := (ArenaAPI.alignment u).leading
    ((ha.1.and hl).mono fun h => ⟨h.1.1, h.2, le_trans (le_abs_self _) h.1.2⟩) ha.2
  apply (hp.win_transfer b _ he).mono
  aprice [hp.rise_size b, hp.lo, hp.time.brief]

omit [Canvas.API] in
private theorem outer_valid (hp : Rim p) (b : Band) (u : Use) :
    Ev (∀ᶠ q in 𝓝 p, Canvas.Valid 1 ∞ (arena.ext u) (rise b q)) := by
  have he : Ev (m * u.bottomRadius Arenas.δ < r (rise b p)) := by
    aprice [hp.rise_size b, hp.lo, hp.time.brief]
  filter_upwards [hp.central_near b, he, ArenaAPI.valid u, central_clear] with i hi hr hv hc
  have c : Continuous (fun q => r (rise b q)) :=
    (continuous_rad.comp continuous_sp).comp (rise_cont b)
  filter_upwards [hi, c.continuousAt.eventually (le_mem_nhds hr)] with q h1 h2
  exact hv _ (hc _ h1).1 h2

omit [Canvas.API] in
theorem outer_vacuum (hp : Rim p) (b : Band) (u : Use) :
    Ev (∀ᶠ q in 𝓝 p, ricci (outer b u arena) q = lambda • outer b u arena q) := by
  filter_upwards [hp.central_near b, hp.outer_valid b u, central_clear] with i hi hv hc
  filter_upwards [hi, hv] with q hq hg
  rw [outer, inCore, ricci_rise, hg.ricci (hc _ hq).2,
    one_pow, mul_one, smul_smul, mul_comm, lambda]
  rfl

theorem outer_quiet [Canvas.EmptyAPI] (hp : Rim p) (b : Band) (u : Use) :
    Quiet (m * t p + (t p)⁻¹) (outer b u arena) p := by
  apply quiet_from_gap hp.toHub (hp.outer_gap b u)
  exact physical_reg hp.toHub b _ ((hp.outer_valid b u).mono fun h => h.mono fun _ h => h.toBasic)

end Rim

/-! ### Interpolating -/

section
omit [Request] [Design] [Scene] [Sparse] [Arenas] [ArenaAPI] [Canvas.API]

theorem continuous_r : Continuous r := continuous_rad.comp continuous_sp
theorem continuous_t : Continuous t := continuous_apply 0

theorem cd_r {q : V 4} (hr : 0 < r q) : ContDiffAt ℝ ∞ r q :=
  (contDiffAt_rad (rad_pos_iff.mp hr)).comp q contDiff_sp.contDiffAt

private theorem ratio_cts {q : V 4} (ht : 0 < t q) :
    ContinuousAt (fun z => r z / t z) q :=
  continuous_r.continuousAt.div continuous_t.continuousAt ht.ne'

private theorem taper_cd {q : V 4} (ht : 0 < t q) (hr : 0 < r q) : ContDiffAt ℝ ∞ taper q := by
  have h : ContDiff ℝ ∞ t := contDiff_apply ℝ ℝ 0
  have h' := (cd_r hr).div h.contDiffAt ht.ne'
  exact Real.smoothTransition.contDiff.contDiffAt.comp q
    ((contDiffAt_const.mul h').sub contDiffAt_const)

theorem transition_jets (B : Budget) (x : Hy ℝ) :
    AllJetAt B 1 Real.smoothTransition x := by
  by_cases h : Ev (x < 0)
  · exact (show AllJetAt B 1 (fun _ => (0 : ℝ)) x by ajprice []).congr (h.mono fun h =>
      (eventually_le_nhds h).mono fun _ => Real.smoothTransition.zero_of_nonpos)
  by_cases h' : Ev (1 < x)
  · exact (show AllJetAt B 1 (fun _ => (1 : ℝ)) x by ajprice []).congr (h'.mono fun h =>
      (eventually_ge_nhds h).mono fun _ => Real.smoothTransition.one_of_one_le)
  have hx : Ev (‖x‖ ≤ 1) := by aprice [h, h']
  obtain ⟨_, he⟩ := exists_near_of_norm_le hx
  exact .of_near Real.smoothTransition.contDiff.contDiffAt he

end

section
omit [Scene] [Sparse] [Arenas] [ArenaAPI] [Canvas.API]
variable [Moment]

theorem reference_outer (b : Band) (u : Use) (a : Arena) {q : V 4} (ht : 0 < t q)
    (hr : 0.8 * t q ≤ r q) : reference b u a =ᶠ[𝓝 q] outer b u a := by
  have h : 0.7 < r q / t q := (lt_div_iff₀ ht).mpr (by rlinear [hr, ht])
  filter_upwards [(ratio_cts ht).eventually (le_mem_nhds h)] with z hz
  have hz : 0.7 ≤ r z / t z := hz
  have ht : taper z = 1 := Real.smoothTransition.one_of_one_le (by rlinear [hz])
  rw [reference, Pi.add_apply, Pi.smul_apply', ht, one_smul, Pi.sub_apply, add_sub_cancel]

theorem reference_inner (b : Band) (u : Use) (a : Arena) {q : V 4} (ht : 0 < t q)
    (hr : r q ≤ t q / 2) : reference b u a =ᶠ[𝓝 q] inner b u a := by
  have h : r q / t q < 0.6 := (div_lt_iff₀ ht).mpr (by rlinear [hr, ht])
  filter_upwards [(ratio_cts ht).eventually (ge_mem_nhds h)] with z hz
  have hz : r z / t z ≤ 0.6 := hz
  have ht : taper z = 0 := Real.smoothTransition.zero_of_nonpos (by rlinear [hz])
  rw [reference, Pi.add_apply, Pi.smul_apply', ht, zero_smul, add_zero]

end

omit [Sparse] [Arenas] [ArenaAPI] [Canvas.API] in
theorem Rim.taper_jet (hp : Rim p) : AJ 1 taper p := by
  have he : Ev (t (patch p 0) = t p ∧ r (patch p 0) = r p) :=
    .of_forall (by intro; rw [patch_zero]; exact ⟨rfl, rfl⟩)
  have hr : AJ (t p) r p := by
    unfold r
    ajprice [hp.self, hp.lo, hp.cap, hp.pos, he]
  have ht : AJ (t p) t p := hp.self.jets.apply 0
  have h : AJ 1 (fun q => 10 * (r q / t q) - 6) p := by
    ajprice [hr, ht, hp.pos, he]
  exact h.jets.comp_left (transition_jets _ _)

namespace Hub

omit [Sparse] [ArenaAPI] [Canvas.API] in
theorem rim_cases (hp : Hub p) (b : Band) (u : Use) :
    Rim p ∨ Ev (reference b u arena =ᶠ[𝓝 p] inner b u arena) := by
  by_cases h : Ev (t p / 2 ≤ r p)
  · exact .inl ⟨hp, h⟩
  exact .inr ((hp.pos.and (ev_not.mpr h)).mono fun h =>
    reference_inner _ _ _ h.1 (le_of_not_ge h.2))

omit [Canvas.API] in
theorem ref_gap (hp : Hub p) (b : Band) (u : Use) :
    AJ (t p)⁻¹ (reference b u arena - inner b u arena) p := by
  rcases hp.rim_cases b u with hr | he
  · have h : AJ (t p)⁻¹ (fun q => taper q • (outer b u arena - inner b u arena) q) p := by
      ajprice [hr.outer_gap b u, hr.taper_jet]
    exact h.congr (.of_forall (.of_forall fun _ => add_sub_cancel_left _ _))
  · have h : AJ (t p)⁻¹ (fun _ => (0 : Mat 4 4)) p := by ajprice []
    exact h.congr (he.mono fun h => h.mono fun _ hq => sub_eq_zero.mpr hq)

variable [Canvas.EmptyAPI]

theorem ref_quiet (hp : Hub p) (b : Band) (u : Use) :
    Quiet (m * t p + (t p)⁻¹) (reference b u arena) p := by
  apply quiet_from_gap hp (hp.ref_gap b u)
  rcases hp.rim_cases b u with hr | he
  · filter_upwards [(hp.inner_quiet b u).reg, (hr.outer_quiet b u).reg, hp.pos, hr.r_pos]
      with i hi ho ht hr
    refine ⟨hi.1.add ((taper_cd ht hr).smul (ho.1.sub hi.1)), ?_⟩
    filter_upwards [hi.2, ho.2] with q h1 h2 using h1.add ((h2.sub h1).smul (taper q))
  · exact ((hp.inner_quiet b u).congr he).reg

theorem ref_defect (hp : Hub p) (b : Band) (u : Use) :
    AJ ((t p)⁻¹ ^ 3) (defect (reference b u arena)) p := by
  let f : Hy Rep := inner b u arena
  let g : Hy Rep := reference b u arena
  have hd : AJ (t p)⁻¹ (g - f) p := hp.ref_gap b u
  have he : AJ ((t p)⁻¹ ^ 3) (defect f) p := inner_defect hp b u
  have hr : AJ ((t p)⁻¹ / t p ^ 2) (ricci g - ricci f) p :=
    (hp.ref_quiet b u).ricci_gap (hp.inner_quiet b u) hd
  have h : AJ ((t p)⁻¹ ^ 3)
      (fun q => (ricci g - ricci f) q + defect f q - lambda • (g - f) q) p := by
    unfold lambda
    ajprice [hd, he, hr, hp.time.brief]
  apply h.congr
  refine .of_forall (.of_forall fun q => ?_)
  change defect g q = _
  simp only [defect, Pi.sub_apply, sub_add_sub_cancel, smul_sub,
    sub_sub_sub_cancel_right]

end Hub

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek
