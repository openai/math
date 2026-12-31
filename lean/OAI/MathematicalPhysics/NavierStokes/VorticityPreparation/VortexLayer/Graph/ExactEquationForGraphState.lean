module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Graph.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Graph.CoefficientsInGraphStateEquation
public import OAI.Analysis.VectorCalculus.Identities
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FlatCoordinates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Geometry
public import OAI.Analysis.Calculus.JointSpatial.Calculus
import OAI.Analysis.VectorCalculus.Basic
import OAI.Analysis.VectorCalculus.FrechetDerivative

/-!
# Exact equation for the graph state

Paper I §§42–43; see `Graph.CoefficientsInGraphStateEquation`. We apply the Lie differentiation
identity twice in each noise direction to pull the
Laplacian. We also compute the longitude forcing and its gradient in
the frame. The result is `pull_spatial`, which puts the entire spatial
operator in frame variables (still flat labels; before changing longitude).

In the second part we change to graph longitude (`graph_change`). This
uses a second order chain rule (`gen_comp`) and the fact that the
longitude shift encoded in the state has a specific forcing (`lonTerm`),
arranged precisely so that vertical drift drops out.

Finally we apply this to the fields on a window, combining with a chain
rule in time. See `Body.Equations.graph_deriv` and
`Body.Local.deriv`. We also check the exact representation hypotheses
of the near-kernel operator (`Body.Local.trueOn`).
-/

open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter
open scoped Topology ContDiff FastVector Analysis.NormEstimates.FastNormed

namespace VorticityPreparation.VortexLayer.Graph

/-! ## Flat spatial terms -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def second (u : R3 → E) (x v : R3) : E :=
  fderiv ℝ (fderiv ℝ u) x v v

/-- Scalar spatial operator, given drift and directions for diffusion. -/
def gen (w : R3) (ds : Fin 3 → R3) (u : R3 → E) (x : R3) : E :=
  fderiv ℝ u x w + ∑ i, second u x (ds i)

lemma diff_one {x : R3} {u : R3 → E} (h : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ u x := h.differentiableAt (by decide)

lemma diff_two {x : R3} {u : R3 → E} (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (fderiv ℝ u) x :=
  (hu.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)

end

/-- First-order terms coupled between the components. -/
def mix (B : Fin 3 → Endo) (ds : Fin 3 → R3) (u : R3 → GS) (x : R3) : GS :=
  ∑ i, (2 : ℝ) • B i (fderiv ℝ u x (ds i))

namespace Slice

variable (s : Slice)

def ds (r : ℝ) (x : R3) (i : Fin 3) : R3 := s.K (s.Y r x i)

/-- Spatial operator before changing longitude. -/
def flatOp (r : ℝ) (a : Drift) (u : R3 → GS) (x : R3) : GS :=
  s.lower a (u x) + gen (s.K (s.A a.1)) (s.ds r x) u x +
    mix (s.noiseStretch r x) (s.ds r x) u x

/-! ### Noise direction -/

def e (r : ℝ) (i : Fin 3) : R3 := (r / s.f.V) • unitVec i

def along (r : ℝ) (i : Fin 3) (u : R3 → GS) (x : R3) : GS :=
  fderiv ℝ u x (s.e r i)

lemma along_eq (r : ℝ) (i : Fin 3) (u : R3 → GS) :
    s.along r i u = (r / s.f.V) • partialDeriv i u :=
  funext fun x => map_smul (fderiv ℝ u x) _ _

lemma along_sq (r : ℝ) (i : Fin 3) (u : R3 → GS) (x : R3) :
    s.along r i (s.along r i u) x =
      (r / s.f.V) ^ 2 • partialDeriv i (partialDeriv i u) x := by
  rw [along, along_eq, fderiv_const_smul_field, e, Pi.smul_apply, smul_apply, map_smul, sq,
    mul_smul]
  rfl

namespace Regular

variable {s : Slice} {M : ℝ} (h : s.Regular M) {x : R3} (hx : x ∈ s.f.dom) (r : ℝ) (i : Fin 3)

include h in
lemma rate_eq : s.f.b s.t * (r * s.rate) = r / s.f.V := by
  have hb := h.b_pos
  have hV := h.V_pos
  rw [rate]
  field_simp

include h hx

lemma smooth_noise : ContDiffAt ℝ 2 (s.noise r i) x :=
  (((h.smooth_C hx).of_le (by decide)).clm_apply contDiffAt_const).const_smul _

lemma diff_Dnoise : DifferentiableAt ℝ (s.D (s.noise r i)) x :=
  (diff_two (h.smooth_noise hx r i)).clm_comp (differentiableAt_const _)

lemma deriv_Y (v : R3) :
    LineD x (s.K v) (fun z => s.Y r z i) ((s.A.comp (s.D (s.noise r i) x)) v) :=
  (s.seed ((h.smooth_noise hx r i).differentiableAt (by decide)) v).map s.A

lemma deriv_noiseStretch (v : R3) :
    LineD x (s.K v) (fun z => s.noiseStretch r z i)
      (stretch (s.A.comp (s.D (s.D (s.noise r i)) x v))) :=
  ((s.seed (h.diff_Dnoise hx r i) v).map
    (ContinuousLinearMap.compL ℝ R3 R3 R3 s.A)).map stretch

lemma deriv_driftSq (v : R3) :
    LineD x (s.K v) (fun z => (s.driftSq r z i).1) ((s.driftSq r x i).2.1 v) :=
  ((s.seed (h.diff_Dnoise hx r i) v).ap (h.deriv_Y hx r i v)).val (add_comm _ _)

lemma T_A_C (v : R3) :
    s.T x (s.A (s.C x v)) = s.f.b s.t • v := by
  have e' : s.f.up s.t (s.C x v) = (s.T x).inverse v := by
    rw [T, s.f.inverse_col h.R_pos.ne' h.k_pos.ne']
    rfl
  rw [A, smul_apply, e', map_smul, (h.invertible hx).self_apply_inverse]

lemma T_Y : s.T x (s.Y r x i) = s.e r i := by
  rw [Y, noise, map_smul, map_smul, h.T_A_C hx, smul_smul, mul_comm, h.rate_eq, e]

lemma pull_along {u : R3 → GS} (hu : DifferentiableAt ℝ u (s.F x))
    {d} (hd : LineD x (s.ds r x i) (s.field u) d) :
    s.field (s.along r i u) x = d + s.noiseStretch r x i (s.field u x) := by
  rw [← show Lie (fun _ => s.e r i) u = s.along r i u from funext (Lie_const _ _)]
  exact h.pull_Lie hx (differentiableAt_const (s.e r i)) (h.deriv_Y hx r i)
    (fun _ hz => h.T_Y hz r i) hu hd

/-! ### Square -/

omit h hx in
private lemma collect (d e' u v : GS) (B B' : Endo) :
    (d + e' + (B v + B' u)) + B (v + B u) =
      d + (B' + B.comp B) u + e' + (2 : ℝ) • B v := by
  rw [map_add, add_apply, ContinuousLinearMap.comp_apply, two_smul]
  abel

/-- Pull a single square in the Laplacian. -/
lemma pull_square {u : R3 → GS} (hu : ContDiff ℝ 2 u) :
    let f := s.field u
    let d := s.driftSq r x i
    let n := s.ds r x i
    s.pull x ((r / s.f.V) ^ 2 • partialDeriv i (partialDeriv i u) (s.F x)) =
      fderiv ℝ f x (s.K (s.A d.1)) + d.2.2 (f x) +
        second f x n + (2 : ℝ) • s.noiseStretch r x i (fderiv ℝ f x n) := by
  intro f d n
  let y := s.Y r x i
  let B := s.noiseStretch r x i
  let B' := stretch (s.A.comp (s.D (s.D (s.noise r i)) x y))
  have inner (z) (hz : z ∈ s.f.dom) : s.field (s.along r i u) z =
      fderiv ℝ f z (s.ds r z i) + s.noiseStretch r z i (f z) :=
    h.pull_along hz r i (diff_one hu.contDiffAt)
      (Graph.seed (diff_one (h.field_reg hz hu.contDiffAt)) _)
  have hf : ContDiffAt ℝ 2 f x := h.field_reg hx hu.contDiffAt
  have hd : LineD x n (s.field (s.along r i u))
      (fderiv ℝ f x (s.K (s.A d.1)) + second f x n +
        (B (fderiv ℝ f x n) + B' (f x))) := by
    -- Differentiate the pulled identity: transport part; stretching part
    have hd1 := (Graph.seed (diff_two hf) n).ap ((h.deriv_Y hx r i y).map s.K)
    have hd2 := (h.deriv_noiseStretch hx r i y).ap (Graph.seed (diff_one hf) n)
    refine (hd1.add hd2).congr_of_eventuallyEq ?_
    filter_upwards [h.dom_open.eventually_mem hx] with z hz
    exact inner _ hz
  -- Pull the outer Lie derivative
  have hw : DifferentiableAt ℝ (s.along r i u) (s.F x) :=
    (diff_two hu.contDiffAt).clm_apply (differentiableAt_const _)
  rw [← along_sq]
  change s.field _ x = _
  rw [h.pull_along hx r i hw hd, inner _ hx]
  exact collect _ _ (f x) (fderiv ℝ f x n) B B'

end Regular

/-! ### Velocity -/

/-- Velocity drift data of a physical field. -/
def vel (V : R3 → R3) (x : R3) : Drift :=
  s.driftVel x (s.f.beta s.t x V)

/-- Full drift data with physical velocity V. -/
def total (r : ℝ) (V : R3 → R3) (x : R3) : Drift :=
  s.drift r x (s.f.beta s.t x V)

namespace Regular

variable {s : Slice} {M : ℝ} (h : s.Regular M) {x : R3} (hx : x ∈ s.f.dom)
    {V : R3 → R3} (hv : DifferentiableAt ℝ V (s.F x))

include h hx

lemma T_vel (V : R3 → R3) :
    s.T x (s.A (s.vel V x).1) = V (s.F x) := by
  change s.T x (s.A (s.C x ((s.f.b s.t)⁻¹ • V (s.F x)))) = _
  rw [h.T_A_C hx, smul_inv_smul₀ h.b_pos.ne']

include hv

lemma deriv_vel (v : R3) :
    LineD x (s.K v) (fun z => (s.vel V z).1) ((s.vel V x).2.1 v) := by
  have hb : LineD x (s.K v) (fun z => (s.f.beta s.t z V).1) ((s.f.beta s.t x V).2 v) :=
    ((h.deriv_F hx v).post hv.hasFDerivAt).scale _
  exact ((s.seed ((h.smooth_C hx).differentiableAt (by simp)) v).ap hb).val (add_comm _ _)

lemma pull_vel {u : R3 → GS} (hu : ContDiffAt ℝ 2 u (s.F x)) :
    s.pull x (Lie V u (s.F x)) =
      fderiv ℝ (s.field u) x (s.K (s.A (s.vel V x).1)) + (s.vel V x).2.2 (s.field u x) :=
  h.pull_Lie hx (Y' := s.A.comp (s.vel V x).2.1) hv
    (fun v => (h.deriv_vel hx hv v).map s.A) (fun _ hz => h.T_vel hz V) (diff_one hu)
    (Graph.seed (diff_one (h.field_reg hx hu)) _)

lemma deriv_total (r : ℝ) (v : R3) :
    LineD x (s.K v) (fun z => (s.total r V z).1) ((s.total r V x).2.1 v) := by
  simp only [total, drift, Fin.sum_univ_three]
  have d i := h.deriv_driftSq hx r i v
  exact (((d 0).add (d 1)).add (d 2)).sub (h.deriv_vel hx hv v)

end Regular

/-! ### Longitude forcing -/

namespace Regular

variable {s : Slice} {M : ℝ} (h : s.Regular M)

include h

lemma ds_eq (x : R3) (r : ℝ) (i : Fin 3) :
    s.K (s.Y r x i) = (r / s.f.V) • s.f.ax s.t (s.C x (unitVec i)) := by
  rw [Y, A, noise, smul_apply, map_smul (s.f.up s.t), smul_smul, h.rate_eq,
    map_smul, K,
    ← s.f.ax_down h.R_pos.ne', ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply (s.f.down s.t),
    s.f.down_up h.R_pos.ne' h.k_pos.ne', one_apply_eq_self]

lemma b_driftSq (x : R3) (r : ℝ) (i : Fin 3) :
    s.f.b s.t • (s.driftSq r x i).1 =
      (r / s.f.V) ^ 2 • s.f.flatPD s.t i (fun z => s.C z (unitVec i)) x := by
  let c (z) := s.C z (unitVec i)
  change s.f.b s.t • fderiv ℝ ((r * s.rate) • c) x (s.K (s.Y r x i)) = _
  rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_smul, h.rate_eq, h.ds_eq,
    map_smul, smul_smul, ← sq]
  rfl

lemma b_vel (x : R3) (V : R3 → R3) :
    s.f.b s.t • (s.vel V x).1 = s.C x (V (s.F x)) := by
  change s.f.b s.t • s.C x ((s.f.b s.t)⁻¹ • V (s.F x)) = _
  rw [map_smul, smul_inv_smul₀ h.b_pos.ne']

/-- The longitude forcing is just the vertical component of the flat drift. -/
lemma lonSrc_eq (x : R3) (r : ℝ) (V : R3 → R3) :
    s.f.lonSrc s.t ((r / s.f.V) ^ 2) V x =
      s.f.k s.t * s.A (s.total r V x).1 2 := by
  change _ = s.K (s.A (s.total r V x).1) 2
  rw [s.K_A_vert h.toFrameScales, mul_comm (s.f.b s.t), mul_assoc]
  change _ = (s.f.R s.t ^ 2)⁻¹ *
    (s.f.b s.t • ((∑ i, s.driftSq r x i).1 - (s.vel V x).1)) 2
  rw [smul_sub, h.b_vel, Prod.fst_sum, Finset.smul_sum]
  simp_rw [h.b_driftSq]
  rw [← Finset.smul_sum]
  rfl

end Regular

/-- Local agreement of scalar forcing on a neighborhood of a point, in flat labels. -/
def Forcing (r : ℝ) (V : R3 → R3) (f : R3 → ℝ) (x : R3) : Prop :=
  ∀ᶠ z in 𝓝 x, f (s.F z) =
    if s.f.fast then 0 else s.f.lonSrc s.t ((r / s.f.V) ^ 2) V z

namespace Regular

variable {s : Slice} {M : ℝ} (h : s.Regular M) {x : R3} (hx : x ∈ s.f.dom)
    {r : ℝ} {V : R3 → R3} (hv : DifferentiableAt ℝ V (s.F x))
    {f : R3 → ℝ} (hf : DifferentiableAt ℝ f (s.F x)) (hl : s.Forcing r V f x)

include h hx hv hf hl

/-- Pull the longitude forcing and its gradient together; `deriv_total`
lets us read off the gradient in the frame. -/
lemma pull_forcing :
    s.pull x (GS.pack 0 0 (f (s.F x)) (grad f (s.F x))) =
      s.lonTerm (s.total r V x) := by
  let k := if s.f.fast then 0 else s.f.k s.t
  have hval : ∀ᶠ z in 𝓝 x, f (s.F z) = k * s.A (s.total r V z).1 2 := by
    filter_upwards [hl] with z hz
    rw [hz, h.lonSrc_eq]
    unfold k
    split
    · simp
    · rfl
  have hj : transp (s.T x) (grad f (s.F x)) =
      k • transp (s.A.comp (s.total r V x).2.1) ez := by
    ext i
    rw [← dot_unitVec_right (transp _ _) i, ← dot_unitVec_right (k • _) i,
      dot_transp, dot_grad_real, dot_smul_left, dot_transp, ez, dot_unitVec_left]
    refine ((h.deriv_F hx (unitVec i)).post hf.hasFDerivAt).unique ?_
    exact ((((h.deriv_total hx hv r (unitVec i)).map s.A).map
      (EuclideanSpace.proj 2)).scale k).congr_of_eventuallyEq hval
  rw [pull_pack, Frame.state]
  change GS.pack _ _ _ ((s.f.c s.t / s.f.k s.t) • transp (s.T x) _) = _
  rw [hj, hval.self_of_nhds, smul_smul, ← mul_assoc, lonTerm]
  simp only [Frame.pullM, Frame.pullW, map_zero, smul_zero]
  unfold k
  split
  · rw [mul_zero, zero_mul, zero_smul]
    simpa using GS.pack_eta 0
  · rw [div_mul_cancel₀ _ h.k_pos.ne', GS.smul_pack, smul_zero]
    rfl

/-! ### Assembly -/

omit h hx hv hf hl in
private lemma reorder (a b c d e f g : GS) :
    (a + b + c + d) - (e + f) + g = (b - f + g) + (a - e + c) + d := by abel

/-- Spatial operator in the moving frame. Velocity is relative to the motion.
We include the forcing of longitude and its gradient; not any forcing on the
fluid fields themselves (that would give an additional source term). -/
lemma pull_spatial {u : R3 → GS} (hu : ContDiff ℝ 2 u) :
    s.pull x ((r / s.f.V) ^ 2 • coordLaplacian u (s.F x) - Lie V u (s.F x)
      + GS.pack 0 0 (f (s.F x)) (grad f (s.F x))) =
      s.flatOp r (s.total r V x) (s.field u) x := by
  rw [map_add, map_sub, h.pull_forcing hx hv hf hl,
    h.pull_vel hx hv hu.contDiffAt, coordLaplacian,
    Finset.smul_sum, map_sum, flatOp, lower, gen, mix]
  simp only [fun i => h.pull_square hx r i hu, Finset.sum_add_distrib, total, vel, drift,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_sum, Prod.snd_sum,
    map_sub, map_sum, sub_apply, sum_apply]
  exact reorder ..

end Regular
end Slice

/-! ## Graph change

Purely spatial calculation: how does the flat spatial operator relate
to the spatial operator in changed longitude?
-/

/-! ### Second order chain rule -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : R3 → E} {φ : R3 → R3} {x : R3}

lemma probe_second (h : ContDiffAt ℝ 2 u x) (v : R3) :
    LineD x v (fun y => fderiv ℝ u y v) (second u x v) :=
  (Graph.seed (diff_two h) v).map (ContinuousLinearMap.apply ℝ E v)

lemma second_comp (hu : ContDiffAt ℝ 2 u (φ x)) (hp : ContDiffAt ℝ 2 φ x) (v : R3) :
    second (u ∘ φ) x v =
      fderiv ℝ u (φ x) (second φ x v) + second u (φ x) (fderiv ℝ φ x v) := by
  refine (probe_second (hu.comp x hp) v).unique ?_
  refine (((Graph.seed (diff_one hp) v).post (diff_two hu).hasFDerivAt).ap
    (probe_second hp v)).congr_of_eventuallyEq ?_
  filter_upwards [hp.eventually (by decide),
    hp.continuousAt.eventually (hu.eventually (by decide))] with y hp' hu'
  rw [fderiv_comp _ (diff_one hu') (diff_one hp')]
  rfl

lemma gen_congr {u' : R3 → E} (he : u =ᶠ[𝓝 x] u') (w ds) :
    gen w ds u x = gen w ds u' x := by
  simp only [gen, second, he.fderiv_eq, he.fderiv.fderiv_eq]

/-- Chain rule: diffusion directions push forward by `Dφ`, drift becomes
`gen φ`. This will be used for a `φ` depending on the field itself. -/
lemma gen_comp (hu : ContDiffAt ℝ 2 u (φ x)) (hp : ContDiffAt ℝ 2 φ x) (w ds) :
    gen w ds (u ∘ φ) x =
      gen (gen w ds φ x) (fun i => fderiv ℝ φ x (ds i)) u (φ x) := by
  simp only [gen, fderiv_comp x (diff_one hu) (diff_one hp), ContinuousLinearMap.comp_apply,
    second_comp hu hp, Finset.sum_add_distrib, map_add, map_sum, add_assoc]

lemma gen_shift (hu : ContDiffAt ℝ 2 u x) (L : E →L[ℝ] R3) (w ds) :
    gen w ds (fun y => y + L (u y)) x =
      w + L (gen w ds u x) := by
  let ψ (y) := y + L (u y)
  have hp : ContDiffAt ℝ 2 ψ x := contDiffAt_id.add (L.contDiff.comp_contDiffAt x hu)
  have hd {z} (hz : ContDiffAt ℝ 2 u z) (v) :
      fderiv ℝ ψ z v = v + L (fderiv ℝ u z v) :=
    DFunLike.congr_fun
      ((hasFDerivAt_id z).add (L.hasFDerivAt.comp z (diff_one hz).hasFDerivAt)).fderiv v
  have hs (v) : second ψ x v = L (second u x v) := by
    refine (probe_second hp v).unique ?_
    refine (((probe_second hu v).map L).const_add v).congr_of_eventuallyEq ?_
    filter_upwards [hu.eventually (by decide)] with z hz
    exact hd hz v
  change gen w ds ψ x = _
  simp only [gen, hd hu, hs, map_add, map_sum, add_assoc]

end

/-! ### Longitude cancellation -/

namespace Slice

variable (s : Slice)

/-- Longitude shift vector from state value. -/
def shiftL : GS →L[ℝ] R3 :=
  ((s.f.k s.t / s.f.c s.t) • GS.s).smulRight ez

lemma shiftL_apply (u : GS) :
    s.shiftL u = (s.f.k s.t / s.f.c s.t * GS.s u) • ez := rfl

lemma shiftL_stretch (B : Mat 3 3) (u : GS) : s.shiftL (stretch B u) = 0 := by
  simp [shiftL_apply, stretch_apply]

lemma shiftL_mix (r : ℝ) (f : R3 → GS) (x : R3) :
    s.shiftL (mix (s.noiseStretch r x) (s.ds r x) f x) = 0 := by
  simp only [mix, noiseStretch, map_sum, map_smul, shiftL_stretch, smul_zero,
    Finset.sum_const_zero]

lemma shiftL_driftSq (r : ℝ) (x : R3) (i : Fin 3) (u : GS) :
    s.shiftL ((s.driftSq r x i).2.2 u) = 0 := by
  simp only [driftSq, noiseStretch, add_apply, ContinuousLinearMap.comp_apply, map_add,
    shiftL_stretch, add_zero]

lemma shiftL_lower (r : ℝ) (x : R3) (β : R3 × Mat 3 3) (u : GS) :
    s.shiftL (s.lower (s.drift r x β) u) =
      s.shiftL (s.lonTerm (s.drift r x β)) := by
  simp only [lower, drift, Prod.snd_sub, Prod.snd_sum, sub_apply, sum_apply, map_add, map_sub,
    map_sum, shiftL_driftSq, Finset.sum_const_zero, driftVel, shiftL_stretch, sub_zero, zero_add]

variable {M : ℝ} (h : FrameScales s.f s.t M)
    (r : ℝ) (x : R3) (β : R3 × Mat 3 3)
    {φ : R3 → R3} {f : R3 → GS}
    (hf : ContDiffAt ℝ 2 f x)
    (hφ : ∀ y, φ y = y + s.shiftL (f y))

include h hf hφ in
/-- The vertical perturbation drift in the operator on the left
has disappeared from the speed on the right (when using graph longitude).
Instead we add exactly the shift vector of the **flat** operator. -/
lemma gen_shift_cancel :
    let a := s.drift r x β
    gen (s.K (s.A a.1)) (s.ds r x) φ x =
      vertScale (s.f.d s.t) (s.speed a) + s.shiftL (s.flatOp r a f x) := by
  intro a
  rw [funext hφ, gen_shift hf, flatOp, map_add, s.shiftL_mix, add_zero, map_add,
    s.shiftL_lower, s.speed_eq h a, add_assoc]
  rfl

lemma coeff_act (u : GS) (g : R3 → GS) (y : R3) :
    let a := s.drift r x β
    let K' := vertScale (s.f.d s.t)
    let ds' := fun i => K' (s.dir r x u i)
    (s.coeff r x u β).act (s.f.d s.t) g y =
      s.lower a u + gen (K' (s.speed a)) ds' g y + mix (s.noiseStretch r x) ds' g y := by
  rw [Principal.act]
  dsimp only
  rw [Finset.sum_add_distrib, ← add_assoc, gen, ← add_assoc (s.lower _ _)]
  rfl

include h hf hφ

/-- Spatial operator change. The last term will be matched by a time-chain term. -/
lemma graph_change {g : R3 → GS} (hg : ContDiffAt ℝ 2 g (φ x))
    (he : f =ᶠ[𝓝 x] g ∘ φ)
    (hj : ∀ v, fderiv ℝ φ x (s.K v) = s.K (s.f.J s.t (f x) v)) :
    let A := s.flatOp r (s.drift r x β) f x
    A = (s.coeff r x (f x) β).act (s.f.d s.t) g (φ x) +
      fderiv ℝ g (φ x) (s.shiftL A) := by
  intro A
  have hp : ContDiffAt ℝ 2 φ x := by
    rw [funext hφ]
    exact contDiffAt_id.add (s.shiftL.contDiff.comp_contDiffAt x hf)
  let ds' := fun i => fderiv ℝ φ x (s.ds r x i)
  have hm : mix (s.noiseStretch r x) (s.ds r x) f x =
      mix (s.noiseStretch r x) ds' g (φ x) := by
    rw [mix, he.fderiv_eq, fderiv_comp _ (diff_one hg) (diff_one hp)]
    rfl
  have hd : (fun i => vertScale (s.f.d s.t) (s.dir r x (f x) i)) = ds' :=
    funext fun i => (s.dir_eq h r x _ i).trans (hj _).symm
  change s.lower _ _ + gen _ _ _ _ + mix _ _ _ _ = _
  rw [hm, gen_congr he, gen_comp hg hp, s.gen_shift_cancel h r x β hf hφ, s.coeff_act, hd]
  rw [gen, map_add, gen, add_right_comm (fderiv ℝ g _ _) (fderiv ℝ g _ _),
      ← add_assoc (s.lower _ _)]
  exact add_right_comm _ _ _

end Slice

/-! ## Application to the equation -/

/-! ### Packed physical fields -/

private lemma project_rhs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : GS →L[ℝ] E) (ν : ℝ) (v : R3 → R3) (src : GS)
    {u : R3 → GS} {x : R3} (hu : ContDiffAt ℝ 2 u x) :
    L (ν • coordLaplacian u x - Lie v u x + src) =
      ν • coordLaplacian (fun y => L (u y)) x -
        (advect v (fun y => L (u y)) x + L (stretch (fderiv ℝ v x) (u x))) + L src := by
  rw [coordLaplacian_clm _ hu, Lie, map_add, map_sub, map_smul, map_add,
    advect_clm v L (diff_one hu), advect_eq_fderiv]

namespace Body

def raw (b : Body) (t : ℝ) (x : R3) : GS :=
  GS.pack (b.m t x) (b.w t x) (b.δ t x) (grad (b.δ t) x)

def forcing (b : Body) (t : ℝ) (x : R3) : GS :=
  GS.pack (b.fm t x) (b.fw t x) (b.fδ t x) (grad (b.fδ t) x)

/-- The source remaining after longitude terms are taken into account. -/
def src (b : Body) (p : Window) (t : ℝ) (x : R3) : GS :=
  p.state t x (b.fm t (p.F t x)) (b.fw t (p.F t x)) 0 0

namespace Equations

variable {p : Window} {I : Set ℝ} {b : Body} {g : ℝ → R3 → GS}
    (h : b.Equations p I g)

include h

lemma reg_raw : SpatialContDiffOn 2 b.raw (I ×ˢ univ) := by
  let L := sharpCLM 3
  have hj : SpatialContDiffOn 2 (fun t => grad (b.δ t)) (I ×ˢ univ) :=
    (h.reg_δ.fderiv (by decide)).postcomp L L.contDiff
  exact (h.reg_m.prodMk (h.reg_w.prodMk
    ((h.reg_δ.of_le (by decide)).prodMk hj))).postcomp GS.packL GS.packL.contDiff

/-- All physical fields together, with full sources. -/
lemma dt_raw {t} (ht : t ∈ I) (x : R3) :
    HasDerivWithinAt (fun τ => b.raw τ x)
      (b.ν t • coordLaplacian (b.raw t) x - Lie (b.v t) (b.raw t) x + b.forcing t x)
      (I ∩ Ici t) t := by
  have hm := (h.imp x).deriv t ht
  have hw := (h.vort x).deriv t ht
  have hs := (h.passive x).deriv t ht
  have hj := (h.gradient x).deriv t ht
  have hu := h.reg_raw.smooth (x := x) ⟨ht, mem_univ _⟩
  refine (pack_deriv hm hw hs hj).congr_deriv ?_
  apply GS.block_ext <;>
    rw [project_rhs _ _ _ _ hu] <;>
    simp only [stretch_apply, raw, forcing, GS.m_pack, GS.w_pack, GS.s_pack, GS.j_pack,
      lieOne, jacobian_eq_fderiv, add_zero]
  rw [lieTwo, h.div t ht, Pi.zero_apply, zero_smul, add_zero, lieBracket,
    advect_eq_fderiv (b.w t), ← sub_eq_add_neg]

end Equations
end Body

private lemma lie_motion {v H : R3 → R3} {x : R3}
    (hv : DifferentiableAt ℝ v x) (hH : DifferentiableAt ℝ H x)
    (u : R3 → GS) (a b : GS) :
    a - Lie v u x + b + fderiv ℝ u x (H x) + stretch (fderiv ℝ H x) (u x) =
    a - Lie (v - H) u x + b := by
  rw [Lie, Lie, Pi.sub_apply, fderiv_sub hv hH, map_sub, map_sub, sub_apply]
  abel

/-! ### Regularity and kinematics of a window -/

abbrev slice (p : Window) (t : ℝ) := Slice.mk p.toFrame t

variable {p : Window} {I : Set ℝ} {G M : ℝ} (hw : WinBounds p I G M)
    {t : ℝ} (ht : t ∈ I)

section
include hw ht

lemma regular_slice : (slice p t).Regular M where
  toFrameScales := hw.scales t ht
  dom_open := hw.dom_open
  smooth hx := hw.smooth.smooth ⟨ht, hx⟩
  smooth_C hx := hw.toIsChart.cx_inverse_L.smooth ⟨ht, hx⟩
  invertible hx := mat_isInvertible.mpr ((p.det_col hw.toIsChart ht hx).trans_ne
    (hw.scales t ht).k_pos.ne')

lemma deforming_slice : (slice p t).Deforming (I ∩ Ici t) :=
  (slice p t).deforming (fun hf => hw.R_deriv hf t ht) (hw.scales t ht).R_pos

end

/-! ### Flat equation -/

namespace Body

lemma pulled_eq (b : Body) (p : Window) (t : ℝ) :
    b.pulled p t = (slice p t).field (b.raw t) := by
  funext x
  rw [Slice.field, raw, Slice.pull_pack]
  rfl

lemma forcing_split (b : Body) (t : ℝ) (y : R3) :
    b.forcing t y = GS.pack 0 0 (b.fδ t y) (grad (b.fδ t) y) +
      GS.pack (b.fm t y) (b.fw t y) 0 0 := by
  rw [forcing, GS.add_pack, zero_add, zero_add, add_zero, add_zero]

lemma s_src (b : Body) (p : Window) (t : ℝ) (x : R3) :
    GS.s (b.src p t x) = 0 := by
  simp [src, Frame.state]

/-- Scaled physical perturbation velocity and derivative. -/
def beta (b : Body) (p : Window) (t : ℝ) (x : R3) : Vel :=
  p.beta t x (b.v t - b.H t)

/-- Rate in the flat operator (before damping and residual sources). -/
def rate (b : Body) (p : Window) (t r : ℝ) (x : R3) : GS :=
  let s := slice p t
  s.flatOp r (s.drift r x (b.beta p t x)) (b.pulled p t) x

include hw ht in
lemma shift_eq (b : Body) (x : R3) :
    b.shift p t x = x + (slice p t).shiftL (b.pulled p t x) := by
  simp only [shift, Slice.shiftL_apply, slice, pulled, Frame.readState, Frame.state, GS.s_pack]
  rw [← mul_assoc, div_mul_div_cancel₀ (hw.scales t ht).c_pos.ne',
    div_self (hw.scales t ht).k_pos.ne', one_mul]

namespace Equations

variable {b : Body} {g : ℝ → R3 → GS} (h : b.Equations p I g)
    {x : R3} (hx : x ∈ box p.w p.B 5)
    {r : ℝ} (hr : b.ν t = (r / p.V) ^ 2)

include hw ht h hx

/-- Differentiate in moving frame, before expressing the spatial terms. -/
lemma dt_pull :
    let y := p.F t x
    HasDerivWithinAt (fun τ => b.pulled p τ x)
      ((slice p t).pull x
        (b.ν t • coordLaplacian (b.raw t) y - Lie (b.v t - b.H t) (b.raw t) y + b.forcing t y)
        - p.damp t (b.pulled p t x)) (I ∩ Ici t) t := by
  simp only [pulled_eq]
  have hx' : x ∈ p.dom := hw.sub (box_mono (by norm_num) hx)
  have hchain := (h.reg_raw.of_le (by decide)).chain ht univ_mem
    (mem_of_superset self_mem_nhdsWithin inter_subset_left)
    (h.motion t ht x hx') (h.dt_raw ht _)
  have hpull := (deforming_slice hw ht).time_pull (regular_slice hw ht) hx'
    (h.linearized t ht x hx') hchain
  refine hpull.congr_deriv ?_
  rw [lie_motion (h.reg_v t ht _) (h.reg_H t ht _)]
  rfl

include hr

/-- Pull to flat labels in the moving frame. -/
lemma dt_flat :
    HasDerivWithinAt (fun τ => b.pulled p τ x)
      (b.rate p t r x + b.src p t x - p.damp t (b.pulled p t x)) (I ∩ Ici t) t := by
  let s := slice p t
  have hx' : x ∈ p.dom := hw.sub (box_mono (by norm_num) hx)
  have hs := regular_slice hw ht
  have hf : s.Forcing r (b.v t - b.H t) (b.fδ t) x := by
    filter_upwards [box_nhds hx (show (5 : ℝ) < 6 by norm_num)] with z hz
    simpa only [hr] using h.lon t ht z hz
  refine (h.dt_pull hw ht hx).congr_deriv ?_
  rw [hr, forcing_split, ← add_assoc, map_add,
    hs.pull_spatial hx' ((h.reg_v t ht _).sub (h.reg_H t ht _)) (h.reg_fδ t ht _) hf
      (h.reg_raw.contDiff ht),
    Slice.pull_pack, rate, pulled_eq]
  rfl

/-- On the shift, scaling changes cancel the damping in `dt_flat`. -/
lemma dt_shift :
    HasDerivWithinAt (fun τ => b.shift p τ x)
      ((slice p t).shiftL (b.rate p t r x)) (I ∩ Ici t) t := by
  have ha := GS.s.hasFDerivAt.comp_hasDerivWithinAt t (h.dt_flat hw ht hx hr)
  have hk := (deforming_slice hw ht).shift_rate (regular_slice hw ht)
  refine ((((hk.mul ha).smul_const ez).const_add x).congr
    (fun τ hτ => b.shift_eq hw hτ.1 x) (b.shift_eq hw ht x)).congr_deriv ?_
  rw [Slice.shiftL_apply, map_sub, map_add, s_src, (slice p t).damp_s]
  congr 1
  simp only [slice, Function.comp_apply]
  ring

/-! ### Graph equation -/

omit hr in
lemma jac (v : R3) :
    fderiv ℝ (b.shift p t) x ((slice p t).K v) =
      (slice p t).K (p.J t (b.pulled p t x) v) := by
  cases hf : p.fast
  · have hd := (h.reg_δ.contDiff ht).differentiable (by decide) (p.F t x)
    have hF := hw.toIsChart.diff ht (hw.sub (box_mono (by norm_num) hx))
    exact p.fderiv_shiftVert hf (hw.scales t ht).R_pos hd hF _ (GS.j_pack ..) _
  · have : b.shift p t = id := by
      funext z
      simp [shift, h.fastδ hf t ht]
    simp [this, Frame.J, hf]

/-- Derivative at the shifted point (`x` flat, `y` graph). Since we know
the derivative of the shifted point itself, as well as that of `g`
along it, the chain rule gives existence of this derivative; its
value then follows by `Slice.graph_change`. -/
lemma graph_deriv {y} (he : b.shift p t x = y) (hy : y ∈ box p.w p.B 4) :
    HasDerivWithinAt (fun τ => g τ y)
      (((slice p t).coeff r x (g t y) (b.beta p t x)).act (p.d t) (g t) y +
        b.src p t x - p.damp t (g t y)) (I ∩ Ici t) t := by
  subst y
  have hx' : x ∈ box p.w p.B 6 := box_mono (by norm_num) hx
  rw [h.encode t ht x hx']
  refine ((h.regular.of_le (by decide)).chain_iff (g := fun τ => b.shift p τ x) ht
    (box_nhds hy (by norm_num)) (mem_of_superset self_mem_nhdsWithin inter_subset_left)
    (h.dt_shift hw ht hx hr) _).mp ?_
  have hf : ContDiffAt ℝ 2 (b.pulled p t) x := by
    rw [pulled_eq]
    exact (regular_slice hw ht).field_reg (hw.sub (box_mono (by norm_num) hx))
      (h.reg_raw.contDiff ht).contDiffAt
  have hg := h.regular.smooth ⟨ht, box_mono (by norm_num) hy⟩
  have heq : b.pulled p t =ᶠ[𝓝 x] g t ∘ b.shift p t := by
    filter_upwards [box_nhds hx (show (5 : ℝ) < 6 by norm_num)] with z hz
    exact (h.encode t ht z hz).symm
  have ha := (slice p t).graph_change (hw.scales t ht) r x (b.beta p t x)
    hf (b.shift_eq hw ht) hg heq (h.jac hw ht hx)
  refine ((h.dt_flat hw ht hx hr).congr
    (fun τ hτ => h.encode τ hτ.1 x hx') (h.encode t ht x hx')).congr_deriv ?_
  rw [sub_add_eq_add_sub, add_right_comm _ (b.src p t x) (fderiv ℝ _ _ _)]
  exact congrArg (fun a => a + b.src p t x - p.damp t (b.pulled p t x)) ha

end Equations
end Body

/-! ### Decode on a smaller box -/

variable (hM : 2 ≤ M)

section
include hw ht hM

lemma c_margin (hf : p.fast = false) : M ≤ p.c t / 4 := by
  have hs := hw.scales t ht
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  calc
    M * 4 ≤ M * M ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hs.M_pos.le
      exact (show (4 : ℝ) ≤ 2 ^ 2 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) hM _)
    _ = M ^ 3 := (pow_succ' M 2).symm
    _ ≤ M ^ 100 := pow_le_pow_right₀ hs.M_one (by decide)
    _ ≤ p.c t := hs.c_large hf

lemma flat_mem {x : R3} (hx : x ∈ box p.w p.B 4)
    {u : GS} (hu : ‖u‖ ≤ M) :
    p.flat t x u ∈ box p.w p.B 5 := by
  cases hf : p.fast
  · have hs := hw.scales t ht
    have hz : |-GS.s u / p.c t| ≤ 1 := by
      rw [abs_div, abs_neg, abs_of_pos hs.c_pos, div_le_one hs.c_pos]
      exact (GS.norm_slots u).2.2.1.trans (hu.trans ((c_margin hw ht hM hf).trans
        (div_le_self hs.c_pos.le (by norm_num))))
    have hkb : p.k t ≤ p.B := by simpa [Frame.k, hf] using hw.B_large t ht
    have he : p.flat t x u = x + (p.k t * (-GS.s u / p.c t)) • ez := by
      rw [Frame.flat, ite_eq_right (by simp [hf]), sub_eq_add_neg, ← neg_smul]
      congr 2
      ring
    rw [he, show (5 : ℝ) = 4 + 1 by norm_num]
    exact box_shift hs.k_pos hkb hx hz
  · rw [Frame.flat, ite_eq_left hf]
    exact box_mono (by norm_num) hx

end

/-- Differential of an inverse in conjugated units. -/
private lemma backward {φ ψ : R3 → R3} {x : R3} {K J : Mat 3 3}
    (hp : DifferentiableAt ℝ φ (ψ x)) (hq : DifferentiableAt ℝ ψ x)
    (hi : φ ∘ ψ =ᶠ[𝓝 x] id) (hk : K.det ≠ 0)
    (hj : ∀ v, fderiv ℝ φ (ψ x) (K v) = K (J v)) (v : R3) :
    fderiv ℝ ψ x (K v) = K (J.inverse v) := by
  let A := fderiv ℝ φ (ψ x)
  let B := fderiv ℝ ψ x
  have h₁ : A.comp B = ContinuousLinearMap.id ℝ R3 := by
    simpa only [fderiv_comp _ hp hq, fderiv_id] using hi.fderiv_eq (𝕜 := ℝ)
  have ha : A.det ≠ 0 := by
    have hd : (ContinuousLinearMap.id ℝ R3).det = 1 := LinearMap.det_id
    exact left_ne_zero_of_mul (show A.det * B.det ≠ 0 by
      rw [← det_comp_clm, h₁, hd]; exact one_ne_zero)
  have hjd : J.det ≠ 0 := by
    have h₂ : A.comp K = K.comp J := by ext u : 1; exact hj u
    exact right_ne_zero_of_mul (show K.det * J.det ≠ 0 by
      rw [← det_comp_clm, ← h₂, det_comp_clm]; exact mul_ne_zero ha hk)
  apply (mat_isInvertible.mpr ha).injective
  change A (B (K v)) = fderiv ℝ φ _ _
  rw [hj, (mat_isInvertible.mpr hjd).self_apply_inverse]
  exact DFunLike.congr_fun h₁ (K v)

namespace Body.Local

variable {b : Body} {g : ℝ → R3 → GS} {ρ E : ℝ} {root : ℝ → ℝ} {far : ℝ → R3 → Vel}
    (h : b.Local p I ρ E M root far g)

include hw ht hM h

lemma flat5 {x : R3} (hx : x ∈ box p.w p.B 4) :
    p.flat t x (g t x) ∈ box p.w p.B 5 :=
  flat_mem hw ht hM hx (h.sup t ht x (box_mono (by norm_num) hx))

/-- The exact equation in graph variables. -/
lemma deriv {x : R3} (hx : x ∈ box p.w p.B 4) :
    let y := p.flat t x (g t x)
    HasDerivWithinAt (fun τ => g τ x)
      (((slice p t).coeff (root t) y (g t x) (b.beta p t y)).act (p.d t) (g t) x +
        b.src p t y - p.damp t (g t x)) (I ∩ Ici t) t :=
  h.toEquations.graph_deriv hw ht (h.flat5 hw ht hM hx) (h.viscosity t ht)
    (h.decode t ht x (box_mono (by norm_num) hx)) hx

/-- The representation needed to identify velocity in the graph operator.
In particular this includes an inverse derivative (`backward`).
We only need `shift ∘ ψ = id` near each point for that, where `ψ` maps
to flat labels. -/
lemma trueOn :
    Near.TrueOn p.toFrame t (b.m t) (b.w t) (g t) (box p.w p.B 4) := by
  let ψ (x) := p.flat t x (g t x)
  have hg {x} (hx : x ∈ box p.w p.B 4) :=
    diff_one (h.regular.smooth ⟨ht, box_mono (by norm_num) hx⟩)
  have hm {x} (hx : x ∈ box p.w p.B 4) := h.sup t ht x (box_mono (by norm_num) hx)
  have heq {x} (hx : x ∈ box p.w p.B 4) : b.pulled p t (ψ x) = g t x := by
    have hy := h.flat5 hw ht hM hx
    unfold ψ
    rw [← h.encode t ht _ (box_mono (by norm_num) hy),
      h.decode t ht x (box_mono (by norm_num) hx)]
  constructor
  · exact fun _ hx => (hg hx).continuousAt.continuousWithinAt
  · exact fun hf _ hx => (GS.norm_slots _).2.2.1.trans ((hm hx).trans (c_margin hw ht hM hf))
  · exact fun hf _ hx => (GS.norm_slots _).2.2.2.trans ((hm hx).trans (c_margin hw ht hM hf))
  · intro x hx
    have hy : ψ x ∈ box p.w p.B 5 := h.flat5 hw ht hM hx
    have hq : DifferentiableAt ℝ ψ x := by
      unfold ψ Frame.flat
      split
      · exact differentiableAt_id
      · exact differentiableAt_id.sub
          (((GS.s.differentiableAt.comp x (hg hx)).const_mul _).smul_const _)
    have hp : DifferentiableAt ℝ (b.shift p t) (ψ x) := by
      have hδ := (h.reg_δ.contDiff ht).differentiable (by decide)
      have hF := hw.toIsChart.diff ht (hw.sub (box_mono (by norm_num) hy))
      exact differentiableAt_id.add (((hδ _).comp _ hF).smul_const _)
    refine ⟨_, hq.hasFDerivAt, backward hp hq ?_ ?_ ?_⟩
    · filter_upwards [box_nhds hx (show (4 : ℝ) < 5 by norm_num)] with z hz
      exact h.decode t ht z hz
    · rw [det_vertScale]; exact (hw.scales t ht).k_pos.ne'
    · rw [← heq hx]
      exact h.toEquations.jac hw ht hy
  · intro x hx y
    rw [← heq hx]
    exact GS.m_pack ..
  · intro x hx y
    rw [← heq hx]
    exact GS.w_pack ..

end Body.Local
end VorticityPreparation.VortexLayer.Graph

end

end OAI.MathematicalPhysics.NavierStokes
