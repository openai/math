module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage.Reel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.StageLamp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Installing a radial chart from inverse coordinates (PRS I.D)

We use EF tags described as functions of the Cartesian position,
retaining radial angles. We install the Cartesian `Lamp` (metric
and normalized brightness datum), work out regularity in parameters
and verify the field equations via the display criterion.

The first-derivative key to the installation is a polar co-frame:
differentials of the EF coordinates, followed by angular differential
in any rotated basis. Thus we get frame and arc conditions compatible
with the forward-panel description.

We use also Minkowski patches (including near axes) and the compatibility
criterion via the flat panel.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage.Glass

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Sphere Ultra
open Real (exp)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped Stage.Notation FastInstances FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.Extensions

def ray (x : V 4) := dir (sp x)

variable {x : V 4} {f : V 4 → ℝ × ℝ} {g : SO} {k : ℕ∞ω}

lemma ne (hx : sp x ≠ 0) : x ≠ 0 := by rintro rfl; simp at hx

lemma ray_cd (hx : sp x ≠ 0) : ContDiffAt ℝ k ray x :=
  link contDiff_sp.contDiffAt (contDiffAt_dir hx)

lemma ray_d (hx : sp x ≠ 0) : DifferentiableAt ℝ ray x :=
  (ray_cd hx).differentiableAt_one

lemma angle (hx : sp x ≠ 0) : ∃ g : SO, g.ang = ray x :=
  SO.exists_ang (rad_dir hx)

lemma section_angle (k) (hx : sp x ≠ 0) :
    ∃ g : V 4 → SO, ContDiffAt ℝ k (fun y => (g y).1) x ∧
      ∀ᶠ y in 𝓝 x, (g y).ang = ray y := by
  obtain ⟨a, e⟩ := angle hx
  have d : 1 + a.ang ⬝ᵥ ray x ≠ 0 := by rw [← e, SO.dot_ang]; norm_num
  refine ⟨fun y => a * SO.r (a.proj (ray y)), ?_, ?_⟩
  · exact contDiffAt_const.matrix_mul (link (link (ray_cd hx) (SO.contDiffAt_proj a d))
      SO.contDiff_r.contDiffAt)
  · filter_upwards [continuous_sp.continuousAt.eventually_ne hx,
      (continuousAt_const.add (continuousAt_const.dotProduct
        (ray_d hx).continuousAt)).eventually_ne d] with y hy hd
    exact SO.param_proj _ (rad_dir hy) hd

/-- Rows of tag derivative followed by angular derivative in frame `g`. -/
def co (f : V 4 → ℝ × ℝ) (x : V 4) (g : SO) : Mat 4 4 :=
  Matrix.toLin'.symm <| packCLE.toLinearEquiv.toLinearMap.comp <|
    (fderiv ℝ f x).toLinearMap.prod
    ((g.upᵀ).mulVecLin.comp (fderiv ℝ ray x).toLinearMap)

lemma co_apply (f x g v) :
    co f x g *ᵥ v =
      packCLE (fderiv ℝ f x v, g.upᵀ *ᵥ fderiv ℝ ray x v) := by
  rw [← Matrix.toLin'_apply, co, LinearEquiv.apply_symm_apply]
  rfl

def frame (f : V 4 → ℝ × ℝ) (x : V 4) (g : SO) := (co f x g)⁻¹

lemma frame_rel {h : SO} (e : g.ang = h.ang) :
    frame f x h = frame f x g * angBlock (g.rel h) := by
  have d : co f x h = angBlock ((g.rel h)ᵀ) * co f x g := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, co_apply, co_apply, packCLE_apply, packCLE_apply,
      angBlock_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, SO.up_mul_rel e]
  have m : angBlock (g.rel h)ᵀ * angBlock (g.rel h) = 1 := by
    rw [← angBlock_mul, SO.ortho_rel e, angBlock_one]
  rw [frame, d, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv m]
  rfl

lemma frame_det : (frame f x g).det ≠ 0 ↔ (co f x g).det ≠ 0 := by
  simp [frame]

/-- The (for fixed sign) open condition that enables radial installation. -/
def Ready (f : V 4 → ℝ × ℝ) (x : V 4) (q a σ : ℝ) : Prop :=
  sp x ≠ 0 ∧ ∃ g : SO, g.ang = ray x ∧ ∃ G, View G (frame f x g) q a σ

/-- Correct installation of a Lamp at a point. -/
def Picture (f : V 4 → ℝ × ℝ) (x : V 4) (q a σ : ℝ) (p : ℝ → ℝ) (L : Lamp) : Prop :=
  sp x ≠ 0 ∧ ∀ g : SO, g.ang = ray x → L.Seen x (frame f x g) q a σ p

variable {q a σ : ℝ} {p : ℝ → ℝ} {L : Lamp}

lemma Ready.make (r : Ready f x q a σ) (p) : ∃ L, Picture f x q a σ p L := by
  obtain ⟨hx, g, e, G, h⟩ := r
  let L := Lamp.make x (frame f x g) q a σ p
  have w : L.mat = G := (Lamp.frame_make h.toFrameEq.det h.pos).unique h.toFrameEq
  rw [← w] at h
  refine ⟨L, hx, fun u a => ?_⟩
  rw [frame_rel (e.trans a.symm)]
  exact (Lamp.seen_make (ne hx) h).ortho (SO.ortho_rel (e.trans a.symm))

namespace Picture

variable (h : Picture f x q a σ p L)
include h

lemma ready : Ready f x q a σ := by
  obtain ⟨g, e⟩ := angle h.1
  exact ⟨h.1, g, e, _, (h.2 g e).toView⟩

lemma unique {L' : Lamp} (k : Picture f x q a σ p L') : L = L' := by
  obtain ⟨g, e⟩ := angle h.1
  exact (h.2 g e).unique (k.2 g e)

lemma profile : Render.Gas.Profile 1 L.root :=
  (angle h.1).elim fun g e => (h.2 g e).profile

end Picture

lemma frame_congr {f' : V 4 → ℝ × ℝ} (e : f =ᶠ[𝓝 x] f') :
    frame f x = frame f' x := by
  funext g; unfold frame co; rw [e.fderiv_eq]

section scaling

variable {c : ℝ}

private lemma dilate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V 4 → E) (d : DifferentiableAt ℝ f (c • x)) (v) :
    c • fderiv ℝ f (c • x) v = fderiv ℝ (fun y => f (c • y)) x v := by
  have m := d.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
  rw [← map_smul]; exact (DFunLike.congr_fun m.fderiv v).symm

lemma ray_scale (hc : 0 < c) (x) : ray (c • x) = ray x := by
  rw [ray, sp_smul, dir_smul hc]; rfl

lemma Picture.scale (h : Picture f x q a σ p L) (hc : 0 < c)
    {f' : V 4 → ℝ × ℝ} {b : ℝ × ℝ} (d : DifferentiableAt ℝ f' (c • x))
    (e : ∀ᶠ y in 𝓝 x, f' (c • y) = f y + b) :
    Picture f' (c • x) q (c ^ 2 * a) σ (fun z => c * p z) L := by
  have n : sp (c • x) ≠ 0 := by rw [sp_smul]; exact smul_ne_zero hc.ne' h.1
  refine ⟨n, fun g k => ?_⟩
  have C : c • co f' (c • x) g = co f x g := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [Matrix.smul_mulVec, co_apply, co_apply, ← map_smul, Prod.smul_mk, ← Matrix.mulVec_smul,
      dilate f' d, dilate ray (ray_d n), funext (ray_scale hc), EventuallyEq.fderiv_eq e,
      fderiv_add_const]
  have A : c • frame f x g = frame f' (c • x) g := by
    rw [frame, ← C, mat_inv_real_smul, smul_inv_smul₀ hc.ne']; rfl
  rw [← A]
  exact (h.2 g (k.trans (ray_scale hc x))).scale hc

lemma jac_scale {M N : V 4 → V 4} (hc : 0 < c)
    (d : DifferentiableAt ℝ N (c • x)) (e : ∀ᶠ y in 𝓝 x, N (c • y) = c • M y) :
    jacmat N (c • x) = jacmat M x := by
  apply Matrix.ext_of_mulVec_single
  intro i
  apply smul_right_injective _ hc.ne'
  dsimp only
  rw [jacmat_mulVec, jacmat_mulVec, dilate _ d, show fderiv ℝ _ x = fderiv ℝ (c • M) x
    from EventuallyEq.fderiv_eq e, fderiv_const_smul_field]
  rfl

end scaling

/-! ## Polar frames and local inversion -/

private def polar (f : V 4 → ℝ × ℝ) (g : SO) (x : V 4) :=
  packCLE (f x, g.upᵀ *ᵥ ray x)

private lemma polar_cd (hx : sp x ≠ 0) (d : ContDiffAt ℝ k f x) (g) :
    ContDiffAt ℝ k (polar f g) x :=
  link (d.prodMk (contDiffAt_const.matrix_mulVec (ray_cd hx))) packCLE.contDiff.contDiffAt

private lemma polar_deriv (hx : sp x ≠ 0) (d : DifferentiableAt ℝ f x) (g v) :
    fderiv ℝ (polar f g) x v = co f x g *ᵥ v := by
  rw [co_apply]
  exact DFunLike.congr_fun (packCLE.hasFDerivAt.comp x (d.hasFDerivAt.prodMk
    (g.upᵀ.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp x (ray_d hx).hasFDerivAt))).fderiv v

lemma up (hx : sp x ≠ 0) (e : g.ang = ray x) (v : V 4) :
    g.up *ᵥ (g.upᵀ *ᵥ fderiv ℝ ray x v) = fderiv ℝ ray x v := by
  apply SO.up_down
  rw [show ray = dir ∘ sp from rfl, fderiv_comp x (differentiableAt_dir hx)
      (show DifferentiableAt ℝ sp x from contDiff_sp.contDiffAt.differentiableAt_one),
    ContinuousLinearMap.comp_apply, fderiv_dir hx, ← show g.ang = dir (sp x) from e,
    dotProduct_smul, dotProduct_sub, dotProduct_smul, SO.dot_ang, smul_eq_mul,
    smul_eq_mul, mul_one, sub_self, mul_zero]

lemma render {M : V 4 → V 4} {P : Panel}
    (hx : sp x ≠ 0) (e : g.ang = ray x) (d : DifferentiableAt ℝ f x)
    (dp : DifferentiableAt ℝ (Function.uncurry P.point) (f x, g.ang))
    (m : ∀ᶠ y in 𝓝 x, M y = P.point (f y) (ray y)) :
    jacmat M x = P.frame (f x) g * co f x g := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [jacmat_mulVec, ← Matrix.mulVec_mulVec, co_apply, packCLE_apply, P.frame_mulVec dp,
    up hx e]
  rw [e] at dp ⊢
  have h := HasFDerivAt.comp (g := Function.uncurry P.point) x dp.hasFDerivAt
    (d.hasFDerivAt.prodMk (ray_d hx).hasFDerivAt)
  exact DFunLike.congr_fun (h.congr_of_eventuallyEq
    (show M =ᶠ[𝓝 x] _ from m)).fderiv _

/-- If also given a panel rendering the inverse map, the two frame
formulas coincide. -/
lemma render_id {P : Panel}
    (hx : sp x ≠ 0) (e : g.ang = ray x) (d : DifferentiableAt ℝ f x)
    (dp : DifferentiableAt ℝ (Function.uncurry P.point) (f x, g.ang))
    (m : ∀ᶠ y in 𝓝 x, P.point (f y) (ray y) = y) :
    frame f x g = P.frame (f x) g :=
  Matrix.inv_eq_left_inv
    ((render (M := id) hx e d dp (m.mono fun _ k => k.symm)).symm.trans jacmat_id)

private lemma hemisphere {y z : V 3} (hy : rad y = 1) (hz : rad z = 1)
    (ay : 0 < g.ang ⬝ᵥ y) (az : 0 < g.ang ⬝ᵥ z)
    (e : g.upᵀ *ᵥ y = g.upᵀ *ᵥ z) : y = z := by
  have h := g.decomp (y - z)
  rw [Matrix.mulVec_sub, e, sub_self, Matrix.mulVec_zero, zero_add] at h
  have b : (y - z) ⬝ᵥ (y + z) = 0 := by
    rw [rad_eq_one] at hy hz
    rw [sub_dotProduct, dotProduct_add, dotProduct_add, hy, hz, dotProduct_comm y, add_comm, sub_self]
  rw [← h, smul_dotProduct, dotProduct_add, smul_eq_mul] at b
  rw [(mul_eq_zero.mp b).resolve_right (add_pos ay az).ne', zero_smul] at h
  exact sub_eq_zero.mp h.symm

private lemma local_inv (hx : sp x ≠ 0) (c : ContDiffAt ℝ 3 f x)
    (det : (co f x g).det ≠ 0) :
    ∃ b, ContDiffAt ℝ 3 b (polar f g x) ∧
      (∀ᶠ y in 𝓝 x, b (polar f g y) = y) ∧
      (∀ᶠ z in 𝓝 (polar f g x), polar f g (b z) = z) := by
  have n : (3 : ℕ∞ω) ≠ 0 := by decide
  let L := (fderiv ℝ (polar f g) x).toLinearMap
  have i : Function.Injective L := by
    intro u v k
    apply mulVec_injective_iff_det_ne.mpr det
    rw [← polar_deriv hx (c.differentiableAt n), ← polar_deriv hx (c.differentiableAt n)]
    exact k
  let e :=
    (LinearEquiv.ofBijective L ⟨i, LinearMap.injective_iff_surjective.mp i⟩).toContinuousLinearEquiv
  let a := polar_cd hx c g
  have d : HasFDerivAt (polar f g) (e : _ →L[ℝ] _) x := (a.differentiableAt n).hasFDerivAt
  have h := a.hasStrictFDerivAt' d n
  exact ⟨_, a.to_localInverse d n, h.eventually_left_inverse, h.eventually_right_inverse⟩

/-- Manufacture such a panel by local inversion. -/
private lemma panel (hx : sp x ≠ 0) (e : g.ang = ray x)
    (d : ContDiffAt ℝ 3 f x) (det : (frame f x g).det ≠ 0) :
    ∃ P : Panel, P.atFrame (f x) g = x ∧ P.RegularAt 3 (f x) g ∧
      ∀ᶠ z in 𝓝 (center4 (f x)), f (P.map g z) = head2 z ∧
        (g * SO.r (tail2 z)).ang = ray (P.map g z) ∧
        P.frame (head2 z) (g * SO.r (tail2 z)) = frame f (P.map g z) (g * SO.r (tail2 z)) := by
  obtain ⟨b, c, l, r⟩ := local_inv hx d (frame_det.mp det)
  let pack (s : (ℝ × ℝ) × V 3) := packCLE (s.1, g.upᵀ *ᵥ s.2)
  let P : Panel := ⟨fun t y => b (pack (t, y))⟩
  have a : P.atFrame (f x) g = x := by rw [Panel.atFrame, e]; exact l.self_of_nhds
  have cp : ContDiff ℝ 3 pack :=
    packCLE.contDiff.comp (contDiff_fst.prodMk (contDiff_const.matrix_mulVec contDiff_snd))
  have n : (3 : ℕ∞ω) ≠ 0 := by decide
  have dp : ContDiffAt ℝ 3 (Function.uncurry P.point) (f x, g.ang) := by
    rw [e]
    exact link (x := (f x, ray x)) (g := b) cp.contDiffAt c
  have l' : ∀ᶠ y in 𝓝 x, P.point (f y) (ray y) = y := l
  have reg : P.RegularAt 3 (f x) g :=
    ⟨dp, by rwa [← render_id hx e (d.differentiableAt n) (dp.differentiableAt n) l']⟩
  refine ⟨P, a, reg, ?_⟩
  let N := 𝓝 (center4 (f x))
  have s : Tendsto (fun z => (head2 z, g.param (tail2 z))) N (𝓝 (f x, g.ang)) := by
    simpa only [head2_center4, tail2_center4, SO.param_zero, Function.comp_apply] using
      (((contDiff_head2 (k := 1)).prodMk ((g.contDiff_param).comp contDiff_tail2)).continuous.tendsto
        (center4 (f x)))
  have u := cp.continuous.continuousAt.tendsto.comp s
  rw [e] at u
  have y : Tendsto (P.map g) N (𝓝 x) := by
    simpa only [Panel.map_center4, a] using reg.map.continuousAt.tendsto
  have m : ∀ᶠ v in 𝓝 g.ang, 0 < g.ang ⬝ᵥ v :=
    (continuousAt_const.dotProduct continuousAt_id).eventually
      (lt_mem_nhds (by simp only [id_eq, g.dot_ang, zero_lt_one]))
  filter_upwards [s.eventually (dp.eventually (by decide)), u.eventually r,
    y.eventually (eventually_eventually_nhds.mpr l'),
    y.eventually (d.eventually (by decide)),
    y.eventually (continuous_sp.continuousAt.eventually_ne hx),
    y.eventually ((ray_d hx).continuousAt.eventually (e ▸ m)),
    s.eventually (continuousAt_snd.eventually m)]
    with z dp r l d hy by' bz
  have pair : (f (P.map g z), g.upᵀ *ᵥ ray (P.map g z)) =
      (head2 z, g.upᵀ *ᵥ (g * SO.r (tail2 z)).ang) := packCLE.injective r
  obtain ⟨h, k⟩ := Prod.mk.inj pair
  rw [← e] at by'
  have w := hemisphere (rad_dir hy) (SO.rad_ang _) by' bz k
  refine ⟨h, w.symm, ?_⟩
  rw [← h]
  refine (render_id hy w.symm (d.differentiableAt n) ?_ l).symm
  rw [h]
  exact dp.differentiableAt n

/-! ## Field equations -/

def area (p : Pulse) (t : ℝ × ℝ) := (exp (-t.1) / p.R t) ^ 2

def beam (p : Pulse) (t : ℝ × ℝ) (z : ℝ) := exp (-t.1) * p.f t z

/-- Radial picture reading from a pulse in central EF variables
(ν=1). -/
abbrev Shows (f : V 4 → ℝ × ℝ) (x : V 4) (p : Pulse) (σ : ℝ) :=
  Picture f x (p.q (f x)) (area p (f x)) σ (beam p (f x))

open Render.Gas

def mat (J : V 4 → Lamp) (y) := (J y).mat
def root (J : V 4 → Lamp) (y) := (J y).root

structure Laws (J : V 4 → Lamp) (x : V 4) : Prop where
  profile : Profile 1 (root J x)
  ricci : Coord.ricci (mat J) x = tensor (mat J x) (promote 1 (root J) x ^ 2)
  liouville (p : V 3) : p ≠ 0 → liouville (mat J) (promote 1 (root J)) x p = 0

variable {J : V 4 → Lamp}

/-- Field equations. As in `Lamp.play`, but with a panel that
only works for angles near the chosen ray. -/
lemma laws [DisplayAPI] {n : ℕ} {p : Pulse} {Z}
    (d : ContDiffAt ℝ 3 f x) (hn : 2 ≤ n)
    (s : ∀ᶠ t in 𝓝 (f x), Tape.At n Z p t)
    (h : ∀ᶠ y in 𝓝 x, Shows f y p σ (J y)) : Laws J x := by
  have r := h.self_of_nhds
  obtain ⟨g, e⟩ := angle r.1
  obtain ⟨P, a, k, w⟩ := panel r.1 e d (r.2 g e).toFrameEq.det
  have y : Tendsto (P.map g) (𝓝 (center4 (f x))) (𝓝 x) := by
    simpa only [Panel.map_center4, a] using k.map.continuousAt.tendsto
  have b := (s.self_of_nhds.regular.mono hn).toBaseRegular
  have nz := s.self_of_nhds.positive.R_pos.ne'
  have hd : Display 2 P p.physical (mat J) 1 (promote 1 (root J)) (f x) g := by
    refine ⟨le_rfl, k, b.physical, σ, fun z => exp (-(head2 z).1) / p.R (head2 z), ?_, ?_⟩
    · have h' : ContDiffAt ℝ ((2 : ℕ) : ℕ∞ω) head2 (center4 (f x)) := contDiff_head2.contDiffAt
      exact h'.fst.neg.exp.div (link h' (by simpa using b.cd_R)) (by simpa)
    · filter_upwards [w, y.eventually h,
        y.eventually (d.continuousAt.eventually s)] with z w h s
      dsimp only
      rw [w.2.2, ← w.1]
      let k := h.2 _ w.2.1
      refine ⟨?_, k.toView, k.arc.congr (fun _ _ => (p.physical_f _ _).symm)⟩
      change 1 = _ * (exp _ * p.R _)
      rw [mul_comm (exp _) (p.R _), ← mul_assoc, div_mul_cancel₀ _ s.positive.R_pos.ne',
        ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have sol : ∀ᶠ t in 𝓝 (f x), p.physical.Solves 0 t :=
    s.mono fun _ v => v.solves.physical ((v.regular.mono ((by decide : 1 ≤ 2).trans hn)).toBaseRegular)
  have idm : exposed (mat J) 1 = mat J := by funext z; simp [exposed]
  exact ⟨r.profile, by
      simpa only [idm, a] using (hd.physical (mul_ne_zero (Real.exp_ne_zero _) nz) sol).ricci,
    by simpa only [a] using hd.facts.transport sol.self_of_nhds.toLaw⟩

/-! ## Minkowski patches -/

/-- Correct Minkowski installation from the given map. -/
structure Pale (M : V 4 → V 4) (x : V 4) (L : Lamp) : Prop where
  det : (jacmat M x).det ≠ 0
  mat : L.mat = pull (eta 4) (jacmat M x)
  dark : L.root = 0

variable {M : V 4 → V 4}

lemma Pale.make (d : (jacmat M x).det ≠ 0) : ∃ L, Pale M x L :=
  ⟨⟨EAlg.ten _, 0⟩, d, EAlg.mat_ten_of_isSymm
    (lorentz_pull_iff.mpr ⟨lorentz_eta 4, d⟩).isSymm, rfl⟩

lemma Pale.unique {L' : Lamp} (h : Pale M x L) (k : Pale M x L') : L = L' :=
  Lamp.ext (h.mat.trans k.mat.symm) (h.dark.trans k.dark.symm)

lemma laws_pale [CurvatureAPI] (d : ContDiffAt ℝ 3 M x)
    (h : ∀ᶠ y in 𝓝 x, Pale M y (J y)) : Laws J x := by
  have a := lorentz_eta 4
  have e : Coord.IsMetricAt 2 (fun _ => eta 4) (M x) :=
    ⟨contDiffAt_const, .of_forall (fun _ => a.isSymm), a.det_ne⟩
  have vac : Coord.ricci (mat J) x = 0 := by
    rw [Coord.ricci_congr (show mat J =ᶠ[𝓝 x] Coord.pullback M (fun _ => eta 4)
      from h.mono fun _ w => w.mat),
      e.ricci_pullback d h.self_of_nhds.det, Coord.ricci_const]
    simp [Coord.pullback, pull]
  have dark : ∀ᶠ y in 𝓝 x, root J y = 0 := h.mono fun _ w => w.dark
  exact ⟨by rw [dark.self_of_nhds]; exact Profile.zero, (Lamp.vacuum dark vac).ricci,
    fun _ k => (Lamp.vacuum dark vac).liouville k⟩

lemma garden_frame (hx : sp x ≠ 0) (e : g.ang = ray x) (d : DifferentiableAt ℝ f x)
    (m : ∀ᶠ y in 𝓝 x, M y = garden.point (f y) (ray y))
    (hy : (f x).2 ≠ 0) (det : (frame f x g).det ≠ 0) :
    FrameEq (pull (eta 4) (jacmat M x)) (frame f x g) (Pulse.flat.q (f x))
      (area Pulse.flat (f x)) := by
  let w := view_garden hy g
  refine ⟨w.pos, ?_⟩
  rw [← pull_mul, render hx e d (smooth_garden hy _).differentiableAt_one m,
    frame, mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (frame_det.mp det)),
    mul_one]
  exact w.eqn

/-- Compatibility: the radial installation on a flat region is
also a Minkowski installation. -/
lemma pale_of_flat (d : DifferentiableAt ℝ f x)
    (m : ∀ᶠ y in 𝓝 x, M y = garden.point (f y) (ray y))
    (hy : (f x).2 ≠ 0) (h : Shows f x Pulse.flat σ L) : Pale M x L := by
  obtain ⟨g, e⟩ := angle h.1
  let w := h.2 g e
  have j := garden_frame h.1 e d m hy w.toFrameEq.det
  refine ⟨(lorentz_pull_iff.mp j.lorentz).2, w.toFrameEq.unique j, w.dark ?_⟩
  intro z hz
  simp [beam, Pulse.f, Pulse.flat]

/-! ## Joint regularity -/

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {z : E} {x : E → V 4} {L : E → Lamp} {v : E → V 3}

private lemma plus (n : ℕ) : (n : ℕ∞ω) + 1 ≤ (↑(n + 1 : ℕ) : ℕ∞ω) := by simp

private lemma mat_cd {A : E → Mat 4 4}
    (h : ∀ u, ContDiffAt ℝ n (fun t => A t *ᵥ u) z) : ContDiffAt ℝ n A z := by
  refine contDiffAt_matrix.mpr fun i j => ?_
  have m := h (Pi.single j 1)
  simp only [Matrix.mulVec_single_one] at m
  exact contDiffAt_pi.mp m i

lemma pale_soft {M : E → V 4 → V 4}
    (h : ∀ᶠ t in 𝓝 z, Pale (M t) (x t) (L t))
    (c : ContDiffAt ℝ (n + 1 : ℕ) (Function.uncurry M) (z, x z))
    (cx : ContDiffAt ℝ n x z) : Lamp.Soft n L v z := by
  have a : ContDiffAt ℝ n (fun t => jacmat (M t) (x t)) z := by
    refine mat_cd fun u => ?_
    simp only [jacmat_mulVec]
    exact (c.fderiv cx (plus n)).clm_apply contDiffAt_const
  refine ⟨Lamp.cd_metric_iff.mpr (((a.matrix_transpose.matrix_mul contDiffAt_const).matrix_mul
    a).congr_of_eventuallyEq (h.mono fun _ p => p.mat)), ?_⟩
  exact contDiffAt_const.congr_of_eventuallyEq (h.mono fun _ p => congrFun p.dark _)

/-- Regularity in families for radial installation. -/
lemma shows_soft {f : E → V 4 → ℝ × ℝ} {S : Strip} {F : ℝ → Tape} {s : E → ℝ} {i}
    (h : ∀ᶠ t in 𝓝 z, Shows (f t) (x t) ((F (s t)).center i) σ (L t))
    (c : ContDiffAt ℝ (n + 1 : ℕ) (Function.uncurry f) (z, x z))
    (cx : ContDiffAt ℝ (n + 1 : ℕ) x z) (cv : ContDiffAt ℝ n v z)
    (j : Tape.Joint F S (n + 1)) (cs : ContDiffAt ℝ (n + 1 : ℕ) s z)
    (m : f z (x z) ∈ (F (s z)).zone i S) : Lamp.Soft n L v z := by
  have l := Nat.cast_le (α := ℕ∞ω) |>.mpr (Nat.le_succ n)
  let T (t) := f t (x t)
  have ct : ContDiffAt ℝ (n + 1 : ℕ) T z := link (contDiffAt_id.prodMk cx) c
  have b := (j.ready _).center m
  have data := j.center cs ct (contDiffAt_const (c := (0 : ℝ))) m
  let expT := (ct.fst.neg.exp.of_le l)
  obtain ⟨g, cd, e⟩ := section_angle n h.self_of_nhds.1
  refine Lamp.soft (Sphere.Stage.nat_le_top _) (A := fun t => frame (f t) (x t) (g (x t)))
    (σ := σ) (f := fun t => beam ((F (s t)).center i) (T t)) ?_ (cx.of_le l) cv ?_
    (data.1.of_le l) ((expT.div (data.2.1.of_le l) b.positive.R_pos.ne').pow 2) ?_
  · filter_upwards [h, cx.continuousAt.eventually e] with t p e using p.2 _ e
  · unfold frame
    have det := frame_det.mp (h.self_of_nhds.2 _ e.self_of_nhds).toFrameEq.det
    refine ContDiffAt.matrix_inv (mat_cd fun u => ?_) det
    simp only [co_apply]
    have r := (ray_cd h.self_of_nhds.1).fderiv_right (plus n)
    exact link
      (((c.fderiv (cx.of_le l) (plus n)).clm_apply contDiffAt_const).prodMk
        ((link (cx.of_le l) (SO.contDiffAt_up cd)).matrix_transpose.matrix_mulVec
          ((link (cx.of_le l) r).clm_apply contDiffAt_const))) packCLE.contDiff.contDiffAt
  · refine (Lamp.Density.pulse (Z := 4 * S.Z) ?_ ?_).mul_left expT
    · intro u cu
      exact link (contDiffAt_id.prodMk cu)
        ((j.center (link contDiffAt_fst cs) (link contDiffAt_fst ct)
          contDiffAt_snd m).2.2.of_le l)
    · filter_upwards [(cs.prodMk ct).continuousAt.eventually
        ((j.zone_open i).mem_nhds m)] with t m
      exact ((j.ready _).center m).support

end Smooth

/-! ## Stability -/

section Stability

variable {X : Hy (V 4)} {F : Hy (V 4 → ℝ × ℝ)} {Q A : Hy ℝ}

lemma near_matrix {U : Hy (Mat 4 4)} {u : Mat 4 4}
    (h : ∀ v : V 4, U *ᵥ v ⇒ₒ u *ᵥ v) : U ⇒ₒ u := by
  refine tendsto_matrix.mpr fun i j => ?_
  have m := h (Pi.single j 1)
  simp only [Matrix.mulVec_single_one] at m
  exact tendsto_pi_nhds.mp m.tendsto i

lemma near_jac {N : Hy (V 4 → V 4)}
    (h : ∀ v : V 4, fderiv ℝ N X v ⇒ₒ fderiv ℝ M x v) :
    jacmat N X ⇒ₒ jacmat M x := by
  refine near_matrix fun v => ?_
  simp only [jacmat_mulVec]
  exact h v

lemma near_det {U : Hy (Mat 4 4)} {u : Mat 4 4}
    (h : U ⇒ₒ u) (ne : u.det ≠ 0) : Ev (U.det ≠ 0) :=
  Near.ev_ne h.tendsto.matrix_det (.const _) ne

lemma near_pull {U V' : Hy (Mat 4 4)} {u v : Mat 4 4}
    (h : U ⇒ₒ u) (k : V' ⇒ₒ v) : pull U V' ⇒ₒ pull u v :=
  (k.tendsto.matrix_transpose.matrix_mul h.tendsto).matrix_mul k.tendsto

private lemma near_co (hx : sp x ≠ 0) (k : X ⇒ₒ x)
    (d : ∀ v : V 4, fderiv ℝ F X v ⇒ₒ fderiv ℝ f x v) :
    ∃ g : SO, g.ang = ray x ∧ ∃ G : Hy SO, Ev (G.ang = ray X) ∧ co F X G ⇒ₒ co f x g := by
  obtain ⟨u, c, e⟩ := section_angle 0 hx
  refine ⟨u x, e.self_of_nhds, u X, k.tendsto.eventually e, near_matrix fun v => ?_⟩
  have r := ((ray_cd hx).fderiv_right (plus 0)).clm_apply (contDiffAt_const (c := v))
  simp only [co_apply]
  exact ((d v).prodMk (k.map_nhds
    ((SO.contDiffAt_up c).matrix_transpose.matrix_mulVec r).continuousAt)).map_nhds
    packCLE.continuous.continuousAt

/-- Close input first derivatives and radial metric values ensure
a viable installation, tracking at the metric level. No tracking of gas
required. -/
lemma Picture.stable (h : Picture f x q a σ p L) (k : X ⇒ₒ x)
    (d : ∀ v : V 4, fderiv ℝ F X v ⇒ₒ fderiv ℝ f x v)
    (hq : Q ⇒ₒ q) (ha : A ⇒ₒ a) :
    Ev (Ready F X Q A σ) ∧
    ∀ (P : Hy (ℝ → ℝ)) (H : Hy Lamp), Ev (Picture F X Q A σ P H) →
      H.mat ⇒ₒ L.mat := by
  obtain ⟨g, e, G, E, C⟩ := near_co h.1 k d
  let v := h.2 g e
  have det := v.toFrameEq.det
  have fr : frame F X G ⇒ₒ frame f x g :=
    C.tendsto.matrix_inv (frame_det.mp det)
  let U : Hy (Mat 4 4) := pull (A • baseMat Q) (frame F X G)⁻¹
  have u : U ⇒ₒ L.mat := also
    (near_pull (Near.smul ha
      (hq.map_nhds (contDiff_baseMat (k := 0)).continuous.continuousAt))
      (fr.tendsto.matrix_inv det)) v.toFrameEq.unpack.symm
  refine ⟨?_, fun _ _ b => u.congr ((b.and E).mono fun r => (r.1.2 _ r.2).toFrameEq.unpack.symm)⟩
  have b : Ev (FrameEq U (frame F X G) Q A) := by
    filter_upwards [near_det fr det, (Near.const _).ev_lt ha v.pos] with _ det pos
    refine ⟨pos, ?_⟩
    unfold U
    rw [← pull_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det), pull_one]
  have s := u.tendsto.eventually_sliced v.sliced (b.mono fun r => r.lorentz.isSymm)
  have o := (Near.const (0 : ℝ)).ev_lt ((Near.const σ).mul (fr.tendsto.matrix_elem 0 1)) v.orient
  filter_upwards [b, s, o, E, (k.map_nhds continuous_sp.continuousAt).ev_ne (.const _) h.1]
    with _ b s o e n using ⟨n, G, e, U, b, s, v.sign, o⟩

lemma Pale.stable (h : Pale M x L) {N : Hy (V 4 → V 4)}
    (d : ∀ v : V 4, fderiv ℝ N X v ⇒ₒ fderiv ℝ M x v) :
    Ev ((jacmat N X).det ≠ 0) ∧
    ∀ H : Hy Lamp, Ev (Pale N X H) → H.mat ⇒ₒ L.mat :=
  ⟨near_det (near_jac d) h.det, fun _ b =>
    (also (near_pull (.const _) (near_jac d)) h.mat.symm).congr (b.mono fun r => r.mat.symm)⟩

end Stability

/-! ## Double-null comparison

Two radial installations with opposite orientation. We hypothesize
abstract DN differentials and a matching area factor and packet.
Then both install the same Lamp. The calculation goes through an
intermediate angular frame supplemented by `ds` and `H(ds-dt)`:
the passage to this frame only needs a triangular radial gauge
change. Once in this frame each side is related to the other by
the usual swap transformation.
-/

section DN

private def dial (q H b : ℝ) := blocks b 0 (q * b - H * b⁻¹) b⁻¹ 1

variable {H b : ℝ} {A : Mat 4 4}

private lemma dial_inv (hb : 0 < b) :
    (dial q H b)⁻¹ = blocks b⁻¹ 0 (-(q * b - H * b⁻¹)) b 1 := by
  apply Matrix.inv_eq_left_inv
  rw [dial, blocks_mul]
  simp [hb.ne']
  convert blocks_one_eq using 2
  ring

private lemma dial_pull (hb : 0 < b) :
    pull (baseMat q) (dial q H b) = baseMat H := by
  rw [baseMat, baseMat, dial, pull, transpose_blocks, blocks_mul, blocks_mul]
  simp [hb.ne']
  congr 1
  field_simp
  ring

private lemma dial_momentum (hb : 0 < b) (w : V 2) :
    momentum (A * dial q H b) H σ w =
      b • momentum A q σ (b⁻¹ • w) := by
  have e : (dial q H b)⁻¹ᵀ *ᵥ arcCov H w = b • arcCov q (b⁻¹ • w) := by
    rw [dial_inv hb, transpose_blocks, Matrix.transpose_one, arcCov, arcCov, blocks_mulVec,
      Matrix.one_mulVec, smul_pack4, smul_inv_smul₀ hb.ne', smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    congr 1
    · field_simp; ring
    · ring
  rw [momentum, momentum, outCov_mul_right, e, outCov_smul, sp_smul]

private lemma dial_pole (hb : 0 < b) :
    pole (A * dial q H b) σ = b⁻¹ • pole A σ := by
  have e : (dial q H b)⁻¹ᵀ *ᵥ poleCov = b⁻¹ • poleCov := by
    rw [dial_inv hb, transpose_blocks, poleCov, blocks_mulVec, smul_pack4]
    simp
  rw [pole, pole, outCov_mul_right, e, outCov_smul, sp_smul]

private lemma dial_time (hb : 0 < b) (w : 0 < σ * A 0 1) :
    0 < σ * (A * dial q H b) 0 1 := by
  have e : (A * dial q H b).col 1 = b⁻¹ • A.col 1 := by
    rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec,
      single_pack4_one, dial, blocks_mulVec, ← Matrix.mulVec_smul, smul_pack4]
    simp
  change 0 < σ * (A * dial q H b).col 1 0
  rw [e, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  exact mul_pos (inv_pos.mpr hb) w

private lemma dial_seen (w : L.Seen x A q a σ p) (hb : 0 < b) (H) :
    L.Seen x (A * dial q H b) H a σ (fun z => p (z / b)) := by
  refine ⟨⟨⟨w.pos, ?_⟩, w.sliced, w.sign, dial_time hb w.orient⟩, w.ne, w.profile, ?_, ?_⟩
  · rw [pull_mul, w.eqn, smul_pull, dial_pull hb]
  · intro c hc v
    rw [dial_momentum hb, smul_smul, w.arc.arc (mul_pos hc hb), rad_smul,
      abs_of_pos (inv_pos.mpr hb), mul_assoc, mul_inv_cancel_left₀ hb.ne', ← div_eq_inv_mul]
  · intro c hc
    rw [dial_pole hb, smul_smul, w.arc.radial (mul_pos hc (inv_pos.mpr hb))]

variable {s t : V 4 → ℝ}

/-- Derivative of EF map factorizes via DN co-frame (`s` and `t`
the differentials here). -/
def DN (f : V 4 → ℝ × ℝ) (x : V 4) (q H b : ℝ) (s t : V 4 → ℝ) : Prop :=
  0 < b ∧ ∀ v, fderiv ℝ f x v = (b * s v, q * (b * s v) - (H / b) * t v)

private def canonical (f : V 4 → ℝ × ℝ) (x : V 4) (g : SO) (q H b : ℝ) :=
  (dial q H b)⁻¹ * co f x g

private lemma DN.canonical_val (d : DN f x q H b s t) (g : SO) (v : V 4) :
    canonical f x g q H b *ᵥ v = pack4 (s v) (H * (s v - t v)) (g.upᵀ *ᵥ fderiv ℝ ray x v) := by
  rw [canonical, ← Matrix.mulVec_mulVec, co_apply, d.2, dial_inv d.1, packCLE_apply, blocks_mulVec]
  simp only [zero_mul, add_zero, Matrix.one_mulVec, inv_mul_cancel_left₀ d.1.ne']
  congr 1
  have := d.1
  field_simp
  ring

private lemma Picture.canonical_seen (w : Picture f x q a σ p L)
    (hb : 0 < b) (H) (e : g.ang = ray x) :
    L.Seen x (canonical f x g q H b)⁻¹ H a σ (fun z => p (z / b)) := by
  rw [canonical, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv]
  · exact dial_seen (w.2 g e) hb H
  · simp [dial, det_blocks, hb.ne']

/-- Two installations agree given DN matching data. -/
lemma Picture.dn_unique {f'} {q' a' σ' b' : ℝ} {p' L'}
    (w : Picture f x q a σ p L) (d : DN f x q H b s t)
    (w' : Picture f' x q' a' σ' p' L') (d' : DN f' x q' H b' t s)
    (pos : 0 < H) (opp : σ' = -σ) (area : a' = a)
    (packet : ∀ z, 0 < z → p' ((2 * H / z) / b') = p (z / b)) : L = L' := by
  subst σ' a'
  obtain ⟨g, e⟩ := angle w.1
  have swap : canonical f' x g q' H b' = swapFrame H * canonical f x g q H b := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← Matrix.mulVec_mulVec, d.canonical_val, d'.canonical_val, swapFrame_mulVec]
    congr 1
    · field_simp; ring
    · ring
  have v := w'.canonical_seen d'.1 H e
  rw [swap, Matrix.mul_inv_rev, inv_swapFrame] at v
  exact ((w.canonical_seen d.1 H e).swap pos packet).unique v

end DN

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage.Glass
