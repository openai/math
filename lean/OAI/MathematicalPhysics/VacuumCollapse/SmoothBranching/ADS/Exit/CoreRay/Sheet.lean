module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIRetain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPier
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManForward
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereGlobal

/-!
# Producing the null sheet from an optical function

Ordinary-real geometry for the core marker in ADd3, ADl.

Flow along an optical function from the marker cut back to the
initial spherical section. We will know that this is possible through
the physical side of the stopped solution, with no breakdown, and
that at the initial slice we do land in the right section.
To construct `Ray.Sail` we also need *all* angles there, and need
an actual immersed sheet carrying the angles.

The immersion comes directly from the reverse flow: if a variation
on the sheet is stationary, the corresponding variation of the
marker endpoint is null (pure change of stopping time). This forces
the angular variation to be zero by spacelikeness.
For the global parametrization, our map on angles from marker to
initial section becomes a local diffeomorphism and hence is a
diffeomorphism; we then use its inverse to relabel throughout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.CoreRay

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Function Eikonal Ray
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-! ## Characteristic flow -/

structure Phase where
  g : V 4 → Mat 4 4
  u : V 4 → ℝ
  k : ℕ

namespace Phase

variable (P : Phase)

def vel := direction P.g P.u

structure Clear (p : V 4) : Prop where
  sliced : Sliced (P.g p)
  diff : DifferentiableAt ℝ P.u p
  optical : Bichar.Optical P.g P.u p
  cd : ContDiffAt ℝ (P.k + 1) P.vel p

def waves := ode
  (Prod.snd ⁻¹' interior {p | P.Clear p})
  (P.vel ∘ Prod.snd)

def follow (p : V 4) (t : ℝ) := P.waves.flow (p 0) p t

def Lives (p : V 4) (t : ℝ) := P.waves.Lives (p 0) p t

theorem good : P.waves.Good :=
  ode_good_of_contDiffOn (isOpen_interior.preimage continuous_snd)
    (fun _ hx => (((interior_subset hx).cd.of_le (by simp)).comp _ contDiffAt_snd).contDiffWithinAt)

theorem follow_self (p : V 4) : P.follow p (p 0) = p := P.waves.flow_self ..

variable {P} {p : V 4} {t : ℝ}

lemma Clear.time (h : P.Clear p) : P.vel p 0 = 1 := inv_mul_cancel₀ h.optical.2.ne

lemma Clear.pair (h : P.Clear p) (v : V 4) :
    bil (P.g p) (P.vel p) v =
      (((P.g p)⁻¹ *ᵥ grad P.u p) 0)⁻¹ * fderiv ℝ P.u p v := by
  unfold vel direction
  dsimp only
  rw [bil_smul_left, bil_raise_left h.sliced.isSymm h.sliced.det_ne, grad_dot]

lemma Clear.du (h : P.Clear p) : fderiv ℝ P.u p (P.vel p) = 0 := by
  unfold vel direction
  dsimp only
  rw [map_smul, ← grad_dot, ← bil, h.optical.1, smul_zero]

lemma Clear.null (h : P.Clear p) : bil (P.g p) (P.vel p) (P.vel p) = 0 := by
  rw [h.pair, h.du, mul_zero]

lemma Lives.unroll (h : P.Lives p t) : P.waves.Lives (p 0) p t := h

lemma Lives.end_clear (h : P.Lives p t) : P.Clear (P.follow p t) :=
  interior_subset (P.good.finish h)

lemma Lives.deriv (h : P.Lives p t) :
    HasDerivAt (P.follow p) (P.vel (P.follow p t)) t :=
  P.good.hasDerivAt h

lemma Lives.constant (h : P.Lives p t) (f : ℝ → ℝ)
    (hf : ∀ s, P.Lives p s → HasDerivAt f 0 s) : f t = f (p 0) :=
  (P.good.isOpen_life _ _).is_const_of_deriv_eq_zero (P.good.isPreconnected_life _ _)
    (fun _ hs => (hf _ hs).differentiableAt.differentiableWithinAt)
    (fun _ hs => (hf _ hs).deriv) h (P.good.lives_refl (P.good.start h))

lemma Lives.time (h : P.Lives p t) : P.follow p t 0 = t := by
  apply sub_eq_zero.mp
  refine (h.constant (fun s => P.follow p s 0 - s) ?_).trans (by rw [follow_self, sub_self])
  intro s hs
  simpa only [hs.end_clear.time, sub_self] using
    (hasDerivAt_pi.mp hs.deriv 0).fun_sub (hasDerivAt_id' s)

lemma Lives.level (h : P.Lives p t) : P.u (P.follow p t) = P.u p := by
  refine (h.constant (fun s => P.u (P.follow p s)) ?_).trans (by rw [follow_self])
  intro s hs
  simpa only [hs.end_clear.du] using!
    hs.end_clear.diff.hasFDerivAt.comp_hasDerivAt s hs.deriv

lemma Lives.shorter (h : P.Lives p t) {s} (hs : s ∈ uIcc (p 0) t) : P.Lives p s :=
  P.good.uIcc_life h hs

lemma Lives.symm (h : P.Lives p t) : P.Lives (P.follow p t) (p 0) := by
  rw [Lives, h.time]
  exact h.unroll.symm

lemma Lives.back (h : P.Lives p t) : P.follow (P.follow p t) (p 0) = p := by
  rw [follow, h.time]
  exact P.good.flow_back h

lemma Lives.cd (h : P.Lives p t) :
    ContDiffAt ℝ (P.k+1) (fun q : V 4 × ℝ => P.follow q.1 q.2) (p, t) := by
  have hi : ContDiffAt ℝ (P.k+1) (fun q : V 4 × ℝ => (q.1 0, q)) (p, t) :=
    ((contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_id
  exact (P.good.contDiffAt_flowMap (k := P.k+1) h (by simp) (by simp)
    (fun _ hs => (h.shorter hs).end_clear.cd.comp (f := Prod.snd) _ contDiffAt_snd)).comp
      (f := fun q : V 4 × ℝ => (q.1 0, q)) _ hi

lemma Lives.nhds (h : P.Lives p t) :
    ∀ᶠ q in 𝓝 (p,t), P.Lives q.1 q.2 :=
  ((continuous_apply (0 : Fin 4)).comp continuous_fst |>.prodMk continuous_id).continuousAt (x := (p,t))
    (P.good.isOpen_flowSet.mem_nhds h)

lemma Lives.change (h : P.Lives p t) {c : ℝ → V 4} {b : ℝ → ℝ} {s d}
    (hc : HasDerivAt c 0 s) (hb : HasDerivAt b d s) (hp : c s = p) (ht : b s = t) :
    HasDerivAt (fun r => P.follow (c r) (b r)) (d • P.vel (P.follow p t)) s := by
  subst p t
  have df := (h.cd.differentiableAt (by simp)).hasFDerivAt
  have dc := df.comp_hasDerivAt s ((hasDerivAt_const s (c s)).prodMk hb)
  rw [← dc.unique (h.deriv.scomp s hb)]
  exact df.comp_hasDerivAt s (hc.prodMk hb)

end Phase

lemma dot_path (x : cyl) :
    HasVelAt cyl (fun t => (t, x.2)) (Pi.single 0 1) x.1 := by
  have ht : HasVelAt line id (1 : V 1) x.1 :=
    hasVelAt_line_iff.mpr (hasDerivAt_id _)
  have e : (Pi.single 0 1 : V 3) = vprod 1 2 (1,0) := by
    rw [vprod_eq_append]
    ext i
    fin_cases i <;> rfl
  rw [e]
  exact ht.prodMk hasVelAt_const

lemma deriv_dot {x : cyl} {F : cyl → V 4} (hF : CdAt cyl (flat 4) 1 F x) :
    HasDerivAt (fun t => F (t,x.2)) (dot (M := flat 4) F x) x.1 :=
  hasVelAt_flat_iff.mp ((dot_path x).andThen (hF.hasJacAt le_rfl))

/-! ## Immersion from the flow -/

namespace Phase

variable (P : Phase) (y : sph 2 → V 4)

structure Endpoint : Prop where
  cd : Cd (sph 2) (flat 4) (P.k+1) y
  space (θ) (v : V 2) (ne : v ≠ 0) :
    let w := jac (sph 2) (flat 4) y θ *ᵥ v
    0 < bil (P.g (y θ)) w w
  time (θ) : 0 < y θ 0
  level (θ) : P.u (y θ) = 0
  life (θ) : P.Lives (y θ) 0

def shoot (x : cyl) := P.follow (y x.2) (x.1 * y x.2 0)

lemma shoot_zero (θ) : P.shoot y (0, θ) = P.follow (y θ) 0 := by
  simp only [shoot, zero_mul]

lemma shoot_one (θ) : P.shoot y (1, θ) = y θ := by
  simp only [shoot, one_mul, follow_self]

namespace Endpoint

variable {P y} (h : P.Endpoint y) {x : cyl}

def Active (_h : P.Endpoint y) (x : cyl) : Prop :=
  P.Lives (y x.2) (x.1 * y x.2 0)

lemma active (hx : x.1 ∈ Icc 0 1) : h.Active x := by
  apply (h.life x.2).shorter
  rw [uIcc_of_ge (h.time x.2).le]
  exact ⟨mul_nonneg hx.1 (h.time _).le, mul_le_of_le_one_left (h.time _).le hx.2⟩

include h in
lemma args (x : cyl) : CdAt cyl (flat 4 ×ᵐ line) (P.k+1)
    (fun z => (y z.2, z.1 * y z.2 0)) x := by
  have h1 : CdAt cyl line (P.k+1) Prod.fst x :=
    cdAt_fst ((cdAt_iff_contDiffAt line line).mpr contDiffAt_id)
  have h2 : CdAt cyl (sph 2) (P.k+1) Prod.snd x := cdAt_snd (sph.reg ..)
  have hy := h2.andThen (h.cd _)
  have hall : Cd (line ×ᵐ flat 4) (flat 4 ×ᵐ line) (P.k+1)
      (fun z => (z.2, z.1 * z.2 0)) :=
    fun z => (cdAt_iff_contDiffAt (line ×ᵐ flat 4) (flat 4 ×ᵐ line)).mpr (contDiffAt_snd.prodMk
      (contDiffAt_fst.mul ((contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt.comp z contDiffAt_snd)))
  exact (h1.prodMk hy).andThen (hall _)

namespace Active
variable {h}

lemma live (a : h.Active x) : P.Lives (y x.2) (x.1 * y x.2 0) := a

lemma nhds (a : h.Active x) : ∀ᶠ z in 𝓝 x, h.Active z :=
  (h.args x).continuousAt.eventually a.live.nhds

lemma cd (a : h.Active x) : CdAt cyl (flat 4) (P.k+1) (P.shoot y) x :=
  (h.args x).andThen ((cdAt_iff_contDiffAt (flat 4 ×ᵐ line) (flat 4)).mpr a.live.cd)

lemma time (a : h.Active x) : P.shoot y x 0 = x.1 * y x.2 0 := a.live.time

lemma level (a : h.Active x) : P.u (P.shoot y x) = 0 := a.live.level.trans (h.level _)

lemma ker (a : h.Active x) {v : V 3} (hv : jac cyl (flat 4) (P.shoot y) x *ᵥ v = 0) :
    v = 0 := by
  obtain ⟨c, rfl, hc⟩ := exists_hasVelAt (M := cyl) 0 x v
  let r t := P.shoot y (c t)
  let e t := y (c t).2
  let w := ((vprod 1 2).symm v).2
  let ew := jac (sph 2) (flat 4) y (c 0).2 *ᵥ w
  have dr : HasDerivAt r 0 0 :=
    hv ▸ hasVelAt_flat_iff.mp (hc.andThen (a.cd.hasJacAt (by simp)))
  have de : HasDerivAt e ew 0 :=
    hasVelAt_flat_iff.mp (hc.snd.andThen ((h.cd _).hasJacAt (by simp)))
  have back0 : P.follow (r 0) (e 0 0) = e 0 := a.live.back
  -- Endpoint variation along any stationary variation is null.
  have along : ew = ew 0 • P.vel (e 0) := by
    rw [← back0]
    apply de.unique
    refine (a.live.symm.change dr (hasDerivAt_pi.mp de 0) rfl rfl).congr_of_eventuallyEq ?_
    exact (hc.continuousAt.eventually a.nhds).mono fun _ z => z.live.back.symm
  have clear : P.Clear (e 0) :=
    back0 ▸ a.live.symm.end_clear
  have hw : w = 0 := by
    by_contra hn
    have hp : 0 < bil (P.g (e 0)) ew ew := h.space _ w hn
    rw [along, bil_smul_smul, clear.null, mul_zero] at hp
    exact lt_irrefl _ hp
  have hew : ew = 0 := by unfold ew; rw [hw, Matrix.mulVec_zero]
  apply (vprod 1 2).symm.injective
  rw [map_zero]
  refine Prod.ext ?_ hw
  funext i
  obtain rfl : i = 0 := Subsingleton.elim ..
  -- Time coordinate recovers the first parameter.
  have hz := (hasVelAt_line_iff.mp hc.fst).mul (hasDerivAt_pi.mp de 0)
  have eqn := (hasDerivAt_pi.mp dr 0).unique (hz.congr_of_eventuallyEq
    ((hc.continuousAt.eventually a.nhds).mono fun _ z => z.time))
  rw [hew, Pi.zero_apply, mul_zero, add_zero] at eqn
  exact (mul_eq_zero.mp eqn.symm).resolve_right (h.time _).ne'

lemma immersion (a : h.Active x) : Injective (jac cyl (flat 4) (P.shoot y) x).mulVec :=
  fun _ _ e => sub_eq_zero.mp (a.ker (by rw [Matrix.mulVec_sub, e, sub_self]))

lemma velocity (a : h.Active x) :
    dot (M := flat 4) (P.shoot y) x = y x.2 0 • P.vel (P.shoot y x) := by
  apply (deriv_dot (a.cd.of_le (by simp))).unique
  have der : HasDerivAt (fun t => t * y x.2 0) (y x.2 0) x.1 := by
    simpa using (hasDerivAt_id' x.1).mul_const (y x.2 0)
  exact a.live.deriv.scomp x.1 der

lemma clear (a : h.Active x) : P.Clear (P.shoot y x) := a.live.end_clear

lemma causal (a : h.Active x) :
    (Lor.ofSlice P.g).causal (P.shoot y x) (dot (M := flat 4) (P.shoot y) x) := by
  rw [a.velocity]
  refine a.clear.sliced.causal_iff.mpr ⟨?_, ?_⟩
  · rw [bil_smul_smul, a.clear.null, mul_zero]
  · rw [Pi.smul_apply, a.clear.time, smul_eq_mul, mul_one]
    exact (h.time _).le

lemma null (a : h.Active x) (v) :
    bil (P.g (P.shoot y x)) (dot (M := flat 4) (P.shoot y) x)
      (jac cyl (flat 4) (P.shoot y) x *ᵥ v) = 0 := by
  rw [a.velocity, bil_smul_left, a.clear.pair]
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
  obtain ⟨c, rfl, hc⟩ := exists_hasVelAt (M := cyl) 0 x v
  have hd := hasVelAt_flat_iff.mp (hc.andThen (a.cd.hasJacAt (by simp)))
  exact (a.clear.diff.hasFDerivAt.comp_hasDerivAt 0 hd).unique
    ((hasDerivAt_const _ 0).congr_of_eventuallyEq
      ((hc.continuousAt.eventually a.nhds).mono fun _ z => z.level))

lemma sign (a : h.Active x) {v} (hv : 0 < fderiv ℝ P.u (P.shoot y x) v) :
    bil (P.g (P.shoot y x)) (dot (M := flat 4) (P.shoot y) x) v < 0 := by
  rw [a.velocity, bil_smul_left, a.clear.pair]
  exact mul_neg_of_pos_of_neg (h.time _)
    (mul_neg_of_neg_of_pos (inv_neg''.mpr a.clear.optical.2) hv)

end Active
end Endpoint
end Phase

/-- If the derivative of a composite is injective, so is the first derivative. -/
lemma jac_inj_left {m n p : ℕ} {M : Mfd m} {N : Mfd n} {P : Mfd p}
    {f : M → N} {g : N → P} {x : M} (hf : CdAt M N 1 f x) (hg : CdAt N P 1 g (f x))
    (h : Injective (jac M P (g ∘ f) x).mulVec) :
    Injective (jac M N f x).mulVec := by
  rw [hf.jac_andThen hg] at h
  intro v w e
  apply h
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]

lemma jac_inj_both {m n p : ℕ} {M : Mfd m} {N : Mfd n} {P : Mfd p}
    {f : M → N} {g : N → P} {x : M} (hf : CdAt M N 1 f x) (hg : CdAt N P 1 g (f x))
    (hi : Injective (jac M N f x).mulVec) (hj : Injective (jac N P g (f x)).mulVec) :
    Injective (jac M P (g ∘ f) x).mulVec := by
  rw [hf.jac_andThen hg]
  intro v w e
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at e
  exact hi (hj e)

lemma jac_inj_id {m : ℕ} {M : Mfd m} {x : M} :
    Injective (jac M M id x).mulVec := by
  intro v w h
  rwa [jac_id, Matrix.one_mulVec, Matrix.one_mulVec] at h

def sectionMap (d : sph 2 → ℝ) (θ : sph 2) : cyl := (d θ, θ)

lemma section_cd {d : sph 2 → ℝ} {θ : sph 2} {k} (h : CdAt (sph 2) line k d θ) :
    CdAt (sph 2) cyl k (sectionMap d) θ :=
  h.prodMk (sph.reg ..)

lemma section_inj {d : sph 2 → ℝ} {θ : sph 2} (h : CdAt (sph 2) line 1 d θ) :
    Injective (jac (sph 2) cyl (sectionMap d) θ).mulVec :=
  jac_inj_left (section_cd h) (cdAt_snd (sph.reg ..)) jac_inj_id

lemma space_pos {W : Wall (flat 4)} {a : cyl → V 4} {x : cyl}
    (h : Space W a x) {v : V 3} (hv : v ≠ 0) :
    let w := jac cyl (flat 4) a x *ᵥ v
    0 < bil (W.h.mat (a x)) w w := by
  dsimp only
  rw [← bil_pull]
  have hp := h.posDef.dotProduct_mulVec_pos hv
  rwa [star_trivial] at hp

/-! ## Inputs for the sheet construction -/

def hatch : cyl → V 4 := tx 0 ∘ shell

def label (p : V 4) := sph.toSph (sp p)

namespace Phase

variable (P : Phase) (W : Wall (flat 4)) (L : Set (V 4))
  (d : sph 2 → ℝ) (a : cyl → V 4) (cut : sph 2 → ℝ)

structure Root (p : V 4) : Prop where
  nz : sp p ≠ 0
  space : Space W hatch (d (label p), label p)
  shape : p = hatch (d (label p), label p)
  dir : 0 < fderiv ℝ P.u p (dot (M := flat 4) hatch (d (label p), label p))

/-- Hypotheses at a single direction. -/
structure Hit (x : cyl) : Prop where
  cd : CdAt cyl (flat 4) (P.k+1) a x
  space : Space W a x
  dir : 0 < fderiv ℝ P.u (a x) (dot (M := flat 4) a x)
  time : 0 < a x 0
  level : P.u (a x) = 0
  life : P.Lives (a x) 0
  path (t : ℝ) (ht : t ∈ Icc 0 (a x 0)) : P.follow (a x) t ∈ L
  root : P.Root W d (P.follow (a x) 0)

structure Stage : Prop where
  metric : W.h = Lor.ofSlice P.g
  physical : ∀ p ∈ L, 0 < W.Ω p
  entry : Cd (sph 2) line 1 d
  cd : Cd (sph 2) line (P.k+1) cut
  hit (θ : sph 2) : P.Hit W L d a (cut θ, θ)

/-- Relabeling marker to initial section. -/
def relabel (θ : sph 2) : sph 2 :=
  label (P.follow (a (cut θ,θ)) 0)

namespace Stage

variable {P W L d a cut} (h : P.Stage W L d a cut)
include h

lemma endpoint {f : sph 2 → sph 2} (hf : Cd (sph 2) (sph 2) (P.k+1) f)
    (hi : ∀ θ, Injective (jac (sph 2) (sph 2) f θ).mulVec) :
    P.Endpoint (a ∘ (sectionMap cut ∘ f)) where
  cd := fun _ => ((hf _).andThen (section_cd (h.cd _))).andThen (h.hit _).cd
  time θ := (h.hit _).time
  level θ := (h.hit _).level
  life θ := (h.hit _).life
  space θ v ne := by
    have hk : 1 ≤ (P.k : ℕ∞ω) + 1 := by simp
    have hc := (h.cd (f θ)).of_le hk
    have hs := (h.hit (f θ)).space
    dsimp only
    rw [(((hf θ).of_le hk).andThen (section_cd hc)).jac_andThen hs.cd, ← Matrix.mulVec_mulVec]
    have ji := jac_inj_both ((hf θ).of_le hk) (section_cd hc) (hi θ) (section_inj hc)
    have hp := space_pos hs (show jac _ _ _ _ *ᵥ v ≠ 0 from
      fun e => ne (ji (e.trans (Matrix.mulVec_zero _).symm)))
    rw [h.metric] at hp
    exact hp

lemma angle_diffeo :
    Cd (sph 2) (sph 2) (P.k+1) (P.relabel a cut) ∧
    Bijective (P.relabel a cut) ∧
    Cd (sph 2) (sph 2) (P.k+1) (invFun (P.relabel a cut)) := by
  have hk : 1 ≤ (P.k : ℕ∞ω) + 1 := by simp
  let y := a ∘ sectionMap cut
  have hy : P.Endpoint y := h.endpoint (sph.reg _ _) (fun _ => jac_inj_id)
  let i := sectionMap (fun _ => 0)
  have ci (θ) : CdAt (sph 2) cyl (P.k+1) i θ := section_cd cdAt_const
  have act (θ) := hy.active (x := i θ) ⟨le_rfl, zero_le_one⟩
  let F θ := P.follow (a (cut θ,θ)) 0
  have eqn : P.shoot y ∘ i = F := funext fun θ => P.shoot_zero y θ
  have cd : Cd (sph 2) (sph 2) (P.k+1) (P.relabel a cut) := by
    intro θ
    have cf : CdAt (sph 2) (flat 4) (P.k+1) F θ := eqn ▸ ((ci θ).andThen (act θ).cd)
    exact (cf.andThen ((cdAt_iff_contDiffAt (flat 4) (flat 3)).mpr
      contDiff_sp.contDiffAt)).andThen (sph.cdAt_toSph (h.hit θ).root.nz)
  refine ⟨cd, sph.global_inverse le_rfl hk cd fun θ => ?_⟩
  -- Injectivity: the composite back into spacetime has injective derivative.
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  refine jac_inj_left ((cd θ).of_le hk)
    ((section_cd (h.entry _)).andThen (h.hit θ).root.space.cd) ?_
  have eqb : F = (hatch ∘ sectionMap d) ∘ P.relabel a cut :=
    funext fun θ => (h.hit θ).root.shape
  rw [← eqb, ← eqn]
  exact jac_inj_both ((ci θ).of_le hk) ((act θ).cd.of_le hk)
    (section_inj cdAt_const) (act θ).immersion

lemma sail : Sail W L P.k hatch d a cut := by
  obtain ⟨cd, bij, smooth⟩ := h.angle_diffeo
  have hk : 1 ≤ (P.k : ℕ∞ω) + 1 := by simp
  have hk' : (P.k : ℕ∞ω) ≤ P.k + 1 := le_self_add
  let f := invFun (P.relabel a cut)
  have right : P.relabel a cut ∘ f = id := funext (rightInverse_invFun bij.2)
  let y := a ∘ (sectionMap cut ∘ f)
  have hy : P.Endpoint y := h.endpoint smooth fun θ =>
    jac_inj_left ((smooth θ).of_le hk) ((cd _).of_le hk) (by rw [right]; exact jac_inj_id)
  have mem (x : cyl) (hx : x.1 ∈ Icc 0 1) : P.shoot y x ∈ L :=
    (h.hit _).path _
      ⟨mul_nonneg hx.1 (hy.time x.2).le,
        mul_le_of_le_one_left (hy.time x.2).le hx.2⟩
  refine ⟨P.shoot y, {
    maps := mem
    phys := fun _ hx => h.physical _ (mem _ ⟨hx.1,hx.2.le⟩)
    cd := fun _ hx => (hy.active hx).cd.of_le hk'
    immersion := fun _ hx => (hy.active hx).immersion
    ruled := fun _ hx => by
      rw [h.metric]
      exact ⟨(hy.active hx).causal, (hy.active hx).null⟩
    germ := fun _ hx _ => by
      rw [h.metric]
      exact (hy.active hx).nhds.mono fun _ z => z.null
  }, ?_, f, smooth.of_le hk', (leftInverse_invFun bij.1).surjective, ?_⟩
  · have root θ : P.Root W d (P.shoot y (0, θ)) := by
      rw [shoot_zero]
      exact (h.hit (f θ)).root
    have lab θ : label (P.shoot y (0, θ)) = θ := by
      rw [shoot_zero]
      exact congrFun right θ
    refine ⟨h.entry, fun θ => ?_, fun θ => ?_, fun θ => ?_⟩
    · rw [← lab θ]
      exact (root θ).space
    · simpa only [lab, id] using (root θ).shape
    · rw [h.metric]
      apply (hy.active (x := (0,θ)) ⟨le_rfl, zero_le_one⟩).sign
      simpa only [lab, id] using (root θ).dir
  · refine ⟨h.cd.of_le hk, fun θ => (h.hit θ).space, P.shoot_one y, fun θ => ?_⟩
    rw [h.metric]
    apply (hy.active (x := (1,θ)) ⟨zero_le_one, le_rfl⟩).sign
    rw [shoot_one]
    exact (h.hit _).dir

end Stage
end Phase

/-! ## Spacelikeness of the charts on cuts -/

lemma cyl_coords {k} (x : cyl) :
    CdAt cyl line k Prod.fst x ∧ CdAt cyl (flat 3) k (fun z => z.2.1) x :=
  ⟨cdAt_fst ((cdAt_iff_contDiffAt line line).mpr contDiffAt_id),
   (show CdAt cyl (sph 2) k Prod.snd x from cdAt_snd (sph.reg ..)).andThen (sph.cd_incl ..)⟩

lemma cyl_cd {k} : Cd cyl (flat 4) k cylMap := by
  intro x
  obtain ⟨cf, cs⟩ := cyl_coords (k := k) x
  have cd : Cd (line ×ᵐ flat 3) (flat 4) k (fun p => tx p.1 p.2) := fun _ =>
    (cdAt_iff_contDiffAt (line ×ᵐ flat 3) (flat 4)).mpr (contDiffAt_fst.tx contDiffAt_snd)
  exact (cf.prodMk cs).andThen (cd _)

lemma seam_cd {k s} : Cd cyl (flat 4) k (seam s 1) := by
  intro x
  obtain ⟨cf, cs⟩ := cyl_coords (k := k) x
  have cd : Cd (line ×ᵐ flat 3) (flat 4) k (fun p => tx s ((s - 1 * p.1) • p.2)) := fun _ =>
    (cdAt_iff_contDiffAt (line ×ᵐ flat 3) (flat 4)).mpr (contDiffAt_const.tx
      ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_fst)).smul contDiffAt_snd))
  exact (cf.prodMk cs).andThen (cd _)

lemma seam_sp {s} {x : cyl} (h : x.1 < s) :
    rad (sp (seam s 1 x)) = s - x.1 ∧
    label (seam s 1 x) = x.2 := by
  have hs := sub_pos.mpr h
  rw [label, seam, one_mul, sp_tx, sph.toSph_smul hs, rad_smul,
    abs_of_pos hs, show rad x.2.1 = 1 from sph.rad_incl _, mul_one]
  exact ⟨rfl, sph.toSph_incl _⟩

lemma seam_posdef {s} {x : cyl} (h : x.1 < s) {g} (hg : Sliced g) :
    (pull g (jac cyl (flat 4) (seam s 1) x)).PosDef := by
  -- Left inverse for rank.
  let b (p : V 4) : cyl := (s - rad (sp p), label p)
  have nz : sp (seam s 1 x) ≠ 0 :=
    rad_pos_iff.mp ((seam_sp h).1.symm ▸ sub_pos.mpr h)
  have cd : CdAt (flat 4) cyl 1 b (seam s 1 x) :=
    ((cdAt_iff_contDiffAt (flat 4) line).mpr (contDiffAt_const.sub
      ((contDiffAt_rad nz).comp _ contDiff_sp.contDiffAt))).prodMk
        (((cdAt_iff_contDiffAt (flat 4) (flat 3)).mpr contDiff_sp.contDiffAt).andThen
          (sph.cdAt_toSph nz))
  have left : b ∘ seam s 1 =ᶠ[𝓝 x] id := by
    filter_upwards [continuous_fst.continuousAt (gt_mem_nhds h)] with z hz
    dsimp only [b, comp_apply, id]
    rw [(seam_sp hz).1, sub_sub_cancel, (seam_sp hz).2]
  have ji := jac_inj_left (seam_cd x) cd (by rw [jac_congr left]; exact jac_inj_id)

  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr ?_, ?_⟩
  · unfold Matrix.IsSymm
    rw [← pull_transpose_metric, hg.isSymm]
  · intro v hv
    rw [star_trivial, ← bil, bil_pull]
    refine hg.bil_pos ?_ (fun e => hv (ji (e.trans (Matrix.mulVec_zero _).symm)))
    obtain ⟨c, rfl, hc⟩ := exists_hasVelAt (M := cyl) 0 x v
    have hd := hasVelAt_flat_iff.mp (hc.andThen ((seam_cd (s := s) _).hasJacAt le_rfl))
    exact (hasDerivAt_pi.mp hd 0).unique (hasDerivAt_const _ _)

lemma hatch_eq : hatch = seam 0 1 := by
  funext x
  simp only [hatch, comp_apply, seam, one_mul, zero_sub, shell]

lemma hatch_space {f : Rig} {μ} {x : cyl} (h : x.1 < 0)
    (hg : Sliced (f.g (hatch x))) (hp : 0 < (f.wall μ).Ω (hatch x)) :
    Space (f.wall μ) hatch x := by
  rw [hatch_eq] at hg hp ⊢
  exact ⟨seam_cd _, seam_posdef h hg, hp⟩

lemma hatch_dot (x : cyl) :
    dot (M := flat 4) hatch x = tx 0 (-x.2.1) := by
  have cd : CdAt cyl (flat 4) 1 hatch x := by rw [hatch_eq]; exact seam_cd _
  apply (deriv_dot cd).unique
  exact (hasDerivAt_const _ _).tx (by
    simpa only [neg_smul, one_smul] using! (hasDerivAt_id' x.1).neg.smul_const x.2.1)

/-- Chart on marker slice, in cylinder coordinates. -/
def top (X : V 4 → V 4) (R : ℝ) := X ∘ seam (2*R) 1

lemma top_ok {m j ρ a R f X} (h : PierOK m j ρ a R f X) (lo : 1 ≤ j) (pos : 0 < R)
    {μ : ℝ} (scale : 0 < μ) {x : cyl} (hx : x.1 < 2*R)
    (mem : seam (2*R) 1 x ∈ m.Lane a R) :
    CdAt cyl (flat 4) j (top X R) x ∧ Space (f.wall μ) (top X R) x := by
  let p := seam (2*R) 1 x
  obtain ⟨-, hf, hc, -, hg, -⟩ := h.chart p mem
  have cd := (cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr hc.self_of_nhds
  have ct : CdAt cyl (flat 4) j (top X R) x := (seam_cd x).andThen cd
  have hp : 0 < f.Ω (X p) := lt_of_lt_of_le (by positivity) hf
  refine ⟨ct, ct.of_le lo, ?_, div_pos hp scale⟩
  have e : f.g (X p) = f.Ω (X p) ^ 2 • f.phys (X p) := by
    change _ = _ • ((f.Ω (X p))⁻¹ ^ 2 • f.g (X p))
    rw [inv_pow, smul_inv_smul₀ (pow_ne_zero _ hp.ne')]
  change (pull (f.g (X p)) _).PosDef
  rw [e, smul_pull, top, (seam_cd x).jac_andThen (cd.of_le lo), pull_mul]
  exact (seam_posdef hx hg).smul (pow_pos hp _)

/-- Marker chart in ambient Cartesian retarded-time and angular variables. -/
def capMap (X : V 4 → V 4) (R : ℝ) := X ∘ pierAt R

lemma pier_cyl (R : ℝ) (x : cyl) :
    pierAt R (cylMap x) = seam (2*R) 1 x := by
  simp only [pierAt, cylMap, angle, sp_tx, seam, one_mul,
    dir, show rad x.2.1 = 1 from sph.rad_incl _, inv_one, one_smul]
  rfl

lemma top_capMap (X : V 4 → V 4) (R : ℝ) :
    top X R = capMap X R ∘ cylMap :=
  funext fun _ => congrArg _ (pier_cyl ..).symm

lemma top_dot {X R} {x : cyl} (hc : ContDiffAt ℝ 1 (capMap X R) (cylMap x)) :
    dot (M := flat 4) (top X R) x = pd 0 (capMap X R) (cylMap x) := by
  rw [top_capMap]
  have hd := (cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr hc
  exact (deriv_dot ((cyl_cd x).andThen hd)).unique
    (hasDerivAt_tx_left (hc.differentiableAt one_ne_zero))

/-! ## Getting membership by going backwards -/

/-- Causal segment ending in the piece, without earlier crossings through the
initial entry except possibly at its start. If the piece lies in the physical
region throughout, such a segment stays in the piece. -/
lemma stays {Q : Piece} {j} (hq : Q.Ok j) (phys : ∀ p ∈ Q.K, 0 < Q.W.Ω p)
    {a b} {c : ℝ → Q.M} (hc : Q.W.h.CausalOn c (Icc a b))
    (hb : c b ∈ Q.K) (avoid : ∀ t ∈ Ioc a b, c t ∉ Q.E) :
    ∀ t ∈ Icc a b, c t ∈ Q.K := by
  intro t ht
  have hc' := hc.mono (Icc_subset_Icc ht.1 le_rfl)
  have compact : IsCompact (Icc t b ∩ c ⁻¹' Q.K) :=
    isCompact_Icc.of_isClosed_subset
      (hc'.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hq.compact.isClosed)
      inter_subset_left
  obtain ⟨s, ⟨hs, hK⟩, least⟩ := compact.exists_isLeast ⟨b, ⟨ht.2, le_rfl⟩, hb⟩
  change c s ∈ Q.K at hK
  rcases hs.1.eq_or_lt with e | e
  · exact e ▸ hK
  have off := avoid s ⟨ht.1.trans_lt e, hs.2⟩
  obtain ⟨U, hU, down⟩ := hq.down _ ⟨hK, off⟩
  have cont : ContinuousAt Q.W.Ω (c s) := by
    obtain ⟨_, hl, hsub⟩ := hq.around
    obtain ⟨_, ho, hsub', cd⟩ := hl.cdNear
    exact cd.continuousOn.continuousAt (ho.mem_nhds (hsub' (hsub hK)))
  have hhood : {p | 0 ≤ Q.W.Ω p} ∈ 𝓝 (c s) :=
    cont (le_mem_nhds (phys _ hK))
  rw [nhdsWithin_eq_nhds.mpr hhood] at hU
  obtain ⟨O, ho, near⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hc'.continuousOn s hs hU)
  obtain ⟨l, u, ⟨hl, hu⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ho
  obtain ⟨r, hr, hrs⟩ := exists_between (max_lt hl e)
  have tr : t ≤ r := (max_lt_iff.mp hr).2.le
  have rr := Icc_subset_Icc tr hs.2
  have prev := down (c r) ((hc'.mono rr).causal hrs.le fun z hz =>
    near ⟨sub ⟨(max_lt_iff.mp hr).1.trans_le hz.1, hz.2.trans_lt hu⟩, rr hz⟩)
  exact False.elim (hrs.not_ge (least ⟨⟨tr, hrs.le.trans hs.2⟩, prev⟩))

lemma stays_rig {f : Rig} {μ L j} (hq : (f.piece μ L).Ok j)
    (phys : ∀ p ∈ L, 0 < (f.wall μ).Ω p)
    {a b} {c : ℝ → V 4} (hc : (Lor.ofSlice f.g).CausalOn c (Icc a b))
    (hb : c b ∈ L) (time : ∀ t ∈ Ioc a b, 0 < c t 0) :
    ∀ t ∈ Icc a b, c t ∈ L :=
  stays hq phys hc hb fun t ht he => (time t ht).ne' he.2

lemma stays_flow [Lor.PathCalc] {f : Rig} {μ L j} (hq : (f.piece μ L).Ok j)
    (phys : ∀ p ∈ L, 0 < (f.wall μ).Ω p)
    {P : Phase} (hg : P.g = f.g)
    {p} (life : P.Lives p 0) (hp : p ∈ L) :
    ∀ t ∈ Icc 0 (p 0), P.follow p t ∈ L := by
  have active (t) (ht : t ∈ Icc 0 (p 0)) :=
    life.shorter (show t ∈ uIcc (p 0) 0 by rw [uIcc_of_ge (ht.1.trans ht.2)]; exact ht)
  refine stays_rig hq phys ?_ (by rw [Phase.follow_self]; exact hp) ?_
  · rw [← hg]
    apply Lor.CausalOn.of_hasVelWithinAt
    intro t ht
    have h := (active t ht).end_clear
    exact ⟨_, (hasVelAt_flat_iff.mpr (active t ht).deriv).hasVelWithinAt,
      h.sliced.causal_iff.mpr ⟨h.null.le, by rw [h.time]; exact zero_le_one⟩⟩
  · exact fun t ht => (active t ⟨ht.1.le, ht.2⟩).time.symm ▸ ht.1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.CoreRay
