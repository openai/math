module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.SingleSpec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Cell
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Gauge

/-!
# Gauge estimate: the transverse system

Alternative to a negative-norm elliptic regularity argument (Xj4).

Here we develop the first-order system and its tangential ops. We stay in
physical components pulled back by the synthetic cone chart. Form a
first-order system in

    Y = (u, Q v)

where u is the gauge error and v the Einstein residual; Q v is its flux.
Use the reduced residual f as a forcing and the perturbation N in
Christoffels multiplied by v as an error. The key left inverse K for
the gauge sector will be estimated from the chart geometry separately.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open _root_.Filter _root_.Matrix SmoothBranching.Ultra SmoothBranching.Cyl SmoothBranching.EAlg SmoothBranching.WJ SmoothBranching.Render SmoothBranching.Render.Gravity SmoothBranching.Rig.Zoom
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "H" => Ten ℝ

abbrev State := X × X

structure Env where
  ψ : X → X
  h : Half
  P : BlockField

/-- Divergence symbol. -/
def symbol (ξ : X) : Mat 4 10 := ∑ i, ξ i • q i

namespace Env

variable (c : Env) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def B (z : X) := (c.P (c.ψ z)).B
def Γ (z : X) := (c.P (c.ψ z)).gamma

/-- Scaled physical derivatives as columns. -/
def columns (z : X) : Mat 4 4 := rad (c.ψ z) • (jacmat c.ψ z)⁻¹

def ξ (z : X) : X := (c.columns z)ᵀ *ᵥ wick (bearing c.h z)

/-- Normal divergence symbol. -/
def Q (z : X) := symbol (c.ξ z)

/-- Gauge block inverse. -/
def K (z : X) := (c.Q z * c.B z * (c.Q z)ᵀ)⁻¹

def τ (i : Ix) (z : X) := c.columns z *ᵥ Pi.single i 1 - c.ξ z i • (Pi.single 0 1 : X)

/-- Tangential part of a scaled physical derivative. -/
def tan (i : Ix) (f : X → E) (z : X) := fderiv ℝ f z (c.τ i z)

def zen (f : Fabric) (u : VField) (z : X) : H :=
  f z - c.B z *ᵥ ((c.Γ z)ᵀ *ᵥ u z -
    ∑ i, (q i)ᵀ *ᵥ (c.tan i u z - dir (c.ψ z) i • u z))

/-- Extract the transverse derivative of u. -/
def fst (y : X → State) (f : Fabric) (z : X) : X :=
  c.K z *ᵥ ((y z).2 - c.Q z *ᵥ c.zen f (fun t => (y t).1) z)

/-- Extract v. -/
def extract (y : X → State) (f : Fabric) (z : X) : H :=
  c.zen f (fun t => (y t).1) z + c.B z *ᵥ (c.Q z)ᵀ *ᵥ c.fst y f z

/-- Transverse derivative of the flux (background divergence). -/
def snd (v : Fabric) (z : X) : X :=
  pd 0 c.Q z *ᵥ v z - (c.Γ z *ᵥ v z +
    ∑ i, q i *ᵥ (c.tan i v z - (2 * dir (c.ψ z) i) • v z))

/-- The tangential operator in the first-order system. -/
def L (y : X → State) (f : Fabric) (z : X) : State :=
  (c.fst y f z, c.snd (c.extract y f) z)

def err (N : X → Mat 4 10) (v : Fabric) (z : X) : State :=
  (0, -(N z *ᵥ v z))

def state (u : VField) (v : Fabric) (z : X) : State :=
  (u z, c.Q z *ᵥ v z)

structure Healthy (z : X) : Prop where
  ne : c.ψ z ≠ 0
  ψ : DifferentiableAt ℝ c.ψ z
  jac : (jacmat c.ψ z).det ≠ 0
  left : c.K z * (c.Q z * c.B z * (c.Q z)ᵀ) = 1

lemma tangent (z : X) (i : Ix) : wick (bearing c.h z) ⬝ᵥ c.τ i z = 0 := by
  rw [τ, dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose, dotProduct_single,
    dotProduct_smul, ξ]
  simp [wick]

namespace Healthy

variable {c} {z : X} (hc : Healthy c z)
include hc

lemma split {f : X → E} (hf : DifferentiableAt ℝ f (c.ψ z)) (i : Ix) :
    rpd i f (c.ψ z) =
      c.tan i (f ∘ c.ψ) z + c.ξ z i • pd 0 (f ∘ c.ψ) z := by
  rw [tan, τ, map_sub, map_smul, pd]
  rw [sub_add_cancel]
  rw [fderiv_comp _ hf hc.ψ, ContinuousLinearMap.comp_apply, ← jacmat_mulVec, columns,
    Matrix.smul_mulVec, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hc.jac),
    one_mulVec, map_smul]
  rfl

lemma shift {f : X → E} (hf : DifferentiableAt ℝ f (c.ψ z)) (i : Ix) (a : E) :
    rpd i f (c.ψ z) - a =
      c.tan i (f ∘ c.ψ) z - a + c.ξ z i • pd 0 (f ∘ c.ψ) z := by
  rw [hc.split hf]; abel

lemma zen_eq {w : VField} (hw : DifferentiableAt ℝ w (c.ψ z)) (f : Fabric) :
    f z - gaugeZ c.P w (c.ψ z) =
      c.zen f (w ∘ c.ψ) z + c.B z *ᵥ (c.Q z)ᵀ *ᵥ pd 0 (w ∘ c.ψ) z := by
  simp only [gaugeZ, puncture_eq _ hc.ne, zJet, rj1_eq, hc.shift hw,
    mulVec_add, mulVec_smul, Finset.sum_add_distrib]
  rw [← sub_sub, mulVec_sub]
  simp only [Q, symbol, transpose_sum, transpose_smul, sum_mulVec, smul_mulVec, zen, B, Γ]
  rw [sub_sub_eq_add_sub, add_sub_right_comm]
  rfl

lemma flux {g w : Fabric} {m : Mat 4 10} (hw : DifferentiableAt ℝ w (c.ψ z))
    (hq : DifferentiableAt ℝ c.Q z) (hg : chr (rj1 g (c.ψ z)) = c.Γ z + m)
    (hd : divert g w (c.ψ z) = 0) :
    pd 0 (fun t => c.Q t *ᵥ (w ∘ c.ψ) t) z =
      c.snd (w ∘ c.ψ) z + -(m *ᵥ (w ∘ c.ψ) z) := by
  rw [divert, puncture_eq _ hc.ne, dJet_eq, hg, rj1_eq] at hd
  simp only [hc.shift hw, mulVec_add, mulVec_smul, Finset.sum_add_distrib, add_mulVec] at hd
  rw [pd_matrix_mulVec hq (hw.comp _ hc.ψ)]
  dsimp only [snd]
  simp only [Q, symbol, sum_mulVec, smul_mulVec, Function.comp_apply]
  rw [← add_assoc] at hd
  rw [eq_sub_iff_add_eq'.mpr hd]
  abel

end Healthy

section

variable {c} {u : VField} {v f : Fabric} {N : X → Mat 4 10} {z : X}

/-- The system holds on a neighborhood; all variables on the chart. -/
structure Law (c : Env) (u : VField) (v f : Fabric) (N : X → Mat 4 10) (z : X) : Prop where
  gauge : v =ᶠ[𝓝 z] fun t =>
    c.zen f u t + c.B t *ᵥ (c.Q t)ᵀ *ᵥ pd 0 u t
  extract : c.extract (c.state u v) f =ᶠ[𝓝 z] v
  pd : SmoothBranching.pd 0 (c.state u v) =ᶠ[𝓝 z] c.L (c.state u v) f + err N v

lemma snd_congr (c : Env) (h : v =ᶠ[𝓝 z] f) : c.snd v z = c.snd f z := by
  simp only [snd, tan, h.fderiv_eq, h.self_of_nhds]

lemma law {g : Fabric}
    (h : ∀ᶠ t in 𝓝 z, c.Healthy t ∧ DifferentiableAt ℝ u (c.ψ t) ∧
      DifferentiableAt ℝ v (c.ψ t) ∧ DifferentiableAt ℝ c.Q t ∧
      v (c.ψ t) = f t - gaugeZ c.P u (c.ψ t) ∧
      chr (rj1 g (c.ψ t)) = c.Γ t + N t ∧ divert g v (c.ψ t) = 0) :
    c.Law (u ∘ c.ψ) (v ∘ c.ψ) f N z := by
  let U := u ∘ c.ψ
  let V' := v ∘ c.ψ
  have hg : ∀ᶠ t in 𝓝 z, V' t =
      c.zen f U t + c.B t *ᵥ (c.Q t)ᵀ *ᵥ pd 0 U t :=
    h.mono fun _ ⟨hc,hu,_,_,he,_⟩ => he.trans (hc.zen_eq hu _)
  have h1 : c.fst (c.state U V') f =ᶠ[𝓝 z] pd 0 U := by
    filter_upwards [h,hg] with t ht hg
    dsimp [fst, state]
    rw [hg, mulVec_add, add_sub_cancel_left]
    simp only [mulVec_mulVec, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (c.K t), Matrix.mul_assoc (c.K t), ht.1.left, one_mulVec]
  have h2 : c.extract (c.state U V') f =ᶠ[𝓝 z] V' := by
    filter_upwards [hg,h1] with t hg h1
    rw [extract,h1]
    exact hg.symm
  change Law c U V' ..
  refine ⟨hg,h2,?_⟩
  filter_upwards [h,h1,eventually_eventually_nhds.mpr h2] with t ⟨hc,hu,hv,hq,_,m,d⟩ h1 h2
  have hpd : pd 0 (c.state U V') t = _ :=
    pd_prodMk (hu.comp t hc.ψ) (hq.matrix_mulVec (hv.comp t hc.ψ))
  rw [Pi.add_apply, L, h1, c.snd_congr h2, hpd, hc.flux hv hq m d, err, Prod.mk_add_mk, add_zero]

/-! Linearity at differentiable inputs. -/

variable {u' : VField} {v' f' : Fabric} {y y' : X → State}

lemma tan_sub {u u' : X → E} (hu : DifferentiableAt ℝ u z)
    (hu' : DifferentiableAt ℝ u' z) (i : Ix) :
    c.tan i (u - u') z = c.tan i u z - c.tan i u' z := by
  rw [tan, fderiv_sub hu hu']
  rfl

private lemma chunk_sub {u u' : X → E} (hu : DifferentiableAt ℝ u z)
    (hu' : DifferentiableAt ℝ u' z) (i : Ix) (a : ℝ) :
    c.tan i (u - u') z - a • (u - u') z =
      (c.tan i u z - a • u z) - (c.tan i u' z - a • u' z) := by
  rw [tan_sub hu hu', Pi.sub_apply, smul_sub, sub_sub_sub_comm]

lemma zen_sub (hu : DifferentiableAt ℝ u z) (hu' : DifferentiableAt ℝ u' z) :
    c.zen (f-f') (u-u') z = c.zen f u z - c.zen f' u' z := by
  simp only [zen, chunk_sub hu hu']
  simp only [Pi.sub_apply, mulVec_sub, Finset.sum_sub_distrib]
  abel

lemma snd_sub (hv : DifferentiableAt ℝ v z) (hv' : DifferentiableAt ℝ v' z) :
    c.snd (v-v') z = c.snd v z - c.snd v' z := by
  simp only [snd, chunk_sub hv hv']
  simp only [Pi.sub_apply, mulVec_sub, Finset.sum_sub_distrib]
  abel

lemma extract_sub (hy : DifferentiableAt ℝ y z) (hy' : DifferentiableAt ℝ y' z) :
    c.fst (y-y') (f-f') z = c.fst y f z - c.fst y' f' z ∧
    c.extract (y-y') (f-f') z = c.extract y f z - c.extract y' f' z := by
  have e : c.zen (f-f') (fun t => ((y-y') t).1) z = _ := zen_sub hy.fst hy'.fst
  have e' : c.fst (y-y') (f-f') z = c.fst y f z - c.fst y' f' z := by
    unfold fst
    rw [e, Pi.sub_apply, Prod.snd_sub, mulVec_sub (c.Q z), sub_sub_sub_comm, mulVec_sub]
  refine ⟨e',?_⟩
  unfold extract
  rw [e,e',mulVec_sub,mulVec_sub,sub_add_sub_comm]

lemma L_sub (hy : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ y t)
    (hy' : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ y' t)
    (hv : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ (c.extract y f) t)
    (hv' : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ (c.extract y' f') t) :
    c.L (y-y') (f-f') =ᶠ[𝓝 z] c.L y f - c.L y' f' := by
  have e : c.extract (y-y') (f-f') =ᶠ[𝓝 z] c.extract y f - c.extract y' f' :=
    (hy.and hy').mono fun _ h => (extract_sub h.1 h.2).2
  filter_upwards [hy,hy',hv,hv',eventually_eventually_nhds.mpr e] with t hy hy' hv hv' e
  rw [L,c.snd_congr e,snd_sub hv hv',(extract_sub hy hy').1]
  rfl

end
end Env

section estimates
/-! ## Tangential bounds -/

variable [Zoom] [Depth] [Early]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Scene (h : Hy Half) (z : Hy X) : Prop where
  cone : Ev (OnCone h r z)
  scale : R r z ≐[subp] 1

structure Bounds (c : Hy Env) (z : Hy X) : Prop extends Scene c.h z where
  P : Pulse.Reg subp r 1 (c.P ∘ c.ψ) z
  dir : Pulse.Reg subp r 1 (fun t => dir (c.ψ t)) z
  cols : Pulse.Reg subp r 1 c.columns z
  K : Pulse.Reg subp r 1 c.K z

variable {A : Hy ℝ} {c : Hy Env} {z : Hy X}

lemma Scene.thick {h : Hy Half} (g : Scene h z) :
    Ev (0 < d r z) ∧ r ≲[subp] d r z ∧ d r z ≲[subp] 1 := by
  ugrow [sizes r_pos z,g.scale]

/-- Thin or regular. -/
inductive Mode (z : Hy X) : Hy Eye → Prop
| thin : Mode z (lens r 1 z)
| reg : Mode z (disk (R r z) z)

variable {e : Hy Eye}

lemma Mode.see (m : Mode z @e) {f : Hy (X → E)} (hf : Pulse.Reg subp r A f z) :
    Seen subp e A f := by
  cases m
  · exact hf.thin r_pos
  exact hf

namespace Bounds

variable (g : Bounds c z)
include g

omit [Early] in
lemma B : Pulse.Reg subp r 1 c.B z := g.P.map Block.bMap

omit [Early] in
lemma Γ : Pulse.Reg subp r 1 c.Γ z := g.P.map Block.gammaMap

lemma ξ : Pulse.Reg subp r 1 c.ξ z := by
  unfold Env.ξ
  pjet [g.cols, reg_wick subp r_pos g.cone]

lemma τ (i : Ix) : Pulse.Reg subp r 1 (c.τ i) z := by
  unfold Env.τ
  pjet [g.cols,g.ξ]

lemma Q : Pulse.Reg subp r 1 c.Q z := by
  refine Seen.sum (s := Finset.univ) (p := fun i t => c.ξ t i • q i) fun i _ => ?_
  pjet [g.ξ]

lemma pdQ : Pulse.Reg subp r 1 (SmoothBranching.pd 0 c.Q) z :=
  (g.Q.pd r_pos 0).mono (by ugrow [g.scale])

lemma tan (m : Mode z @e) {f : Hy (X → E)} (hf : Seen subp e A f) (i : Ix) :
    Seen subp e A (c.tan i f) := by
  cases m
  · have p : Thin subp r (R r z) (fun t => sp ((1:ℝ) • c.τ i t)) z := by
      pjet [(g.τ i).thin r_pos,g.scale]
    refine (ThinAt.tangent hf r_pos (.one r_pos) g.cone (a := 1) ?_ ?_ p ?_).mono (by ugrow [])
    · exact .of_forall one_pos
    · exact .of_forall (.of_forall fun y => c.tangent y i)
    · exact (jet_tran p.jet).mono (by ugrow [])
  · unfold Env.tan
    pjet [Reg.fderiv hf r_pos,g.τ i,g.scale]

variable {u : Hy VField} {v f : Hy Fabric} {y : Hy (X → State)}

lemma zen (m : Mode z e) (hf : Seen subp e A f) (hu : Seen subp e A u) :
    Seen subp e A (c.zen f u) := by
  have a := m.see g.dir
  have hs (i : Ix) : Seen subp e A (fun t =>
      (q i)ᵀ *ᵥ (c.tan i u t - SmoothBranching.dir (c.ψ t) i • u t)) := by
    pjet [g.tan m hu i,hu,a]
  unfold Env.zen
  pjet [hf, m.see g.B, m.see g.Γ, hu,
    Seen.sum (s := Finset.univ) (fun i _ => hs i)]

lemma snd (m : Mode z e) (hv : Seen subp e A v) :
    Seen subp e A (c.snd v) := by
  have hs (i : Ix) : Seen subp e A (fun t =>
      q i *ᵥ (c.tan i v t - (2 * SmoothBranching.dir (c.ψ t) i) • v t)) := by
    pjet [g.tan m hv i,hv,m.see g.dir]
  unfold Env.snd
  pjet [hv,m.see g.pdQ,m.see g.Γ,
    Seen.sum (s := Finset.univ) (fun i _ => hs i)]

lemma fst (m : Mode z e) (hy : Seen subp e A y) (hf : Seen subp e A f) :
    Seen subp e A (c.fst y f) := by
  unfold Env.fst
  pjet [hy,m.see g.K,m.see g.Q,
    g.zen m (u := fun t => (y t).1) hf (hy.map (ContinuousLinearMap.fst ..))]

lemma extract (m : Mode z e) (hy : Seen subp e A y) (hf : Seen subp e A f) :
    Seen subp e A (c.extract y f) := by
  unfold Env.extract
  pjet [m.see g.Q,m.see g.B,g.fst m hy hf,
    g.zen m (u := fun t => (y t).1) hf (hy.map (ContinuousLinearMap.fst ..))]

lemma L (m : Mode z e) (hy : Seen subp e A y) (hf : Seen subp e A f) :
    Seen subp e A (c.L y f) :=
  (g.fst m hy hf).prodMk (g.snd m (g.extract m hy hf))

lemma L_sub {A' : Hy ℝ} {y' : Hy (X → State)} {f' : Hy Fabric}
    (hy : Thin subp r A y z) (hy' : Thin subp r A' y' z)
    (hf : Thin subp r A f z) (hf' : Thin subp r A' f' z) :
    Ev (c.L (y-y') (f-f') =ᶠ[𝓝 z] c.L y f - c.L y' f') := by
  filter_upwards [hy.diff r_pos, hy'.diff r_pos,
    Thin.diff (g.extract .thin hy hf) r_pos,
    Thin.diff (g.extract .thin hy' hf') r_pos] with _ a b d e
  exact Env.L_sub a b d e

variable {N : Hy (X → Mat 4 10)}
  (l : Ev (c.Law u v f N z))

include l

lemma recover (hy : Thin subp r A (c.state u v) z)
    (hf : Thin subp r A f z) : Thin subp r A v z :=
  (g.extract .thin hy hf).congr (l.mono fun h => h.extract.symm)

lemma pd (hy : Thin subp r A (c.state u v) z)
    (hf : Thin subp r A f z) (hN : Thin subp r 1 N z) :
    Thin subp r A (SmoothBranching.pd 0 (c.state u v)) z := by
  have e : Thin subp r A (Env.err N v) z := by
    unfold Env.err
    refine Seen.prodMk .zero ?_
    pjet [hN,g.recover l hy hf]
  exact ((g.L .thin hy hf).add e).congr (l.mono fun h => h.pd)

lemma start (hu : Thin subp r A u z) (hf : Thin subp r A f z) :
    Thin subp r (A / d r z) (c.state u v) z := by
  have hv : Thin subp r (A / d r z) v z := by
    refine Seen.congr ?_ (l.mono fun h => h.gauge)
    pjet [g.zen .thin hf hu,g.B.thin r_pos,g.Q.thin r_pos,hu.pd r_pos 0,g.thick]
  unfold Env.state
  pjet [hu,g.Q.thin r_pos,hv,g.thick]

end Bounds

end estimates

/-! ## Travel -/

variable {I : Type} [TopologicalSpace I]

structure Moves (K : Hy (Set I)) (c : Hy (I → Env)) (s : Hy I) (z : Hy X) : Prop where
  Γ : Arrives K (fun i => (c i).Γ) s z
  B : Arrives K (fun i => (c i).B) s z
  dir : Arrives K (fun i t => dir ((c i).ψ t)) s z
  Q : Arrives K (fun i => (c i).Q) s z
  inv : Arrives K (fun i => (c i).K) s z
  τ (j : Ix) : Arrives K (fun i => (c i).τ j) s z

namespace Moves

variable {K : Hy (Set I)} {s : Hy I} {z : Hy X}
  {c : Hy (I → Env)} (m : Moves K c s z)

include m

lemma tan {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (I → X → E)} (hf : Arrives K f s z) (j : Ix) :
    Arrives K (fun i => (c i).tan j (f i)) s z :=
  hf.fderiv.clm_apply (m.τ j)

lemma zen {f : Hy (I → Fabric)} {u : Hy (I → VField)}
    (hf : Arrives K f s z) (hu : Arrives K u s z) :
    Arrives K (fun i => (c i).zen (f i) (u i)) s z :=
  hf.sub (m.B.mv ((m.Γ.transpose.mv hu).sub
    (Arrives.sum (s := Finset.univ) fun j _ =>
      (Arrives.constant (q j)ᵀ).mv ((m.tan hu j).sub ((m.dir.apply j).smul hu)))))

lemma snd {v : Hy (I → Fabric)} (hv : Arrives K v s z) :
    Arrives K (fun i => (c i).snd (v i)) s z :=
  ((m.Q.pd 0).mv hv).sub ((m.Γ.mv hv).add
    (Arrives.sum (s := Finset.univ) fun j _ =>
      (Arrives.constant (q j)).mv ((m.tan hv j).sub
        (((Arrives.constant 2).mul (m.dir.apply j)).smul hv))))

lemma L {y : Hy (I → X → State)} {f : Hy (I → Fabric)}
    (hy : Arrives K y s z) (hf : Arrives K f s z) :
    Arrives K (fun i => (c i).L (y i) (f i)) s z :=
  let hz := m.zen hf hy.fst
  let h := m.inv.mv (hy.snd.sub (m.Q.mv hz))
  h.prodMk (m.snd (hz.add (m.B.mv (m.Q.transpose.mv h))))

end Moves

/-! ## Getting transverse regularity -/
section regularity

variable [Zoom] [Depth] [Early]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Hy ℝ} {z : Hy X} {n : ℕ} {f : Hy (X → E)}

def Approx (n : ℕ) (A : Hy ℝ) (f : Hy (X → E)) (z : Hy X) : Prop :=
  ∃ g : Hy (X → E), Pulse.Reg subp r A g z ∧ Thin subp r (A * d r z ^ n) (f - g) z

namespace Scene

variable {h : Hy Half} (σ : Scene h z)
include σ

lemma trace (hf : Thin subp r A f z) :
    Pulse.Reg subp r A (fun y => f (setS h y (s h z))) z := by
  refine hf.plot r_pos (p := fun y => setS h ((disk (R r z) z).go y) (s h z))
    (Looks.of_cone σ.cone ?_ ?_ ?_)
  · exact .of_forall (by intro; rw [Eye.center]; exact setS_self ..)
  · simp only [sp_setS]
    pjet [reg_id subp r_pos z]
  · simp only [s_setS]
    exact .const (thin_s subp r_pos σ.cone).val

lemma reg_prim (hf : Pulse.Reg subp r A f z) :
    Pulse.Reg subp r A (vprim h (fun _ => s h z) f) z := by
  let l : Hy (X → X) := (disk (R r z) z).go
  have hl : AllJetAt subp (R r z) l 0 := reg_id subp r_pos z
  have hs := (reg_s subp r_pos σ.cone).mono σ.scale.1
  refine jet_integral (f := fun y t => f (setS h (l y) t)) ?_ (.const hs.val) hs.jet ?_
  · simp; ugrow []
  intro t ht
  have e : Ev (t = s h z) := ht.mono fun ht => by
    rw [Eye.center] at ht
    change t ∈ Set.uIcc (s h z) (s h z) at ht
    simpa using ht
  refine (hf.plot r_pos (p := fun y : X × ℝ => setS h (l y.1) y.2)
    (x := (0, s h z)) ?_ ?_).congr_point (e.mono fun h => by rw [h])
  · exact .of_forall (by intro; dsimp only [l]; rw [Eye.center]; exact setS_self ..)
  · have hp := jet_pair (D := X) (x := 0) (by simp; ugrow []) hs.val
    have eqn {k : Half} {z : X} {t : ℝ} :
        setS k z t = tx (t - s k z + z 0) (sp z) := by
      unfold setS s
      congr 1; ring
    have ss : AllJetAt subp 1 (fun y => s h (l y)) 0 := hs
    simp only [eqn]
    have a : AllJetAt subp (R r z) (fun y : X × ℝ => l y.1) (0,s h z) := hp.fst.comp_left hl
    have b : AllJetAt subp 1 (fun y : X × ℝ => s h (l y.1)) (0,s h z) := hp.fst.comp_left ss
    have c : AllJetAt subp 1 (fun y : X × ℝ => y.2) (0,s h z) := hp.snd
    pjet [c,a,b,σ.scale]

variable [Slow] [CompleteSpace E]

/-- Gain from a better transverse derivative, using an interval with the
other endpoint either here or out at ordinary scale. -/
lemma gain {p : Hy ℝ} (hp : p ≲[subp] 1)
    (der : ∀ t : Hy ℝ, Ev (t ∈ Set.uIcc p (s h z)) →
      Ev (OnCone h r (setS h z t)) ∧ Ev (ContDiffAt ℝ 1 f (setS h z t)) ∧
      Thin subp r (A / d r (setS h z t)) (pd 0 f) (setS h z t)) :
    Thin subp r A (fun y => f y - f (setS h y p)) z := by
  have h1 : Thin subp r A (vprim h (fun _ => p) (pd 0 f)) z :=
    thin_vprim r_pos (.of_forall one_pos) (by ugrow []) σ.cone
      (.const (by ugrow [r_pos])) (arsinh_cost hp) (vertical_cost σ.scale.1 σ.cone)
      (fun t ht => ⟨(der t ht).1,(der t ht).2.2⟩)
  exact h1.congr (germ_vprim_pd (.of_forall (by intro; exact continuousAt_const))
    fun t ht => (der t ht).2.1)

lemma improve (hf : Thin subp r A f z) (hd : Approx n A (pd 0 f) z) :
    Approx (n+1) A f z := by
  obtain ⟨g,hg,hd⟩ := hd
  let v : Hy (X → E) := vprim h (fun _ => s h z) g
  have hv : Pulse.Reg subp r A v z := σ.reg_prim hg
  have hv' : Thin subp r A v z := hv.thin r_pos
  have here (t : Hy ℝ) (ht : Ev (t ∈ Set.uIcc (s h z) (s h z))) : Ev (setS h z t = z) :=
    ht.mono fun ht => by simp at ht; rw [ht,setS_self]
  have eqn : Ev (pd 0 v =ᶠ[𝓝 z] g) := by
    apply germ_pd_vprim
    · exact .of_forall (by intro; exact continuousAt_const)
    · exact .of_forall (.of_forall fun _ _ => rfl)
    · intro t ht
      filter_upwards [here t ht,hg.cd r_pos 0] with _ e h
      rw [e]
      exact h
    · exact hv.cd r_pos 1
  have w : Thin subp r A (f-v) z := hf.sub hv'
  have wd : Thin subp r (A * d r z ^ n) (pd 0 (f-v)) z := by
    apply hd.congr
    filter_upwards [hf.diff r_pos,hv'.diff r_pos,eqn] with _ h k l
    filter_upwards [h,k,l] with y h k e
    rw [pd_sub h k, e]
    rfl
  refine ⟨_, hv.add (σ.trace w), ?_⟩
  refine (σ.gain (p := s h z) (f := f-v) ?_ ?_).congr
    (.of_forall (.of_forall fun _ => (sub_sub ..).symm))
  · ugrow [σ.thick,vert_size r_pos σ.cone]
  intro t ht
  have e := here t ht
  refine ⟨?_,?_,?_⟩
  · filter_upwards [e,σ.cone] with _ e h
    rwa [e]
  · filter_upwards [e,w.cd r_pos 1] with _ e h
    rwa [e]
  · have l : Ev (d r (setS h z t) = d r z) := e.mono fun e => by rw [e]
    exact (ThinAt.congr_point wd (.of_forall rfl) (e.mono fun e => e.symm)).mono
      (by simp only [pow_succ]; ugrow [l,σ.thick])

end Scene

omit [Depth] [Early] in
/-- Recovery of ordinary jets, debiting powers of scale. -/
lemma ordinary {a : Hy ℝ} (p : Ev (0 < a)) (s : a ≲[subp] 1)
    (h : RoundAt subp a (A * a ^ n) f z) :
    JetAt subp n A f z := by
  induction n generalizing E with
  | zero =>
    exact JetAt.of_order_zero (h.cd p 0)
      (h.val.trans (by simp only [pow_zero,mul_one]; exact .refl _))
  | succ n ih =>
    refine JetAt.of_hasFDerivAt (ih ((h.fderiv p).mono ?_)) (h.val.trans ?_) ?_
    · simp only [pow_succ]
      ugrow [p]
    · have q := s.pow (n+1)
      simp only [one_pow] at q
      ugrow [q]
    · exact (h.cd p 1).mono fun h =>
        (h.eventually (by simp)).mono fun _ h => (h.differentiableAt (by simp)).hasFDerivAt

namespace Approx

omit [Early] in
lemma zero (hf : Thin subp r A f z) : Approx 0 A f z := by
  refine ⟨0,Seen.zero,?_⟩
  simpa using hf

omit [Early] in
lemma congr (hf : Approx n A f z) {g : Hy (X → E)} (e : Ev (g =ᶠ[𝓝 z] f)) :
    Approx n A g z :=
  let ⟨v,h,k⟩ := hf
  ⟨v,h,k.congr (e.mono fun q => q.sub .rfl)⟩

lemma regular {h : Hy Half} (σ : Scene h z) (hf : ∀ n, Approx n A f z) :
    Pulse.Reg subp r A f z := by
  suffices j : AllJetAt subp A f z from
    (roundAt_one.mpr j).shrink (.of_forall one_pos) σ.scale.1
  intro n
  obtain ⟨v,h,k⟩ := hf n
  have j : AllJetAt subp A v z :=
    roundAt_one.mp (h.shrink (by ugrow [sizes r_pos z]) σ.scale.2)
  exact ((ordinary σ.thick.1 σ.thick.2.2 (k.small r_pos)).add (j n)).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

end Approx

variable {c : Hy Env} {Y : Hy (X → State)} {F : Hy Fabric}

lemma Approx.L (g : Bounds c z)
    (hY : Approx n A Y z) (hy : Thin subp r A Y z) (hF : Pulse.Reg subp r A F z) :
    Approx n A (c.L Y F) z := by
  obtain ⟨v,h,k⟩ := hY
  refine ⟨_, g.L .reg h hF, (g.L .thin k (f := F-F) ?_).congr ?_⟩
  · simp only [sub_self]; exact Seen.zero
  · exact (g.L_sub hy (h.thin r_pos) (hF.thin r_pos) (hF.thin r_pos)).mono fun e => e.symm

/-- The infinite-order conclusion from backwards chains of rough
corrections W. We overspill to get such chains; see GaugeProof. -/
lemma regularize [Slow] (g : Bounds c z)
    (hy : Thin subp r A Y z) (hF : Pulse.Reg subp r A F z)
    {err : Hy (X → State)}
    (he : Ev (pd 0 Y =ᶠ[𝓝 z] c.L Y F + err))
    (W : ℕ → Hy (X → State)) (hw : ∀ j, Thin subp r A (W j) z)
    (hd : ∀ j, Ev (pd 0 (W j) =ᶠ[𝓝 z] c.L (W (j+1)) 0 + err)) :
    Pulse.Reg subp r A (Y - W 0) z := by
  suffices ∀ n j, Approx n A (Y - W j) z from
    Approx.regular g.toScene (fun n => this n 0)
  intro n
  induction n with
  | zero => exact fun j => Approx.zero (hy.sub (hw j))
  | succ n ih =>
    intro j
    refine g.improve (hy.sub (hw j))
      (((ih (j+1)).L g (hy.sub (hw _)) hF).congr ?_)
    filter_upwards [hy.diff r_pos, (hw j).diff r_pos, he, hd j,
      g.L_sub hy (hw (j+1)) (hF.thin r_pos) (f' := 0) Seen.zero] with _ a b e d k
    filter_upwards [a,b,e,d,k] with t a b e d k
    rw [sub_zero] at k
    rw [pd_sub a b, e, d, k, Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub, Pi.sub_apply]

end regularity

/-! ## Collar estimates -/

open _root_.Set
section collar

/-- Smooth cutoff one (as a germ) on (-∞,a], zero above b. -/
def cut (a b t : ℝ) : ℝ :=
  Real.smoothTransition (2 * ((b-t) / (b-a)))

lemma cut_one {a b t : ℝ} (h : a < b) (ht : t ≤ a) :
    cut a b =ᶠ[𝓝 t] 1 := by
  refine (gt_mem_nhds (show t < (a+b)/2 by linarith)).mono fun y hy =>
    Real.smoothTransition.one_of_one_le ?_
  rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < b-a)]
  linarith

lemma cut_zero {a b t : ℝ} (h : a < b) (ht : b < t) :
    cut a b =ᶠ[𝓝 t] 0 :=
  (lt_mem_nhds ht).mono fun _ hy => Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hy.le) (sub_nonneg.mpr h.le)))

lemma cut_cd (a b : ℝ) : ContDiff ℝ ∞ (cut a b) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul ((contDiff_const.sub contDiff_id).div_const _))

lemma jet_cut {a b : ℝ} (h : a < b) (β : Budget) (t : Hy ℝ) :
    AllJetAt β 1 (cut a b) t := by
  by_cases lo : Ev (t ≤ a)
  · exact (AllJetAt.const (by ugrow [])).congr (lo.mono (cut_one h))
  by_cases hi : Ev (b < t)
  · exact AllJetAt.zero.congr (hi.mono (cut_zero h))
  refine .of_compact (s := Icc a b) isCompact_Icc (fun _ _ => (cut_cd a b).contDiffAt) ?_
  filter_upwards [ev_not.mpr lo,ev_not.mpr hi] with _ l u using
    ⟨(not_le.mp l).le, not_lt.mp u⟩

variable [Zoom] [Depth] [Early]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {c : Hy Env} {S : Hy (Set X)} {ht : Hy (X → ℝ)} {z : Hy X}

/-- A collar on one cone half. Rectangular in vertical label through a
fixed (subpower-budget) width; height-independent bounds throughout. -/
structure Strip (c : Hy Env) (S : Hy (Set X)) (ht : Hy (X → ℝ)) : Prop where
  bounds {z : Hy X} : Ev (z ∈ S) → Bounds c z
  height {z : Hy X} : Ev (z ∈ S) → Pulse.Reg subp r 1 ht z
  thick {z : Hy X} : Ev (z ∈ S) → ∃ ℓ : Hy ℝ,
    ℓ ≐[subp] 1 ∧ Ev (0 < ℓ ∧ ∀ t : ℝ, |t| ≤ |s c.h z| ∨ |t| ≤ ℓ → setS c.h z t ∈ S)

/-- Through any fixed intermediate ceiling. -/
def Low (ht : Hy (X → ℝ)) (z : Hy X) : Prop :=
  ∃ a : ℝ, a < 1 ∧ Ev (ht z ≤ a)

namespace Strip

variable (g : Strip c S ht)
include g

omit [Early] in
lemma vertical (hz : Ev (z ∈ S)) {t : Hy ℝ} (h : Ev (|t| ≤ |s c.h z|)) :
    Ev (setS c.h z t ∈ S) :=
  let ⟨_,_,q⟩ := g.thick hz
  (h.and q).mono fun k => k.2.2 _ (.inl k.1)

omit [Early] in
lemma cut {a b : ℝ} (hab : a < b) (hz : Ev (z ∈ S)) :
    Pulse.Reg subp r 1 (cut a b ∘ ht) z := (g.height hz).comp_left (jet_cut hab _ _)

lemma cont (hz : Ev (z ∈ S)) : Ev (ContinuousAt ht z) :=
  ((g.height hz).cd r_pos 1).mono fun h => h.continuousAt

lemma one {a b : ℝ} (hab : a < b) (hz : Ev (z ∈ S)) (hl : Ev (ht z ≤ a)) :
    Ev (Gauge.cut a b ∘ ht =ᶠ[𝓝 z] 1) :=
  (hl.and (g.cont hz)).mono fun h => h.2.eventually (cut_one hab h.1)

lemma zero {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hz : Ev (z ∈ S)) (hl : ¬Low ht z) :
    Ev (Gauge.cut a b ∘ ht =ᶠ[𝓝 z] 0) :=
  have hn : ¬Ev (ht z ≤ b) := fun h => hl ⟨b,hb,h⟩
  ((ev_not.mpr hn).and (g.cont hz)).mono fun h => h.2.eventually (cut_zero hab (not_le.mp h.1))

omit g [Zoom] [Depth] [Early] in
private lemma point {x l : ℝ} (h : 0 < l) :
    ∃ p : ℝ, l ≤ |p| ∧ |p| ≤ l + |x| ∧
    ∀ t ∈ uIcc p x, |x| ≤ |t| ∧ (|t| ≤ |x| ∨ |t| ≤ l) := by
  by_cases y : l ≤ |x|
  · exact ⟨x,y,by linarith,by simp⟩
  have v := abs_lt.mp (not_le.mp y)
  rcases le_total 0 x with zero|zero
  · refine ⟨l,le_abs_self _,by rw [abs_of_pos h]; linarith [abs_nonneg x],?_⟩
    rw [uIcc_of_ge v.2.le]
    rintro t ⟨xt,tl⟩
    rw [abs_of_nonneg zero, abs_of_nonneg (zero.trans xt)]
    exact ⟨xt,.inr tl⟩
  · refine ⟨-l, by simp [abs_of_pos h],by rw [abs_neg,abs_of_pos h]; linarith [abs_nonneg x],?_⟩
    rw [uIcc_of_le v.1.le]
    rintro t ⟨lt,tx⟩
    rw [abs_of_nonpos zero,abs_of_nonpos (tx.trans zero)]
    exact ⟨neg_le_neg tx,.inr (neg_le.mpr lt)⟩

lemma edge (hz : Ev (z ∈ S)) :
    ∃ p : Hy ℝ, p ≐[subp] 1 ∧ d r (setS c.h z p) ≐[subp] 1 ∧
    ∀ t : Hy ℝ, Ev (t ∈ uIcc p (s c.h z)) →
      Ev (setS c.h z t ∈ S) ∧ d r z ≲[subp] d r (setS c.h z t) := by
  obtain ⟨l,e,h⟩ := g.thick hz
  obtain ⟨p,w⟩ := ev_exists.mp (h.mono fun hl => point (x := s c.h z) hl.1)
  have d0 := (g.bounds hz).thick
  have k := (g.bounds hz).cone
  have v0 := vert_size r_pos k
  have hp : p ≐[subp] 1 := by ugrow [d0,v0,w.mono (fun q => And.intro q.1 q.2.1),h.mono (fun q => q.1),e]
  have mid (t : Hy ℝ) (ht : Ev (t ∈ uIcc p (s c.h z))) :
      Ev (setS c.h z t ∈ S) ∧ d r z ≲[subp] d r (setS c.h z t) := by
    have q := (w.and ht).mono fun hw => hw.1.2.2 _ hw.2
    have m := (h.and q).mono fun e => e.1.2 _ e.2.2
    exact ⟨m,by ugrow [v0,q.mono (fun k => k.1),set_size r_pos k (g.bounds m).cone]⟩
  have endpt := g.bounds (mid p (.of_forall left_mem_uIcc)).1
  exact ⟨p,hp,by ugrow [hp,endpt.thick,set_size r_pos k endpt.cone],mid⟩

variable [Slow] [CompleteSpace E]

/-- Gain a power of d on integrating the transverse derivative
from an ordinary d-value, localized in height. -/
lemma improve {A : Hy ℝ} {m : ℕ} {f : Hy (X → E)}
    (hf : ∀ {z : Hy X}, Ev (z ∈ S) → Low ht z →
      Thin subp r (A / d r z ^ m / d r z) f z ∧
      Thin subp r (A / d r z ^ m / d r z) (pd 0 f) z)
    (hz : Ev (z ∈ S)) (lo : Low ht z) :
    Thin subp r (A / d r z ^ m) f z := by
  obtain ⟨a,ha,low⟩ := lo
  obtain ⟨b,hab,hb⟩ := exists_between ha
  let χ : Hy (X → ℝ) := Gauge.cut a b ∘ ht
  let F : Hy (X → E) := χ • f
  have cut_est {y : Hy X} (hy : Ev (y ∈ S)) :
      Thin subp r (A / d r y ^ m / d r y) F y ∧
      Thin subp r (A / d r y ^ m / d r y) (pd 0 F) y := by
    by_cases l : Low ht y
    · obtain ⟨h,k⟩ := hf hy l
      have b : Pulse.Reg subp r 1 χ y := g.cut hab hy
      have w := b.thin r_pos
      refine ⟨(w.smul h).mono (by ugrow []),?_⟩
      have j := ((b.pd r_pos 0).thin r_pos).mono (W₂ := 1) (by ugrow [(g.bounds hy).scale])
      refine (((j.smul h).add (w.smul k)).mono (by ugrow [])).congr ?_
      exact ((w.diff r_pos).and (h.diff r_pos)).mono fun e =>
        (e.1.and e.2).mono fun _ d => pd_smul d.1 d.2
    · have e : Ev (F =ᶠ[𝓝 y] fun _ => 0) :=
        (g.zero hab hb hy l).mono fun e => e.mono fun _ d => by
          exact (congrArg (· • _) d).trans (zero_smul ..)
      refine ⟨Seen.zero.congr e, Seen.zero.congr ?_⟩
      exact e.mono fun e => (e.pd 0).trans (.of_forall fun _ => pd_const _)
  obtain ⟨p,q,d1,mid⟩ := g.edge hz
  let σ := (g.bounds hz).toScene
  have dm := σ.thick.1.mono fun h => pow_pos h m
  have start : Thin subp r (A / d r z ^ m) (fun y => F (setS c.h y p)) z := by
    obtain ⟨v,k⟩ := mid p (.of_forall left_mem_uIcc)
    refine thin_vertical (o := fun _ => p) r_pos (.of_forall one_pos) (by ugrow []) σ.cone
      (.const (by ugrow [r_pos])) (g.bounds v).cone ((cut_est v).1.mono ?_)
    ugrow [k.pow m,d1,dm]
  have w := σ.gain (f := F) (A := A / d r z ^ m) q.1 fun t ht => by
    obtain ⟨v,k⟩ := mid t ht
    refine ⟨(g.bounds v).cone, (cut_est v).1.cd r_pos 1, (cut_est v).2.mono ?_⟩
    ugrow [dm, k.pow m]
  refine (w.add start).congr ?_
  exact (g.one hab hz low).mono fun e => e.mono fun y k => by
    simp only [sub_add_cancel]
    exact ((congrArg (· • f y) k).trans (one_smul ℝ _)).symm

end Strip

variable {u : Hy VField} {v F : Hy Fabric}
variable [Slow]

/-- Rapid linear decay. -/
lemma Strip.linear (g : Strip c S ht)
    (l : ∀ {z : Hy X}, Ev (z ∈ S) → Low ht z →
      Ev (c.Law u v F 0 z) ∧ (∀ m : ℕ, Thin subp r (r * (r / d r z)^m) u z) ∧
      ∀ n : ℕ, Thin subp r (r^n) F z)
    (hz : Ev (z ∈ S)) (lo : Low ht z) (n : ℕ) :
    Thin subp r (r^n) u z := by
  let P (m : ℕ) : Prop :=
    ∀ {z : Hy X}, Ev (z ∈ S) → Low ht z → Thin subp r (r^n / d r z ^ m) (c.state u v) z
  have k {z : Hy X} (hz : Ev (z ∈ S)) (m : ℕ) :
      Ev (0 < d r z ^ m) ∧ d r z ^ m ≲[subp] 1 :=
    let w := (g.bounds hz).thick
    ⟨w.1.mono fun h => pow_pos h _, by simpa only [one_pow] using w.2.2.pow m⟩
  have start : P n := by
    intro x hx lo
    obtain ⟨law,hu,hf⟩ := l hx lo
    refine ((g.bounds hx).start law (hu n) ((hf (n+1)).mono ?_)).mono ?_
    · simp only [pow_succ,div_pow]
      ugrow [k hx n]
    · simp only [div_pow]
      ugrow [(g.bounds hx).thick]
  have step (m : ℕ) (ih : P (m+1)) : P m := by
    intro x hx lo
    refine g.improve ?_ hx lo
    intro z hz lo
    obtain ⟨law,_,hf⟩ := l hz lo
    have w := ih hz lo
    have w' := (g.bounds hz).pd law w ((hf n).mono (by ugrow [k hz (m+1)])) .zero
    simp only [pow_succ] at w w'
    exact ⟨w.mono (by ugrow []),w'.mono (by ugrow [])⟩
  have w : P 0 := Nat.decreasingInduction (motive := fun m _ => P m)
    (fun _ _ => step _) start (Nat.zero_le n)
  have e := w hz lo
  simp only [pow_zero, div_one] at e
  exact e.map (ContinuousLinearMap.fst ..)

/-! ## Strong case -/

structure Strong (c : Hy Env) (S : Hy (Set X)) (ht : Hy (X → ℝ)) (u : Hy VField)
    (v F : Hy Fabric) (N : Hy (X → Mat 4 10)) extends Strip c S ht where
  law {z : Hy X} : Ev (z ∈ S) → Low ht z → Ev (c.Law u v F N z)
  gauge {z : Hy X} : Ev (z ∈ S) → Low ht z → Thin subp r (b*r) u z
  residual {z : Hy X} : Ev (z ∈ S) → Low ht z → Pulse.Reg subp r (b*r) F z
  perturb {z : Hy X} : Ev (z ∈ S) → Low ht z → Thin subp r (r / d r z) N z

namespace Strong

variable {N : Hy (X → Mat 4 10)} (g : Strong c S ht u v F N)
include g

lemma state (hz : Ev (z ∈ S)) (lo : Low ht z) :
    Thin subp r (b*r) (c.state u v) z := by
  refine (g.improve (A := b*r) (m := 0) ?_ hz lo).mono ?_
  · intro x hx lx
    simp only [pow_zero, div_one]
    have a := g.bounds hx
    have l := g.law hx lx
    have hf := (g.residual hx lx).thin r_pos
    have w := a.start l (g.gauge hx lx) hf
    exact ⟨w, a.pd l w (hf.mono (by ugrow [a.thick]))
      ((g.perturb hx lx).mono (by ugrow [a.thick]))⟩
  · simp only [pow_zero, div_one]; exact .refl _

lemma err (hz : Ev (z ∈ S)) (lo : Low ht z) :
    Thin subp r (r^2 / d r z) (Env.err N v) z := by
  have hv := (g.bounds hz).recover (g.law hz lo) (g.state hz lo)
    ((g.residual hz lo).thin r_pos)
  unfold Env.err
  refine Seen.prodMk .zero ?_
  pjet [hv,g.perturb hz lo,b_small]

end Strong

abbrev Ink := X → State

/-- Rough correction. -/
def source (ht : X → ℝ) (N : X → Mat 4 10) (v : Fabric) : Ink :=
  (cut (1/2) (3/4) ∘ ht) • Env.err N v

def iterate (c : Env) (G : Ink) : ℕ → Ink
| 0 => 0
| n+1 => vprim c.h (fun _ => 0) (c.L (iterate c G n) 0 + G)

namespace Strong

variable {N : Hy (X → Mat 4 10)} (g : Strong c S ht u v F N)
include g

lemma forcing (hz : Ev (z ∈ S)) :
    Thin subp r (r^2 / d r z) (source ht N v) z := by
  unfold source
  have a : (1/2 : ℝ) < 3/4 := by norm_num
  by_cases l : Low ht z
  · exact (((g.cut a hz).thin r_pos).smul (g.err hz l)).mono (by ugrow [])
  refine Seen.zero.congr ?_
  exact (g.zero a (by norm_num) hz l).mono fun e => e.mono fun y d =>
    (congrArg (· • Env.err N v y) d).trans (zero_smul ..)

end Strong

def Small (S : Hy (Set X)) (w : Hy Ink) : Prop :=
  ∀ {z : Hy X}, Ev (z ∈ S) → Thin subp r (r^2) w z

def Cost (S : Hy (Set X)) (G : Hy Ink) : Prop :=
  ∀ {z : Hy X}, Ev (z ∈ S) → Thin subp r (r^2 / d r z) G z

namespace Strip

variable {G : Hy Ink} (g : Strip c S ht)
include g

lemma prim {W : Hy Ink} (hw : Small S W) (hG : Cost S G) :
    let f : Hy Ink := c.L W 0 + G
    let w : Hy Ink := vprim c.h (fun _ => 0) f
    Small S w ∧ ∀ {z : Hy X}, Ev (z ∈ S) → Ev (pd 0 w =ᶠ[𝓝 z] f) := by
  intro f w
  have q : Cost S f := by
    intro z hz
    have k := g.bounds hz
    exact ((k.L .thin (hw hz) (f := 0) .zero).mono (by ugrow [k.thick])).add (hG hz)
  have p : Small S w := by
    intro z hz
    have k := g.bounds hz
    exact thin_vprim_zero r_pos (.of_forall one_pos) (by ugrow []) k.cone
      (vertical_cost k.scale.1 k.cone) (fun _ h => q (g.vertical hz h))
  exact ⟨p, fun hz => germ_pd_vprim (.of_forall (by intro; exact continuousAt_const))
    (.of_forall (.of_forall fun _ _ => rfl))
    (fun _ h => (q (g.vertical hz (in_span h))).cd r_pos 0) ((p hz).cd r_pos 1)⟩

lemma steps (hG : Cost S G) (n : ℕ) : Small S (iterate c G n) := by
  induction n with
  | zero => exact fun _ => Seen.zero
  | succ n ih =>
    simp only [iterate]
    exact (g.prim ih hG).1

end Strip

/-- Approximation of u using n rough steps (first component of Y-W). -/
def dye (u : VField) (w : Ink) (z : X) : X := u z - (w z).1

namespace Strong

variable {N : Hy (X → Mat 4 10)} (g : Strong c S ht u v F N)
include g

lemma colored {k : Hy ℕ} (hk : Near atTop k)
    (small : ∀ j : ℕ, Small S (iterate c (source ht N v) (k-j)))
    (hz : Ev (z ∈ S)) (hl : Ev (ht z ≤ 1/2)) :
    let D : Hy VField := dye u (iterate c (source ht N v) k)
    Pulse.Reg subp r (b*r) D z ∧ Thin subp r (r^2) (u - D) z := by
  intro D
  let W (j : ℕ) : Hy Ink := iterate c (source ht N v) (k-j)
  have lo : Low ht z := ⟨1/2,by norm_num,hl⟩
  have d (j : ℕ) :
      Ev (pd 0 (W j) =ᶠ[𝓝 z] c.L (W (j+1)) 0 + Env.err N v) := by
    filter_upwards [(g.prim (small (j+1)) g.forcing).2 hz, near_atTop.mp hk (j+1),
      g.one (b := 3/4) (by norm_num) hz hl] with _ e hj h1
    dsimp only [W]
    conv_lhs => rw [show k - j = k - (j+1) + 1 by omega, iterate]
    refine e.trans ?_
    exact EventuallyEq.add .rfl (h1.mono fun t a =>
      (congrArg (· • Env.err N v t) a).trans (one_smul ℝ _))
  have p := regularize (g.bounds hz) (g.state hz lo) (g.residual hz lo)
    ((g.law hz lo).mono fun h => h.pd) W
    (fun j => (small j hz).mono (by ugrow [r_tick])) d
  refine ⟨p.map (ContinuousLinearMap.fst ..),?_⟩
  exact ((small 0 hz).map (ContinuousLinearMap.fst ..)).congr
    (.of_forall (.of_forall fun _ => sub_sub_cancel ..))

end Strong

end collar

lemma Env.L_zero (c : Env) : c.L 0 0 = 0 := by
  have z : c.zen 0 0 = 0 := by
    funext x
    simp [zen,tan]
  have f : c.fst 0 0 = 0 := by
    funext x
    simp [fst, show c.zen 0 (fun _ => 0) = _ from z]
  have v : c.extract 0 0 = 0 := by
    funext x
    simp [extract, show c.zen 0 (fun _ => 0) = _ from z,f]
  funext x
  simp [L,v,f,snd,tan]

lemma iterate_zero (c : Env) (n : ℕ) : iterate c 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate,ih,c.L_zero,add_zero]
    funext x
    simp [vprim]

lemma source_zero (ht : X → ℝ) (v : Fabric) : source ht 0 v = 0 := by
  funext x
  simp [source,Env.err]

/-! ## Uniform choice for families -/

variable [Zoom] [Depth] [Early] [Slow]

structure Palette (K : Hy (Set I)) (S : Hy (I → Set X)) (ht : Hy (I → X → ℝ))
    (c : Hy (I → Env)) (G : Hy (I → Ink)) : Prop where
  strip {i : Hy I} : Ev (i ∈ K) → Strip (c i) (S i) (ht i)
  cost {i : Hy I} : Ev (i ∈ K) → Cost (S i) (G i)
  move {i : Hy I} {z : Hy X} : Ev (i ∈ K) → Ev (z ∈ S i) → Moves K c i z
  travel : Travels K S G
  fixed : Ev (∀ i j, (c i).h = (c j).h)

namespace Palette

variable {K : Hy (Set I)} {S : Hy (I → Set X)} {ht : Hy (I → X → ℝ)}
  {c : Hy (I → Env)} {G : Hy (I → Ink)} (p : Palette K S ht c G)
include p

omit [Early] [Slow] in
lemma prim {F : Hy (I → Ink)} (t : Travels K S F) :
    Travels K S (fun i => vprim (c i).h (fun _ => 0) (F i)) := by
  intro i hi z hz
  suffices a : Arrives K (fun j => vprim (c i).h (fun _ => 0) (F j)) i z from
    a.congr hi (p.fixed.mono fun h => .of_forall fun t => by rw [h i t.1])
  have h := p.strip hi
  have v := (h.bounds hz).cone
  let k : Hy Half := (c i).h
  refine Arrives.integral (r := fun j y => F j (setS k y.1 y.2)) .zero
    (.fixed (fun _ => v.mono fun q => smooth_s k q.pos)) ?_
  intro a ha
  have r : Arrives K (fun _ y => setS k y.1 y.2) i (z,a) := by
    refine .fixed (fun _ => v.mono fun q => ?_)
    exact (contDiffAt_snd.add (contDiffAt_const.mul
      ((smooth_ρ q.pos).comp (f := Prod.fst) (z,a) contDiffAt_fst))).tx contDiffAt_fst.sp
  exact r.andThen (t hi (h.vertical hz (in_span ha)))

omit [Early] [Slow] in
lemma route (n : ℕ) :
    Travels K S (fun i => iterate (c i) (G i) n) := by
  induction n with
  | zero => exact fun _ _ _ _ => Arrives.zero
  | succ n ih =>
    simp only [iterate]
    apply p.prim
    intro i hi z hz
    exact ((p.move hi hz).L (ih hi hz) Arrives.zero).add (p.travel hi hz)

lemma choose :
    ∃ k : Hy ℕ, Near atTop k ∧
      (∀ i : Hy I, Ev (i ∈ K) → ∀ j : ℕ, Small (S i) (iterate (c i) (G i) (k-j))) ∧
      Travels K S (fun i => iterate (c i) (G i) k) := by
  let W : Hy (ℕ → I → Ink) := fun j i => iterate (c i) (G i) j
  let test : Hy (ℕ → ℕ → Prop) := fun k j =>
    ∀ i ∈ K, ∀ z ∈ S i,
      let f := W j i ∘ (lens r 1 z).go
      TendsCAt k (𝓝[K] i) (W j) (W j i) z ∧
      ContDiffAt ℝ k f 0 ∧
      |jnorm k f 0| ≤ b⁻¹ ^ (1 / (k+1 : ℝ)) * |r^2|
  have ok (k j : ℕ) : Ev (test k j) := by
    refine ev_forall.mpr fun i => ev_imp.mpr fun hi =>
      ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    have a := (p.strip hi).steps (p.cost hi) j hz k
    exact (p.route j hi hz k).and (a.cd.and
      (b_huge.bound_subpow_iff.mp a.bound _ (.const _) (.of_forall (by intro; positivity))))
  obtain ⟨k,hk,w⟩ := overspill (fun k => ∀ j ≤ k, test k j) (by
    intro k
    change ∀ᶠ i in uf, ∀ j ∈ Iic k, @test i k j
    exact (eventually_all_finite (finite_Iic k)).mpr fun j _ => ok k j)
  have le := near_atTop.mp hk
  refine ⟨k,hk,?_,?_⟩
  · intro i hi j z hz n
    constructor
    · filter_upwards [w,hi,hz,le n] with _ w hi hz l
      exact (w (k-j) (Nat.sub_le ..) _ hi _ hz).2.1.of_le (by exact_mod_cast l)
    · refine b_huge.bound_subpow_iff.mpr fun ε he ep => ?_
      obtain ⟨e,ee⟩ := std_zero_iff.mp he
      obtain ⟨m,q⟩ := exists_nat_one_div_lt
        (show 0 < e from ev_const.mp ((ee.and ep).mono fun h => h.1 ▸ h.2))
      filter_upwards [w,hi,hz,le n,ee,le m,b_huge.one_lt] with _ w hi hz l ee m' h
      rw [ee]
      refine le_trans ?_ ((w (k-j) (Nat.sub_le ..) _ hi _ hz).2.2.trans
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h.le
          ((one_div_le_one_div_of_le (by positivity) (by gcongr)).trans q.le))
          (abs_nonneg _)))
      rw [abs_of_nonneg (jnorm_nonneg ..)]
      exact (jnorm_mono l).trans (le_abs_self _)
  · intro i hi z hz n
    filter_upwards [w,hi,hz,le n] with _ w hi hz l
    exact (w k le_rfl _ hi _ hz).1.of_le (by exact_mod_cast l)

end Palette

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Gauge
