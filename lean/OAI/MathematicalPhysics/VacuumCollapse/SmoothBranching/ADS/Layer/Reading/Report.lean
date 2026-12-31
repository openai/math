module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Reading.Dials
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray.RayHamilton
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFGAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Harbor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallBoundaryFGTends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.ReturnPlane
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone

/-!
# Readout of the reflection layer

We complete both rays and stress estimates here.

## Smallness of a null root

ADi and ADl, propagating null rays and a null sheet through both
layers. We take a common chart for the ray ODE, choosing a schedule
for depth as a function of a longitudinal variable ξ and retarded
time u.

Here is the local smallness analysis used in either PEC region.
We compute covectors dual to our longitudinal and Cartesian label
coordinates via the boost, and only use metric estimates in PEC
components with derivatives taken w.r.t. tags. In particular,
angular terms from transverse momenta here carry the inverse PEC
radius and vanish in the limit. The schedule is regular and strictly
advancing; the rate −∂ξ depth can be small without causing any
problem for the root.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Reading

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

noncomputable section
open SmoothBranching.Extensions Ultra.Extensions Ultra.NearJet.Extensions
open scoped DecArith

section

open _root_.Set _root_.Filter Ultra
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open Ray.Hamilton

namespace Ribbon

variable (e : ℝ) (d : ℝ × ℝ → ℝ) (b : Boost)

def pair (x : V 4) : ℝ × ℝ := (x 0, radius x - e)

def tag (x : V 4) : V 4 :=
  label (pair e x).2 (d (pair e x)) (angle x)

def into := b.cast ∘ tag e d

def rate (x : V 4) := -fderiv ℝ d (pair e x) (1,0)
def slope (x : V 4) := fderiv ℝ d (pair e x) (0,1)

/-- Scaled longitudinal covector. -/
def axial (x : V 4) :=
  slope e d x • b.rig.dU (angle x) - b.rig.dD (angle x)

/-- Transverse covector. -/
def outer (x : V 4) (p : V 3) :=
  (p ⬝ᵥ angle x) • b.rig.dU (angle x) +
  (radius x * (b.rig.R b.α (tag e d x))⁻¹) • tx 0 (p - (p ⬝ᵥ angle x) • angle x)

lemma cd_pair {k : ℕ∞ω} {x : V 4} (hx : 0 < radius x) :
    ContDiffAt ℝ k (pair e) x :=
  cd_zero.contDiffAt.prodMk ((cd_radius hx).sub contDiffAt_const)

lemma cd_tag {k : ℕ∞ω} {x : V 4} (hx : 0 < radius x)
    (c : ContDiffAt ℝ k d (pair e x)) : ContDiffAt ℝ k (tag e d) x :=
  (cd_pair e hx).snd.tx ((contDiffAt_const.add (c.comp x (cd_pair e hx))).smul (cd_angle hx))

section
variable [Request] [Design] [Moment]

/-- Expression for the propagation chart in one region. -/
structure Uses (C : Chart) (n : Nav) (k : ℕ) (x : V 4) : Prop where
  pos : 0 < radius x
  valid : 0 < 1 + d (pair e x)
  advancing : 0 < rate e d x
  cd : ContDiffAt ℝ (k + 1) d (pair e x)
  eqn : C.Φ =ᶠ[𝓝 x] fun z => b.point n (tag e d z)
  link : b.Bridge n (tag e d x) (C.Φ x)

namespace Uses
variable {e d b} {C : Chart} {n : Nav} {k : ℕ} {x : V 4}
variable (h : Uses e d b C n k x)
include h

lemma cd_into : ContDiffAt ℝ ((k : ℕ∞ω) + 1) (into e d b) x :=
  (b.rig.cd_cast h.link.pos).comp x (cd_tag _ _ h.pos h.cd)

lemma eventually : ∀ᶠ z in 𝓝 x, Uses e d b C n k z := by
  have cp := (cd_pair (k := 1) e h.pos).continuousAt
  have ca : ContinuousAt (rate e d) x :=
    (((h.cd.continuousAt_fderiv (by simp)).comp cp).clm_apply continuousAt_const).neg
  filter_upwards [near_radius h.pos, (continuousAt_const.add (h.cd.continuousAt.comp cp)).eventually
    (lt_mem_nhds h.valid), ca.eventually (lt_mem_nhds h.advancing), h.eqn.eventuallyEq_nhds,
    cp.eventually (h.cd.eventually (by simp)),
    (cd_tag _ _ h.pos h.cd).continuousAt.eventually h.link.near_tag] with z p v a e c l
  exact ⟨p,v,a,c,e,(e.eq_of_nhds).symm ▸ l⟩

lemma pos_into : 0 < radius (into e d b x) := h.link.source.target.pos

lemma depth_eq : depth (tag e d x) = d (pair e x) :=
  depth_label h.valid (rad_angle h.pos)

lemma angle_into : angle (into e d b x) = angle x :=
  h.link.source.angle_cast.trans (angle_label h.valid (rad_angle h.pos))

lemma chain {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : V 4 → E}
    (cf : ContDiffAt ℝ 1 f (into e d b x))
    (eqn : f ∘ into e d b =ᶠ[𝓝 x] g) (v : V 4) :
    fderiv ℝ f (into e d b x) (jacmat (into e d b) x *ᵥ v) = fderiv ℝ g x v := by
  rw [← eqn.fderiv_eq, fderiv_comp _ (cf.differentiableAt (by simp))
    (h.cd_into.differentiableAt (by simp)), jacmat_mulVec]; rfl

lemma pull_U (v : V 4) :
    b.rig.dU (angle x) ⬝ᵥ (jacmat (into e d b) x *ᵥ v) = angle x ⬝ᵥ sp v := by
  have eqn : b.rig.U b.α ∘ into e d b =ᶠ[𝓝 x] fun z => radius z - e := by
    filter_upwards [h.eventually] with z hz
    exact hz.link.source.U_cast.trans (label_zero ..)
  have a := h.chain (b.rig.cd_U h.pos_into) eqn v
  rwa [Rig.fderiv_U _ h.pos_into, h.angle_into, fderiv_sub_const, fderiv_radius h.pos] at a

lemma pull_D (v : V 4) :
    b.rig.dD (angle x) ⬝ᵥ (jacmat (into e d b) x *ᵥ v) =
      -(rate e d x * v 0) + slope e d x * (angle x ⬝ᵥ sp v) := by
  have eqn : b.rig.D b.α ∘ into e d b =ᶠ[𝓝 x] d ∘ pair e := by
    filter_upwards [h.eventually] with z hz
    exact hz.link.source.D_cast.trans hz.depth_eq
  have a := h.chain (b.rig.cd_D h.pos_into) eqn v
  rw [Rig.fderiv_D _ h.pos_into, h.angle_into] at a
  have fp : fderiv ℝ (pair e) x v =
      v 0 • ((1,0) : ℝ × ℝ) + (angle x ⬝ᵥ sp v) • ((0,1) : ℝ × ℝ) := by
    unfold pair
    rw [((cd_zero (k := 1)).contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.prodMk
      (((cd_radius (k := 1) h.pos).differentiableAt one_ne_zero).hasFDerivAt.sub_const e)
      |>.fderiv]
    ext <;> simp [fderiv_zero_slot, fderiv_radius h.pos]
  rw [a, fderiv_comp _ (h.cd.differentiableAt (by simp))
    ((cd_pair (k := 1) e h.pos).differentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply, fp, map_add, map_smul, map_smul, rate, slope,
    smul_eq_mul, smul_eq_mul]
  ring

lemma pull_axial :
    (jacmat (into e d b) x)ᵀ *ᵥ axial e d b x = rate e d x • tx 1 0 := by
  refine dual_of fun v => ?_
  rw [axial, sub_dotProduct, smul_dotProduct, smul_dotProduct, h.pull_D, h.pull_U,
    smul_eq_mul, smul_eq_mul, Rig.tx_dot, zero_dotProduct]
  ring

lemma pull_outer (p : V 3) :
    (jacmat (into e d b) x)ᵀ *ᵥ outer e d b x p = tx 0 p := by
  refine dual_of fun v => ?_
  have a := h.chain (cd_angle h.pos_into) (h.eventually.mono fun _ g => g.angle_into) v
  rw [fderiv_angle h.pos_into, h.angle_into, fderiv_angle h.pos] at a
  have z := congrArg (fun w => p ⬝ᵥ (radius x • w)) a
  have R : radius (into e d b x) = _ := h.link.source.radius_cast
  simp only [R, smul_inv_smul₀ h.pos.ne', dotProduct_smul, screen, dotProduct_sub,
    smul_eq_mul] at z
  rw [outer, add_dotProduct, smul_dotProduct, smul_dotProduct, h.pull_U, Rig.tx_dot,
    sub_dotProduct, smul_dotProduct, Rig.tx_dot]
  simp only [smul_eq_mul]
  linear_combination z

lemma into_det : (jacmat (into e d b) x).det ≠ 0 := by
  rw [← Matrix.det_transpose, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_isUnit]
  intro z
  refine ⟨(z 0 / rate e d x) • axial e d b x + outer e d b x (sp z), ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, h.pull_axial, h.pull_outer,
    smul_smul, div_mul_cancel₀ _ h.advancing.ne']
  funext i
  cases i using Fin.cases <;> simp [tx, sp]

lemma world : C.Φ =ᶠ[𝓝 x] b.world n ∘ into e d b :=
  h.eventually.mono fun _ g => g.link.world_eq.symm

lemma jac : jacmat C.Φ x = jacmat (b.world n) (into e d b x) * jacmat (into e d b) x := by
  rw [← jacmat_comp (f := into e d b) (z := x) h.link.atlas.diff (h.cd_into.differentiableAt (by simp))]
  simp only [jacmat, pd, h.world.fderiv_eq]

lemma det : (jacmat C.Φ x).det ≠ 0 := by
  rw [h.jac, Matrix.det_mul]
  exact mul_ne_zero h.link.atlas.det h.into_det

lemma regular : ContDiffAt ℝ k C.Φ x :=
  ((h.link.atlas.cd.of_le (show (k : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).comp x
    (h.cd_into.of_le le_self_add)).congr_of_eventuallyEq
    h.world

lemma inverse (u v : V 4) :
    bil (b.boost n C.W.h.mat (b.cast (tag e d x)))⁻¹ u v =
      b.stretch (C.Φ x)^2 * bil (C.g.mat x)⁻¹
        ((jacmat (into e d b) x)ᵀ *ᵥ u) ((jacmat (into e d b) x)ᵀ *ᵥ v) := by
  change _ = _ * bil (pull (C.W.h.mat (C.Φ x)) (jacmat C.Φ x))⁻¹ _ _
  rw [h.link.boost_eq, Coord.inv_smul, inv_pow, inv_inv, smul_bil,
    h.jac, pull_mul, bil_inv_pull _ h.into_det]
  rfl

end Uses
end

def point (q : Param) := tx q.1 q.2.1

section
variable [Request] [Design] [Moment]

/-- Normalization of the chart quadratic by the depth rate and
the boost's conformal factor. -/
def normalized (C : Chart) (n : Nav) (q : Param) : Quad :=
  let x := point q
  let g := b.boost n C.W.h.mat (b.cast (tag e d x))
  let u := axial e d b x
  let v := outer e d b x q.2.2
  ⟨bil g⁻¹ u u, bil g⁻¹ u v, bil g⁻¹ v v⟩

lemma certificate {e d b} {C : Chart} {n : Nav} {k : ℕ} {q : Param}
    (h : Uses e d b C n k (point q)) :
    let v := rate e d (point q)
    let r := normalized e d b C n q
    0 < v ∧ ∃ L, 0 < L ∧ v * (C.quad q).a = L * r.a ∧
      (C.quad q).d = L * r.d ∧ (C.quad q).c = v * L * r.c := by
  have ha := h.advancing
  have hs := h.link.stretch_pos
  refine ⟨ha, (rate e d (point q) * b.stretch (C.Φ (point q))^2)⁻¹, by positivity, ?_⟩
  simp only [normalized, h.inverse, h.pull_axial, h.pull_outer, bil_smul_left,
    bil_smul_right, Chart.quad]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> rfl

end

/-! ## Null-form limits -/

variable {e d b}

lemma uu (A : Rig) {θ : V 3} (hθ : rad θ = 1) :
    bil (eta 4) (A.dU θ) (A.dU θ) = 0 := by
  rw [Rig.dU, bil_eta_tx, smul_dotProduct, dotProduct_smul, rad_eq_one.mp hθ,
    smul_eq_mul, smul_eq_mul]
  ring

lemma du {A : Rig} (hc : A.C ≠ 0) {θ : V 3} (hθ : rad θ = 1) :
    bil (eta 4) (A.dD θ) (A.dU θ) = 1 := by
  rw [Rig.dD, Rig.dU, bil_eta_tx, smul_dotProduct, dotProduct_smul, rad_eq_one.mp hθ,
    smul_eq_mul, smul_eq_mul, sub_mul, inv_mul_cancel₀ hc]
  ring

lemma jet_bil {k : ℕ} {g : Hy (Param → Mat 4 4)} {u v : Hy (Param → V 4)}
    {q : Hy Param} {q₀ u₀ v₀}
    (hg : NearJet k g (fun _ => eta 4) q q₀)
    (hu : NearJet k u u₀ q q₀)
    (hv : NearJet k v v₀ q q₀) :
    NearJet k (fun z => bil (g z) (u z) (v z))
      (fun z => bil (eta 4) (u₀ z) (v₀ z)) q q₀ :=
  (hg.prodMk (hu.prodMk hv)).post (contDiffAt_fst.bil contDiffAt_snd.fst contDiffAt_snd.snd)

variable {k : ℕ}

/-- Smooth convergence of schedules at matching arguments. -/
structure Schedule (k : ℕ) (e : ℝ) (d : Hy (ℝ × ℝ → ℝ)) (d₀ : ℝ × ℝ → ℝ)
    (x : Hy (V 4)) (x₀ : V 4) : Prop where
  near : Near (𝓝 x₀) x
  pos : 0 < radius x₀
  jet : NearJet (k + 1) d d₀ (pair e x) (pair e x₀)

section

variable {d : Hy (ℝ × ℝ → ℝ)} {d₀ : ℝ × ℝ → ℝ} {x : Hy (V 4)} {x₀ : V 4}

lemma Schedule.jet_tag (s : Schedule k e d d₀ x x₀) :
    NearJet k (tag e d) (tag e d₀) x x₀ := by
  have p := (cd_pair (k := k) e s.pos).nearJet s.near
  exact (p.snd.prodMk (((NearJet.fixed (c := (1 : ℝ)) s.near).add
    (p.andThen (s.jet.of_le (by omega)))).smul
    ((cd_angle s.pos).nearJet s.near))).post (txCLE 3).contDiff.contDiffAt

lemma Schedule.jet_rate (s : Schedule k e d d₀ x x₀) :
    NearJet k (rate e d) (rate e d₀) x x₀ :=
  (((cd_pair e s.pos).nearJet s.near).andThen
    ((s.jet.fderiv_right le_rfl).clm_apply (NearJet.fixed s.jet.point))).neg

variable {b : Hy Boost} {A : Rig}

lemma Schedule.jet_axial (s : Schedule k e d d₀ x x₀) (hb : Ev (b.rig = A)) :
    NearJet k (axial e d b)
      (fun z => slope e d₀ z • A.dU (angle z) - A.dD (angle z)) x x₀ := by
  have a := (cd_angle (k := k) s.pos).nearJet s.near
  have j : NearJet k (slope e d) (slope e d₀) x x₀ :=
    ((cd_pair e s.pos).nearJet s.near).andThen
      ((s.jet.fderiv_right le_rfl).clm_apply (NearJet.fixed s.jet.point))
  refine ((j.smul (a.post A.cd_dU.contDiffAt)).sub (a.post A.cd_dD.contDiffAt)).congr
    ?_ .rfl
  filter_upwards [hb] with i h
  filter_upwards with z
  rw [axial, h]

lemma cd_point : ContDiff ℝ k point :=
  contDiff_fst.tx contDiff_snd.fst

lemma Schedule.jet_outer {q : Hy Param} {q₀} (hp : Near (𝓝 q₀) q)
    (s : Schedule k e d d₀ (point q) (point q₀))
    (hb : Ev (b.rig = A))
    (hR : NearJet k (fun t => (b.rig.R b.α t)⁻¹) (fun _ => 0)
      (tag e d (point q)) (tag e d₀ (point q₀))) :
    NearJet k (fun z => outer e d b (point z) z.2.2)
      (fun z => (z.2.2 ⬝ᵥ angle (point z)) • A.dU (angle (point z))) q q₀ := by
  have x := (cd_point (k := k)).contDiffAt.nearJet hp
  have a := x.post (cd_angle s.pos)
  have p := (NearJet.id (n := k) hp).snd.snd
  have c := (p.prodMk a).post (Rig.cd_dot contDiffAt_fst contDiffAt_snd)
  have r := (x.post (cd_radius s.pos)).mul ((x.andThen s.jet_tag).andThen hR)
  have v := (p.sub (c.smul a)).post (contDiffAt_const (c := (0 : ℝ)) |>.tx contDiffAt_id)
  refine ((c.smul (a.post A.cd_dU.contDiffAt)).add (r.smul v)).congr ?_ ?_
  · filter_upwards [hb] with i h
    filter_upwards with z
    simp only [outer, h, id_eq]
  · filter_upwards with z
    rw [mul_zero, zero_smul, add_zero]

variable [Request] [Design] [Scene]

/-- PEC description and metric limit at one chart point. -/
structure Control (C : Hy Chart) (n : Hy Nav) (k : ℕ) (e : ℝ)
    (d : Hy (ℝ × ℝ → ℝ)) (d₀ : ℝ × ℝ → ℝ) (b : Hy Boost) (x : Hy (V 4)) (x₀ : V 4) :
    Prop where
  sched : Schedule k e d d₀ x x₀
  uses : Ev (Uses e d b C n k x)
  metric : NearJet k (b.atTag (b.boost n C.W.h.mat)) (fun _ => eta 4)
    (tag e d x) (tag e d₀ x₀)
  norm : NearJet k b.N (fun _ => 1) (tag e d x) (tag e d₀ x₀)
  rig : ∃ A, Ev (b.rig = A)
  shrinks : Near (𝓝 0) b.α

variable {C : Hy Chart} {n : Hy Nav}

lemma Control.jet_R (h : Control C n k e d d₀ b x x₀) :
    NearJet k (fun t => (b.rig.R b.α t)⁻¹) (fun _ => 0) (tag e d x) (tag e d₀ x₀) := by
  refine ((NearJet.const h.shrinks h.norm.point).mul
    (h.norm.inv one_ne_zero)).congr ?_ ?_
  · filter_upwards [h.uses] with i g
    filter_upwards with t
    rw [g.link.regular.inv_R, div_eq_mul_inv]
  · filter_upwards with t
    rw [zero_mul]

theorem Control.tiny [Ray.Hamilton.API] {q : Hy Param} {q₀}
    (h : Control C n k e d d₀ b (point q) (point q₀))
    (hq : Near (𝓝 q₀) q) (hp : 0 < q₀.2.2 ⬝ᵥ angle (point q₀)) : Tiny C k q := by
  obtain ⟨A,hA⟩ := h.rig
  have hc : A.C ≠ 0 := by
    obtain ⟨i,g,r⟩ := (h.uses.and hA).exists
    exact r ▸ g.link.regular.C
  have cp := (cd_point (k := k)).contDiffAt (x := q₀)
  have x := cp.nearJet hq
  have u := x.andThen (h.sched.jet_axial hA)
  have v := h.sched.jet_outer hq hA h.jet_R
  have g := ((x.andThen h.sched.jet_tag).andThen h.metric).post
    (contDiffAt_matrix_inv (lorentz_eta 4).det_ne)
  simp only [inv_eta] at g
  have a := jet_bil g u u
  have r := jet_bil g u v
  have l : NearJet k (fun z => (normalized e d b C n z).c) (fun _ => 0) q q₀ := by
    refine (jet_bil g v v).congr (.of_forall .rfl) ?_
    filter_upwards [cp.continuousAt.eventually (near_radius h.sched.pos)] with z hz
    rw [bil_smul_smul, uu _ (rad_angle hz), mul_zero]
  refine Ray.Hamilton.API.tiny (fun z => rate e d (point z))
    (fun z => (normalized e d b C n z).a)
    (fun z => (normalized e d b C n z).d)
    (fun z => (normalized e d b C n z).c)
    ?_ (jet_of_near (x.andThen h.sched.jet_rate)) (jet_of_near a) (jet_of_near r)
    ?_ l.cd ?_
  · filter_upwards [h.uses] with i t
    filter_upwards [(cd_point (k := 0)).continuous.continuousAt.eventually t.eventually]
      with z tz
    exact certificate tz
  · refine ⟨_, ?_, r.near⟩
    rw [bil_smul_right, bil_sub_left, bil_smul_left, uu _ (rad_angle h.sched.pos),
      du hc (rad_angle h.sched.pos), mul_zero, zero_sub, mul_neg_one]
    exact neg_neg_of_pos hp
  · simpa only [jnorm_const, norm_zero] using l.jnorm

end
end Ribbon
end

/-!
# Through both PEC regions

Choose a single smooth chart path from the entry seam to the wall,
using label coordinates and a depth schedule in two halves. Verify
the hypotheses for propagation of rays and a null sheet, on a label
domain below the limiting window top (and bounded below by the choice
of label coordinates).
-/

section
open scoped RealArith

open _root_.Set _root_.Filter Ultra
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open Ray Ray.Hamilton Ribbon

variable (L : Plan)

/-- Reflection-scale schedule (Z). -/
def tailDepth (q : ℝ × ℝ) := 2 * L.D * (1 - q.1)

def χ (t : ℝ) := Real.smoothTransition (1 - 4 * t)

variable {k : ℕ}

lemma cd_tail : ContDiff ℝ k (tailDepth L) :=
  contDiff_const.mul (contDiff_const.sub contDiff_fst)

lemma cd_χ : ContDiff ℝ k χ :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))

lemma χ_anti : Antitone χ := fun _ _ h =>
  Real.smoothTransition.monotone (by darith [h])

lemma partial_rate {e : ℝ} {d : ℝ × ℝ → ℝ} {x : V 4}
    (cd : DifferentiableAt ℝ d (pair e x)) {w : ℝ}
    (h : HasDerivAt (fun t => d (t, radius x - e)) w (x 0)) :
    rate e d x = -w :=
  congrArg Neg.neg ((cd.hasFDerivAt.comp_hasDerivAt (x 0)
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))).unique h)

lemma tail_deriv (t u : ℝ) :
    HasDerivAt (fun t => tailDepth L (t,u)) (2 * L.D * -1) t :=
  ((hasDerivAt_id' _).const_sub 1).const_mul _

lemma tail_rate (h : 0 < L.D) (e : ℝ) (x : V 4) :
    0 < rate e (tailDepth L) x := by
  rw [partial_rate ((cd_tail (k := 1) L).differentiable (by simp) _)
    (tail_deriv ..)]
  darith [h]

def target (e : ℝ) : Set cyl := {z | 0 < z.1 + e ∧ z.1 ≤ L.w.hi z.2.1}

variable [Request] [Design]
section
variable [Moment]

/-- Incident schedule. Near the layer it is exactly
`zeta * tailDepth`; this is where the depth rate becomes tiny. -/
def path (q : ℝ × ℝ) :=
  zeta * tailDepth L q + χ q.1 * (startX q.2 - zeta * (2 * L.D))

def belt (n : Nav) (A : Passage) (e : ℝ) : Chart where
  W := A.W
  K := A.K
  Φ := L.inc.point n ∘ tag e (path L)
  α := seam (2 * r0) m
  β z := L.ref.point n (label z.1 0 z.2.1)

lemma path_zero (u : ℝ) : path L (0, u) = startX u := by
  simp [path, tailDepth, χ]

lemma path_rate (h : 0 < L.D) {e : ℝ} {x : V 4}
    (cd : DifferentiableAt ℝ (path L) (pair e x))
    (hu : zeta * (2 * L.D) < startX (radius x - e)) :
    0 < rate e (path L) x := by
  have c := ((cd_χ (k := 1)).differentiable (by simp) (x 0)).hasDerivAt
  rw [partial_rate cd (((tail_deriv ..).const_mul zeta).add
    (c.mul_const (startX (radius x - e) - zeta * (2 * L.D))))]
  exact neg_pos.mpr (add_neg_of_neg_of_nonpos
    (mul_neg_of_pos_of_neg zeta_pos (by darith [h]))
    (mul_nonpos_of_nonpos_of_nonneg χ_anti.deriv_nonpos (sub_nonneg.mpr hu.le)))

lemma path_mem (h : 0 < L.D) {t u : ℝ}
    (hu : zeta * (2 * L.D) < startX u) (ht : t ∈ Icc 0 (1/2)) :
    path L (t,u) ∈ Icc (zeta * L.D) (startX u) := by
  have h' : 0 < zeta * L.D := mul_pos zeta_pos h
  have h'' := sub_pos.mpr hu
  unfold path tailDepth
  have cn : 0 ≤ χ t := Real.smoothTransition.nonneg _
  refine ⟨by rarith [h' * ht.2, cn * h''], ?_⟩
  have c : χ t ≤ 1 := Real.smoothTransition.le_one _
  rarith [h' * ht.1, c * h'']

lemma in_tail (n : Nav) (A : Passage) {e : ℝ} {x : V 4}
    (hx : 0 < radius x) (ht : 1/2 ≤ x 0)
    (hd : 0 ≤ tailDepth L (pair e x)) :
    (belt L n A e).Φ =ᶠ[𝓝 x] L.ref.point n ∘ tag e (tailDepth L) := by
  have c := (cd_tail (k := 0) L).contDiffAt (x := pair e x)
  have hf := Focus.of_nonneg ((depth_label (u := (pair e x).2)
    (add_pos_of_pos_of_nonneg zero_lt_one hd) (rad_angle hx)).symm ▸ hd)
  change Focus (tag e (tailDepth L) x) at hf
  filter_upwards [near_radius hx, (cd_tag _ _ hx c).continuousAt.eventually hf.eventually,
    (cd_zero (k := 0)).continuous.continuousAt.eventually
      (lt_mem_nhds (show (1/4:ℝ) < x 0 by darith [ht])),
    (continuousAt_const.add (c.comp x (cd_pair e hx)).continuousAt).eventually
      (lt_mem_nhds (add_pos_of_pos_of_nonneg zero_lt_one hd))] with z p f t d
  change 0 < 1 + tailDepth L (pair e z) at d
  have χz : χ (pair e z).1 = 0 :=
    Real.smoothTransition.zero_of_nonpos (show 1 - 4 * z 0 ≤ 0 by darith [t])
  change L.inc.point n (tag e (path L) z) = L.ref.point n _
  rw [← f.point_zoom]
  unfold tag zoom path
  rw [label_zero, depth_label d (rad_angle p), angle_label d (rad_angle p),
      χz, zero_mul, add_zero]

end

omit [Request] [Design] in
lemma temporal {C : Chart} {x : V 4} (diff : DifferentiableAt ℝ C.Φ x)
    (det : (jacmat C.Φ x).det ≠ 0) (h : C.W.h.TemporalAt (fun p => p 0) (C.Φ x))
    (after : ∀ᶠ z in 𝓝 x, x 0 ≤ z 0 → C.Φ x 0 ≤ C.Φ z 0) :
    C.temporal x := by
  intro v hv vn
  rw [Rig.tx_dot, zero_dotProduct, add_zero, one_mul]
  have pos := h.pos _ ((Cone.pull_causal _ det).mp hv)
    (mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr det) vn)
  rw [jac_mulVec, jacmat_mulVec] at pos
  change 0 < fderiv ℝ (fun p : V 4 => p 0) (C.Φ x) ((fderiv ℝ C.Φ x) v) at pos
  by_contra! h'
  have g : HasDerivAt (fun t : ℝ => x - t • v) (-v) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_sub x)
  have δ : DifferentiableAt ℝ C.Φ (x - (0:ℝ) • v) := by rw [zero_smul, sub_zero]; exact diff
  have d := δ.hasFDerivAt.comp_hasDerivAt 0 g
  have a := (cd_zero (k := 1) |>.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 d
  apply not_le.mpr pos
  have le := ge_of_tendsto a.tendsto_slope_zero_right (b := 0) (by
    have t : Tendsto (fun t : ℝ => x - t • v) (𝓝 0) (𝓝 x) := by simpa using g.continuousAt.tendsto
    filter_upwards [self_mem_nhdsWithin,
      (t.mono_left nhdsWithin_le_nhds).eventually after] with t ht z
    simp only [zero_smul, sub_zero, zero_add, Function.comp_apply, smul_eq_mul]
    have t0 := le_of_lt (show 0 < t from ht)
    refine mul_nonneg (inv_nonneg.mpr t0) (sub_nonneg.mpr (z ?_))
    change x 0 ≤ x 0 - t * v 0
    rarith [t0 * h'])
  simpa using le

variable [Scene] [Sparse]

lemma path_jet {q : Hy (ℝ × ℝ)} {q₀} (h : Near (𝓝 q₀) q) :
    NearJet k (path L) (fun z => χ z.1 * 0.5) q q₀ := by
  have a := NearJet.id (n := k) h
  have b := NearJet.const (n := k) near_zeta h
  simpa only [zero_mul, sub_zero, zero_add] using!
    (b.mul ((cd_tail L).contDiffAt.nearJet h)).add
      ((a.fst.post cd_χ.contDiffAt).mul
       ((a.snd.andThen (L.startX_jet a.snd.near)).sub
         (b.mul (NearJet.fixed (c := 2 * L.D) h))))

structure Setup (s : Bool) (p : Pol) (g : Hy Rep) (b : Hy (cyl → cyl))
    (n : Hy Nav) (A : Hy Passage) (k j : ℕ) : Prop where
  ok : L.Ok j
  tame : Tame n
  arrived : Arrived L s j p n g b A
  low : 2 ≤ k
  high : k + 2 ≤ j

structure Test (e : ℝ) (x : Hy (V 4)) (x₀ : V 4) : Prop where
  near : Near (𝓝 x₀) x
  pos : 0 < radius x₀
  high : radius x₀ - e ≤ L.w.hi (angle x₀)
  interval : Ev (x 0 ∈ Icc 0 1)

variable {L} {e : ℝ} {x : Hy (V 4)} {x₀ : V 4} {j : ℕ}

namespace Test

variable (t : Test L e x x₀)
include t

section
omit [Request] [Design] [Scene] [Sparse]

lemma near_pair : Near (𝓝 (pair e x₀)) (pair e x) :=
  ((cd_pair (k := 0) e t.pos).continuousAt.tendsto.comp t.near)

lemma radius_pos : Ev (0 < radius x) := t.near.eventually (near_radius t.pos)

lemma under (ho : L.Ok j) : Ev (radius x - e < L.high 2 (angle x)) :=
  (t.near_pair.snd.eventually_lt
    (((ho.cd_high (rad_angle t.pos)).comp x₀ (cd_angle t.pos)).continuousAt.tendsto.comp t.near))
    (by change radius x₀ - e < _ + 2 * L.δ; darith [ho.pos, t.high])

lemma tail_schedule :
    Schedule k e (tailDepth L) (tailDepth L) x x₀ :=
  ⟨t.near, t.pos, (cd_tail L).contDiffAt.nearJet t.near_pair⟩

end

lemma margin : Ev (zeta * (2 * L.D) < startX (radius x - e)) :=
  (near_zeta.mul_const _).eventually_lt (L.near_startX t.near_pair.snd)
    (by rw [zero_mul]; norm_num)

lemma path_schedule :
    Schedule k e (path L) (fun q => χ q.1 * 0.5) x x₀ :=
  ⟨t.near, t.pos, path_jet L t.near_pair⟩

variable (ho : L.Ok j)
include ho

lemma bounds (ht : Ev (x 0 ≤ 1/2)) :
    Ev (path L (pair e x) ∈ Icc (zeta * L.D) (startX (radius x - e))) := by
  filter_upwards [t.interval, ht, t.margin] with i a b m
    using path_mem L ho.D_pos m ⟨a.1,b⟩

lemma half (ht : Ev (x 0 ≤ 1/2)) :
    IncidentTag (tag e (path L) x) (tag e (fun q => χ q.1 * 0.5) x₀) := by
  have both : Ev (0 ≤ depth (tag e (path L) x) ∧ depth (tag e (path L) x) ≤ 0.506) := by
    filter_upwards [t.bounds ho ht, t.radius_pos,
      (L.near_startX t.near_pair.snd).eventually
        (ge_mem_nhds (show (0.5:ℝ) < 0.506 by darith))] with i u p v
    have h := (mul_pos zeta_pos ho.D_pos).le.trans u.1
    rw [tag, depth_label (by positivity) (rad_angle p)]
    exact ⟨h, u.2.trans v⟩
  rw [ev_and] at both
  exact ⟨⟨(t.path_schedule (k := 0)).jet_tag.near, both.1⟩, both.2⟩

end Test

/-- Regularity, location and estimates at one point in the belt. -/
structure Clear (C : Hy Chart) (n : Hy Nav) (k : ℕ) (e : ℝ)
    (x : Hy (V 4)) (x₀ : V 4) : Prop where
  control : ∃ (d : Hy (ℝ × ℝ → ℝ)) (d₀ : ℝ × ℝ → ℝ) (b : Hy Boost), Control C n (k+2) e d d₀ b x x₀
  mem : Ev (C.Φ x ∈ C.K)
  phys : Ev ((x 0 < 1 → 0 < C.W.Ω (C.Φ x)) ∧ (x 0 = 1 → C.W.Ω (C.Φ x) = 0))

namespace Setup
variable {s : Bool} {p : Pol} {g : Hy Rep} {b : Hy (cyl → cyl)}
  {n : Hy Nav} {A : Hy Passage}
variable (h : Setup L s p g b n A k j)
include h

lemma first (t : Test L e x x₀) (ht : Ev (x 0 ≤ 1/2)) :
    Clear (belt L n A e) n k e x x₀ := by
  have tg := t.half h.ok ht
  have sc := t.path_schedule (k := k+2)
  have br := tg.bridge_inc h.ok h.tame
  have pos : Ev (0 < path L (pair e x)) :=
    (t.bounds h.ok ht).mono fun a => (mul_pos zeta_pos h.ok.D_pos).trans_le a.1
  have uses : Ev (Uses e (path L) L.inc (belt L n A e) n (k+2) x) := by
    filter_upwards [br, pos, t.margin, t.radius_pos, sc.jet.cd] with i f a m p c
    exact ⟨p, by positivity, path_rate L h.ok.D_pos (c.differentiableAt (by simp)) m,
      by simpa only [Nat.cast_add, Nat.cast_one] using c, .rfl, f⟩
  obtain ⟨mem,metric⟩ := h.arrived.incident _ _ tg.near (by
    filter_upwards [uses, t.bounds h.ok ht] with i u f
    rw [u.depth_eq, tag, label_zero]
    exact f) (by
    filter_upwards [uses, t.under h.ok] with i u f
    rw [tag, angle_label u.valid (rad_angle u.pos), label_zero]
    exact f.le)
  refine ⟨⟨_, _, _, sc, uses, metric.of_le h.high, tg.jet_N_inc L, ⟨L.first, ?_⟩,
    near_sq_eps⟩, mem, ?_⟩
  · exact .of_forall rfl
  · filter_upwards [uses, pos, h.arrived.factor, ht] with i u p f t
    change (x 0 < 1 → 0 < A.W.Ω _) ∧ _
    rw [f, u.link.factor_pos, u.link.omega, u.depth_eq]
    exact ⟨fun _ => p, fun z => False.elim (by darith [z,t])⟩

lemma last (t : Test L e x x₀) (ht : Ev (1/2 ≤ x 0)) :
    Clear (belt L n A e) n k e x x₀ := by
  have sc := t.tail_schedule (k := k+2)
  have bounds : Ev (tailDepth L (pair e x) ∈ Icc 0 (2 * L.D)) := by
    filter_upwards [t.interval] with i u
    change 2 * L.D * (1 - x 0) ∈ _
    constructor <;> rarith [h.ok.D_pos * u.1, h.ok.D_pos * u.2]
  have tg : ExteriorTag (tag e (tailDepth L) x) (tag e (tailDepth L) x₀) :=
    ⟨sc.jet_tag.near, by
      filter_upwards [bounds, t.radius_pos] with i a p
      rw [tag, depth_label (add_pos_of_pos_of_nonneg zero_lt_one a.1) (rad_angle p)]
      exact a.1⟩
  have uses : Ev (Uses e (tailDepth L) L.ref (belt L n A e) n (k+2) x) := by
    filter_upwards [tg.bridge_ref L h.tame, bounds, ht, t.radius_pos,
      sc.jet.cd] with i f a t p c
    have eqn := in_tail L n A p t a.1
    exact ⟨p, add_pos_of_pos_of_nonneg zero_lt_one a.1, tail_rate L h.ok.D_pos e x,
      by simpa only [Nat.cast_add, Nat.cast_one] using c, eqn, eqn.eq_of_nhds.symm ▸ f⟩
  obtain ⟨mem,showing⟩ := h.arrived.layer _ _ tg.near (by
    filter_upwards [uses,bounds] with i u f
    rwa [u.depth_eq]) (by
    filter_upwards [uses,t.under h.ok] with i u f
    rw [tag, angle_label u.valid (rad_angle u.pos), label_zero]
    exact f.le)
  refine ⟨⟨_, _, _, sc, uses, showing.metric.of_le h.high, tg.jet_N_ref L,
    ⟨L.last, .of_forall rfl⟩, near_m⟩, ?_, ?_⟩
  · filter_upwards [uses, mem] with i u t
    rw [u.eqn.eq_of_nhds]; exact t
  · filter_upwards [uses, h.arrived.factor] with i u f
    change (x 0 < 1 → 0 < A.W.Ω _) ∧ (x 0 = 1 → A.W.Ω _ = 0)
    rw [f, u.link.factor_pos, u.link.factor_zero, u.link.omega, u.depth_eq]
    constructor
    · exact fun ht => mul_pos (by darith [h.ok.D_pos]) (sub_pos.mpr ht)
    · intro ht
      simp [tailDepth, pair, ht]

lemma clear (t : Test L e x x₀) : Clear (belt L n A e) n k e x x₀ := by
  have : Ev (x 0 ≤ 1/2 ∨ 1/2 ≤ x 0) := .of_forall (le_total ..)
  rw [ev_or] at this
  exact this.elim (h.first t) (h.last t)

/-- At the start the schedule gives exactly the entry time; right
after that it stays on the forward side. -/
lemma opening (t : Test L e x x₀) (hx : x₀ 0 = 0) :
    Ev (2 * r0 ≤ (belt L n A e).Φ x 0 ∧
      (x 0 = 0 → (belt L n A e).Φ x =
        tx (2 * r0) ((2 * r0 - m * (radius x - e)) • angle x))) := by
  have ht : Ev (x 0 ≤ 1/2) :=
    t.near_pair.fst.eventually (ge_mem_nhds (by change x₀ 0 < _; rw [hx]; darith))
  have tg := t.half h.ok ht
  have leg := tg.leg h.ok h.tame (tg.near_depth.eventually (le_mem_nhds (by
    unfold tag
    simp [pair, hx, χ, depth_label (show (0:ℝ) < 1 + 0.5 by darith) (rad_angle t.pos)]
    darith)))
  have seg : Ev (2 * r0 - m * (radius x - e) ∈ Ioo 0 π) := by
    filter_upwards [tiny_mul_m t.near_pair.snd (show (0:ℝ) < 1 by darith),
      near_r0.eventually (gt_mem_nhds (show (0:ℝ) < π/3 by darith [Real.pi_pos]))] with i a b
    rw [pair, abs_lt] at a
    constructor <;> darith [b,r0_pos,a.1,a.2]
  filter_upwards [leg, seg, t.bounds h.ok ht, tg.pos, t.radius_pos]
    with i leg seg bound pos p
  let z := tag e (path L) x
  have vd : 0 < 1 + path L (pair e x) :=
    add_pos zero_lt_one ((mul_pos zeta_pos h.ok.D_pos).trans_le bound.1)
  have dez : depth z = path L (pair e x) := depth_label vd (rad_angle p)
  have az : angle z = angle x := angle_label vd (rad_angle p)
  have uz : z 0 = radius x - e := label_zero ..
  have r : L.inc.toRadius (startX (radius x - e)) = _ := h.ok.reg_inc.radius_depth seg
  have f : (belt L n A e).Φ x =
      tx (L.inc.x z + m * (radius x - e)) (L.inc.x z • angle x) := by
    change n.shoot (L.inc.ray z) + tx (m * z 0) 0 = _
    rw [show n.shoot (L.inc.ray z) = _ from leg.eq_of_nhds, uz,
      L.inc.rad_ray pos, Boost.ray, az]
    funext j
    cases j using Fin.cases <;> simp [z]
  rw [f, tx_zero, Boost.x, dez]
  constructor
  · darith [r,h.ok.reg_inc.radius_anti.antitone bound.2]
  · intro hx'
    rw [pair, hx', path_zero, r, sub_add_cancel]

lemma forward (t : Test L e x x₀) (hx : x₀ 0 = 0) (hx' : Ev (x 0 = 0)) :
    Ev ((belt L n A e).temporal x ∧ (belt L n A e).Φ x ∈ A.E) := by
  have f : Ev (∀ z, dist x z < m → 0 ≤ z 0 → 2 * r0 ≤ (belt L n A e).Φ z 0) := by
    rw [ev_forall]
    intro z
    rw [ev_imp, ev_imp]
    intro hz ht
    have nz : Near (𝓝 x₀) z :=
      t.near.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
        (hz.mono fun g => g.le) near_m)
    have up := ((cd_zero (k := 0)).continuous.continuousAt.tendsto.comp nz).eventually
      (ge_mem_nhds (show x₀ 0 < 1 by darith [hx]))
    exact (h.opening ⟨nz, t.pos, t.high, ht.and up⟩ hx).mono And.left
  have c := h.clear t
  obtain ⟨_,_,_,use⟩ := c.control
  filter_upwards [f, hx', h.opening t hx, use.uses, c.mem, h.arrived.entry,
    h.arrived.horizontal] with i f a op u mem eqn hor
  have z := congrFun (op.2 a) 0
  rw [tx_zero] at z
  have w : (belt L n A e).Φ x ∈ A.E := eqn.symm ▸ And.intro mem z
  refine ⟨temporal (u.regular.differentiableAt (by simp)) u.det (hor _ w) ?_, w⟩
  rw [z, a]
  filter_upwards [Metric.ball_mem_nhds x m_pos] with y hy
  exact f y (by rwa [dist_comm])

variable {z₀ : cyl} {z : Hy cyl}

section
omit h [Request] [Design] [Scene] [Sparse]

lemma radius_y {z : cyl} (hz : 0 < z.1 + e) (r : ℝ) :
    radius (tx r (y e z)) = z.1 + e := by
  rw [y, radius_tx, rad_smul, abs_of_pos hz,
    (show rad z.2.1 = 1 from (rad_eq_one.mpr z.2.2)), mul_one]

lemma angle_y {z : cyl} (hz : 0 < z.1 + e) (r : ℝ) :
    angle (tx r (y e z)) = z.2.1 := by
  rw [y, angle_tx, dir_smul hz, dir_eq (rad_eq_one.mpr z.2.2)]

lemma near_y (e : ℝ) (hz : Near (𝓝 z₀) z) :
    Near (𝓝 (y e z₀)) (y e z) :=
  (hz.fst.add_const e).smul (continuous_subtype_val.continuousAt.tendsto.comp hz.snd)

lemma test {t : Hy ℝ} {t₀} (h₀ : z₀ ∈ target L e) (hz : Near (𝓝 z₀) z)
    (ht : Near (𝓝 t₀) t) (h' : Ev (t ∈ Icc 0 1)) :
    Test L e (tx t (y e z)) (tx t₀ (y e z₀)) where
  near := (txCLE 3).continuous.continuousAt.tendsto.comp (ht.prodMk (near_y e hz))
  pos := by rw [radius_y h₀.1]; exact h₀.1
  high := by rw [radius_y h₀.1, angle_y h₀.1, add_sub_cancel_right]; exact h₀.2
  interval := h'

end

lemma spans (h₀ : z₀ ∈ target L e) (hz : Near (𝓝 z₀) z) :
    Ev ((belt L n A e).Span k e z ∧ seam (2 * r0) m z ∈ A.E ∧
      A.W.Ω ((belt L n A e).β z) = 0) := by
  let C : Hy Chart := belt L n A e
  have mid : Ev (∀ r ∈ Icc (0:ℝ) 1, let x := tx r (y e z)
      C.Φ x ∈ C.K ∧ (r < 1 → 0 < C.W.Ω (C.Φ x)) ∧
      ContDiffAt ℝ k C.Φ x ∧ (jacmat C.Φ x).det ≠ 0) := by
    rw [ev_forall]
    intro r
    rw [ev_imp]
    intro hr
    obtain ⟨_, _, nr⟩ := isCompact_Icc.exists_near hr
    have c := h.clear (test h₀ hz nr hr)
    obtain ⟨_,_,_,v⟩ := c.control
    filter_upwards [c.mem, c.phys, v.uses] with i m p u
    exact ⟨m, p.1, u.regular.of_le (by exact_mod_cast Nat.le_add_right k 2), u.det⟩
  have a := test h₀ hz tendsto_const_nhds (.of_forall (left_mem_Icc.mpr zero_le_one))
  have r := test h₀ hz tendsto_const_nhds (.of_forall (right_mem_Icc.mpr zero_le_one))
  filter_upwards [mid, h.opening a rfl, h.forward a rfl (.of_forall rfl),
    (h.clear r).phys, r.radius_pos,
    (hz.fst.add_const e).eventually (lt_mem_nhds h₀.1)] with i mid a f w rp p

  have s : seam (2 * r0) m z = (belt L n A e).Φ (tx 0 (y e z)) := by
    rw [a.2 rfl, radius_y p, angle_y p, add_sub_cancel_right]; rfl
  have t : (belt L n A e).β z = (belt L n A e).Φ (tx 1 (y e z)) := by
    have d : tailDepth L (pair e (tx 1 (y e z))) = 0 := by simp [tailDepth, pair]
    rw [(in_tail L n A rp (show (1:ℝ)/2 ≤ 1 by darith) d.ge).eq_of_nhds,
      Function.comp_apply, tag, d, pair, radius_y p, angle_y p, add_sub_cancel_right]
    rfl
  exact ⟨⟨s,t,f.1,fun _ m => (mid _ m).1,
      fun _ m => (mid _ ⟨m.1,m.2.le⟩).2.1 m.2,
      fun _ m => (mid _ m).2.2.1,
      fun _ m => (mid _ m).2.2.2⟩, by rw [s]; exact f.2, by rw [t]; exact w.2 rfl⟩

/-- Chart hypotheses through the belt for the entire label domain. -/
theorem passable [Ray.Hamilton.API] (e : ℝ) :
    Passable (belt L n A e) k e (target L e) where
  low := h.low
  around := h.arrived.good.mono (fun g => ⟨_, g.ok.around⟩)
  pos := fun _ h => h.1
  span := fun _ hz₀ _ hz => (h.spans hz₀ hz).mono And.left
  tiny _ hz₀ _ hz _ hp₀ _ hp _ ht := by
    obtain ⟨_, _, nt⟩ := isCompact_Icc.exists_near ht
    obtain ⟨_,_,_,v⟩ := (h.clear (test hz₀ hz nt ht)).control
    exact Control.tiny v (nt.prodMk ((near_y e hz).prodMk hp))
      (by simpa only [point, angle_y hz₀.1, dotProduct_comm] using hp₀)

theorem face (e : ℝ) : Hamilton.Face (belt L n A e) (target L e) :=
  fun _ hz₀ _ hz => (h.spans hz₀ hz).mono (fun a => a.2.2)

theorem entry (hz₀ : z₀ ∈ target L e) (hz : Near (𝓝 z₀) z) :
    Ev (seam (2 * r0) m z ∈ A.E) :=
  (h.spans hz₀ hz).mono (fun a => a.2.1)

end Setup
end

/-!
# Finish propagation of null rays and sheet through the belt

ADi and ADl. With the chart estimates in place we just apply the
propagation lemma. Rewrite the wall endpoint via the calibrated dial
and check the required graph property and timing.
-/

section

open _root_.Set _root_.Filter Ultra
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open Ray Ray.Hamilton ADS.Tangent

variable {k : ℕ}

lemma conv_cut {d : sph 2 → ℝ} {d' : Hy (sph 2 → ℝ)}
    (c : CutTends k d' d) :
    Conv (sph 2) line k d' d := by
  intro x
  have t := ((sph.cd_incl k x).tendsMCAt).andThen
    ((tendsMCAt_iff_tendsCAt (flat 3) line).mpr (c _ (sph.incl_ne_zero x)))
  simpa only [Function.comp_apply, sph.toSph_incl] using t

lemma compact_cap (c C : ℝ) : IsCompact (cap c C) := by
  have f : cap c C = (Icc (-c) c ×ˢ (univ : Set (sph 2))) ×ˢ Metric.closedBall 0 C := by
    ext
    simp [cap, abs_le, Metric.mem_closedBall, Set.mem_Icc]
  rw [f]
  exact (isCompact_Icc.prod isCompact_univ).prod (isCompact_closedBall ..)

lemma edge_inj : Function.Injective (Canvas.edge 1) := by
  intro z w h
  have s := congrArg sp h
  have t := congrFun h 0
  simp only [Canvas.edge, div_one, tx_zero, sp_tx] at s t
  exact Prod.ext t (Subtype.ext (smul_right_injective _ (by positivity) s))

def rimTag (z : cyl) := label z.1 0 z.2.1

lemma depth_rimTag (z : cyl) : depth (rimTag z) = 0 :=
  depth_label (by norm_num) (sph.rad_incl _)

lemma angle_rimTag (z : cyl) : angle (rimTag z) = z.2.1 :=
  angle_label (by norm_num) (sph.rad_incl _)

variable [Request] [Design] [Scene] [Sparse]

namespace Setup

variable {s : Bool} {p : Pol} {g : Hy Rep} {b : Hy (cyl → cyl)}
  {n : Hy Nav} {A : Hy Passage} {L : Plan} {j : ℕ} {T : Hy ℝ}

lemma mark_dial (h : Setup L s p g b n A k j) :
    Ev (∀ z, (A.finalWall p b).mark (L.ref.point n (rimTag z)) =
      dial p n b (focus p m z)) := by
  filter_upwards [h.arrived.mark, rim_exact h.tame] with i f r z
  have eqn : A.W.mark (L.ref.point n (rimTag z)) = ((rim n z.2) 0 + m * z.1, turn n z.2) := by
    rw [f, Boost.point, Boost.ray, Boost.x, angle_rimTag, depth_rimTag,
      Boost.radius_zero, rimTag, label_zero]
    have a := Function.leftInverse_invFun edge_inj
      ((rim n z.2) 0 + m * z.1, turn n z.2)
    rw [← a]
    congr 1
    simp only [Canvas.edge, div_one, r.2, rim]
    funext i
    cases i using Fin.cases <;> simp [sp]
  cases p <;>
    simp [Passage.finalWall, Wall.remark, reorient, Wall.reverse, dial, raw,
      cylRev, eqn, focus, base, Pol.sign] <;>
    ring_nf

lemma arrive_stamp (h : Setup L s p g b n A k j) (e : ℝ) :
    Ev (∀ z, (A.finalWall p b).mark ((belt L n A e).β z) =
      stamp m p (clock p n b) (drive m p n b z)) :=
  h.mark_dial.mono fun a z => (a z).trans (stamp_drive m_pos.ne' ..).symm

variable [Ray.Hamilton.API]

lemma past (h : Setup L s .past g b n A k j) (hb : Adjusted T b)
    (c C : ℝ) (hc : ∀ θ : sph 2, c ≤ L.w.hi θ.1) :
    Ev (Shine A.W A.K (seam (2 * r0) m) (cap c C)
        (strip (b ∘ cylRev) (clock .past n b) m (c + 1)) ∧
      OnSeam (2 * r0) m (cap c C) A.E) := by
  have targ : ∀ z ∈ cap c C, z.1 ∈ target L (c+1) := by
    intro z hz
    obtain ⟨a,d⟩ := abs_le.mp hz.1
    exact ⟨by darith [a], d.trans (hc _)⟩
  unfold Shine OnSeam
  rw [ev_and, ev_forall, ev_forall]
  constructor
  · intro z
    rw [ev_imp]
    intro hz
    obtain ⟨w, hw, nz⟩ := (compact_cap c C).exists_near hz
    obtain ⟨d, nd, path⟩ := (h.passable (c+1)).stamp_face (h.face _) w (targ w hw) z nz
    have bound := ((drive_conv .past h.tame hb).near nd).fst
    filter_upwards [h.arrive_stamp (c+1), path, bound.abs.eventually
      (ge_mem_nhds (lt_of_le_of_lt hw.1 (lt_add_one c)))] with i eqn edge r
    obtain ⟨p,q,latch,link,a,hp,sgn,-⟩ := edge
    refine ⟨p,q,latch,link,hp,sgn,?_⟩
    change |((A.finalWall .past b).mark _).1 -
      clock .past n b ((A.finalWall .past b).mark _).2| ≤ _
    rw [a, eqn, stamp]
    simp only [add_sub_cancel_left, Pol.sign, one_mul, neg_mul, abs_neg, abs_mul,
      abs_of_pos m_pos]
    exact mul_le_mul_of_nonneg_left r m_pos.le
  · intro z
    rw [ev_imp]
    intro hz
    obtain ⟨w, hw, nz⟩ := (compact_cap c C).exists_near hz
    exact h.entry (targ w hw) nz.fst

lemma future (h : Setup L s .future g b n A k j) (hb : Adjusted T b)
    (d : sph 2 → ℝ) (d' : Hy (sph 2 → ℝ))
    (hd : ∀ θ, d θ < L.w.hi θ.1)
    (hd' : CutTends (k + 10) d' d) (l : ℕ) :
    Ev (∃ last, Cd (sph 2) line k last ∧
      ClockClose k (tol l) (moving m (clock .future n b) last) d ∧
      Land A.W A.K k (seam (2 * r0) m) d' b last ∧ OnCut (2 * r0) m d' A.E) := by
  -- Propagate the null sheet; end cut in the chart is an approximate copy.
  have cont : Continuous d :=
    continuous_iff_continuousAt.mpr fun θ => (conv_cut hd' θ).cdAt.continuousAt
  obtain ⟨r,low⟩ := (isCompact_range cont).bddBelow
  have targ (θ) : (d θ, θ) ∈ target L (1-r) :=
    ⟨by have := low (mem_range_self θ); dsimp; darith [this], (hd θ).le⟩
  obtain ⟨a,ha,arr⟩ := (h.passable (1-r)).arrival (h.face _) d d' targ
    (hd'.of_le (by omega))
  have ent : Ev (OnCut (2 * r0) m d' A.E) := by
    unfold OnCut
    rw [ev_forall]
    intro θ
    obtain ⟨x,nθ⟩ := exists_near_of_compactSpace θ
    exact h.entry (targ x) ((hd'.eval_near nθ).prodMk nθ)

  -- Read the graph in calibrated coordinates, regraphing by angle.
  have kk : 1 ≤ (k : ℕ∞ω) := by exact_mod_cast (show 1 ≤ k from le_trans (by decide) h.low)
  have ki : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  let z : Hy (sph 2 → cyl) := fun x => drive m .future n b (a x,x)
  have cz : Conv (sph 2) cyl k z (fun x => (d x,x)) :=
    ((drive_conv .future h.tame hb).of_le ki).comp
      ((conv_cut ha).pair (Conv.fixed (sph.reg _ _)))
  have bij := cz.snd.bijective kk
  let u : Hy (sph 2 → ℝ) := fun x => (z (Function.invFun (fun y => (z y).2) x)).1
  have cu : Conv (sph 2) line k u d := cz.fst.comp (cz.snd.inverse kk bij)
  let last : Hy (sph 2 → ℝ) := fun x => clock .future n b x + m * u x
  filter_upwards [h.arrive_stamp (1-r), arr, ent, bij, cu.close (tol_pos l),
    clock_smooth .future h.tame hb,
    cu.cd (sph.reg _ _) (reg_linear line) (by simp)] with i eqn ar en bj cl co cd
  have em : moving m (clock .future n b) last = u := by
    funext x
    dsimp only [moving, last]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ m_pos.ne']
  obtain ⟨F,sheet,cut,trans,endCut⟩ := ar
  refine ⟨last, ?_, by rwa [em], ⟨F,sheet,cut,fun x => (trans x).1,fun x => (trans x).2,?_⟩, en⟩
  · exact (co.of_le ki).add (cd_const.smul cd)
  · change range ((A.finalWall .future b).mark ∘ fun x => F (1,x)) = _
    rw [range_comp, endCut, ← range_comp]
    let ang := fun x => (z x).2
    calc
      _ = range ((fun x => (last x, x)) ∘ ang) := by
        congr 1
        funext x
        have gut : u (ang x) = (z x).1 :=
          congrArg (fun y => (z y).1) (Function.leftInverse_invFun bj.1 x)
        rw [Function.comp_apply, eqn, Function.comp_apply]
        dsimp only [last, stamp, Pol.sign]
        rw [gut, one_mul]
      _ = _ := by rw [range_comp, (show range ang = univ from range_eq_univ.mpr bj.2), image_univ]

attribute [local instance] makeClocks

theorem rays [Navigation] {B : Hy Rep}
    (h : Setup L s p g b (navigate B) A k j)
    (hb : Adjusted T b) :
    @Rays _ _ _ makeClocks k p b L.w B A where
  past := by rintro rfl; exact h.past hb
  future := by rintro rfl; exact h.future hb

end Setup
end

/-!
# Electric tensor in the layer frame

ADi2: limiting electric part of rescaled Weyl on the wall. Here we
evaluate from the layer frame using tag jets. We include passage from
positive depth to zero depth for this field defined by regular division.

Then sample stress exactly via frames on this layer wall and thus obtain
the radiation law. See `facePlate` for the aligned chart used here.
Completion of ReadoutAPI.
-/

open _root_.Set _root_.Filter Ultra
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open ADS.Tangent

section Electric
variable {k : ℕ}

lemma jet_closure {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (V 4 → F)} {g : V 4 → F} {t : Hy (V 4)} {x} (ht : ExteriorTag t x)
    (cf : Ev (ContDiffAt ℝ k f t)) {ε : Hy ℝ} (hp : Ev (0 < ε)) (hz : Near (𝓝 0) ε)
    (positive : ∀ s : Hy (V 4), Near (𝓝 x) s → Ev (0 < depth s) → NearJet k f g s x) :
    NearJet k f g t x := by
  suffices a : ∀ j ≤ k, ContDiffAt ℝ k g x ∧
      Near (𝓝 (iteratedFDeriv ℝ j g x)) (iteratedFDeriv ℝ j f t) from
    ⟨ht.near,(a k le_rfl).1,cf,fun j hj => (a j hj).2⟩
  intro j hj
  have ev : Ev (∃ s, 0 < depth s ∧ dist t s ≤ ε ∧
      dist (iteratedFDeriv ℝ j f s) (iteratedFDeriv ℝ j f t) ≤ ε) := by
    filter_upwards [ht.nonneg, cf, hp] with i ht cf hp
    have c := cf.continuousAt_iteratedFDeriv (k := j) (by exact_mod_cast hj)
    have r : Tendsto (· • t) (𝓝[>] (1 : ℝ)) (𝓝 t) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (1 : ℝ)) (a := (1 : ℝ)) (tendsto_id.smul (tendsto_const_nhds (x := t))))
    have ev := (eventually_mem_nhdsWithin.and
        ((r.eventually (Metric.ball_mem_nhds _ hp)).and
         ((c.tendsto.comp r).eventually (Metric.ball_mem_nhds _ hp))))
    obtain ⟨a,ha,b,d⟩ := ev.exists
    refine ⟨a • t,?_,(dist_comm _ _).trans_le (le_of_lt b),le_of_lt d⟩
    unfold depth radius at ht ⊢
    rw [sp_smul, rad_smul, abs_of_pos (zero_lt_one.trans ha), sub_pos]
    exact one_lt_mul_of_lt_of_le ha (sub_nonneg.mp ht)
  obtain ⟨s,es⟩ := ev_exists.mp ev
  have jet := positive s (ht.near.congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) (es.mono fun a => a.2.1) hz))
    (es.mono fun a => a.1)
  exact ⟨jet.cd₀,(jet.iter j hj).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) (es.mono fun a => a.2.2) hz)⟩

def inward (t : V 4) := tx 0 (-angle t)

def electric (R : T4 4) (N : V 4) : Mat 4 4 :=
  (-2 / 3 : ℝ) • Matrix.of fun i j => eval4 R N (Pi.single i 1) N (Pi.single j 1)

def model (w : Window) (t : V 4) := electric (w.profile t) (inward t)

lemma cd_electric {r : ℕ∞ω} {z} :
    ContDiffAt ℝ r (fun x : T4 4 × V 4 => electric x.1 x.2) z := by
  unfold electric
  refine contDiffAt_const.fun_smul (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_)
  exact contDiffAt_fst.eval4 contDiffAt_snd contDiffAt_const contDiffAt_snd contDiffAt_const

lemma electric_scale (c : ℝ) (R : T4 4) (N : V 4) :
    electric (c • R) N = c • electric R N := by
  unfold electric
  rw [smul_comm c]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, eval4, Pi.smul_apply,
    mul_assoc, Finset.mul_sum]

lemma rimTag_eq (z : cyl) : rimTag z = cylMap z := by simp [rimTag, label, cylMap]

lemma model_eq {w} (h : Window.Ok w k) (hk : k ≠ 0)
    {z : cyl} (hz : z.1 < w.hi z.2.1 + w.gap) :
    model w (rimTag z) = (2 / 3 : ℝ) • transverse (pd 0 w.news (cylMap z)) := by
  rw [model, inward, angle_rimTag, rimTag_eq, cylMap]
  ext i j
  rw [electric, Matrix.smul_apply, Matrix.of_apply, h.eval_profile hk (θ := z.2.1) (sph.rad_incl _) hz,
    ← bil_single ((2 / 3 : ℝ) • transverse _) i j, smul_bil, bil_transverse, Window.R, smul_bil, smul_eq_mul]
  ring

lemma cd_rescaled [Wall.FGAPI] {W : Wall (flat 4)} {U} {k r : ℕ∞ω} (h : W.Local k U)
    (hk : 16 ≤ k) (hr : r + 3 ≤ k) {x} (hx : x ∈ U) :
    ContDiffAt ℝ r W.rWeyl x := by
  have c := h.regular_rWeyl hk hr hx ((flat 4).mem _)
  change ContDiffAt ℝ r (fun y => pull4 (W.rWeyl y) (jac (flat 4) (flat 4) id y)) x at c
  refine c.congr_of_eventuallyEq (.of_forall fun y => ?_)
  exact ((congrArg (pull4 _) (jac_id (M := flat 4))).trans (pull4_one _)).symm

variable {L : Plan} {p : Pol}

lemma final_Ω {A : Passage} {b} : (A.finalWall p b).Ω = A.W.Ω := by cases p <;> rfl

variable [Request] [Design]

section
variable [Moment]

abbrev pane (L : Plan) (p : Pol) (n : Nav) (b : cyl → cyl) (A : Passage) :=
  L.glass n (A.finalWall p b)

lemma normal_pane {n : Nav} {b} {A} {t} (hs : L.ref.rig.Source L.ref.α t) :
    (pane L p n b A).normal (L.ref.cast t) =
      ((pane L p n b A).h.mat (L.ref.cast t))⁻¹ *ᵥ inward t := by
  rw [Wall.normal, Mfd.gradUp, Mfd.inChart_flat, Coord.gradUp]
  congr 1
  funext i
  change L.last.Source L.ref.α t at hs
  change pd i (L.last.D _) (L.last.cast _ _) = _
  rw [pd, L.last.fderiv_D hs.target.pos, hs.angle_cast, L.dD_last, dotProduct_single, mul_one]
  rfl

end

variable [Scene]

/-- Sampled at bounded calibrated times, in a window. -/
structure Inquiry (L : Plan) (s : Bool) (p : Pol) (g : Hy Rep) (T : Hy ℝ)
    (b : Hy (cyl → cyl)) (n : Hy Nav) (A : Hy Passage) (k j : ℕ) (z₀ : cyl) : Prop
    extends Setup L s p g b n A k j where
  adj : Adjusted T b
  bound : z₀.1 ≤ L.w.hi z₀.2.1
  extra : k + 3 ≤ j
  deep : 16 ≤ j

namespace Inquiry
variable {s : Bool} {g : Hy Rep} {T : Hy ℝ} {b : Hy (cyl → cyl)}
    {n : Hy Nav} {A : Hy Passage} {j : ℕ} {z₀ : cyl}
    (h : Inquiry L s p g T b n A k j z₀)
include h
local notation "X" => pane L p n b A
local notation "W" => A.finalWall p b

variable {t : Hy (V 4)}

lemma kj : k ≤ j := Nat.le_trans (Nat.le_add_right ..) h.extra
lemma large : 16 ≤ grade s j := by
  cases s <;> simp [grade]
  · exact_mod_cast h.deep

lemma layer (ht : ExteriorTag t (rimTag z₀)) :
    Ev (L.ref.point n t ∈ A.K) ∧ L.Shows k (X).h.mat t (rimTag z₀) L.w.profile := by
  have hd := ht.near_depth.ev_lt (.const (2*L.D))
    (by rw [depth_rimTag]; exact mul_pos (by norm_num) h.ok.D_pos)
  have c := (h.ok.cd_high (s := 2) (rad_angle ht.pos₀)).comp _ (cd_angle ht.pos₀)
  have hu := (ht.near.apply 0).eventually_lt (c.continuousAt.tendsto.comp ht.near)
    (by rw [Function.comp_apply, angle_rimTag, rimTag, label_zero, Plan.high]
        darith [h.bound,h.ok.pos])
  obtain ⟨a,d⟩ := h.arrived.layer t _ ht.near
    ((ht.nonneg.and hd).mono fun b => ⟨b.1,b.2.le⟩) (hu.mono fun _ q => q.le)
  cases p <;> exact ⟨a,d.of_le h.kj⟩

variable [Sparse]

lemma normal (ht : ExteriorTag t (rimTag z₀)) :
    NearJet k (L.ref.atTag (X).normal) inward t (rimTag z₀) := by
  have d := (h.layer ht).2.metric.post (contDiffAt_matrix_inv (lorentz_eta 4).det_ne)
  have a : ContDiffAt ℝ k inward (rimTag z₀) :=
    contDiffAt_const.tx (cd_angle ht.pos₀).neg
  refine ((d.prodMk (a.nearJet ht.near)).post
    (contDiffAt_fst.matrix_mulVec contDiffAt_snd)).congr ?_ (.of_forall ?_)
  · exact (ht.source_ref L).mono fun hs => hs.eventually.mono fun _ b => (normal_pane b).symm
  · intro y
    simp only [inv_eta, inward, eta_tx, neg_zero]

lemma rescaled_positive (ht : ExteriorTag t (rimTag z₀)) (hp : Ev (0 < depth t)) :
    NearJet k (L.ref.atTag fun q => (m ^ 2)⁻¹ • (X).rWeyl q) L.w.profile t (rimTag z₀) := by
  refine ((h.layer ht).2.curvature hp).congr ?_ .rfl
  filter_upwards [hp, ht.source_ref L] with i hp hs
  filter_upwards [hs.eventually, continuous_depth.continuousAt.eventually
    (lt_mem_nhds hp)] with y a c
  have d : 0 < (X).Ω (L.ref.cast y) := (show 0 < depth y from c).trans_eq a.D_cast.symm
  rw [Boost.atTag, Boost.atTag, Wall.rWeyl, ite_eq_right d.ne', Mfd.weyl_flat]
  rfl

variable [CurvatureAPI]

lemma emb (ht : ExteriorTag t (rimTag z₀)) :
    Ev (∃ U, L.ref.cast t ∈ U ∧ (X).Good (grade s j) U ∧
      (X).Emb W (grade s j) U A.U (L.ref.world n)) := by
  filter_upwards [ht.bridge_ref L h.tame, h.arrived.good, (h.layer ht).1, h.arrived.factor]
    with i r a d e using r.glass a.finalGood (a.subset d) (final_Ω.trans e)

variable [Wall.FGAPI]

lemma rescaled (ht : ExteriorTag t (rimTag z₀)) :
    NearJet k (L.ref.atTag fun q => (m ^ 2)⁻¹ • (X).rWeyl q) L.w.profile t (rimTag z₀) := by
  refine jet_closure ht ?_ (.of_forall m_pos) near_m
    (fun _ n hp => h.rescaled_positive ⟨n,hp.mono fun b => b.le⟩ hp)
  have kj : (k : ℕ∞ω) + 3 ≤ grade s j := by
    rw [← Nat.cast_ofNat, ← Nat.cast_add]
    cases s
    · change _ ≤ (j : ℕ∞ω)
      exact_mod_cast h.extra
    · exact WithTop.coe_le_coe.mpr le_top
  filter_upwards [h.emb ht, ht.source_ref L] with i e hs
  obtain ⟨U,x,y,-⟩ := e
  exact ((contDiffAt_const (c := (m ^ 2)⁻¹)).smul (cd_rescaled y.toLocal h.large kj x)).comp _
    (L.ref.rig.cd_cast hs.pos)

lemma stress (ht : ExteriorTag t (rimTag z₀)) :
    NearJet k (L.ref.atTag fun q => (m ^ 2)⁻¹ • (X).stress0 q) (model L.w) t (rimTag z₀) :=
  (((h.rescaled ht).prodMk (h.normal ht)).post cd_electric).congr
    (.of_forall (.of_forall fun _ => electric_scale ..)) .rfl

end Inquiry
end Electric

/-! ## The wall frame at stamp points

Frames in scaled layer coordinates, as functions at sampled stamps.
We compute them by partially differentiating a map of two cylinder
variables `(z,v)`: stamp at the first variable; translate second
variable to align that stamp; take the corresponding PEC point
and scale by m. Smooth convergence is then elementary, and the
partial differential at `v=z` keeps ordinary cylinder frame slots.
-/

def platen (p : Pol) (zv : cyl × cyl) :=
  tx (p.sign * (zv.2.1 - zv.1.1)) zv.2.2.1

section
variable [Request] [Design] [Moment] (L : Plan) (p : Pol) (n : Nav) (b : cyl → cyl)

/-- PEC inverse chart at the wall. -/
def preimage (w : cyl) :=
  L.ref.cast (rimTag (Function.invFun (drive m p n b) (read m p (clock p n b) w)))

/-- Translate the second variable. -/
def offsetAt (z : cyl) := (stamp m p (clock p n b) z).1 - z.1

def facePlate (zv : cyl × cyl) :=
  m • preimage L p n b (cylShift (offsetAt p n b zv.1) zv.2)

lemma shift_stamp (z : cyl) :
    cylShift (offsetAt p n b z) z = stamp m p (clock p n b) z :=
  Prod.ext (add_sub_cancel ..) rfl

lemma sample_preimage (z : cyl) :
    preimage L p n b (stamp m p (clock p n b) z) =
      L.ref.cast (rimTag (Function.invFun (drive m p n b) z)) := by
  rw [preimage, read_stamp m_pos.ne']

lemma R_rim (z : cyl) : L.last.R m (rimTag z) = m⁻¹ := by
  simp [Rig.R, Rig.L, Rig.T, Plan.last, depth_rimTag]

lemma source_rim (z : cyl) : L.ref.rig.Source L.ref.α (rimTag z) := by
  change L.last.Source m _
  exact ⟨one_ne_zero, by rw [← one_add_depth, depth_rimTag, add_zero]; exact zero_lt_one,
    by rw [R_rim]; exact inv_pos.mpr m_pos⟩

lemma cast_scaled (z : cyl) :
    let y := focus p m z
    m • L.ref.cast (rimTag z) =
      tx (p.sign * (y.1 - base p) - m * L.a) y.2.1 := by
  dsimp only [focus, Boost.cast, Plan.ref]
  rw [Rig.cast, ← tx_smul, R_rim, smul_inv_smul₀ m_pos.ne', angle_rimTag,
    Rig.T, depth_rimTag, rimTag, label_zero, add_sub_cancel_left]
  congr 1
  cases p <;> dsimp only [Pol.sign, Plan.last] <;> ring

lemma decode (bij : Function.Bijective (drive m p n b)) (w : cyl) :
    dial p n b (focus p m
      (Function.invFun (drive m p n b) (read m p (clock p n b) w))) = w := by
  rw [← stamp_drive m_pos.ne', Function.rightInverse_invFun bij.2,
    stamp_read m_pos.ne']

end

section
variable [Request] [Design] [Scene] {L : Plan} {p : Pol} {k : ℕ}
variable [Sparse]
namespace Inquiry
variable {s : Bool} {g : Hy Rep} {T : Hy ℝ} {b : Hy (cyl → cyl)}
    {n : Hy Nav} {A : Hy Passage} {j : ℕ} {z₀ : cyl}
    (h : Inquiry L s p g T b n A k j z₀)
include h
local notation "X" => pane L p n b A
local notation "W" => A.finalWall p b

lemma mark :
    Ev (∀ w, (X).Ω (preimage L p n b w) = 0 ∧ (X).mark (preimage L p n b w) = w) := by
  filter_upwards [h.toSetup.mark_dial, drive_bij p h.tame h.adj] with i e d w
  rw [preimage]
  refine ⟨(source_rim ..).D_cast.trans (depth_rimTag _),?_⟩
  change (W).mark (L.ref.point n (L.ref.rig.tag _ (L.ref.rig.cast _ _))) = _
  rw [(source_rim ..).tag_cast, e, decode _ _ _ d]

lemma plate :
    Conv (cyl ×ᵐ cyl) (flat 4) ∞ (facePlate L p n b) (platen p) := by
  have zz := Conv.fixed ((reg_cyl (k := ∞)).prod reg_cyl)
  have sh : Conv (cyl ×ᵐ cyl) cyl ∞
      (fun zv => cylShift (-T) (cylShift (offsetAt p n b zv.1) zv.2))
      (fun zv => (zv.2.1 - zv.1.1 + base p, zv.2.2)) := by
    refine ((((zz.snd.fst.sub zz.fst.fst).add
      ((clock_conv p h.tame h.adj).comp zz.fst.snd)).add
      (((Conv.const near_m).scale p.sign).smul zz.fst.fst)).pair zz.snd.snd).congr
      (.of_forall fun _ => Prod.ext ?_ rfl) (fun _ => Prod.ext ?_ rfl)
    · dsimp only [offsetAt, cylShift, id_eq, stamp, smul_eq_mul]; ring
    · dsimp only [id_eq, smul_eq_mul]; ring
  have bij : Ev (Function.Bijective (faceDial p n b T)) :=
    (face_bij p h.tame h.adj).mono fun d => (isWarp_cylShift _).bij.comp d
  have f := ((face_twist p h.tame h.adj).inverse (by decide) bij).comp sh
  have time := ((f.fst.sub (Conv.const (.const (base p)))).scale p.sign).sub
    (Conv.const (near_m.mul (.const L.a)))
  refine ((time.pair f.snd.incl).post (flat 4) _ (contDiff_fst.tx contDiff_snd)).congr ?_ ?_
  · filter_upwards [bij, drive_bij p h.tame h.adj] with i d e x
    have ie (w) : Function.invFun (faceDial p n b T) (cylShift (-T) w) =
        focus p m (Function.invFun (drive m p n b) (read m p (clock p n b) w)) :=
      d.1 ((Function.rightInverse_invFun d.2 _).trans
        (congrArg _ (decode p n b e w).symm))
    rw [ie]
    exact (cast_scaled ..).symm
  · intro x; simp [platen]

lemma tag :
    Conv cyl (flat 4) ∞ (rimTag ∘ Function.invFun (drive m p n b)) rimTag := by
  refine (Conv.fixed ?_).comp ((drive_conv p h.tame h.adj).inverse
    (by decide) (drive_bij p h.tame h.adj))
  rw [show rimTag = cylMap from funext rimTag_eq]
  exact cd_cylMap

end Inquiry
end

section

variable {a : cyl} {y : V 3}
local notation "e" => cyl.chart a

def inPlate (a : cyl) (P : cyl × cyl → V 4) (w : V 3 × V 3) :=
  P ((cyl.chart a).symm w.1, (cyl.chart a).symm w.2)

def basis (F : V 3 × V 3 → V 4) (y : V 3) : Mat 4 3 :=
  Matrix.of fun i j => fderiv ℝ F (y,y) (0,Pi.single j 1) i

lemma basis_eq {F : V 3 × V 3 → V 4} (hc : ContDiffAt ℝ 1 F (y,y)) :
    basis F y = jac (flat 3) (flat 4) (fun v => F (y,v)) y := by
  rw [← jacmat_eq_jac]
  ext i j
  change _ = fderiv ℝ (F ∘ fun v => (y,v)) y _ i
  rw [fderiv_comp _ (hc.differentiableAt one_ne_zero) (by fun_prop),
    (hasFDerivAt_prodMk_right _ _).fderiv]
  rfl

lemma basis_jet {k : ℕ} {y : Hy (V 3)} {y₀} {F : Hy (V 3 × V 3 → V 4)} {G}
    (hc : NearJet (k+1) F G (y,y) (y₀,y₀)) :
    NearJet k (basis F) (basis G) y y₀ := by
  have h := NearJet.id (n := k) hc.point.fst
  have d := (h.prodMk h).andThen (hc.fderiv_right le_rfl)
  exact NearJet.pi h.point fun i => NearJet.pi h.point fun j =>
    (d.clm_apply (.fixed h.point)).apply i

lemma column (p : Pol) (z : cyl) :
    Cd cyl (flat 4) 1 (fun v => platen p (z,v)) ∧
    jac cyl (flat 4) (fun v => platen p (z,v)) z *ᵥ Pi.single 0 1 = tx p.sign 0 := by
  cases p with
  | past =>
    rw [show (fun v => platen .past (z,v)) = cylMap ∘ cylRev ∘ cylShift (-z.1) by
      funext; simp [platen, cylMap, cylRev, cylShift, Pol.sign, sub_eq_add_neg]]
    refine ⟨cd_cylMap.comp (cd_cylRev.comp (cd_cylShift _)), ?_⟩
    rw [jac_comp _ cd_cylMap.cdAt (cd_cylRev.comp (cd_cylShift _)).cdAt,
      jac_comp _ cd_cylRev.cdAt (cd_cylShift _).cdAt, jac_cylShift, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, jac_cylRev, jac_cylMap, tx_zero, sp_tx, sp_single_zero,
      Pi.single_eq_same, Matrix.mulVec_zero]
    rfl
  | future =>
    rw [show (fun v => platen .future (z,v)) = cylMap ∘ cylShift (-z.1) by
      funext; simp [platen, cylMap, cylShift, Pol.sign, sub_eq_add_neg]]
    refine ⟨cd_cylMap.comp (cd_cylShift _), ?_⟩
    rw [jac_comp _ cd_cylMap.cdAt (cd_cylShift _).cdAt, jac_cylShift, Matrix.mul_one,
      jac_cylMap, sp_single_zero, Pi.single_eq_same, Matrix.mulVec_zero]
    rfl

/-- The representative-changing factor, with the frame scale removed. -/
def gainSq (g : Mat 4 4) (B : Mat 4 3) := -pull g B 0 0

/-- Transform the stress slots to cylinder frames; correct the representative. -/
def readStress (v : Mat 4 4 × Mat 4 4 × Mat 4 3) :=
  √(gainSq v.1 v.2.2) • pull v.2.1 v.2.2

lemma cd_readStress {k : ℕ∞ω} {v} (hv : gainSq (v : Mat 4 4 × Mat 4 4 × Mat 4 3).1 v.2.2 ≠ 0) :
    ContDiffAt ℝ k readStress v :=
  ((contDiffAt_fst.pull contDiffAt_snd.snd).matrix_elem 0 0).neg.sqrt hv
    |>.smul (contDiffAt_snd.fst.pull contDiffAt_snd.snd)

variable {p : Pol}
local notation "B" => basis (inPlate a (platen p))

lemma basis_gain (hy : y ∈ (e).target) (hc : ContDiffAt ℝ 1 (inPlate a (platen p)) (y,y)) :
    gainSq (eta 4) (B y) = 1 := by
  have d := column p ((e).symm y)
  have ax : B y *ᵥ Pi.single 0 1 = tx p.sign 0 := by
    rw [basis_eq hc]
    change jac (flat 3) (flat 4) ((fun v => platen p ((e).symm y,v)) ∘ (e).symm) y *ᵥ _ = _
    rw [jac_comp _ d.1.cdAt ((cyl.isChart a).symm_cdAt hy), ← Matrix.mulVec_mulVec,
      jac_cyl_chart_symm_time hy, d.2]
  unfold gainSq
  rw [← bil_single (pull (eta 4) _), bil_pull, ax, bil_eta_tx]
  cases p <;> simp [Pol.sign]

lemma limit_read {k : ℕ} {w} (h : Window.Ok w k) (hk : k ≠ 0)
    (hy : y ∈ (e).target) (hz : ((e).symm y).1 < w.hi ((e).symm y).2.1 + w.gap)
    (hc : ContDiffAt ℝ 1 (inPlate a (platen p)) (y,y)) :
    readStress (eta 4, model w (rimTag ((e).symm y)), B y) =
      cyl.inChart (radiation w.news) e y := by
  let z := (e).symm y
  have d := column p z
  have spB : jacmat sp 0 * B y = jac cyl (flat 3) (fun z => z.2.1) z *
      jac (flat 3) cyl (e).symm y := by
    rw [basis_eq hc]
    change (jacmat sp 0 : Mat 3 4) * jac (flat 3) (flat 4) ((fun v => platen p (z,v)) ∘ (e).symm) y = _
    have s : jacmat sp 0 = jac (flat 4) (flat 3) sp (platen p (z,z)) := by
      rw [← jacmat_eq_jac, jacmat_sp_eq_sliceIncl, jacmat_sp_eq_sliceIncl]
    rw [jac_comp _ d.1.cdAt ((cyl.isChart a).symm_cdAt hy), ← Matrix.mul_assoc, s,
      ← jac_comp z cd_sp.cdAt d.1.cdAt]
    rw [show sp ∘ (fun v => platen p (z,v)) = _ from funext fun _ => sp_tx ..]
  dsimp only [readStress, Mfd.inChart, Mfd.pullback, radiation]
  rw [basis_gain hy hc, Real.sqrt_one, one_smul, model_eq h hk hz, smul_pull, smul_pull,
    transverse, ← pull_mul, spB, pull_mul]

end

/-! ### Exact frame formula -/

section

lemma jac_scale {f : V 3 → V 4} {y} (h : CdAt (flat 3) (flat 4) 1 f y) (r : ℝ) :
    jac (flat 3) (flat 4) (r • f) y = r • jac (flat 3) (flat 4) f y := by
  rw [← jacmat_eq_jac, ← jacmat_eq_jac]
  ext i j
  simp only [jacmat, Matrix.of_apply, pd,
    fderiv_const_smul ((cdAt_flat_iff.mp h).differentiableAt one_ne_zero)]
  rfl

variable {a : cyl} {y : V 3} {X : Wall (flat 4)} {k : ℕ∞ω} {U : Set (V 4)}
local notation "e" => cyl.chart a
local notation "J" => jac (flat 3) cyl (OpenPartialHomeomorph.symm e) y

lemma read_eq [Wall.FGAPI] {r : ℝ} (hr : 0 < r) (hy : y ∈ (e).target)
    (hx : X.Good k U) {w : cyl} (hw : w ∈ X.dom U) :
    readStress (X.h.mat (X.param U w), (r ^ 2)⁻¹ • X.stress0 (X.param U w),
      r • (jac cyl (flat 4) (X.param U) w * J)) = pull (r • X.stress U w) J := by
  rw [← hx.stressIn_eq hx.isParam hw]
  dsimp only [readStress, Wall.stressIn, Wall.scale, Lor.first, Mfd.pullback, gainSq]
  have jj (S : Mat 3 3) : pull S J 0 0 = S 0 0 := by
    rw [← bil_single (pull S J), bil_pull, jac_cyl_chart_symm_time hy, bil_single]
  rw [pull_smul, pull_mul, Matrix.smul_apply, jj, smul_eq_mul, ← mul_neg,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, pull_smul, smul_pull,
    smul_inv_smul₀ (pow_ne_zero _ hr.ne'), pull_mul, smul_pull, smul_pull, mul_smul]

lemma read_shift [Wall.FGAPI] {r s : ℝ} (hr : 0 < r) (hy : y ∈ (e).target)
    (hx : X.Good k U) (hk : 1 ≤ k) {F : V 3 × V 3 → V 4}
    (hc : ContDiffAt ℝ 1 F (y,y)) (f : V 3 → V 4)
    (hf : ∀ v, F (y,v) = r • f v)
    (edge : ∀ v, X.Ω (f v) = 0 ∧ X.mark (f v) = cylShift s ((e).symm v))
    (hu : f y ∈ U) :
    cylShift s ((e).symm y) ∈ X.dom U ∧
    readStress (X.h.mat (f y), (r ^ 2)⁻¹ • X.stress0 (f y), basis F y) =
      pull (r • X.stress U (cylShift s ((e).symm y))) J := by
  have hw : cylShift s ((e).symm y) ∈ X.dom U := ⟨_,⟨hu,(edge y).1⟩,(edge y).2⟩
  refine ⟨hw, ?_⟩
  have ct : ContinuousAt f y := by
    rw [show f = fun v => r⁻¹ • F (y,v) from
      funext fun v => by rw [hf, inv_smul_smul₀ hr.ne']]
    exact (hc.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)).const_smul r⁻¹
  have eg : f =ᶠ[𝓝 y] X.param U ∘ cylShift s ∘ (e).symm := by
    filter_upwards [ct.eventually (hx.eventually hu)] with v hv
    rw [Function.comp_apply, Function.comp_apply, ← (edge v).2,
      hx.param_mark ⟨hv.mpr (edge v).1.ge, (edge v).1⟩]
  have eqf : (fun v => F (y,v)) =ᶠ[𝓝 y] r • (X.param U ∘ cylShift s ∘ (e).symm) :=
    eg.mono fun v hv => (hf v).trans (congrArg _ hv)
  have cp : CdAt cyl (flat 4) 1 _ ((cylShift s ∘ (e).symm) y) := (hx.isParam.cdAt hw).of_le hk
  have cv := (cyl.isChart a).symm_cdAt hy
  have cs := ((cd_cylShift s).cdAt).comp _ cv
  rw [basis_eq hc, jac_congr eqf, jac_scale (cp.comp y (f := _ ∘ _) cs),
    jac_comp y (M := flat 3) (N := cyl) (f := cylShift s ∘ (e).symm) cp cs,
    jac_comp _ (cd_cylShift s).cdAt cv, jac_cylShift, Matrix.one_mul,
    eg.eq_of_nhds]
  exact read_eq hr hy hx hw

end

/-! ### Sampling limit in a fixed chart -/

section
variable {a : cyl} {y₀ : V 3} {y : Hy (V 3)}
local notation "e" => cyl.chart a
local notation "v" => OpenPartialHomeomorph.symm e

variable [Request] [Design] [Scene] {L : Plan} {p : Pol} {k : ℕ}
namespace Inquiry
variable {s : Bool} {g : Hy Rep} {T : Hy ℝ} {b : Hy (cyl → cyl)}
    {n : Hy Nav} {A : Hy Passage} {j : ℕ}
    (h : Inquiry L s p g T b n A k j ((cyl.chart a).symm y₀))
include h
local notation "X" => pane L p n b A
local notation "W" => A.finalWall p b

local notation "ts" => rimTag ∘ Function.invFun (drive m p n b) ∘ v
local notation "ts₀" => rimTag ∘ v
local notation "F" => inPlate a (facePlate L p n b)
local notation "F₀" => inPlate a (platen p)
local notation "stampAt" => stamp m p (clock p n b)
local notation "sample" => m • (Wall.stress W A.U ∘ stampAt)

lemma near_z (hy : y₀ ∈ (e).target) :
    ∀ᶠ u in 𝓝 y₀, (v u).1 < L.w.hi (v u).2.1 + L.w.gap :=
  ((e).continuousAt_symm hy).fst.eventually_lt
    (((h.ok.window.cd _ (sph.rad_incl (v y₀).2)).continuousAt.comp (x := y₀) (f := fun u => (v u).2.1)
      (continuous_subtype_val.continuousAt.comp ((e).continuousAt_symm hy).snd)).add
        continuousAt_const)
    (lt_add_of_le_of_pos h.bound h.ok.window.pos)

variable [Sparse] (hy : y₀ ∈ (cyl.chart a).target)
include hy

lemma jet_tag (ny : Near (𝓝 y₀) y) :
    NearJet k ts ts₀ y y₀ := by
  have t := ((reg_cyl (k := ∞)).isChart a).symm_cdAt hy
  have c := t.tendsMCAt.andThen (h.tag _)
  rw [tendsMCAt_iff_tendsCAt] at c
  exact (c.of_le (grade_le false k)).nearJet ny

lemma jet_F (ny : Near (𝓝 y₀) y) :
    NearJet (k+1) F F₀ (y,y) (y₀,y₀) := by
  have t := ((reg_cyl (k := ∞)).isChart a).symm_cdAt hy
  let c := (reg_flat (m := 3) (k := ∞)).prod (reg_flat (m := 3)) (y₀,y₀)
  have d := ((t.comp _ c.fst).prodMk (t.comp _ c.snd)).tendsMCAt.andThen (h.plate _)
  rw [tendsMCAt_iff_tendsCAt] at d
  exact (d.of_le (grade_le false (k+1))).nearJet (ny.prodMk ny)

lemma cd₀ : ContDiffAt ℝ 1 F₀ (y₀,y₀) :=
  (h.jet_F hy (.const _)).cd₀.of_le (by exact_mod_cast Nat.succ_pos k)

lemma exterior (ny : Near (𝓝 y₀) y) :
    ExteriorTag ((ts) y) ((ts₀) y₀) :=
  ⟨(h.jet_tag hy ny).near,.of_forall (depth_rimTag _).ge⟩

variable [CurvatureAPI] [Wall.FGAPI]

lemma sample_eq (ny : Near (𝓝 y₀) y) :
    Ev (stampAt (v y) ∈ (W).dom A.K ∧
      readStress ((X).h.mat (L.ref.cast ((ts) y)),
        (m ^ 2)⁻¹ • (X).stress0 (L.ref.cast ((ts) y)), basis F y) =
      cyl.inChart sample e y) := by
  have ht := h.exterior hy ny
  filter_upwards [h.emb ht, h.arrived.good, h.mark, (h.layer ht).1, (h.jet_F hy ny).cd,
    ny.open (e).open_target hy] with i em hw edge here cd yy
  obtain ⟨U,hu,hx,ψ⟩ := em
  let f (u : V 3) := preimage L p n b (cylShift (offsetAt p n b (v y)) (v u))
  have fy : f y = L.ref.cast ((ts) y) := by unfold f; rw [shift_stamp, sample_preimage]; rfl
  have a := read_shift m_pos yy hx (le_trans (by decide) h.large)
    (cd.of_le (by exact_mod_cast Nat.succ_pos k)) f (fun _ => rfl) (fun u => edge _)
    (fy.symm ▸ hu)
  rw [fy, shift_stamp] at a
  rw [ψ.toImm.stress_eq hx hw.finalGood h.large a.1] at a
  refine ⟨?_,a.2⟩
  have d := edge (stampAt (v y))
  rw [sample_preimage] at d
  have t : L.ref.cast ((ts) y) ∈ (X).face U := ⟨hu,d.1⟩
  refine ⟨_,⟨?_, (ψ.face t).2⟩, d.2⟩
  change L.ref.point n (L.ref.rig.tag _ (L.ref.rig.cast _ (rimTag _))) ∈ _
  rw [(source_rim ..).tag_cast]
  exact here

lemma convergence :
    TendsCAt k uf (fun _ => cyl.inChart sample e)
      (cyl.inChart (radiation L.w.news) e) y₀ := by
  have c : TendsCAt k uf (fun _ y => readStress
      ((X).h.mat (L.ref.cast ((ts) y)),
        (m ^ 2)⁻¹ • (X).stress0 (L.ref.cast ((ts) y)), basis F y))
      (fun y => readStress (eta 4, model L.w ((ts₀) y), basis F₀ y)) y₀ := by
    refine TendsCAt.of_nearJet fun y ny => ?_
    have tag := h.jet_tag hy ny
    have ht := h.exterior hy ny
    refine ((tag.andThen (h.layer ht).2.metric).prodMk ((tag.andThen (h.stress ht)).prodMk
      (basis_jet (h.jet_F hy ny)))).post (cd_readStress ?_)
    exact (basis_gain hy (h.cd₀ hy)).trans_ne one_ne_zero
  refine c.congr ((eventually_prod_near (fun y => readStress
      ((X).h.mat (L.ref.cast ((ts) y)),
        (m ^ 2)⁻¹ • (X).stress0 (L.ref.cast ((ts) y)), basis F y) = cyl.inChart sample e y)).mpr
    (fun _ ny => (h.sample_eq hy ny).mono fun z => z.2)) ?_
  filter_upwards [h.near_z hy, (e).open_target.mem_nhds hy,
    (tendsto_id.prodMk_nhds tendsto_id).eventually ((h.cd₀ hy).eventually (by decide))]
    with y hz hy cy
  exact limit_read h.ok.window (Nat.ne_zero_of_lt (lt_of_lt_of_le (by decide : 0 < 16) h.deep)) hy hz cy

end Inquiry
end

/-! ## Completion -/

variable [Request] [Design] [Scene] {L : Plan} {p : Pol} {k : ℕ}
variable [Sparse] [CurvatureAPI] [Wall.FGAPI]

namespace Inquiry
variable {s : Bool} {g : Hy Rep} {T : Hy ℝ} {b : Hy (cyl → cyl)}
    {n : Hy Nav} {A : Hy Passage} {j : ℕ} {z₀ : cyl}
    (h : Inquiry L s p g T b n A k j z₀)
include h
local notation "X" => pane L p n b A
local notation "W" => A.finalWall p b

lemma pulse {z : Hy cyl} (nz : Near (𝓝 z₀) z) (l : ℕ) :
    Ev (Pulse ((W).dom A.K) ((W).stress A.U)
      m p (clock p n b) (radiation L.w.news) k (tol l) z) := by
  obtain ⟨a,ha,c⟩ := stable_cyl nz
  have hy := (cyl.chart a).map_source ha
  have i : Inquiry L s p g T b n A k j ((cyl.chart a).symm (cyl.chart a z₀)) :=
    by rwa [(cyl.chart a).left_inv ha]
  have ny := nz.map_nhds ((cyl.chart a).continuousAt ha)
  refine (c.and ((nz.open (cyl.chart a).open_source ha).and ((i.sample_eq hy ny).and
    (close ny ((i.convergence hy).nearJet ny) (tol_pos l))))).mono fun ⟨e,bz,sm,cl⟩ => ?_
  constructor
  · exact ((cyl.chart a).left_inv bz) ▸ sm.1
  · rwa [TraceClose, e]

end Inquiry

variable [Navigation] [Ray.Hamilton.API]

public theorem makeReadout : @ReadoutAPI _ _ _ _ makeClocks := by
  let := makeClocks
  constructor
  intro L s k hk ho p T b B g A _ adj tn ar hg
  have h : Setup L s p g b (navigate B) A k (100*k) :=
    ⟨ho,tn,ar,by omega,by omega⟩
  refine ⟨⟨hg,fun l => ev_forall.mpr fun z =>
    ev_imp.mpr fun hz => ev_imp.mpr fun high => ?_⟩, h.rays adj⟩
  obtain ⟨x,nx⟩ := exists_near_of_compactSpace z.2
  have bound := (ho.window.cd _ (sph.rad_incl x)).continuousAt
  have nx' : Near (𝓝 (L.w.hi x.1)) (L.w.hi z.2.1) :=
    (nx.map_nhds continuous_subtype_val.continuousAt).map_nhds bound
  obtain ⟨t,_,nt⟩ := isCompact_Icc.exists_near
    (hz.and ((high.and (nx'.eventually (ge_mem_nhds (lt_add_one _)))).mono
      fun a => a.1.trans a.2))
  have i : Inquiry L s p g T b (navigate B) A k (100*k) (t,x) :=
    ⟨h,adj,nt.le nx' high,by omega,by omega⟩
  exact i.pulse (nt.prodMk nx) l

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Layer.Reading.makeReadout

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Reading
