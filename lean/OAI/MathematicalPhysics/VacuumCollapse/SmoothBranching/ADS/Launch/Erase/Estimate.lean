module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase.Track
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# The comparison metric and the stress

Estimate the source in the dust system. The stress of the blended metric
is supported just where we are changing it. Near the pulse, the blending
is by a constant factor. Each vacuum metric cancels the potentially large
Einstein residual from its own Hessian, and up to affordable errors this
cancellation is linear.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

open SmoothBranching.Extensions

open _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

-- Avoid costly delta during instance unification

attribute [local irreducible] Matrix.det

attribute [local irreducible] warp slope openUp

open Ultra _root_.Matrix
open scoped Real

open scoped Price Tips

def dd (f : X → M4) := grad (grad f)

section
variable {f g : X → M4} {x : X}

lemma grad_diff (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    grad (f - g) x = grad f x - grad g x :=
  funext fun _ => pd_sub (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))

lemma dd_diff (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    dd (f - g) x = dd f x - dd g x := by
  have e : grad (f - g) =ᶠ[𝓝 x] grad f - grad g := by
    filter_upwards [(hf.of_le (by decide : 1 ≤ (∞ : ℕ∞ω))).eventually (by decide),
      (hg.of_le (by decide : 1 ≤ (∞ : ℕ∞ω))).eventually (by decide)] with y a b
    exact funext fun _ => pd_sub (a.differentiableAt one_ne_zero) (b.differentiableAt one_ne_zero)
  rw [dd, grad_congr e]
  exact funext fun _ => pd_sub
    ((hf.grad (by decide)).differentiableAt one_ne_zero)
    ((hg.grad (by decide)).differentiableAt one_ne_zero)

lemma dd_linear (a : ℝ) (h : f =ᶠ[𝓝 x] (fun y => a • g y)) :
    dd f x = a • dd g x := by
  have e := h.eventually_nhds.mono fun _ h => (grad_congr h).trans (grad_const_smul ..)
  exact (grad_congr e).trans (grad_const_smul ..)

end

private lemma eta_det : (eta 4).det ≠ 0 := (sliced_eta 4).det_ne

variable [Request] [Design] [Scene]

lemma Paid.every {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : Spot Field} {f g : Hy (Field → F)} {c}
    (hf : Paid p c f) (e : Ev (∀ z, g z = f z)) :
    Paid p c g := hf.congr (e.mono Eventually.of_forall)

def Close (p : Spot Field) (g : Hy (Field → M4)) : Prop :=
  Paid p cr (fun z => g z - eta 4)

namespace Close
variable [Sparse] {p : Spot Field} {g f : Hy (Field → M4)}

omit [Sparse] in
lemma diff (hg : Close p g) : Paid p cr (fun z => g z - eta 4) := hg

omit [Sparse] in
lemma step (hg : Close p g) (hf : Paid p cr (fun z => f z - g z)) : Close p f :=
  (hf.addSame hg.diff).every (.of_forall fun _ => (sub_add_sub_cancel ..).symm)

lemma paid (hg : Close p g) : Paid p 1 g :=
  (hg.diff.up.addSame (Paid.std (eta 4))).every
    (.of_forall fun _ => (sub_add_cancel ..).symm)

lemma near (hg : Close p g) : Near (𝓝 (eta 4)) (g p.point) := hg.diff.near

lemma inv (hg : Close p g) : Close p (fun z => (g z)⁻¹) := by
  have h := hg.paid.post_center hg.diff (contDiffAt_id.matrix_inv eta_det) hg.near
  simp only [id_eq, inv_eta] at h
  exact h

lemma inv_sub {c} (hg : Close p g) (hf : Close p f) (h : Paid p c (fun z => g z - f z)) :
    Paid p c (fun z => (g z)⁻¹ - (f z)⁻¹) :=
  hg.paid.post_sub hf.paid h (contDiffAt_id.matrix_inv eta_det) hg.near hf.near

lemma nonsing (hg : Close p g) : Ev (∀ᶠ z in 𝓝 p.point, (g z).det ≠ 0) := by
  have hd : Ev ((g p.point).det ≠ 0) :=
    hg.near.eventually (continuousAt_id.matrix_det.eventually (eventually_ne_nhds eta_det))
  filter_upwards [hd, (hg.paid.jets 0).cd] with i h a
  exact a.continuousAt.matrix_det.eventually (eventually_ne_nhds h)

end Close

lemma cube (p : Spot Field) : Exact p (cR ^ 3) (fun _ => R ^ 3) := by
  simp only [pow_succ, pow_zero, one_mul]
  exact (p.ex_R.mul p.ex_R).mul p.ex_R

def fast := (cR ^ 2)⁻¹

structure Values (p : Spot Field) (g : Hy (Field → M4)) (z : Hy (Field → DM)) : Prop where
  close : Close p g
  speed : Paid p fast z

namespace Values

variable [Sparse] {p : Spot Field} {g f : Hy (Field → M4)} {z y : Hy (Field → DM)}

lemma args (hg : Values p g z) : Paid p 1 (fun v => (R ^ 3, g v, R ^ 3 • z v)) :=
  (cube p).paid.up.pair (hg.close.paid.pair ((cube p).paid.smul hg.speed).up)

lemma shadow (hg : Values p g z) :
    Near (𝓝 (0, eta 4, 0)) (R ^ 3, g p.point, R ^ 3 • z p.point) :=
  (cube p).paid.near_zero.prodMk (hg.close.near.prodMk ((cube p).paid.smul hg.speed).near_zero)

lemma rescale {c} (hg : Values p g z) (hf : Values p f y)
    (hd : Paid p c (fun v => g v - f v))
    (hz : Paid p c (fun v => z v - y v))
    (φ : ℝ → M4 → DM → M4)
    (hs : ContDiffAt ℝ ∞ (fun v : ℝ × M4 × DM => φ v.1 v.2.1 v.2.2) (0, eta 4, 0))
    (he : ∀ G : M4, G.det ≠ 0 → ∀ r z, φ r G (r • z) = r ^ 2 • φ 1 G z) :
    Paid p ((cR ^ 3 * cR ^ 3)⁻¹ * c) (fun v => φ 1 (g v) (z v) - φ 1 (f v) (y v)) := by
  have h : Paid p c (fun v =>
      (R ^ 3, g v, R ^ 3 • z v) - (R ^ 3, f v, R ^ 3 • y v)) := by
    simp only [Prod.mk_sub_mk, sub_self, ← smul_sub]
    exact Paid.zero.pair (hd.pair (one_mul c ▸ (cube p).paid.up.smul hz))
  have a := hg.args.post_sub hf.args h hs hg.shadow hf.shadow
  refine (((cube p).mul (cube p)).inv.paid.smul a).congr ?_
  filter_upwards [hg.close.nonsing, hf.close.nonsing] with i e d
  filter_upwards [e, d] with v e d
  rw [he _ e, he _ d, ← smul_sub, ← sq, inv_smul_smul₀]
  exact pow_ne_zero _ (pow_ne_zero _ R_pos.ne')

end Values

def pulseSize := cm / cj
def stressSize := pulseSize / (cL * cg)

structure Input (t : Test) (b : Hy (Field → ℝ)) : Prop where
  seeds : Ev t.p.Seeds
  base : Close t.spot (fun v => t.p.flat (t.x v))
  base_d : Paid t.spot 1 (fun v => grad t.p.flat (t.x v))
  pulse : t.Active → Paid t.spot pulseSize (fun v => t.p.pulse (t.x v) - t.p.flat (t.x v))
  near_one : Paid t.spot cr (fun v => b v - 1)
  normal : Paid t.spot pulseSize
    (fun v => t.p.flat (t.x v) *ᵥ t.x v - b v • (eta 4 *ᵥ t.x v))

namespace Test
variable (t : Test)

structure Perturb (f : Hy (X → M4)) : Prop where
  smooth : Ev (∀ x ∈ wide, ContDiffAt ℝ ∞ f x)
  diff : Paid t.spot pulseSize (fun v => f (t.x v) - t.p.flat (t.x v))

def proxy (f : Hy (X → M4)) : Hy (X → M4) :=
  fun x => lead (t.p.flat x)⁻¹ (dd (f - t.p.flat) x)

def metric : Hy (Field → M4) := fun v => t.p.rig.val (t.x v) v.2
def rate : Hy (Field → DM) := fun v => t.p.rig.rate (t.x v) v.2
def inv : Hy (Field → M4) := fun v => (t.metric v)⁻¹

variable [Sparse]

lemma x_tends : Ev (ContinuousAt t.x t.point) :=
  (t.x_cost.jets 0).cd.mono fun h => h.continuousAt

lemma metric_cost : Paid t.spot ca (fun v => t.metric v - t.p.blend (t.x v)) :=
  ((t.spot.ex_a.paid.smul (t.v.via increment)).up).every (.of_forall fun v => add_sub_cancel_left ..)

variable {t} {f : Hy (X → M4)}

lemma Perturb.dd (hf : Perturb t f) :
    Paid t.spot (pulseSize * cg⁻¹ * cg⁻¹) (fun v => dd (f - t.p.flat) (t.x v)) :=
  t.gradient _ (t.gradient (f - t.p.flat) hf.diff)

end Test

namespace Input
variable [Sparse] {t : Test} {b : Hy (Field → ℝ)} (w : Input t b)
  {f : Hy (X → M4)}
include w

omit [Sparse] in
lemma pulse_ok (h : t.Active) : t.Perturb t.p.pulse :=
  ⟨w.seeds.mono (fun s => fun _ hx => (s.pulse.regular hx).contDiffAt), w.pulse h⟩

lemma blend : t.Perturb t.p.blend := by
  refine ⟨w.seeds.mono (fun s => fun _ hx => s.smooth hx), ?_⟩
  rcases t.active_or_flat with h|h
  · exact (t.factor.smul (w.pulse h)).up.every (.of_forall fun _ => add_sub_cancel_left ..)
  refine Paid.zero.congr ?_
  filter_upwards [t.x_tends, h] with i ht e
  exact (ht.eventually e).mono fun _ hv => sub_eq_zero.mpr hv

lemma rate_diff (h : t.Perturb f) : Paid t.spot (pulseSize * cg⁻¹)
    (fun v => grad f (t.x v) - grad t.p.flat (t.x v)) :=
  t.same (t.gradient (f - t.p.flat) h.diff) ((w.seeds.and h.smooth).mono fun hw _ _ hx =>
    (grad_diff (hw.2 _ hx) (hw.1.flat.regular hx).contDiffAt).symm)

lemma values (h : t.Perturb f) :
    Values t.spot (fun v => f (t.x v)) (fun v => grad f (t.x v)) :=
  ⟨w.base.step h.diff.up,
   ((w.rate_diff h).add w.base_d).up.every (.of_forall fun _ => (sub_add_cancel ..).symm)⟩

lemma dd_cost (h : t.Perturb f) :
    Paid t.spot (fast * cg⁻¹) (fun v => dd f (t.x v)) :=
  t.gradient _ (w.values h).speed

lemma low_cost (h : t.Perturb f) :
    Paid t.spot stressSize (fun v => low 1 (f (t.x v)) (grad f (t.x v)) -
      low 1 (t.p.flat (t.x v)) (grad t.p.flat (t.x v))) :=
  ((w.values h).rescale ⟨w.base, w.base_d.up⟩ h.diff.up (w.rate_diff h) low
    (cd_low contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd eta_det) low_smul).up

/-- Up to affordable errors, stress is linear. -/
lemma remainder (h : t.Perturb f) :
    Paid t.spot stressSize (fun v => stress f (t.x v) - t.proxy f (t.x v)) := by
  have a := (w.values h).close.inv_sub w.base h.diff
  refine t.same (((a.via lead).ev (w.dd_cost h)).up.subSame (w.low_cost h)) ?_
  filter_upwards [w.seeds, h.smooth] with i s hf
  intro v _ hx
  have e := (s.flat _ hx).2
  unfold stress stressForm at e ⊢
  rw [Test.proxy, dd_diff (hf _ hx) (s.flat.regular hx).contDiffAt, map_sub,
    map_sub, _root_.sub_apply]
  unfold dd
  rw [← sub_eq_zero.mp e]
  abel

lemma pulse_proxy (ha : t.Active) :
    Paid t.spot stressSize (fun v => t.proxy t.p.pulse (t.x v)) :=
  t.same (w.remainder (w.pulse_ok ha)).neg (w.seeds.mono fun s v _ hx => by
    rw [(s.pulse _ hx).2, zero_sub, neg_neg])

lemma locked_proxy (ha : t.Active) (hl : t.locked) :
    Paid t.spot stressSize (fun v => t.proxy t.p.blend (t.x v)) := by
  refine (t.knob.smul (w.pulse_proxy ha)).up.congr ?_
  filter_upwards [t.x_tends, hl] with i ht e
  have d : t.p.blend - t.p.flat =ᶠ[𝓝 (t.x t.point)]
      (fun y => t.p.knob • (t.p.pulse - t.p.flat) y) := by
    filter_upwards [e] with y hy
    rw [Pi.sub_apply, Program.blend, hy, add_sub_cancel_left]
    rfl
  filter_upwards [ht.eventually d.eventually_nhds] with z hz
  rw [Test.proxy, dd_linear _ hz, map_smul]
  rfl

lemma wide_proxy (hw : t.fullWidth) :
    Paid t.spot stressSize (fun v => t.proxy t.p.blend (t.x v)) := by
  have h := (w.base.inv.paid.via lead).ev w.blend.dd
  rw [one_mul] at h
  apply Paid.of_jets h.jets (bound_of_eq ?_)
  unfold stressSize
  filter_upwards [t.bank.div pulseSize (cL * cg), t.bank.mul cL cg,
    t.bank.mul (pulseSize * cg⁻¹) cg⁻¹, t.bank.mul pulseSize cg⁻¹, t.bank.inv cg, hw]
    with i a b c d e g
  rw [a, b, c, d, e, g, div_eq_mul_inv, mul_inv, mul_assoc]

lemma stress_cost : Paid t.spot stressSize (fun v => stress t.p.blend (t.x v)) := by
  rcases t.active_or_flat with ha|he
  · have h := t.lock_or_wide.elim (w.locked_proxy ha) w.wide_proxy
    exact ((w.remainder w.blend).addSame h).every (.of_forall fun _ => (sub_add_cancel ..).symm)
  refine Paid.zero.congr ?_
  filter_upwards [he, t.x_tends, t.here, w.seeds] with i e ht hx s
  exact ht.eventually ((e.eventually_nhds.and (s.flat.calm hx)).mono fun _ h =>
    (stress_congr h.1).trans h.2)

lemma close_blend : Close t.spot (fun v => t.p.blend (t.x v)) :=
  (w.values w.blend).close

lemma metric : Close t.spot t.metric :=
  w.close_blend.step t.metric_cost.up

lemma inv : Paid t.spot 1 t.inv := w.metric.inv.paid

lemma symm : Ev (∀ᶠ v in 𝓝 t.point, (t.metric v).IsSymm) := by
  filter_upwards [w.seeds, t.near] with i s h
  exact h.mono fun _ hv => s.val_symm hv.2 _

lemma sliced : Ev (Sliced (t.metric t.point)) :=
  (w.symm.and (w.metric.near.eventually (sliced_eta 4).eventually_symm)).mono
    fun h => h.2 h.1.self_of_nhds

end Input

variable [Sparse]

namespace Test
variable (t : Test)

def D (z : Hy (Field → X)) : Hy (Field → X) :=
  fun v => coframe t.p.k (t.x v) (z v)

variable {z : Hy (Field → X)}

omit [Sparse] in
lemma two : Exact t.spot 1 (fun _ => 2) := Exact.fix _ two_ne_zero

lemma coframe_cost (hz : Paid t.spot 1 z) : Paid t.spot (ch * cg)⁻¹ (t.D z) :=
  have a := (hz.idx 0).div (t.two.mul t.spot.ex_h)
  have b := (t.two.mul t.spot.ex_L).inv.paid.smul ((t.radial_cost hz).smul t.plus_cost)
  have c := t.size_cost.inv.paid.smul (t.tan_cost hz)
  (((a.smul (t.gap.inv.paid.smul t.minus_cost)).add b).add c).up

lemma rate_cost : Paid t.spot (ca / cg) (fun v => t.rate v - grad t.p.blend (t.x v)) := by
  have a : Paid t.spot (ch * cg)⁻¹ (fun v => frame (coframe t.p.k (t.x v)) v.2) :=
    Paid.pi fun i => Paid.mat fun j k =>
      (t.coframe_cost (t.v.via (speed (entry j k)))).idx i
  exact (t.spot.ex_a.paid.smul (t.spot.ex_h.paid.smul a)).up.every
    (.of_forall fun _ => add_sub_cancel_left ..)

omit [Sparse] in
lemma op_cost {c} {d : Hy (Field → X →L[ℝ] X)}
    (h : ∀ i, Paid t.spot c (fun v => d v (Energy.unit i))) :
    Paid t.spot c d :=
  ((Paid.pi h).via toOp).every (.of_forall fun _ => (toOp_unit _).symm)

lemma dual_cost : Paid t.spot ch⁻¹ (fun v => dual (t.x v)) := by
  apply t.op_cost
  intro i
  have z : Paid t.spot 1 (fun _ => Energy.unit i) := Paid.std _
  have a := t.spot.ex_h.inv.paid.smul (z.sub ((z.idx 0).smul t.minus_cost))
  have b := (t.two.paid.mul (z.idx 0)).sub (a.via countAll)
  exact (a.add (b.smul (Paid.std clk))).up

lemma axis_eq : Ev (∀ᶠ v in 𝓝 t.point, axis (t.x v) = axis v.1) :=
  t.near.mono fun h => h.mono fun _ a => by rw [axis, a.1.dir]; rfl

lemma ray_shadow (i) : ∃ a : X, Near (𝓝 a) (ray i (t.x t.point)) := by
  obtain ⟨y, hy, h⟩ := t.shadow
  have a := (h.map_nhds (smooth_axis hy).continuousAt).congr
    (t.axis_eq.mono fun h => h.self_of_nhds.symm)
  exact ⟨_, ((Near.const (2 : ℝ)⁻¹).smul ((Near.const clk).sub a)).add
    (t.spot.ex_h.paid.near_zero.smul (Near.const (perturb i)))⟩

end Test

lemma Values.contraction {p : Spot Field} {g z} (h : Values p g z) :
    Paid p fast (fun v => contracted (g v) (z v)) :=
  have a := h.close.inv.paid
  (a.mv ((a.via gau).ev h.speed)).up

namespace Input
variable {t : Test} {b : Hy (Field → ℝ)} (w : Input t b)
include w

lemma running : Values t.spot t.metric t.rate :=
  ⟨w.metric, (t.rate_cost.add (w.values w.blend).speed).up.every
    (.of_forall fun _ => (sub_add_cancel ..).symm)⟩

lemma inverse_diff : Paid t.spot ca (fun v => t.inv v - (t.p.blend (t.x v))⁻¹) :=
  w.metric.inv_sub w.close_blend t.metric_cost

lemma grain_term (i) : Paid t.spot 1 (fun v => grain (t.metric v) (ray i (t.x v))) := by
  obtain ⟨_, h⟩ := t.ray_shadow i
  exact (w.metric.paid.pair (t.ray_cost i)).post smooth_grain.contDiffAt (w.metric.near.prodMk h)

lemma grain_drift (i) : Paid t.spot fast (fun v =>
    grainCost (t.metric v) (t.rate v) (ray i (t.x v)) (grad (ray i) (t.x v))) := by
  obtain ⟨_, h⟩ := t.ray_shadow i
  have a := (w.metric.paid.pair (t.ray_cost i)).post
    ((smooth_grain.fderiv_right (by decide)).contDiffAt) (w.metric.near.prodMk h)
  have d : Paid t.spot fast (fun v =>
      dGrain (t.metric v) (t.rate v) (ray i (t.x v)) (grad (ray i) (t.x v))) :=
    Paid.pi fun j => (a.ev ((w.running.speed.idx j).pair ((t.ray_pd i).idx j).up)).up
  exact (((w.inv.via gau).ev d).sub ((w.grain_term i).mv w.running.contraction)).up

def impact := ca * ch^2 / (cg * cL)

lemma target : Paid t.spot impact (fun v => t.p.rig.target (t.x v) v.2) :=
  ((t.κ_cost.smul w.stress_cost).add (t.spot.ex_b.paid.smul
    (Paid.sum fun i => ((t.v.via density).idx i).smul (w.grain_term i)))).up

lemma drive_term : Paid t.spot impact (fun v =>
    drive 1 (t.metric v) (t.rate v) - drive 1 (t.p.blend (t.x v)) (grad t.p.blend (t.x v))) :=
  (w.running.rescale (w.values w.blend) t.metric_cost.up t.rate_cost drive
    (cd_drive contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd eta_det) drive_smul).up

lemma rhs : Paid t.spot impact (fun v => t.p.rig.rhs (t.x v) v.2) :=
  have d : Paid t.spot ca (fun v => (t.p.blend (t.x v))⁻¹ - t.inv v) :=
    w.inverse_diff.neg.every (.of_forall fun _ => (neg_sub ..).symm)
  have a := (d.via (trace₂ (F := M4))).ev (w.dd_cost w.blend)
  (a.up.addSame w.drive_term).addSame (w.target.subSame w.stress_cost.up)

lemma wave_rhs (q : Pair) :
    Paid t.spot (ch / (cg * cL)) (fun v => t.p.rig.waveRHS (t.x v) v.2 q) :=
  (((w.rhs.rows.idx q.val.1).idx q.val.2).div (t.spot.ex_a.mul t.spot.ex_h)).up

lemma debt : Paid t.spot (ch^2 * cb / cg)
    (fun v => t.p.rig.debt (t.x v) v.2 (density v.2)) :=
  have df := t.gradient _ w.stress_cost
  have a := w.running.contraction.subSame (w.values w.blend).contraction
  have d := ((w.inverse_diff.via gau).ev df).sub (w.stress_cost.mv a)
  have k := (w.inv.via gau).ev ((t.κ_grad.via dyad).ev w.stress_cost)
  have l := Paid.sum (fun i => ((t.v.via density).idx i).smul (w.grain_drift i))
  (((t.κ_cost.smul d).add k).add (t.spot.ex_b.paid.smul l)).up

lemma repay : Paid t.spot (ch / cg)
    (fun v => t.p.rig.repay (t.x v) v.2 (density v.2)) :=
  (t.spot.ex_b.inv.paid.neg.smul (t.dual_cost.ev (w.inv.mv w.debt))).up

end Input

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase
