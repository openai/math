module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.LiftTwin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.LiftGauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Developing effective caps

Last step. Match the effective caps with the cylinder. Show readiness,
including quiet-bottom state and weld.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Filter _root_.Set DeckStat Bichar Cartan Render.Gas
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise FastInstances
  FastInstances.Elementwise

sb_fix_matrix

/-! ## Matching in adiabatic panels -/

lemma carry {G H A B L : Mat 4 4} {q a τ : ℝ} {b d : V 3 → ℝ} {f : ℝ → ℝ}
    (τsq : τ * τ = 1)
    (v : View G A q a (-1)) (w : View H B q a (-τ)) (e : L * A = B)
    (p : ArcRoot A q (-1) b f) (s : ArcRoot B q (-τ) d f) (zero : b 0 = d 0) :
    Transfer H L τ G 1 ∧ b = d ∘ cross G L τ := by
  refine ⟨⟨w.sliced,v.sliced,one_pos,?_,τsq,?_⟩,?_⟩
  · apply (pull_eq_iff v.det).mp
    rw [one_smul,← pull_mul,e,v.eqn,w.eqn]
  · have w' : View H (τ • B) q a (-1) :=
      ⟨⟨w.pos,by rw [pull_smul,sq,τsq,one_smul,w.eqn]⟩,w.sliced,v.sign,
       by simpa using w.orient⟩
    intro z
    rw [← Matrix.smul_mulVec]
    exact v.causal_transfer w' (by rw [smul_mul_assoc,e]) z
  · rw [← e, ← mul_neg_one τ] at s
    exact p.ext_fun v (s.pre v) (by simp [zero,cross])

namespace CanvasCap

structure Pass (s : CanvasCap) (k : ℕ) (zone : Set (V 4)) (g : Met) (b : Glow)
    (i : Side) (χ : V 4 → V 4) (x : V 4) : Prop where
  mem : χ x ∈ interior zone
  cd : ContDiffAt ℝ k χ x
  transfer : Transfer (g (χ x)) (jacmat χ x) i.sign (s.g x) 1
  gas (p) : s.gas x p = b (χ x) (cross (s.g x) (jacmat χ x) i.sign p)

def sparks (s : CanvasCap) (x : V 4) (f : ℝ → ℝ) :=
  (∃ z, 0 < z ∧ f z ≠ 0) → ∃ p, 0 < s.gas x p

variable {s : CanvasCap} {k n N : ℕ} {zone : Set (V 4)} {g : Met} {b : Glow}
  {i : Side} {x : V 4}

lemma sparks_of {A : Mat 4 4} {q σ : ℝ} {f}
    (h : ArcRoot A q σ (s.root x) f) : s.sparks x f := by
  rintro ⟨z,p,e⟩
  refine ⟨momentum A q σ (ax z),?_⟩
  rw [gas_sq,h.value,rad_ax p.le]
  exact sq_pos_of_ne_zero (div_ne_zero (div_ne_zero e (pow_ne_zero _ p.ne')) (by positivity))

/-- Disk chart into cylinder coordinates. The axis formula is chosen
to give a common Cartesian-affine germ. -/
def affine (i : Side) (c : ℝ) (x : V 4) :=
  tx (i.sign * (1 + c * x 0)) (sp x)

def into (i : Side) (W : Lens) (Q : Panel) (c : ℝ) (x : V 4) :=
  if sp x = 0 then affine i c x else Q.point (W.coords (uv x)) (angle x)

section

variable {W : Lens} {P : Panel} (Q : Panel) (c : ℝ) {t : ℝ × ℝ}

lemma into_chart (h : W.Chart false n P t) (u) :
    into i W Q c (P.atFrame t u) = Q.atFrame t u := by
  have e : W.coords (uv (P.atFrame t u)) = t := h.at_loc u
  rw [into,ite_eq_right (h.ne u),e,h.at_angle]; rfl

lemma cd_into (h : W.Chart false n P t) (u) (j : Q.RegularAt n t u) :
    ContDiffAt ℝ n (into i W Q c) (P.atFrame t u) ∧
    jacmat (into i W Q c) (P.atFrame t u) * P.frame t u = Q.frame t u := by
  have d := Lens.cd_loc (h.ne u) (h.good u)
  have cd : ContDiffAt ℝ n (into i W Q c) (P.atFrame t u) := by
    have j' : ContDiffAt ℝ n (Function.uncurry Q.point)
        (W.loc false (P.atFrame t u),angle (P.atFrame t u)) := by
      rw [Lens.loc,h.at_loc,h.at_angle]
      exact j.smooth
    apply (j'.comp (P.atFrame t u) (d.prodMk (cd_angle (h.ne u)))).congr_of_eventuallyEq
    filter_upwards [off_axis (h.ne u)] with y hy
    rw [into,ite_eq_right hy]; rfl
  refine ⟨cd,?_⟩
  rw [← Panel.post_frame (h.diff u) (cd.differentiableAt h.nn)]
  exact Panel.frame_congr (h.eventually.mono fun _ h' => into_chart Q c h')

end

lemma pass_off {p : Pair} {Q : Panel} (c : ℝ) {W : Lens}
    (n0 : n ≠ 0) (le : n ≤ N)
    (hw : W.p = p.field i)
    (hx : sp x ≠ 0) (h : s.Holds k x) (unit : s.Ω x = 1)
    (e : W.Presents n s.F (uv x)) {t : ℝ × ℝ} (et : W.coords (uv x) = t)
    (sh : p.Shows N zone g b i Q t) :
    s.Pass n zone g b i (into i W Q c) x ∧ s.sparks x ((p.field i).f t) := by
  obtain ⟨P,u,chart,here⟩ := Lens.chart (b := false) hx n0 e.2
  change W.loc false x = t at et
  rw [et] at chart here
  subst x
  have w := sh.view u
  rw [← hw] at w
  obtain ⟨cd,frame⟩ := cd_into (i := i) Q c chart u
    ((sh.regular u).of_le (by exact_mod_cast le))
  have v : View (s.g (P.atFrame t u)) (P.frame t u) (W.p.q t) ((W.p.R t ^ 2)⁻¹) (-1) := by
    refine chart.view u ⟨hx,?_,w.pos,?_⟩
    · obtain ⟨_,f⟩ := h.polar hx
      change 0 < W.dn.h (uv _)
      rw [DN.h,← e.1.eq_of_nhds]
      exact f.pos
    have v := h.value hx (by simp [unit])
    simp only [physical,unit,inv_one,one_pow,one_smul] at v
    rw [v,DN.metric,DN.ρ,DN.h,e.1.eq_of_nhds]
    have t' : (W.dn (uv (P.atFrame t u))).ρ = W.p.R t := congrArg W.p.R et
    rw [t']; rfl
  have a := chart.arc u e.1.eq_of_nhds v (by simp)
  obtain ⟨f,gas,z,r⟩ := sh.arc u
  rw [← hw] at r
  obtain ⟨tr,root⟩ := carry i.sign_sq v w frame a r (by rw [root_zero,z])
  rw [← hw]
  refine ⟨⟨?_,cd,?_,?_⟩,sparks_of a⟩
  · rw [into_chart Q c chart]; exact sh.mem u
  · rw [into_chart Q c chart]; exact tr
  · intro l
    rw [gas_sq,into_chart Q c chart,gas,root]; rfl

lemma pass_axis {χ : V 4 → V 4} {c : ℝ} (cp : 0 < c)
    (hx : sp x = 0) (h : s.Holds k x) (mem : χ x ∈ interior zone)
    (cg : ContinuousAt g (χ x)) (sl : Sliced (g (χ x))) (dark : b (χ x) = 0)
    (e : χ =ᶠ[𝓝 x] affine i c)
    (a : ∀ᶠ y in 𝓝 x, sp y ≠ 0 → s.Pass n zone g b i χ y) :
    s.Pass n zone g b i χ x := by
  let w := resize (i.sign*c) 1
  have t : χ =ᶠ[𝓝 x] fun y => tx i.sign 0 + w y := by
    filter_upwards [e] with y eq
    rw [eq,affine,← tx_sp (w y),← tx_add]
    simp only [w,Resize.time,Resize.space,one_smul,zero_add]
    congr 1
    ring
  have cd {r} : ContDiffAt ℝ r χ x :=
    (contDiffAt_const.add w.contDiff.contDiffAt).congr_of_eventuallyEq t
  have jac : jacmat χ x = jacmat w x := by
    simp [jacmat,pd,t.fderiv_eq]
  have l : ContinuousAt (Coord.pullback χ g) x :=
    (cg.comp (cd (r := 1)).continuousAt).pull
      ((cd.jacmat (r := 0) le_rfl).continuousAt)
  have r : ContinuousAt s.g x := h.cap.cd_g.continuousAt
  have eq : s.g x = Coord.pullback χ g x :=
    (realize dense_offAxis r (.of_forall fun _ _ => rfl)).symm.trans
      (realize dense_offAxis l (a.mono fun _ j hy => by
        simpa [Coord.pullback] using (j hy).transfer.eqn.symm))
  refine ⟨mem,cd,?_,fun _ => by simp [dark,gas_sq,root,hx]⟩
  rw [eq,Coord.pullback,jac]
  exact (Resize.slice ..).transfer sl
    (Resize.det (mul_ne_zero (by cases i <;> simp [Side.sign]) cp.ne') one_ne_zero _) i.sign_sq
    (by rw [Resize.jac_time,← mul_assoc,i.sign_sq,one_mul]; exact cp)

structure Joined (s : CanvasCap) (n : ℕ) (zone : Set (V 4)) (g : Met) (b : Glow)
    (p : Pair) (i : Side) (χ : V 4 → V 4) (y : V 3) : Prop where
  slice : χ ∘ tx 0 =ᶠ[𝓝 y] i.chart p.pat ∘ tx 0
  pass : ∀ᶠ x in 𝓝 (tx 0 y), s.Pass n zone g b i χ x
  sparks : 0 < rad y → s.sparks (tx 0 y) ((p.field i).f ((p.cut i).coords (rad y)))

variable {p : Pair} {Q : Side → Panel} {c : Side → ℝ}

lemma uv_tx (y : V 3) : uv (tx 0 y) = (-rad y,rad y) := by simp [uv]

lemma join_off {y : V 3} (ry : rad y ∈ Icc (p.left i) (5 * p.D)) (yp : 0 < rad y)
    (n0 : n ≠ 0) (le : n ≤ N) (d : p.Display N zone g b Q c)
    {W : Lens} (hw : W.p = p.field i)
    (h : s.Good k (tx 0 y)) (u : ∀ᶠ x in 𝓝 (tx 0 y), s.Ω x = 1)
    (e : W.Presents n s.F (-rad y,rad y))
    (eq : ∀ᶠ t in 𝓝 (rad y), W.coords (-t,t) = (p.cut i).coords t) :
    s.Joined n zone g b p i (into i W (Q i) (c i)) y := by
  rw [← uv_tx] at e
  have ey : W.coords (uv (tx 0 y)) = (p.cut i).coords (rad y) := by
    rw [uv_tx]; exact eq.self_of_nhds
  have ne := rad_pos_iff.mp yp
  have ny : sp (tx 0 y) ≠ 0 := by simpa
  have sh := d.shows i ry yp
  constructor
  · filter_upwards [continuous_rad.continuousAt.eventually ((d.slice i ry yp).and eq),
      eventually_ne_nhds ne] with z ⟨l,t⟩ nz
    have n' : sp (tx 0 z) ≠ 0 := by simpa
    simp only [Function.comp_apply,into,ite_eq_right n',uv_tx,t,l _ (radius_angle n')]
    simp [angle,rad_smul_dir]
  · have t : Tendsto (W.loc false) (𝓝 (tx 0 y)) (𝓝 ((p.cut i).coords (rad y))) := by
      rw [← ey]
      exact (Lens.cd_loc ny e.2.self_of_nhds).continuousAt
    filter_upwards [off_axis ny,h,u,t.eventually sh,
      continuous_uv.continuousAt.eventually e.eventually] with _ nx hx ux j ex
    exact (pass_off _ n0 le hw nx hx ux ex rfl j).1
  · exact fun _ => (pass_off (c i) n0 le hw ny h.self_of_nhds u.self_of_nhds e ey
      sh.self_of_nhds).2

open Attach.Door.Pattern in
lemma affine_slice (large : 2 < p.B) (c : ℝ) :
    affine i c ∘ tx 0 =ᶠ[𝓝 0] i.chart p.pat ∘ tx 0 := by
  have hp : p.pat.Good := by constructor <;> norm_num [Pair.pat]; assumption
  filter_upwards [continuous_rad.continuousAt.eventually
    (ge_mem_nhds (show rad 0 < p.pat.B by rw [rad_zero]; exact zero_lt_two.trans large))]
    with y hy
  cases i
  · simp [Side.chart,Side.sign,affine,minus_bottom,hp.minus_inner hy]
    simp [Pair.pat]
  · simp [Side.chart,Side.sign,affine,plus_bottom,hp.plus_inner hy]
    simp [Attach.Door.Pattern.Q,Pair.pat]

lemma join_center (a : p.left i = 0) (large : 2 < p.B)
    (n0 : n ≠ 0) (le : n ≤ N) (d : p.Display N zone g b Q c)
    {W : Lens} (hw : W.p = p.field i)
    (h : s.Good k (tx 0 0)) (u : ∀ᶠ x in 𝓝 (tx 0 0), s.Ω x = 1)
    (e : ∀ᶠ z in 𝓝 (0,0), z.1 < z.2 → W.Presents n s.F z ∧
      W.coords z = ((p.cut i).s z.2,(p.cut i).coreY z.1 z.2)) :
    s.Joined n zone g b p i (into i W (Q i) (c i)) 0 := by
  let χ := into i W (Q i) (c i)
  have t : Tendsto uv (𝓝 (tx 0 0)) (𝓝 (0,0)) := by
    simpa only [uv_tx,rad_zero,neg_zero] using continuous_uv.tendsto (tx 0 0)
  have pair : ∀ᶠ x in 𝓝 (tx 0 0), χ x = affine i (c i) x ∧
      (sp x ≠ 0 → s.Pass n zone g b i χ x) := by
    filter_upwards [t.eventually (e.and (d.center i a)), h,u] with x ⟨j,k⟩ hx ux
    by_cases nx : sp x = 0
    · simp [χ,into,nx]
    obtain ⟨ex,et⟩ := j (times_lt nx)
    obtain ⟨sh,pt⟩ := k (times_lt nx)
    refine ⟨?_,fun _ => (pass_off _ n0 le hw nx hx ux ex et sh).1⟩
    dsimp only [χ,into]
    rw [ite_eq_right nx, et,pt _ (radius_angle nx),time_mid,time_diff,amp]; rfl
  constructor
  · refine EventuallyEq.trans ?_ (affine_slice large (c i))
    exact (continuousAt_const.tx continuousAt_id).eventually (pair.mono fun _ => And.left)
  · have t' : Tendsto (fun x : V 4 => i.sign * (1 + c i * x 0)) (𝓝 (tx 0 0)) (𝓝 i.sign) := by
      have c' : Continuous (fun x : V 4 => i.sign * (1 + c i * x 0)) := by fun_prop
      simpa using c'.tendsto (tx 0 0)
    filter_upwards [eventually_eventually_nhds.mpr pair,h,t'.eventually (d.axis i a)]
      with x j hx ax
    by_cases nx : sp x = 0
    swap
    · exact j.self_of_nhds.2 nx
    have eq : χ x = tx (i.sign * (1 + c i * x 0)) 0 := by
      rw [j.self_of_nhds.1,affine,nx]
    rw [← eq] at ax
    exact pass_axis (d.pos i) nx hx ax.1 ax.2.1 ax.2.2.1 ax.2.2.2
      (j.mono fun _ => And.left) (j.mono fun _ => And.right)
  · simp

lemma join (n0 : n ≠ 0) (le : n ≤ N) (p0 : p.Starts N zone g b)
    (bot : (p.cut i).Bottom (p.W i).p n (p.left i) p.L s.F)
    {R : ℝ} (hs : s.Sound k (p.left i) p.m R) (big : 5 * p.D ≤ R) :
    ∃ χ, ∀ y, rad y ∈ Icc (p.left i) (5 * p.D) → s.Joined n zone g b p i χ y := by
  obtain ⟨Q,c,d⟩ := p0.display
  obtain ⟨Y,off,center⟩ := bot
  let W := (p.cut i).lens (p.W i).p Y
  have a := (p0.good i).nonneg
  refine ⟨into i W (Q i) (c i), ?_⟩
  intro y hy
  have hr := hy.2.trans big
  have u := hs.bottom hr
  have h := hs.good ((bottom a).mpr ⟨hy.1,by rarith [hs.T,hs.pos,hr]⟩)
  by_cases e : y = 0
  · subst y
    rw [rad_zero] at hy
    have z := le_antisymm hy.1 a
    refine join_center z p0.large n0 le d rfl h u ?_
    filter_upwards [center z] with _ t
    intro lt
    exact ⟨(t lt).2,Prod.ext rfl (t lt).1⟩
  · have yp := rad_pos_iff.mpr e
    obtain ⟨presents,j⟩ := off _ ⟨hy.1,hy.2.trans p0.wide.le⟩ yp
    exact join_off hy yp n0 le d rfl h u presents (j.mono fun _ q => Prod.ext rfl q)

end CanvasCap

/-! ## Developing both caps -/

namespace Pair

/-- Joint development of effective solutions for a pair of caps.
Order `k` for readiness; we keep a little extra regularity on the caps.
Orders `n`, `N` of completion, input data respectively. -/
structure Developed (p : Pair) (k n N : ℕ) (zone : Set (V 4)) (g : Met) (b : Glow)
    (R : ℝ) (s : Side → CanvasCap) (χ : Side → V 4 → V 4) : Prop where
  kn : k + 2 ≤ n
  start : p.Starts N zone g b
  finish : p.Complete n R (fun i => (s i).F)
  sound (i) : (s i).Sound (k+2) (p.left i) p.m R
  join (i y) : rad y ∈ Icc (p.left i) (5 * p.D) →
    (s i).Joined n zone g b p i (χ i) y

variable {p : Pair} {k n N : ℕ} {zone : Set (V 4)} {g : Met} {b : Glow} {R : ℝ}

lemma develop [Static.API] [Quiet.EdgeAPI] [CurvatureAPI] [DisplayAPI]
    {F : Side → DN} (kn : 2*k + 100 ≤ n) (le : n ≤ N)
    (p0 : p.Starts N zone g b) (j : p.Complete n R F) :
    ∃ s χ, p.Developed k n N zone g b R s χ := by
  have d := p0.D_pos
  have hr : 1 < R := by rarith [j.room,p0.mass,d]
  obtain ⟨G,u⟩ := Tuning.gauge hr (by rarith [j.room,d]) p0.mass.le
  have big : 5 * p.D ≤ R := by rarith [j.room,p0.mass,d]
  let s (i) : CanvasCap := ⟨G,F i⟩
  have hs (i) : (s i).Sound (k+2) (p.left i) p.m R := by
    have t : (s i).T = 10 * R := u.T
    apply CanvasCap.sound (n := n) (by omega) (by omega) u (p0.good i).nonneg
    · rarith [t,big,d,p0.left_lt i]
    · rw [t]; exact j.good i
    · rw [t]; exact j.axis i
  choose χ hj using fun i => CanvasCap.join (by omega) le p0 (j.bottom i) (hs i) big
  exact ⟨s,χ,by omega,p0,j,hs,hj⟩

/-- Plan with formal truncation parameter `a`. -/
def plan (p : Pair) (R : ℝ) (s : Side → CanvasCap) (χ : Side → V 4 → V 4) (a : ℝ) : Plan :=
  ⟨p.B,p.m,R,a,fun i => (s i).cap,fun i => (s i).gas,χ⟩

namespace Developed

open CanvasCap

variable {s : Side → CanvasCap} {χ : Side → V 4 → V 4}
  (h : p.Developed k n N zone g b R s χ)
include h

lemma Dp : 0 < p.D := h.start.D_pos
lemma Rp : 0 < R := by rarith [h.finish.room_L,h.start.L_pos]
lemma big : p.D < R/3 := by rarith [h.finish.room_L,h.start.D_lt,h.Dp]
lemma far : 20000 * p.m < R := by rarith [h.finish.room,h.Dp]

variable {y : V 3} {x : V 4}

lemma outer (l : R/3 ≤ rad y) : Static.Outer p.m y :=
  ⟨h.start.mass.le,by rarith [h.start.outer,h.finish.room_L,l,h.Rp]⟩

lemma ne (l : p.D ≤ rad y) : sp (tx 0 y) ≠ 0 := by
  rw [sp_tx]
  exact rad_pos_iff.mp (h.Dp.trans_le l)

variable (i : Side)

lemma nneg : 0 ≤ p.left i := (h.start.good i).nonneg

lemma good (hx : x ∈ body (p.left i) (10*R)) : (s i).Good (k+2) x :=
  (h.sound i).good (by rwa [(h.sound i).T])

lemma bottom_mem (l : p.D ≤ rad y) (u : rad y ≤ 10*R) :
    tx 0 y ∈ body (p.left i) (10*R) :=
  (bottom (h.nneg i)).mpr ⟨(h.start.left_lt i).le.trans l,u⟩

lemma edge [SecondAPI] (hy : rad y ∈ Icc (R/3) (10*R)) :
    ∀ᶠ z in 𝓝 y, (s i).Ω (tx 0 z) = (Quiet.edge p.m R).Ω (tx 0 z) ∧
      ((s i).Ω (tx 0 z) ≠ 0 →
        Coord.sliceData (s i).physical 0 z = Coord.sliceData (Quiet.edge p.m R).physical 0 z) := by
  have l := h.big.le.trans hy.1
  have e := eventually_eventually_nhds.mpr (h.good i (h.bottom_mem i l hy.2))
  filter_upwards [(h.outer hy.1).eventually,h.finish.edge i hy,
    (continuousAt_const.tx continuousAt_id).eventually (e.and (off_axis (h.ne l)))]
    with z o j ⟨g,nz⟩
  have t := (h.sound i).edge o
  exact ⟨t,fun ne => (Coord.sliceData_congr (Good.metric_eq g nz ne)).trans
    (j (by rwa [← t]))⟩

lemma static [SecondAPI] [Quiet.EdgeAPI] (hy : rad y ∈ Icc (R/3) R) :
    Coord.sliceData (s i).physical 0 =ᶠ[𝓝 y] Data.schwarzschild p.m := by
  have sm : rad y < 2*R := by rarith [hy.2,h.Rp]
  filter_upwards [(h.outer hy.1).eventually, h.edge i ⟨hy.1,by rarith [h.Rp,sm]⟩,
    continuous_rad.continuousAt.eventually (gt_mem_nhds sm)] with z o ⟨t,j⟩ sz
  obtain ⟨e,d⟩ := Quiet.EdgeAPI.inner h.far o sz
  exact (j (by rw [t,e.self_of_nhds]; simp)).trans d

lemma dark (hy : rad y ∈ Icc (R/4) (10*R)) :
    ∀ᶠ z in 𝓝 y, (s i).gas (tx 0 z) = 0 := by
  filter_upwards [continuous_rad.continuousAt.eventually (h.finish.dark i hy)] with z e
  rw [← uv_tx] at e
  simp [gas,(s i).root_dark e]

lemma face (hy : rad y ∈ Icc p.D R) : (s i).Face (k+2) n (tx 0 y) := by
  have u : rad y < 10*R := by rarith [hy.2,h.Rp]
  have hx := h.bottom_mem i hy.1 u.le
  have ne := h.ne hy.1
  have g := h.finish.good i (triangle ne hx)
  exact ⟨h.good i hx,ne,(h.sound i).bottom hy.2,g.regular,
    (g.pos (by rw [uv_tx]; exact u)).ne'⟩

lemma common [SecondAPI] (hy : rad y ∈ Icc p.D R) : ∀ᶠ z in 𝓝 y,
    Coord.sliceData (s .future).physical 0 z =
      (Coord.sliceData (s .past).physical 0).flipK z ∧
      ∀ w, (s .future).gas (tx 0 z) w = (s .past).gas (tx 0 z) (-w) := by
  have kn := h.kn
  have t : ContinuousAt (tx 0) y := continuousAt_const.tx continuousAt_id
  filter_upwards [t.eventually ((h.face .future hy).eventually (by omega)),
    t.eventually ((h.face .past hy).eventually (by omega)),
    continuous_rad.continuousAt.eventually
      ((h.finish.seam .future hy).and (h.finish.seam .past hy))]
    with _ a b e
  rw [← uv_tx] at e
  exact CanvasCap.seam (by omega) (by omega) a b e.1 e.2

lemma bright : ∃ y w, rad y ∈ Ioo (3 * p.D) (3.5 * p.D) ∧ 0 < (s .past).gas (tx 0 y) w := by
  obtain ⟨t,z,⟨l,u⟩,zp,e⟩ := h.start.bright
  have pos : 0 < t := by rarith [l,h.Dp]
  let y := t • SO.ang 1
  have ry : rad y = t := by simp [y, rad_smul, SO.rad_ang, abs_of_pos pos]
  have mem : rad y ∈ Icc (p.left .past) (5 * p.D) :=
    ⟨rad_nonneg _, by rw [ry]; exact u.le.trans (mul_le_mul_of_nonneg_right (by norm_num) h.Dp.le)⟩
  obtain ⟨w,r⟩ := (h.join .past y mem).sparks (by rwa [ry]) ⟨z,zp,by rwa [ry]⟩
  exact ⟨y,w,ry ▸ ⟨l,u⟩,r⟩

variable {a : ℝ}
local notation "P" => p.plan R s χ a

/-- Shape assignment for the plan; both whole-cap and truncated-cap
variants. -/
structure Assignment (p : Pair) (a : ℝ) (j : Side → Side) : Prop where
  mem : a ∈ Ioo 0 p.B
  whole (i : Side) : j i = .past → p.left i = 0
  trunc (i : Side) : j i = .future → p.left i = a

variable {j : Side → Side} (f : Assignment p a j)
include f

omit h in
lemma K : (P).K (j i) = body (p.left i) (10*R) := by
  ext z
  cases e : j i
  · simp [f.whole i e,body,Plan.K,uv,plan,add_comm,le_sub_iff_add_le]
  · simp [f.trunc i e,body,Plan.K,Plan.h,uv,plan,f.mem.1,
      add_comm,le_sub_iff_add_le]

lemma link (hy : y ∈ (P).disk (j i)) :
    (s i).Joined n zone g b p i (χ i) y := by
  obtain ⟨z,u⟩ := hy
  rw [K i f,bottom (h.nneg i)] at z
  exact h.join i y ⟨z.1,u⟩

lemma fit [SecondAPI] [Quiet.EdgeAPI] : (P).Fit k zone g b i (j i) where
  effective hx := by
    rw [K i f] at hx
    filter_upwards [h.good i hx] with _ l
    have v : k ≤ k+2 := by omega
    exact ⟨l.cap.of_le (by exact_mod_cast v),l.radiant.of_le v,l.ein⟩
  sign _ := by
    filter_upwards with y
    intro hy
    have e : (P).finish (j i) ≤ (s i).T := by
      rw [(h.sound i).T]
      cases j i
      · exact le_rfl
      · change (10*R-a)/2 ≤ _
        rarith [h.Rp,f.mem.1]
    have eq := CanvasCap.sign (hy.2.trans e)
    rw [(h.sound i).T] at eq
    exact eq
  one _ := (h.sound i).bottom
  static := h.static i
  outer hy := h.edge i ⟨(show R/3 ≤ R by rarith [h.Rp]).trans hy.1,hy.2⟩
  dark := h.dark i
  slice hy := (h.link i f hy).slice
  match_disk hy := (h.link i f hy).pass.mono fun _ l =>
    ⟨l.mem,l.cd.of_le (by exact_mod_cast (Nat.le_add_right ..).trans h.kn),l.transfer,l.gas⟩

theorem kit [SecondAPI] [Quiet.EdgeAPI] : (P).Kit j k zone g b := by
  have e (i) : (P).K (j i) = body (p.left i) (s i).T := by rw [K i f,(h.sound i).T]
  have c (i) : IsCompact (body (p.left i) (s i).T) := by rw [← e]; exact (P).compact_K _
  refine
    { large := h.start.large
      mass := h.start.mass
      room := h.finish.room
      radius := f.mem
      upright := h.start.upright
      works := fun i => h.fit i f
      common := h.common
      bright := h.bright
      root := ⟨(s .past).root,?_⟩
      past := ?_
      future := ?_ }
  · intro y hy
    change rad y ∈ Icc (2*p.D) (R/3) at hy
    have hx := h.bottom_mem .past (y := y) (by rarith [hy.1,h.Dp]) (by rarith [hy.2,h.Rp])
    filter_upwards [h.good .past hx] with _ l
    intro w hw
    exact ⟨(l.cd hw).of_le (by exact_mod_cast Nat.le_add_right k 2),rfl⟩
  · intro i q
    have v : (P).vertex = vertex (s i).T := by rw [(h.sound i).T]; rfl
    rw [v,← q,e]
    exact (h.sound i).past (f.whole i q) (c i)
  · intro i q
    have u : (P).h = horizon (p.left i) := by rw [f.trunc i q]; rfl
    rw [u,← q,e]
    exact (h.sound i).future (by rw [f.trunc i q]; exact f.mem.1) (c i)

end Developed

end Pair

/-! ## Lift contracts -/

theorem liftAPI [Static.API] [Quiet.EdgeAPI] [CurvatureAPI] [DisplayAPI] [SecondAPI] :
    LiftAPI where
  lift {_ _ _ p _ _ _ _ _} k l hp hf pos := by
    obtain ⟨s,χ,h⟩ := Pair.develop k l hp hf
    have f : Pair.Developed.Assignment p p.a id :=
      ⟨⟨pos,hp.radius.2⟩,by rintro i (e : i = _); subst i; rfl,
       by rintro i (e : i = _); subst i; rfl⟩
    have j := h.kit f
    exact ⟨p.plan _ s χ p.a,
      { j with
        works := fun i => { j.works i with }
        past := j.past _ rfl
        future := j.future _ rfl },
      rfl,rfl⟩

theorem twinLiftAPI [Static.API] [Quiet.EdgeAPI] [CurvatureAPI] [DisplayAPI] [SecondAPI] :
    TwinLiftAPI where
  lift {_ _ _ p _ _ _ _ _} k l hp hf z := by
    obtain ⟨s,χ,h⟩ := Pair.develop k l hp hf
    have f : Pair.Developed.Assignment p 1 (fun _ => .past) :=
      ⟨⟨one_pos,one_lt_two.trans hp.large⟩,
       by intro i _; cases i; exact rfl; exact z,by simp⟩
    have j := h.kit f
    exact ⟨_,⟨j.toCanvas,fun i => j.past i rfl⟩,rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Caps.liftAPI SmoothBranching.Sphere.Caps.twinLiftAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps
