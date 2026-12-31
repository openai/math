module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabGenericWavesFocusStationary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Generating phase of the vertex parametrix

Resolve the focusing cone into regular real waves. Auxiliary plane waves
with momentum p launched at varying vertex time s. If y denotes the
launch point, not necessarily on axis, the phase is a regrading of

`s + p·(sp y - sp axis(s))`.

We use all four parameters for simplicity. Their phase derivatives by
contact measure (1) launch-covector normalization against axis velocity
and (2) spatial displacement from the axis, respectively. Thus the
critical point occurs precisely on the cone relation. The critical
equations are nondegenerate in phase space, so they have invertible
parameter-Jacobian on the regular branch of that relation.

All geometry here is ordinary standard and local near a vertex.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter WJ Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Stab.Laser.Ray Stab.Port Bichar

structure Lamp where
  f : Fleet 1
  D : Set (V 4)
  h : ℝ → ℝ

namespace Lamp
open SmoothBranching.Extensions

local notation "X" => V 4

variable (l : Lamp)

structure OK : Prop where
  base : l.f.BaseCore l.D
  good : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ l.h s ∧ deriv l.h s ≠ 0

def axis (s : ℝ) : X := l.f.center 0 s

/-- Phase on lanes. -/
def ψ (x : X) : ℝ := l.h (l.f.phase x)

/-- Parameter of the stationary point. -/
def tag (a : Label) : X := tx a.1 (l.f.sky 0 a).2

/-- Critical section on the lane. -/
def sectionTag (x : X) : X := l.tag (l.f.label x)

@[simp] lemma tag_time (a) : l.tag a 0 = a.1 := rfl
@[simp] lemma tag_space (a) : sp (l.tag a) = (l.f.sky 0 a).2 := sp_tx ..

/-- Coordinates z = ((t,d),w), observation time, displacement of
launch point and phase parameter. -/
def launch (z : X × X) : Phase :=
  (sp (l.axis (z.2 0)) + sp z.1, sp z.2)

def args (z : X × X) : ℝ × Phase × ℝ :=
  (l.axis (z.2 0) 0, l.launch z, z.1 0)

def feed (z : X × X) : X × X :=
  (event l.f.g (l.axis (z.2 0) 0) (l.launch z) (z.1 0), z.2)

def inner (z : X × X) : ℝ :=
  z.2 0 + sp z.2 ⬝ᵥ sp z.1

def initial (z : X × X) : X := cov l.f.g (l.axis (z.2 0) 0) (l.launch z)
def final (z : X × X) : X :=
  cov l.f.g (z.1 0) (ray l.f.g (l.axis (z.2 0) 0) (l.launch z) (z.1 0))

def spoke (a : Label) (t : ℝ) : X × X := (tx t 0, l.tag a)
def origin : X × X := l.spoke 0 (l.axis 0 0)

lemma launch_spoke (a t) : l.launch (l.spoke a t) = (l.f.sky 0 a).phase := by
  simp [launch,spoke]
  rfl

lemma feed_spoke (a t) : l.feed (l.spoke a t) = (l.f.place 0 a t, l.tag a) := by
  rw [feed, launch_spoke]
  rfl

lemma inner_spoke (a t) : inner (l.spoke a t) = a.1 := by simp [inner,spoke]

structure Good (z : X × X) : Prop where
  axis : ContDiffAt ℝ ∞ l.axis (z.2 0)
  h : ContDiffAt ℝ ∞ l.h (inner z)
  nonzero : deriv l.h (inner z) ≠ 0
  through : Through l.f.g l.D (l.axis (z.2 0) 0) (l.launch z) (z.1 0)

structure Prism where
  e : OpenPartialHomeomorph (X × X) (X × X)
  feeds : (e : _ → _) = l.feed
  origin : l.origin ∈ e.source
  good : ∀ z ∈ e.source, l.Good z
  cd_symm : ∀ z ∈ e.target, ContDiffAt ℝ ∞ e.symm z

variable {l}

def Prism.φ (p : l.Prism) (q : X × X) : ℝ := l.h (inner (p.e.symm q))

namespace OK

variable (h : l.OK)
include h

lemma axis_cd {s} (hs : |s| < l.f.maxT) : ContDiffAt ℝ ∞ l.axis s :=
  (h.base.axis 0 s hs).cd_center.comp _ (contDiffAt_const.prodMk contDiffAt_id)

lemma tag_cd {a} (ha : a ∈ l.f.labels) : ContDiffAt ℝ ∞ l.tag a := by
  have lin := (h.base.axis 0 _ (h.base.label_time ha)).cd_spot
    ((h.base.narrow ha).trans (by norm_num))
  exact contDiffAt_fst.tx ((lin.comp _ (contDiffAt_const.prodMk contDiffAt_id)).snd)

private lemma origin_through :
    Through l.f.g l.D (l.args l.origin).1 (l.args l.origin).2.1 (l.args l.origin).2.2 := by
  unfold args origin
  rw [l.launch_spoke]
  have pa := h.base.seam_pass 0 .out h.base.zero_label
  have mem := h.base.diamond _ (l.f.diamond_mono _ h.base.eight
    (h.base.seam_diamond 0 .out h.base.zero_label))
  have level : Through l.f.g l.D _ _ _ :=
    ⟨pa.through.lives, fun _ ht => h.base.initial pa.on mem ht⟩
  exact level.sub left_mem_uIcc

omit h in
private lemma args_cd {z : X × X} (ha : ContDiffAt ℝ ∞ l.axis (z.2 0)) :
    ContDiffAt ℝ ∞ l.args z := by
  have c := ha.comp z ((contDiff_apply ℝ ℝ 0).contDiffAt.comp _ contDiffAt_snd)
  exact (((contDiff_apply ℝ ℝ 0).contDiffAt.comp _ c).prodMk
    (((c.sp.add contDiffAt_fst.sp).prodMk contDiffAt_snd.sp).prodMk
      ((contDiff_apply ℝ ℝ 0).contDiffAt.comp _ contDiffAt_fst)))

omit h in
private lemma inner_cd : ContDiff ℝ ∞ inner :=
  ((contDiff_apply ℝ ℝ 0).comp contDiff_snd).add
    ((contDiff_sp.comp contDiff_snd).dotProduct (contDiff_sp.comp contDiff_fst))

private lemma good_origin : ∀ᶠ z in 𝓝 l.origin, l.Good z := by
  have ht : |l.origin.2 0| < l.f.maxT := by
    change |(0:ℝ)| < _
    simpa using h.base.maxT_pos
  have ca := args_cd (h.axis_cd ht)
  have time : ContinuousAt (fun z : X × X => |z.2 0|) l.origin := by fun_prop
  have ci : Tendsto inner (𝓝 l.origin) (𝓝 0) :=
    (show inner l.origin = 0 from inner_spoke ..) ▸ inner_cd.continuous.continuousAt
  filter_upwards [ca.continuousAt.eventually (h.origin_through.eventually h.base.openD),
    time.eventually (gt_mem_nhds ht),ci.eventually h.good] with z hz ht hg
  exact ⟨h.axis_cd ht, hg.1, hg.2, hz⟩

lemma feed_cd {z} (hz : l.Good z) : ContDiffAt ℝ ∞ l.feed z := by
  have c := hz.through.lives.cd (k := ∞) (by decide) (by decide) (fun t ht =>
    (h.base.smoothD.g (hz.through.mem t ht)).of_le (by decide))
  exact (((args_cd hz.axis).snd.snd.tx
    ((c.comp (f := l.args) z (args_cd hz.axis)).fst)).prodMk contDiffAt_snd)

private lemma feed_inj : Function.Injective (fderiv ℝ l.feed l.origin) := by
  let d := (h.feed_cd h.good_origin.self_of_nhds).differentiableAt (by decide)
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro v hv
  have q : v.2 = 0 := by
    have k := d.hasFDerivAt.snd.unique (hasFDerivAt_snd (𝕜 := ℝ))
    simpa [hv] using (DFunLike.congr_fun k v).symm
  have qt : v.1 0 = 0 := by
    let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0
    have k := (L.hasFDerivAt.comp _ d.hasFDerivAt.fst).unique
      (L.hasFDerivAt.comp (f := Prod.fst) _ hasFDerivAt_fst)
    simpa [hv] using! (DFunLike.congr_fun k v).symm
  let u (r : ℝ) := l.origin + r • v
  have hf : (fun r => l.feed (u r)) = fun r => (l.axis 0,l.tag 0) + r • v := by
    funext r
    have us : (u r).2 = l.tag 0 := by simp [u,q,origin,spoke]
    have ut : (u r).1 0 = l.axis 0 0 := by simp [u,qt,origin,spoke]
    have ud : sp (u r).1 = sp (r • v.1) := by simp [u,origin,spoke,sp_add]
    simp [feed,event,us,ut,ray,launch,ud, ← sp_add]
    refine Prod.ext ?_ (by simp [q])
    simpa [qt] using tx_sp (l.axis 0 + r • v.1)
  have lin (z) : HasDerivAt (fun r : ℝ => z + r • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have du : HasDerivAt (fun r => l.feed (u r)) 0 0 := by
    rw [← hv]
    have hd : HasFDerivAt l.feed (fderiv ℝ l.feed l.origin) (u 0) := by
      simpa [u] using d.hasFDerivAt
    exact hd.comp_hasDerivAt _ (lin _)
  rw [hf] at du
  exact (lin _).unique du

theorem prism : Nonempty l.Prism := by
  let L := (fderiv ℝ l.feed l.origin).toLinearMap
  have hi : Function.Injective L := h.feed_inj
  let A := (LinearEquiv.ofBijective L ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩)
    |>.toContinuousLinearEquiv
  have c := h.feed_cd h.good_origin.self_of_nhds
  have d : HasStrictFDerivAt l.feed (A : _ →L[ℝ] _) l.origin :=
    c.hasStrictFDerivAt (by decide)
  obtain ⟨U,k,o,m⟩ := mem_nhds_iff.mp (h.good_origin.and
    ((c.continuousAt_fderiv (by decide)).eventually_mem
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨A,rfl⟩)))
  let e := (d.toOpenPartialHomeomorph _).restrOpen U o
  refine ⟨⟨e, rfl, ⟨d.mem_toOpenPartialHomeomorph_source,m⟩,
    fun z hz => (k hz.2).1, fun q hq => ?_⟩⟩
  obtain ⟨g,B,hB⟩ := k (e.map_target hq).2
  refine e.contDiffAt_symm (f₀' := B) hq ?_ (h.feed_cd g)
  rw [hB]
  exact ((h.feed_cd g).differentiableAt (by decide)).hasFDerivAt

end OK

def defect (l : Lamp) (z : X × X) : ℝ := l.initial z ⬝ᵥ deriv l.axis (z.2 0)
def fiber (l : Lamp) (z : X × X) : X := tx (1 - l.defect z) (sp z.1)
def factor (l : Lamp) (z : X × X) : ℝ := deriv l.h (inner z)

namespace Prism

variable (p : l.Prism) {z : X × X}

lemma target (hz : z ∈ p.e.source) : l.feed z ∈ p.e.target :=
  p.feeds ▸ p.e.map_source hz

lemma inv (hz : z ∈ p.e.source) : p.e.symm (l.feed z) = z :=
  p.feeds ▸ p.e.left_inv hz

lemma phase_cd {q} (hq : q ∈ p.e.target) : ContDiffAt ℝ ∞ p.φ q :=
  ((p.good _ (p.e.map_target hq)).h.comp _ OK.inner_cd.contDiffAt).comp _ (p.cd_symm _ hq)

private lemma phase_curve {x w : ℝ → X} {r : ℝ} {dx dw}
    (hx : HasDerivAt x dx r) (hw : HasDerivAt w dw r)
    (hm : (x r,w r) ∈ p.e.target) :
    let z := p.e.symm (x r,w r)
    HasDerivAt (fun u => p.φ (x u,w u))
      (l.factor z * (l.final z ⬝ᵥ dx + l.fiber z ⬝ᵥ dw)) r := by
  let b u := p.e.symm (x u,w u)
  have near : ∀ᶠ u in 𝓝 r, l.feed (b u) = (x u,w u) :=
    ((hx.prodMk hw).continuousAt.eventually_mem (p.e.open_target.mem_nhds hm)).mono
      fun _ hu => p.feeds ▸ p.e.right_inv hu
  have w' : HasDerivAt (fun u => (b u).2) dw r :=
    hw.congr_of_eventuallyEq (near.mono fun _ hu => congrArg Prod.snd hu)
  obtain ⟨db,b'⟩ : ∃ db, HasDerivAt (fun u => (b u).1) db r := ⟨_,
    ((p.cd_symm _ hm).differentiableAt (by decide)).fst.hasFDerivAt.comp_hasDerivAt _
      (f := fun u => (x u,w u)) (hx.prodMk hw)⟩
  have g : l.Good (b r) := p.good _ (p.e.map_target hm)
  let a (u) := l.axis ((b u).2 0)
  let d := dw 0 • deriv l.axis ((b r).2 0)
  have s' := hasDerivAt_pi.mp w' 0
  have a' : HasDerivAt a d r :=
    (g.axis.differentiableAt (by decide)).hasDerivAt.scomp (h := fun u => (b u).2 0) r s'
  have e' : HasDerivAt (l.launch ∘ b) (sp d + sp db,sp dw) r :=
    (a'.sp.add b'.sp).prodMk w'.sp
  have k := g.through.lives.contact_curve
    (s := fun u => a u 0) (e := l.launch ∘ b) (t := fun u => (b u).1 0)
    (hasDerivAt_pi.mp a' 0) e' (hasDerivAt_pi.mp b' 0)
    (hx.congr_of_eventuallyEq (near.mono fun _ hu => congrArg Prod.fst hu))
  change l.final (b r) ⬝ᵥ dx = l.initial (b r) ⬝ᵥ tx (d 0) (sp d + sp db) at k
  rw [show tx (d 0) (sp d + sp db) = d + tx 0 (sp db) by
      simpa using (tx_add (d 0) 0 (sp d) (sp db)),
    dotProduct_add, dot_tx] at k
  have ki : sp (l.initial (b r)) = sp (b r).2 := sp_wav ..
  rw [ki] at k
  have di : HasDerivAt (inner ∘ b) (l.final (b r) ⬝ᵥ dx + l.fiber (b r) ⬝ᵥ dw) r := by
    rw [k,dotProduct_comm (l.fiber _),fiber,dot_tx]
    convert! (s'.add (w'.sp.dotProduct b'.sp)) using 1
    unfold defect d
    rw [dotProduct_smul,smul_eq_mul]
    ring
  exact (g.h.differentiableAt (by decide)).hasDerivAt.comp
    (h := inner ∘ b) _ di

private lemma pd_test {f : X → ℝ} {x g : X} {k : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (h : ∀ (u : ℝ → X) d, HasDerivAt u d 0 → u 0 = x →
      HasDerivAt (f ∘ u) (k * (g ⬝ᵥ d)) 0) (i) :
    pd i f x = (k • g) i := by
  let d : X := Pi.single i 1
  let u (r : ℝ) := x+r•d
  have du : HasDerivAt u d 0 := by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x
  have e : u 0 = x := by simp [u]
  have df : HasFDerivAt f (fderiv ℝ f x) (u 0) := e.symm ▸ hf.hasFDerivAt
  simpa [d,pd] using (df.comp_hasDerivAt _ du).unique (h u d du e)

lemma grad_x (hz : z ∈ p.e.source) :
    grad (fun x => p.φ (x,z.2)) (l.feed z).1 =
      l.factor z • l.final z := by
  refine funext (pd_test (((p.phase_cd (p.target hz)).differentiableAt (by decide)).comp
    (f := fun x => (x,z.2)) (l.feed z).1
    (differentiableAt_id.prodMk (differentiableAt_const z.2))) ?_)
  intro u d du e
  have q : (u 0,z.2) = l.feed z := by rw [e]; rfl
  have r := p.phase_curve du (hasDerivAt_const _ z.2) (q.symm ▸ p.target hz)
  simpa [q,p.inv hz] using! r

lemma grad_w (hz : z ∈ p.e.source) :
    SP.wgrad p.φ (l.feed z) = l.factor z • l.fiber z := by
  show grad (fun w => p.φ ((l.feed z).1,w)) z.2 = _
  refine funext (pd_test (((p.phase_cd (p.target hz)).differentiableAt (by decide)).comp
    (f := fun w => ((l.feed z).1,w)) z.2
    ((differentiableAt_const _).prodMk differentiableAt_id)) ?_)
  intro u d du e
  have q : ((l.feed z).1,u 0) = l.feed z := by rw [e]; rfl
  have r := p.phase_curve (hasDerivAt_const _ (l.feed z).1) du (q.symm ▸ p.target hz)
  simpa [q,p.inv hz] using! r

end Prism

/-! ## Regular stationary relation -/

namespace OK

variable (h : l.OK)
include h

lemma calibrated {a} (ha : a ∈ l.f.labels) (t) :
    l.defect (l.spoke a t) = 1 := by
  have ax := h.base.axis 0 _ (h.base.label_time ha)
  let k := wav (l.f.g (l.axis a.1)) (l.f.sky 0 a).2
  have ik : l.initial (l.spoke a t) = k := by
    rw [initial,l.launch_spoke]
    change wav (l.f.g (tx (l.axis a.1 0) (sp (l.axis a.1)))) _ = _
    rw [tx_sp]; rfl
  rw [defect,ik]
  have m : (Stab.Port.Node.frame l.f.g (l.f.node 0) a.1)ᵀ *ᵥ k = tx 1 (-skyDir a.2) :=
    ax.frame_wav (rad_skyDir ((h.base.narrow ha).le.trans (by norm_num)))
  change k ⬝ᵥ deriv (l.f.center 0) a.1 = _
  rw [Fleet.center,ax.center_velocity.deriv]
  have f := ax.frame_tx 1 0
  simp [tx_zero_zero] at f
  rw [← f, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,m,dot_tx]
  simp

variable (p : l.Prism) {a : Label} {t : ℝ}

lemma critical_spoke (ha : a ∈ l.f.labels) (hm : l.spoke a t ∈ p.e.source) :
    p.φ (l.feed (l.spoke a t)) = l.h a.1 ∧
      SP.wgrad p.φ (l.feed (l.spoke a t)) = 0 := by
  rw [Prism.φ,p.inv hm,inner_spoke,p.grad_w hm,fiber,h.calibrated ha]
  simp [spoke,tx_zero_zero]

lemma full_rank (ha : a ∈ l.f.labels) (hm : l.spoke a t ∈ p.e.source) :
    Function.Surjective (fderiv ℝ (SP.wgrad p.φ) (l.feed (l.spoke a t))) := by
  let z := l.spoke a t
  let f := SP.wgrad p.φ
  let L := fderiv ℝ f (l.feed z)
  have g := p.good _ hm
  have k : l.factor z ≠ 0 := g.nonzero
  have df : HasFDerivAt f L (l.feed z) :=
    ((SP.wgrad_cd (m := ∞) (p.phase_cd (p.target hm))
      (by decide)).differentiableAt (by decide)).hasFDerivAt
  have test (u : ℝ → X × X) (du : DifferentiableAt ℝ u 0) (e : u 0 = z) :
      ∃ v, HasDerivAt (fun r => l.fiber (u r)) (L v) 0 := by
    have dc := h.feed_cd (show l.Good (u 0) from e.symm ▸ g)
    have d := ((dc.differentiableAt (by decide)).comp _ du).hasDerivAt
    have df' : HasFDerivAt f L ((l.feed ∘ u) 0) := by simpa [e] using df
    have dd := df'.comp_hasDerivAt _ d
    have m : ContDiffAt ℝ ∞ l.factor (u 0) := by
      rw [e]
      exact (g.h.derivWithin (by decide)).comp _ inner_cd.contDiffAt
    have di := (((m.differentiableAt (by decide)).comp _ du).hasDerivAt.inv
      (by simpa [e] using k)).smul dd
    have zero : (f ∘ l.feed ∘ u) 0 = 0 := by
      rw [Function.comp_apply,Function.comp_apply,e]
      exact (h.critical_spoke p ha hm).2
    rw [zero, smul_zero,add_zero, ← map_smul] at di
    refine ⟨_, di.congr_of_eventuallyEq ?_⟩
    filter_upwards [du.continuousAt.eventually_mem (p.e.open_source.mem_nhds (e.symm ▸ hm))]
      with r hr
    change l.fiber (u r) = (l.factor (u r))⁻¹ • SP.wgrad p.φ (l.feed (u r))
    rw [p.grad_w hr,factor, inv_smul_smul₀ (p.good _ hr).nonzero]
  obtain ⟨e0,he⟩ : ∃ v, L v = tx 1 0 := by
    let u (r : ℝ) := (z.1,tx (z.2 0) ((1-r) • sp z.2))
    obtain ⟨v,d⟩ := test u ((differentiableAt_const _).prodMk ((differentiableAt_const _).tx
      (by fun_prop)))
      (by simp [u,tx_sp])
    have ref := (hasDerivAt_id' (0:ℝ)).tx (hasDerivAt_const _ (0 : V 3))
    refine ⟨v,(d.congr_of_eventuallyEq ?_).unique ref⟩
    filter_upwards [gt_mem_nhds (show (0:ℝ)<1 by norm_num)] with r hr
    have m : l.initial (u r) = (1-r) • l.initial z := by
      unfold initial cov launch
      simp [u,wav_smul _ _ (sub_nonneg.mpr hr.le)]
    have k0 : l.initial z ⬝ᵥ deriv l.axis (z.2 0) = 1 := h.calibrated ha t
    rw [fiber,defect,m,smul_dotProduct,show (u r).2 0 = z.2 0 from rfl,k0]
    simp [u,z,spoke]
  intro y
  let u (r : ℝ) := (tx t (r • sp y),z.2)
  obtain ⟨v,d⟩ := test u (((differentiableAt_const _).tx (by fun_prop)).prodMk
    (differentiableAt_const _)) (by simp [u,z,spoke])
  have b : sp (L v) = sp y := by
    have c := d.sp
    simp only [u,fiber,sp_tx] at c
    exact c.unique (by simpa using (hasDerivAt_id' (0:ℝ)).smul_const (sp y))
  refine ⟨v + (y 0 - L v 0) • e0, ?_⟩
  change L _ = _
  rw [map_add,map_smul,he,←tx_smul,mul_one,smul_zero]
  conv => lhs; lhs; rw [←tx_sp (L v)]
  rw [← tx_add,add_zero,b,add_sub_cancel,tx_sp]

end OK

def Prism.normal (p : l.Prism) (q : X × X) : ℝ := p.φ q - l.ψ q.1

lemma Prism.wgrad_normal (p : l.Prism) :
    SP.wgrad p.normal = SP.wgrad p.φ :=
  funext fun q => funext fun i =>
    DFunLike.congr_fun (fderiv_sub_const (𝕜 := ℝ) (x := q.2)
      (f := fun w => p.φ (q.1,w)) (l.ψ q.1)) (SP.axes i)

/-- Point with regular lane phase seen by the prism. -/
structure Spot (p : l.Prism) (s : Half) (x : X) : Prop where
  lane : l.f.On 0 s (l.f.label x) x
  spoke : l.spoke (l.f.label x) (x 0) ∈ p.e.source

namespace Spot

variable {p : l.Prism} {s : Half} {x : V 4} (hs : Spot p s x)
include hs

lemma feed :
    l.feed (l.spoke (l.f.label x) (x 0)) = (x,l.sectionTag x) := by
  rw [feed_spoke,hs.lane.eq]
  rfl

lemma target : (x,l.sectionTag x) ∈ p.e.target :=
  hs.feed ▸ p.target hs.spoke

lemma mem : x ∈ l.D :=
  show (x,l.sectionTag x).1 ∈ _ from hs.feed ▸
    (show (l.feed _).1 ∈ _ from (p.good _ hs.spoke).through.finish)

variable (h : l.OK)
include h

lemma tag_cd : ContDiffAt ℝ ∞ l.sectionTag x :=
  (h.tag_cd hs.lane.small).comp _ (h.base.smoothD.label hs.lane.lanes hs.mem)

lemma phase_cd : ContDiffAt ℝ ∞ l.ψ x := by
  have c := (p.good _ hs.spoke).h
  rw [inner_spoke] at c
  exact c.comp (f := l.f.phase) _ (h.base.smoothD.phase hs.lane.lanes hs.mem)

lemma near : ∀ᶠ y in 𝓝 x, Spot p s y := by
  have c : ContinuousAt (fun y => l.spoke (l.f.label y) (y 0)) x :=
    ((continuous_apply _).continuousAt.tx continuousAt_const).prodMk
      (hs.tag_cd h).continuousAt
  filter_upwards [h.base.near_on hs.lane,
    c.eventually_mem (p.e.open_source.mem_nhds hs.spoke)] with y a b
  exact ⟨a,b⟩

lemma critical :
    p.normal (x,l.sectionTag x) = 0 ∧ SP.wgrad p.normal (x,l.sectionTag x) = 0 := by
  have k := h.critical_spoke p hs.lane.small hs.spoke
  rw [hs.feed] at k
  rw [Prism.normal,p.wgrad_normal,k.1]
  exact ⟨sub_self _, k.2⟩

lemma nondeg : Function.Surjective
    (fderiv ℝ (fun w => SP.wgrad p.normal (x,w)) (l.sectionTag x)) := by
  rw [p.wgrad_normal]
  have r := h.full_rank p hs.lane.small hs.spoke
  rw [hs.feed] at r
  let f := SP.wgrad p.φ
  have df : DifferentiableAt ℝ f (x,l.sectionTag x) :=
    (SP.wgrad_cd (m := ∞) (p.phase_cd hs.target) (by decide)).differentiableAt (by decide)
  have zero : (fun x => f (x,l.sectionTag x)) =ᶠ[𝓝 x] (fun _ => 0) := by
    unfold f
    rw [← p.wgrad_normal]
    exact (hs.near h).mono fun _ hy => (hy.critical h).2
  have dg := df.hasFDerivAt.comp (f := fun x => (x,l.sectionTag x)) x
    ((hasFDerivAt_id x).prodMk ((hs.tag_cd h).differentiableAt (by decide)).hasFDerivAt)
  have q := dg.unique ((hasFDerivAt_const 0 x).congr_of_eventuallyEq zero)
  rintro t
  obtain ⟨⟨u,v⟩,rfl⟩ := r t
  refine ⟨v - fderiv ℝ l.sectionTag x u,(prod_right df _).symm.trans ?_⟩
  have k : fderiv ℝ f _ (u,fderiv ℝ l.sectionTag x u) = 0 := DFunLike.congr_fun q u
  rw [show (0,v-_) = (u,v)-(u,fderiv ℝ l.sectionTag x u) by ext <;> simp, map_sub,k,sub_zero]

lemma station :
    ∃ S ∈ 𝓝 (l.sectionTag x), ∀ᶠ y in 𝓝 x, SP.Station p.normal l.sectionTag y S := by
  have c {y : X} (hy : Spot p s y) (w) (hw : (y,w) ∈ p.e.target) :
      ContDiffAt ℝ ∞ p.normal (y,w) :=
    (p.phase_cd hw).sub ((hy.phase_cd h).comp (f := Prod.fst) (g := l.ψ) (y,w) contDiffAt_fst)
  obtain ⟨C,U,hU,est⟩ := SP.Station.slice_bound (SP.wgrad_cd (c hs _ hs.target)
    (by decide)) (hs.nondeg h)
  obtain ⟨V,hV,W,hW,sub⟩ := mem_nhds_prod_iff.mp
    (inter_mem hU (p.e.open_target.mem_nhds hs.target))
  obtain ⟨S,k,hsS,sW⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hW)
  refine ⟨S, mem_interior_iff_mem_nhds.mp hsS, ?_⟩
  filter_upwards [hs.near h,hV,(hs.tag_cd h).continuousAt.eventually_mem
    (isOpen_interior.mem_nhds hsS)] with y hy hv hk
  have r (w) (hw : w ∈ S) : (y,w) ∈ U ∩ p.e.target :=
    sub ⟨hv,interior_subset (sW hw)⟩
  refine ⟨k,mem_interior_iff_mem_nhds.mp hk, fun w hw => c hy w (r w hw).2,
    hy.tag_cd h,(hy.near h).mono (fun _ ht => ht.critical h),hy.nondeg h,
    fun w hw e => ?_⟩
  have a := est y _ _ (r w hw).1 (r _ (interior_subset hk)).1
  rw [e,(hy.critical h).2,sub_self,norm_zero,mul_zero] at a
  exact sub_eq_zero.mp (norm_le_zero_iff.mp a)

end Spot

lemma OK.grad_lane (h : l.OK) {x} (hx : x ∈ l.D) (hm : x ∈ l.f.lanes)
    (hh : ContDiffAt ℝ ∞ l.h (l.f.phase x)) :
    grad l.ψ x = deriv l.h (l.f.phase x) • l.f.k x := by
  have c := ((hh.differentiableAt (by decide)).hasDerivAt.hasFDerivAt.comp _
    ((h.base.smoothD.phase hm hx).differentiableAt (by decide)).hasFDerivAt)
  funext i
  change pd i (l.h ∘ l.f.phase) x = _ * pd i l.f.phase x
  rw [pd,c.fderiv,mul_comm]
  rfl

lemma OK.grad_spoke (h : l.OK) (p : l.Prism) {a s t}
    (ha : l.f.Pass 0 s a t) (hm : l.spoke a t ∈ p.e.source) :
    grad (fun x => p.φ (x,l.tag a)) (l.f.place 0 a t) =
      grad l.ψ (l.f.place 0 a t) := by
  have d := p.grad_x hm
  rw [l.feed_spoke,factor,l.inner_spoke,final,l.launch_spoke] at d
  change grad _ (l.f.place 0 a t) =
    deriv l.h a.1 • (l.f.fly 0 a t).cov l.f.g at d
  have e : l.f.phase (l.f.place 0 a t) = a.1 :=
    congrArg Prod.fst (h.base.on_label ha.on)
  have c := (p.good _ hm).h
  rw [l.inner_spoke,←e] at c
  have hx : (l.feed (l.spoke a t)).1 ∈ l.D := (p.good _ hm).through.finish
  rw [l.feed_spoke] at hx
  rw [h.grad_lane hx ha.on.lanes c,e,h.base.k_fly ha.on,Fleet.place_time]
  exact d

/-! ## Fixing widths

In a short time interval about the vertex:

* separated incoming and outgoing overlaps, each introduced at a regular
  point of the center lane;
* stationary data on sufficiently narrow regular lanes in these overlaps;
* narrower still, a stable prism trajectory tube about the center,
  projecting to the lanes in each overlap;
* finally enough room to seed from a sufficiently thin incoming lane and a
  fixed small phase cutoff, and continue after the focus on the outgoing
  lane.
-/

open Metric

abbrev Token := V 3 × V 4

def start (t : ℝ) (b : Token) : X × X := (tx t b.1,b.2)

def key (z : X × X) : Token := (sp z.1,z.2)

variable (l)

def focus : Token := (0,l.tag 0)

def path (t : ℝ) (b : Token) := l.feed (start t b)

structure Plan where
  p : l.Prism
  cut : Half → ℝ
  δ : ℝ
  aperture : ℝ
  seed : ℝ
  room : Set Token
  core : Set Token
  χ : X → ℝ
  S : Half → Set X

def slab (I : Set ℝ) : Set X := {x | x ∈ l.D ∧ x 0 ∈ I}

def Lit (side : Half) (x : X) : Prop := l.f.On 0 side (l.f.label x) x
def Mark (side : Half) (a : ℝ) (x : X) : Prop :=
  ∃ b, l.f.On 0 side b x ∧ l.f.size b ≤ a

variable {l}

namespace Plan

variable (P : l.Plan)

def s := P.cut .back
def t := P.cut .out

def window (side : Half) : Set ℝ := ball (P.cut side) P.δ

def short : Set ℝ := Ioo (P.s-P.δ) (P.t+P.δ)

def address (q : X × X) := key (P.p.e.symm q)

def Bead (q : X × X) : Prop := q ∈ P.p.e.target ∧ P.address q ∈ P.core

structure Valid (ε : ℝ) : Prop where
  ok : l.OK
  s_mem : P.s ∈ Ioo (l.axis 0 0 - ε) (l.axis 0 0)
  t_mem : P.t ∈ Ioo (l.axis 0 0) (l.axis 0 0 + ε)
  δ_pos : 0 < P.δ
  seed_pos : 0 < P.seed
  seed_le : P.seed ≤ P.aperture
  width : 2 * P.aperture < min ε 16
  clock {a} (ha : l.f.size a < 2 * P.aperture) :
    l.f.clock 0 a.1 ∈ Ioo (P.s+P.δ) (P.t-P.δ)
  regular {a} (ha : l.f.size a < 2 * P.aperture) :
    ContDiffAt ℝ ∞ l.h a.1 ∧ deriv l.h a.1 ≠ 0
  port {a} (ha : l.f.size a < 2 * P.aperture) {s τ} (ht : τ ∈ P.window s) :
    l.f.Pass 0 s a τ ∧ l.f.place 0 a τ ∈ l.D ∧ dist (l.f.place 0 a τ) (l.axis 0) ≤ ε ∧
    SP.Station P.p.normal l.sectionTag (l.f.place 0 a τ) (P.S s)
  safe {τ} (ht : τ ∈ P.short) {b} (hb : b ∈ P.room) :
    start τ b ∈ P.p.e.source ∧ dist (l.path τ b).1 (l.axis 0) ≤ ε ∧ ∀ s, b.2 ∈ P.S s
  projects {s τ} : τ ∈ P.window s → ∀ b ∈ P.room, l.Mark s P.aperture (l.path τ b).1
  room_open : IsOpen P.room
  core_compact : IsCompact P.core
  core_sub : P.core ⊆ P.room
  focus : l.focus ∈ P.core
  χ_cd : ContDiff ℝ ∞ P.χ
  χ_support : ∀ w, P.χ w ≠ 0 → w ∈ P.S .back
  launch {a} (ha : l.f.size a ≤ P.seed) :
    P.χ (l.tag a) = 1 ∧
      ∀ τ ∈ P.window .back, ∀ w, P.χ w ≠ 0 → P.Bead (l.f.place 0 a τ, w)

end Plan

private lemma start_cd : ContDiff ℝ ∞ (Function.uncurry start) :=
  (contDiff_fst.tx contDiff_snd.fst).prodMk contDiff_snd.snd

private lemma key_cd : ContDiff ℝ ∞ key :=
  (contDiff_sp.comp contDiff_fst).prodMk contDiff_snd

@[simp] lemma key_start (t b) : key (start t b) = b := by simp [start,key]

lemma focus_path (l : Lamp) (t) :
    l.path t l.focus = (l.f.place 0 0 t,l.tag 0) := l.feed_spoke 0 t

lemma size_zero (l : Lamp) : l.f.size 0 = 0 := by simp [Fleet.size]

namespace OK

variable (h : l.OK)
include h

lemma path_cd (p : l.Prism) {t b} (hz : start t b ∈ p.e.source) :
    ContDiffAt ℝ ∞ (Function.uncurry l.path) (t,b) :=
  (h.feed_cd (p.good _ hz)).comp (f := Function.uncurry start) (t,b)
    start_cd.contDiffAt

private lemma thin {U : Set Label} (hU : U ∈ 𝓝 (0 : Label)) {ε : ℝ} (he : 0 < ε) :
    ∃ a, a ∈ Ioo 0 ε ∧ ∀ b, l.f.size b ≤ 2*a → b ∈ U := by
  have c := l.f.compact_labels h.base.width_pos ε
  have pos (b) (hb : b ∉ interior U) : 0 < l.f.size b := by
    have z : b ≠ 0 := fun e => hb (e.symm ▸ mem_interior_iff_mem_nhds.mpr hU)
    apply div_pos _ (pow_pos h.base.width_pos _)
    by_cases e : b.1 = 0
    · have k := mt rad_eq_zero.mp (fun a => z (Prod.ext e a))
      positivity
    · positivity
  obtain ⟨d,hd,m⟩ := (c.diff isOpen_interior).exists_forall_le'
    (l.f.cd_size (m := ∞)).continuous.continuousOn (fun b hb => pos b hb.2)
  obtain ⟨a,ha,hb⟩ := exists_between (lt_min he hd)
  refine ⟨a/2, ⟨by positivity,by linarith [(lt_min_iff.mp hb).1]⟩, fun b h => ?_⟩
  have k : l.f.size b < min ε d := by linarith
  obtain ⟨he,hd⟩ := lt_min_iff.mp k
  apply interior_subset
  exact by_contra fun n => hd.not_ge (m b ⟨he.le,n⟩)

lemma field {x} (hx : x ∈ l.D) : x ∈ l.f.field :=
  h.base.subset (subset_closure hx)

variable (p : l.Prism) {ε : ℝ}

private lemma spot_side (τ) (hz : start τ l.focus ∈ p.e.source)
    {s : Half} (hs : 0 < s.sign * (τ - l.axis 0 0)) :
    Spot p s (l.f.place 0 0 τ) ∧ l.f.Pass 0 s 0 τ := by
  have tg := (p.good (l.spoke 0 τ) hz).through
  rw [l.launch_spoke] at tg
  have k : l.f.Pass 0 s 0 τ := ⟨h.base.zero_label,
    tg.mono (fun _ => h.field),hs⟩
  refine ⟨?_,k⟩
  constructor <;> rw [h.base.on_label k.on]
  · exact k.on
  · exact hz

private lemma window_data {τ s} (hspot : Spot p s (l.f.place 0 0 τ))
    (hpass : l.f.Pass 0 s 0 τ)
    (hd : dist (l.f.place 0 0 τ) (l.axis 0) < ε) :
    ∃ S ∈ 𝓝 (l.tag 0), ∀ᶠ z : Label × ℝ in 𝓝 (0,τ),
      l.f.Pass 0 s z.1 z.2 ∧ l.f.place 0 z.1 z.2 ∈ l.D ∧
      dist (l.f.place 0 z.1 z.2) (l.axis 0) ≤ ε ∧
      SP.Station p.normal l.sectionTag (l.f.place 0 z.1 z.2) S := by
  obtain ⟨S,hS,hst⟩ := hspot.station h
  rw [sectionTag,h.base.on_label hpass.on] at hS
  have c := (h.base.smoothD.place hpass hspot.mem).continuousAt
  have k : ∀ᶠ z : Label × ℝ in 𝓝 (0,τ), l.f.Pass 0 s z.1 z.2 :=
    (h.base.pass_open _ _).mem_nhds hpass
  exact ⟨S,hS,k.and <| (c.eventually_mem (h.base.openD.mem_nhds hspot.mem)).and <|
    ((c.dist continuousAt_const).eventually (ge_mem_nhds hd)).and (c.eventually hst)⟩

private lemma seed_data {τ s} (hz : start τ l.focus ∈ p.e.source)
    (ha : l.f.Pass 0 s 0 τ) (hd : l.f.place 0 0 τ ∈ l.D)
    {core : Set Token} (hc : core ∈ 𝓝 l.focus) {S : Set X} (hS : S ∈ 𝓝 (l.tag 0)) :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ (∀ w, χ w ≠ 0 → w ∈ S) ∧
      ∀ᶠ z : Label × ℝ in 𝓝 (0,τ), χ (l.tag z.1) = 1 ∧
        ∀ w, χ w ≠ 0 →
          (l.f.place 0 z.1 z.2,w) ∈ p.e.target ∧
          key (p.e.symm (l.f.place 0 z.1 z.2,w)) ∈ core := by
  have kv : ∀ᶠ q in 𝓝 (l.f.place 0 0 τ,l.tag 0),
      q ∈ p.e.target ∧ key (p.e.symm q) ∈ core := by
    rw [← l.focus_path]
    unfold path
    have c := key_cd.continuous.continuousAt.comp (p.cd_symm _ (p.target hz)).continuousAt
    exact Eventually.and (p.e.open_target.mem_nhds (p.target hz))
      (c.eventually_mem (by simpa [p.inv hz] using hc))
  obtain ⟨U,hu,W,hw,r⟩ := mem_nhds_prod_iff.mp kv
  obtain ⟨r₂,h₂,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hw hS)
  obtain ⟨r₁,h₁,h₁₂⟩ := exists_between h₂
  let χ : ContDiffBump (l.tag 0) := ⟨r₁,r₂,h₁,h₁₂⟩
  have hχ : Function.support χ ⊆ W ∩ S := χ.support_eq.symm ▸ sub
  refine ⟨χ,χ.contDiff, fun _ e => (hχ e).2, ?_⟩
  have n : ContinuousAt (fun z : Label × ℝ => l.tag z.1) (0,τ) :=
    (h.tag_cd ha.small).continuousAt.comp (f := Prod.fst) (x := (0,τ)) continuousAt_fst
  filter_upwards [(h.base.smoothD.place ha hd).continuousAt.eventually_mem hu,
    n.eventually χ.eventuallyEq_one] with z hz eq
  exact ⟨eq, fun w hw => r ⟨hz,(hχ hw).1⟩⟩

lemma mark_near {s x} (hx : x ∈ l.D) {b} (ho : l.f.On 0 s b x)
    {a} (ha : l.f.size b < a) :
    ∀ᶠ y in 𝓝 x, l.Lit s y ∧ l.f.size (l.f.label y) < a := by
  have c := (l.f.cd_size (m := ∞)).continuous.continuousAt.comp
    (h.base.smoothD.label ho.lanes hx).continuousAt
  exact (h.base.near_on ho).and (c.eventually (gt_mem_nhds (by
    simpa [h.base.on_label ho] using ha)))

private lemma projects_near {τ s} (hz : start τ l.focus ∈ p.e.source)
    (ha : l.f.Pass 0 s 0 τ) (hd : l.f.place 0 0 τ ∈ l.D)
    {w : ℝ} (hw : 0 < w) {S : Half → Set X} (hS : ∀ s, S s ∈ 𝓝 (l.tag 0)) :
    ∀ᶠ z : Token × ℝ in 𝓝 (l.focus,τ),
      l.Mark s w (l.path z.2 z.1).1 ∧ ∀ i, z.1.2 ∈ S i := by
  have c : Tendsto (fun z => (l.path z.2 z.1).1) (𝓝 (l.focus,τ)) (𝓝 (l.f.place 0 0 τ)) := by
    have k := (h.path_cd p hz).continuousAt.fst.comp (f := Prod.swap)
      (x := (l.focus,τ)) (by fun_prop)
    simpa [Function.uncurry,l.focus_path] using! k.tendsto
  refine Eventually.and ((c.eventually (h.mark_near hd ha.on (by simpa [l.size_zero] using hw))).mono
    fun _ m => ⟨_,m.1,m.2.le⟩) ?_
  exact eventually_all.mpr fun i => continuousAt_fst.snd.eventually_mem (hS i)

omit h in
private lemma uniform {α : Type} [TopologicalSpace α] (σ : Half → ℝ)
    {x : α} {P : Half → α × ℝ → Prop} (g : ∀ s, ∀ᶠ z in 𝓝 (x,σ s), P s z) :
    ∃ U ∈ 𝓝 x, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ s, ∀ b ∈ U, ∀ τ ∈ ball (σ s) δ, P s (b,τ) := by
  choose U hU T hT sub using fun s => mem_nhds_prod_iff.mp (g s)
  refine ⟨⋂ s, U s,iInter_mem.mpr hU, eventually_all.mpr fun s => ?_⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hT s)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hr)] with δ hd b hb τ ht
  exact sub s ⟨mem_iInter.mp hb s, hs (ball_subset_ball hd ht)⟩

omit h in
private lemma at_window {α : Type} [TopologicalSpace α] {x : α} {τ : ℝ} {P : α × ℝ → Prop}
    (g : ∀ᶠ z in 𝓝 (x,τ), P z) :
    ∃ U ∈ 𝓝 x, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ b ∈ U, ∀ t ∈ ball τ δ, P (b,t) := by
  obtain ⟨U,hU,q⟩ := uniform (P := fun _ => P) (fun _ => τ) (fun _ => g)
  exact ⟨U,hU,q.mono fun _ m => m .back⟩

private lemma times (he : 0 < ε) :
    ∃ a ∈ Ioo (l.axis 0 0 - ε) (l.axis 0 0),
      ∃ b ∈ Ioo (l.axis 0 0) (l.axis 0 0 + ε),
      ∃ U ∈ 𝓝 l.focus, ∃ d : ℝ, 0 < d ∧
        ∀ τ ∈ Ioo (a-d) (b+d), ∀ c ∈ U, start τ c ∈ p.e.source ∧
          dist (l.path τ c).1 (l.axis 0) < ε := by
  let t := l.axis 0 0
  have ho : start t l.focus ∈ p.e.source := p.origin
  have e : (l.path t l.focus).1 = l.axis 0 :=
    congrArg Prod.fst (l.focus_path t) |>.trans (l.f.place_vertex 0 0)
  have k := (h.path_cd p ho).continuousAt.fst.eventually_mem
    (Metric.ball_mem_nhds _ he)
  have q := start_cd.continuous.continuousAt (x := (t,l.focus)) |>.eventually_mem
    (p.e.open_source.mem_nhds ho)
  obtain ⟨T,hT,U,hU,s⟩ := mem_nhds_prod_iff.mp (inter_mem q k)
  obtain ⟨r,hr,m⟩ := Metric.mem_nhds_iff.mp hT
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min he (half_pos hr))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hd'
  refine ⟨t-d,⟨sub_lt_sub_left h₁ _, sub_lt_self _ hd⟩,t+d,
    ⟨lt_add_of_pos_right _ hd,add_lt_add_right h₁ _⟩,U,hU,d,hd,fun τ ht c hc => ?_⟩
  rw [←e]
  exact @s (τ,c) ⟨m (by rw [Real.ball_eq_Ioo]; constructor <;> linarith only [ht.1,ht.2,h₂]),hc⟩

private lemma aperture {U : Set Label} (hU : U ∈ 𝓝 0)
    {a b : ℝ} (ha : a < l.axis 0 0) (hb : l.axis 0 0 < b) (he : 0 < ε) :
    ∃ w, 0 < w ∧ 2*w < min ε 16 ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ z, l.f.size z < 2*w →
        l.f.clock 0 z.1 ∈ Ioo (a+δ) (b-δ) ∧ z ∈ U ∧
        ContDiffAt ℝ ∞ l.h z.1 ∧ deriv l.h z.1 ≠ 0 := by
  obtain ⟨a',ha',ha⟩ := exists_between ha
  obtain ⟨b',hb,hb'⟩ := exists_between hb
  have ct : ContinuousAt (fun z : Label => l.f.clock 0 z.1) 0 :=
    (h.base.clock_cd 0 _ (h.base.label_time h.base.zero_label)).continuousAt.comp continuousAt_fst
  obtain ⟨w,⟨hw,hwe⟩,q⟩ := h.thin (inter_mem (ct.eventually_mem (Ioo_mem_nhds ha hb))
    (inter_mem hU (continuousAt_fst.eventually h.good)))
    (half_pos (lt_min he (show (0:ℝ)<16 by norm_num)))
  refine ⟨w,hw,by linarith only [hwe],?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (sub_pos.mpr ha')),
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (sub_pos.mpr hb'))]
    with δ hd₁ hd₂ z hz
  obtain ⟨k,k'⟩ := q z hz.le
  exact ⟨⟨(le_sub_iff_add_le'.mp hd₁).trans_lt k.1,
    k.2.trans_le (le_sub_comm.mp hd₂)⟩,k'⟩

theorem plan (he : 0 < ε) : ∃ P : l.Plan, P.Valid ε := by
  obtain ⟨p⟩ := h.prism
  obtain ⟨a,ha,b,hb,R,hR,d,hd,r⟩ := h.times p he
  have ab := ha.2.trans hb.1
  let τ : Half → ℝ | .back => a | .out => b
  have step (s) := r (τ s)
    (by cases s <;> dsimp [τ] <;> constructor <;> linarith only [ab,hd])
    l.focus (mem_of_mem_nhds hR)
  have spot (s) := h.spot_side p _ (step s).1 (s := s) (by
    cases s
    · simpa [τ,Half.sign] using hb.1
    · simpa [τ,Half.sign] using ha.2)
  choose S hS port using fun s => h.window_data p (spot s).1 (spot s).2
    (ε := ε) (by simpa only [l.focus_path] using (step s).2)
  obtain ⟨U,hU, hu⟩ := uniform τ port
  obtain ⟨w,hw,hwe,wide⟩ := h.aperture hU ha.2 hb.1 he
  obtain ⟨V,hV,hv⟩ := uniform τ (fun s => h.projects_near p (step s).1 (spot s).2
    (spot s).1.mem hw hS)
  obtain ⟨J,sub,o,j⟩ := _root_.mem_nhds_iff.mp (inter_mem hV hR)
  obtain ⟨C,k,fc,cs⟩ := exists_compact_subset o j
  obtain ⟨χ,cd,supp,seed⟩ := h.seed_data p (step .back).1 (spot .back).2
    (spot .back).1.mem (mem_interior_iff_mem_nhds.mp fc) (hS .back)
  obtain ⟨W,hW,seed⟩ := at_window seed
  obtain ⟨z,⟨hz,hz'⟩,zw⟩ := h.thin hW hw
  have bnd : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ ≤ d :=
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hd))
  obtain ⟨δ,hu,hv,wide,seed,hδ,hδd⟩ :=
    (hu.and (hv.and (wide.and (seed.and bnd)))).exists
  refine ⟨⟨p,τ,δ,w,z,J,C,χ,S⟩,
    h,ha,hb,hδ,hz,hz'.le,hwe,
    fun hx => (wide _ hx).1,fun hx => (wide _ hx).2.2,
    fun hx s t ht => hu s _ (wide _ hx).2.1 t ht,
    ?_,fun ht _ hc => (hv _ _ (sub hc).1 _ ht).1,
    o,k,cs,interior_subset fc,cd,supp,?_⟩
  · intro t ht v vh
    change t ∈ Ioo (a-δ) (b+δ) at ht
    have rr := r t ⟨(sub_le_sub_left hδd _).trans_lt ht.1,
      ht.2.trans_le (add_le_add_right hδd _)⟩ _ (sub vh).2
    exact ⟨rr.1,rr.2.le,(hv .back _ (sub vh).1 _ (mem_ball_self hδ)).2⟩
  · intro u huz
    change _ ≤ z at huz
    have rs := seed u (zw u (by linarith only [huz,hz]))
    exact ⟨(rs _ (mem_ball_self hδ)).1,fun t ht => (rs t ht).2⟩

end OK

/-! ### Neighborhood and tracking lemmas -/

lemma OK.slab_open (h : l.OK) {I} (hi : IsOpen I) : IsOpen (l.slab I) :=
  h.base.openD.inter (hi.preimage (continuous_apply _))

lemma OK.mark_iff (h : l.OK) {s b x} :
    l.Mark s b x ↔ l.Lit s x ∧ l.f.size (l.f.label x) ≤ b := by
  constructor
  · rintro ⟨u,hu,hb⟩
    unfold Lit
    rw [h.base.on_label hu]; exact ⟨hu,hb⟩
  · rintro ⟨ho,hb⟩
    exact ⟨_,ho,hb⟩

@[simp] lemma path_time (l : Lamp) (τ b) : (l.path τ b).1 0 = τ := rfl

namespace Plan

variable (P : l.Plan)

/-- Short prism tube live domain. -/
def tube : Set (X × X) :=
  {q | q.1 0 ∈ P.short ∧ q ∈ P.p.e.target ∧ P.address q ∈ P.room}

/-- Lane live domain on a short or long interval. -/
def lane (s : Half) (I : Set ℝ) : Set X :=
  {x | x ∈ l.slab I ∧ l.Lit s x ∧ l.f.size (l.f.label x) < 2 * P.aperture}

def long : Set ℝ := Ioi (P.t-P.δ)

inductive Zone : Half → Set ℝ → Prop
  | endcap (s) : Zone s (P.window s)
  | late : Zone .out P.long

lemma Zone.open {P : l.Plan} {s I} (hi : P.Zone s I) : IsOpen I := by
  cases hi
  · exact isOpen_ball
  · exact isOpen_Ioi

variable {P} {s : Half} {I : Set ℝ}

lemma Zone.segment (hi : P.Zone s I) {t u} (ht : t ∈ I) (hu : u ∈ I) : uIcc t u ⊆ I := by
  refine Set.OrdConnected.uIcc_subset ?_ ht hu
  cases hi
  · rw [window,Real.ball_eq_Ioo]; exact ordConnected_Ioo
  · exact ordConnected_Ioi

lemma Zone.sub (hi : P.Zone s I) : P.window s ⊆ I := by
  cases hi
  · exact subset_rfl
  · rw [window,Real.ball_eq_Ioo]; exact fun _ ht => ht.1

namespace Valid
open Ultra.Extensions

variable {ε : ℝ} (v : P.Valid ε)
include v

lemma pos : 0 < P.aperture := v.seed_pos.trans_le v.seed_le

lemma twice : P.aperture < 2*P.aperture := by linarith only [v.pos]
lemma zero : l.f.size 0 < 2*P.aperture := by rw [l.size_zero]; exact v.pos.trans v.twice

lemma gap : P.s + P.δ < P.t - P.δ :=
  (v.clock v.zero).1.trans (v.clock v.zero).2

lemma order : P.s < P.t := v.s_mem.2.trans v.t_mem.1

lemma window_short : P.window s ⊆ P.short := by
  rw [window,Real.ball_eq_Ioo]
  cases s
  · exact Ioo_subset_Ioo_left (sub_le_sub_right v.order.le _)
  · exact Ioo_subset_Ioo_right (add_le_add_left v.order.le _)

lemma cut (s) : P.cut s ∈ P.window s := mem_ball_self v.δ_pos

lemma center_station (s) :
    SP.Station P.p.normal l.sectionTag (l.f.place 0 0 (P.cut s)) (P.S s) :=
  (v.port v.zero (v.cut s)).2.2.2

lemma lane_open (hi : P.Zone s I) : IsOpen (P.lane s I) :=
  isOpen_iff_mem_nhds.mpr fun _ hx =>
    inter_mem ((v.ok.slab_open hi.open).mem_nhds hx.1)
      (v.ok.mark_near hx.1.1 hx.2.1 hx.2.2)

lemma lane_of_mark {x} (hx : x ∈ l.slab I) (hm : l.Mark s P.aperture x) :
    x ∈ P.lane s I :=
  let h := v.ok.mark_iff.mp hm
  ⟨hx,h.1,h.2.trans_lt v.twice⟩

private lemma axis_gap (hi : P.Zone s I) {a} (ha : l.f.size a < 2*P.aperture) :
    l.f.clock 0 a.1 ∉ I := by
  have k := v.clock ha
  cases hi
  · rw [window,Real.ball_eq_Ioo]
    cases s
    · exact fun m => k.2.asymm m.1
    · exact fun m => k.1.asymm m.2
  · exact k.2.asymm

lemma off (hi : P.Zone s I) {x} (hx : x ∈ l.slab I) {b} (hb : b ≤ P.aperture)
    (h : ¬ l.Mark s b x) : ∀ᶠ y in 𝓝 x, ¬ l.Mark s b y := by
  have m := hb.trans_lt v.twice
  filter_upwards [v.ok.base.off_tag (i := 0) (s := s) (v.ok.field hx.1)
    (m.trans (v.width.trans_le (min_le_right _ _)))
    (fun _ ha ho => h ⟨_,ho,ha⟩)
    (fun a ha e => v.axis_gap hi (ha.trans_lt m) (show l.f.center 0 a.1 0 ∈ I by rw [←e]; exact hx.2))]
    with y hm
  rintro ⟨a,ho,ha⟩
  exact (hm a ho).not_ge ha

lemma in_window {a} (ha : l.f.size a < 2*P.aperture) {τ} (ht : τ ∈ P.window s)
    (hi : P.Zone s I) : l.f.place 0 a τ ∈ P.lane s I := by
  have p := v.port ha ht
  refine ⟨⟨p.2.1,hi.sub ht⟩, ?_⟩
  unfold Lit
  rw [v.ok.base.on_label p.1.on]
  exact ⟨p.1.on,ha⟩

lemma follow (hi : P.Zone s I) {x} (hx : x ∈ P.lane s I)
    {τ} (ht : τ ∈ uIcc (P.cut s) (x 0)) :
    l.f.Pass 0 s (l.f.label x) τ ∧ l.f.place 0 (l.f.label x) τ ∈ P.lane s I := by
  have a : l.f.On .. := hx.2.1
  have c := v.cut s
  have p := v.port hx.2.2 c
  have k := v.ok.base.segment p.1 a.toPass ht
  refine ⟨k,⟨v.ok.base.through p.1.on a ht p.2.1 hx.1.1,
    hi.segment (hi.sub c) hx.1.2 ht⟩,?_⟩
  unfold Lit
  rw [v.ok.base.on_label k.on]
  exact ⟨k.on,hx.2.2⟩

lemma tube_open : IsOpen P.tube :=
  isOpen_iff_mem_nhds.mpr fun x hx =>
    inter_mem ((((continuous_apply 0).comp continuous_fst).continuousAt
      (x := x)).eventually_mem (isOpen_Ioo.mem_nhds hx.1))
      (inter_mem (P.p.e.open_target.mem_nhds hx.2.1)
        ((key_cd.continuous.continuousAt.comp (P.p.cd_symm _ hx.2.1).continuousAt).eventually_mem
          (v.room_open.mem_nhds hx.2.2)))

lemma tube_of_bead {q : X × X} (ht : q.1 0 ∈ P.short) (hb : P.Bead q) : q ∈ P.tube :=
  ⟨ht,hb.1,v.core_sub hb.2⟩

lemma address {τ b} (ht : τ ∈ P.short) (hb : b ∈ P.room) :
    P.address (l.path τ b) = b := by
  rw [Plan.address,path,P.p.inv (v.safe ht hb).1,key_start]

lemma in_tube {τ b} (ht : τ ∈ P.short) (hb : b ∈ P.room) :
    l.path τ b ∈ P.tube :=
  ⟨ht, P.p.target (v.safe ht hb).1, by rw [v.address ht hb]; exact hb⟩

lemma path_bead {τ b} (ht : τ ∈ P.short) (hb : b ∈ P.core) :
    P.Bead (l.path τ b) :=
  ⟨(v.in_tube ht (v.core_sub hb)).2.1,by rw [v.address ht (v.core_sub hb)]; exact hb⟩

variable {q : V 4 × V 4}

omit v in
lemma waypoint (hq : q ∈ P.tube) : l.path (q.1 0) (P.address q) = q := by
  let z := P.p.e.symm q
  have e : l.feed z = q := P.p.feeds ▸ P.p.e.right_inv hq.2.1
  have k : q.1 0 = z.1 0 := (congrArg (fun u => u.1 0) e).symm
  unfold path
  rw [k,show start (z.1 0) (P.address q) = z from Prod.ext (tx_sp _) rfl,e]

lemma off_bead (ht : q.1 0 ∈ P.short) (hb : ¬P.Bead q) :
    ∀ᶠ z in 𝓝 q, ¬P.Bead z := by
  rw [eventually_iff_near]
  intro z hz
  rw [ev_not]
  intro h
  obtain ⟨b,bm,bn⟩ := v.core_compact.exists_near (x := P.address z) (h.mono And.right)
  have k : Near (𝓝 (q.1 0)) (z.1 0) := hz.fst.map_nhds (continuous_apply _).continuousAt
  have c := v.ok.path_cd P.p (v.safe ht (v.core_sub bm)).1
  have e : q = l.path (q.1 0) b := by
    refine hz.eq_of_eq ((k.prodMk bn).map_nhds c.continuousAt) ?_
    filter_upwards [k.mem (isOpen_Ioo.mem_nhds ht),h] with _ kt be
    exact (waypoint (v.tube_of_bead kt be)).symm
  apply hb
  rw [e]
  exact v.path_bead ht bm

lemma tube_data (hq : q ∈ P.tube) :
    q.1 ∈ l.D ∧ dist q.1 (l.axis 0) ≤ ε ∧ ∀ s, q.2 ∈ P.S s := by
  rw [←waypoint hq]
  have k := v.safe hq.1 hq.2.2
  exact ⟨(P.p.good _ k.1).through.finish,k.2⟩

lemma tube_mark (hq : q ∈ P.tube) (ht : q.1 0 ∈ P.window s) :
    l.Mark s P.aperture q.1 := by
  rw [←waypoint hq]
  exact v.projects ht _ hq.2.2

end Valid
end Plan
end Lamp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus
