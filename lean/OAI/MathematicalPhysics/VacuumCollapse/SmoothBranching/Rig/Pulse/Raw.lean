module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.SymbolFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology

/-!
# The unscaled operators and their covariance

Here `rawEin` is the Einstein operator before multiplying by radius squared;
likewise for its variations and for the gauge terms `rawC`, `rawZ`. Hence all
the operators are geometrically natural. They are also invariant under the
rescaling part of the change, `g → a²g` (we are in spacetime dimension four).

`Switch` and `Pull` keep track of such changes of chart and metric scale,
locally at a point of interest, while `Pins` matches poles up to a scalar.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open EAlg WJ Render _root_.Matrix _root_.Filter Cyl
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4
local notation "M" => Mat 4 4
local notation "D" => Mat 10 10

def rawEin (g : Fabric) : Fabric :=
  fun x => ein 0 (j2 g x)

def rawLin (g h : Fabric) : Fabric :=
  fun x => fderiv ℝ (ein 0) (j2 g x) (j2 h x)

def rawQuad (g h : Fabric) : Fabric :=
  fun x => quadJet (j2 g x) (j2 h x)

def binder (g : Fabric) (Y : VField) (h : Fabric) : Fabric :=
  fun x => B (g x) (Y x) *ᵥ h x

def rawC (g : Fabric) (Y : VField) (h : Fabric) : VField :=
  fun x => A (g x) (Y x) *ᵥ dvg (j1 g x) (j1 (binder g Y h) x)

def rawZ (g : Fabric) (Y v : VField) : Fabric :=
  fun x => B (g x) (Y x) *ᵥ killing (j1 g x) (j1 v x)

def rawFix (g : Fabric) (Y : VField) (h : Fabric) : Fabric :=
  rawZ g Y (rawC g Y h)

structure Switch (a : ℝ) (φ : VField) (x : X) : Prop where
  ne : a ≠ 0
  cd : ContDiffAt ℝ 3 φ x
  det : (jacmat φ x).det ≠ 0

def hauled (a : ℝ) (φ : VField) (g : Fabric) : Fabric :=
  fun z => a^2 • (action (jacmat φ z) *ᵥ g (φ z))

def Pull (a : ℝ) (φ : VField) (x : X) (g' g : Fabric) : Prop :=
  g' =ᶠ[𝓝 x] hauled a φ g

def Pins (φ : VField) (x : X) (Y' Y : VField) : Prop :=
  ∀ᶠ z in 𝓝 x, ∃ c : ℝ, c ≠ 0 ∧ jacmat φ z *ᵥ Y' z = c • Y (φ z)

structure ReadyRaw (g : Fabric) (Y : VField) (x : X) : Prop where
  cd : ContDiffAt ℝ 2 g x
  cdY : ContDiffAt ℝ 2 Y x
  lor : Lorentz (mat (g x))
  time : bil (mat (g x)) (Y x) (Y x) < 0

variable {g g' h h' : Fabric} {φ Y Y' : VField} {x : X} {a : ℝ}

lemma Switch.jcd (hs : Switch a φ x) : ContDiffAt ℝ 2 (jacmat φ) x :=
  hs.cd.jacmat le_rfl

lemma Switch.nhds (hs : Switch a φ x) : ∀ᶠ z in 𝓝 x, Switch a φ z := by
  filter_upwards [hs.cd.eventually (by decide),
    hs.jcd.continuousAt.matrix_det.eventually_ne hs.det] with y h d using ⟨hs.ne,h,d⟩

lemma Pull.nhds (hg : Pull a φ x g' g) : ∀ᶠ z in 𝓝 x, Pull a φ z g' g :=
  eventually_eventually_nhds.mpr hg

lemma Pull.eq (hg : Pull a φ x g' g) :
    g' x = a^2 • (action (jacmat φ x) *ᵥ g (φ x)) :=
  EventuallyEq.eq_of_nhds hg

lemma Pins.nhds (hy : Pins φ x Y' Y) : ∀ᶠ z in 𝓝 x, Pins φ z Y' Y :=
  eventually_eventually_nhds.mpr hy

lemma Pull.add (hg : Pull a φ x g' g) (hh : Pull a φ x h' h) :
    Pull a φ x (g' + h') (g + h) := by
  filter_upwards [hg,hh] with y hg hh
  simp only [Pi.add_apply,hg,hh,hauled,mulVec_add,smul_add]

lemma Pull.smul (hg : Pull a φ x g' g) (c : ℝ) :
    Pull a φ x (c • g') (c • g) := by
  filter_upwards [hg] with y hg
  rw [Pi.smul_apply,hg,hauled,hauled,Pi.smul_apply,mulVec_smul,smul_comm]

lemma action_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : E → M} {y : E} {n : ℕ∞ω} (hs : ContDiffAt ℝ n S y) :
    ContDiffAt ℝ n (fun z => action (S z)) y :=
  smooth_action hs

lemma Pull.cd (hg : Pull a φ x g' g) (hs : Switch a φ x) (hc : ContDiffAt ℝ 2 g (φ x)) :
    ContDiffAt ℝ 2 g' x :=
  ((contDiffAt_const (c := a^2)).smul ((action_cd hs.jcd).matrix_mulVec
    (hc.comp x (hs.cd.of_le (by decide))))).congr_of_eventuallyEq hg

lemma Pull.det (hg : Pull a φ x g' g) (hs : Switch a φ x) (hd : (mat (g (φ x))).det ≠ 0) :
    (mat (g' x)).det ≠ 0 := by
  rw [hg.eq,map_smul,det_smul,action_eq]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hs.ne)) (det_ne_mat_pullMat hs.det hd)

lemma ReadyRaw.det (h : ReadyRaw g Y x) : (mat (g x)).det ≠ 0 := h.lor.det_ne

lemma ReadyRaw.nhds (h : ReadyRaw g Y x) : ∀ᶠ z in 𝓝 x, ReadyRaw g Y z := by
  have hc := mat.continuous.continuousAt.comp h.cd.continuousAt
  filter_upwards [h.cd.eventually (by decide),h.cdY.eventually (by decide),
    hc.eventually h.lor.eventually_symm,
    (hc.bil h.cdY.continuousAt h.cdY.continuousAt).eventually (gt_mem_nhds h.time)]
    with y h₁ h₂ h₃ h₄ using ⟨h₁,h₂,h₃ (isSymm_mat _),h₄⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : X → E}

lemma j1_add (hu : ContDiffAt ℝ 1 u x) (hv : ContDiffAt ℝ 1 v x) :
    j1 (u + v) x = j1 u x + j1 v x :=
  Prod.ext rfl (funext fun _ => pd_add (hu.differentiableAt one_ne_zero)
    (hv.differentiableAt one_ne_zero))

lemma j2_add (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    j2 (u + v) x = j2 u x + j2 v x := by
  refine Prod.ext (j1_add (hu.of_le (by decide)) (hv.of_le (by decide))) ?_
  funext i j
  change pd i (pd j (u+v)) x = pd i (pd j u) x + pd i (pd j v) x
  rw [← pd_add ((hu.pd j le_rfl).differentiableAt one_ne_zero)
    ((hv.pd j le_rfl).differentiableAt one_ne_zero)]
  refine Filter.EventuallyEq.pd_eq ?_
  filter_upwards [hu.eventually (by decide),hv.eventually (by decide)]
    with y h k using pd_add (h.differentiableAt (by decide)) (k.differentiableAt (by decide))

lemma j1_smul (c : ℝ) (u : X → E) (x : X) :
    j1 (c • u) x = c • j1 u x :=
  Prod.ext rfl (funext fun _ => pd_const_smul ..)

lemma j2_smul (c : ℝ) (u : X → E) (x : X) :
    j2 (c • u) x = c • j2 u x := by
  refine Prod.ext (j1_smul ..) ?_
  funext i j
  change pd i (pd j (c • u)) x = c • pd i (pd j u) x
  rw [show pd j (c • u) = c • pd j u by exact funext fun _ => pd_const_smul .., pd_const_smul]

lemma pd_rescale (u : X → E) (a : ℝ) (i : Ix) :
    pd i (fun y => u (a • y)) = a • fun y => pd i u (a • y) := by
  funext y; rw [pd, fderiv_comp_smul]; rfl

lemma j1_rescale (u : X → E) (a : ℝ) (x : X) :
    j1 (fun y => u (a • y)) x = scaleJet1 a (j1 u (a • x)) :=
  Prod.ext rfl (funext fun i => congrFun (pd_rescale u a i) x)

lemma j2_rescale (u : X → E) (a : ℝ) (x : X) :
    j2 (fun y => u (a • y)) x = scaleJet2 a (j2 u (a • x)) := by
  refine Prod.ext (j1_rescale ..) ?_
  funext i j
  change pd i (pd j (fun y => u (a • y))) x = a^2 • pd i (pd j u) (a • x)
  rw [pd_rescale,pd_const_smul,pd_rescale,Pi.smul_apply,smul_smul,sq]

end

lemma jac_rescale (a : ℝ) (x : X) :
    jacmat (fun y => a • y) x = a • 1 := by
  refine ext_mulVec fun v => ?_
  rw [jacmat_mulVec,smul_mulVec,one_mulVec]
  rw [show fderiv ℝ (fun y : X => a • y) x = a • ContinuousLinearMap.id ℝ X from
    (a • ContinuousLinearMap.id ℝ X).fderiv]
  rfl

section
variable [CovarianceAPI]

lemma rawEin_scale (ha : a ≠ 0) (hg : ContDiffAt ℝ 2 g x)
    (hd : (mat (g x)).det ≠ 0) :
    rawEin (a^2 • g) x = rawEin g x := by
  obtain ⟨z,rfl⟩ : ∃ z, x = a • z := ⟨_, (smul_inv_smul₀ ha x).symm⟩
  have h := ein_pullMat (φ := fun y => a • y) (x := z)
    ((contDiffAt_const (c := a)).smul contDiffAt_id)
    (by rw [jac_rescale,det_smul,det_one,mul_one]; exact pow_ne_zero _ ha)
    hg hd 0
  simp only [jac_rescale, ← action_eq,action_scalar,weigh_scalar ha,smul_mulVec,
    one_mulVec] at h
  apply smul_right_injective _ (pow_ne_zero 2 ha)
  dsimp only
  rw [rawEin, ← ein_scale_zero, ← j2_rescale]
  exact h

lemma rawEin_pull (hs : Switch a φ x) (hp : Pull a φ x g' g)
    (hg : ContDiffAt ℝ 2 g (φ x)) (hd : (mat (g (φ x))).det ≠ 0) :
    rawEin g' x = weigh (jacmat φ x) *ᵥ rawEin g (φ x) := by
  rw [← rawEin_scale hs.ne hg hd, rawEin, rawEin, ← ein_pullMat (g := a^2 • g) hs.cd hs.det
    ((contDiffAt_const (c := a^2)).smul hg) (by
      change (mat (a^2 • _)).det ≠ 0
      rw [map_smul,det_smul]
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hs.ne)) hd)]
  refine congrArg _ (j2_congr ?_)
  filter_upwards [hp] with y e
  change g' y = _ *ᵥ (a^2 • g (φ y))
  rw [e, hauled, action_eq,mulVec_smul]

section
omit [CovarianceAPI]

lemma det_add_smul_nhds {g : H} (hg : (mat g).det ≠ 0) (v : H) :
    ∀ᶠ c : ℝ in 𝓝 0, (mat (g + c • v)).det ≠ 0 :=
  (mat.continuous.comp (continuous_const.add (continuous_id.smul
    (continuous_const (y := v))))).matrix_det.continuousAt.eventually_ne (by simpa using hg)

variable {G G' V V' : Jet2 H}

private lemma step (G V : Jet2 H) (t : ℝ) :
    HasDerivAt (fun r => G + r • V) V t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const V).const_add G

private lemma deriv (t : ℝ) (hd : (mat (G.1.1 + t • V.1.1)).det ≠ 0) :
    HasDerivAt (fun r => ein 0 (G+r • V)) (fderiv ℝ (ein 0) (G+t • V) V) t := by
  have h := (Gravity.ein_diff (g := G+t • V) hd).hasFDerivAt.comp_hasDerivAt t (step G V t)
  exact h

private lemma deriv' (hd : (mat G.1.1).det ≠ 0) (V : Jet2 H) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (ein 0) (G+t • V) V)
      (fderiv ℝ (fderiv ℝ (ein 0)) G V V) 0 := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ (ein 0)) G :=
    Gravity.ein_fderiv_cd contDiffAt_id hd
  have h := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
    _ (step G V 0) (by simp)
  simpa using h.clm_apply (hasDerivAt_const _ V)

lemma response (M₁ : D)
    (hd : (mat G.1.1).det ≠ 0) (hd' : (mat G'.1.1).det ≠ 0)
    (he : ∀ᶠ t : ℝ in 𝓝 0, ein 0 (G'+t • V') = M₁ *ᵥ ein 0 (G+t • V)) :
    fderiv ℝ (ein 0) G' V' = M₁ *ᵥ fderiv ℝ (ein 0) G V ∧
      quadJet G' V' = M₁ *ᵥ quadJet G V := by
  have e : ∀ᶠ t : ℝ in 𝓝 0,
      fderiv ℝ (ein 0) (G'+t • V') V' = M₁ *ᵥ fderiv ℝ (ein 0) (G+t • V) V := by
    filter_upwards [det_add_smul_nhds hd V.1.1,det_add_smul_nhds hd' V'.1.1,
      eventually_eventually_nhds.mpr he] with t hd hd' ht
    exact (deriv t hd').unique
      (((M₁.toLin'.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t (deriv t hd)).congr_of_eventuallyEq ht)
  refine ⟨by simpa using e.self_of_nhds, ?_⟩
  rw [quadJet,quadJet,mulVec_smul]
  exact congrArg _ ((deriv' hd' V').unique
    (((M₁.toLin'.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt _ (deriv' hd V)).congr_of_eventuallyEq e))

end

lemma raw_variation_pull (hs : Switch a φ x)
    (hp : Pull a φ x g' g) (hq : Pull a φ x h' h)
    (hg : ContDiffAt ℝ 2 g (φ x)) (hh : ContDiffAt ℝ 2 h (φ x))
    (hd : (mat (g (φ x))).det ≠ 0) :
    rawLin g' h' x = weigh (jacmat φ x) *ᵥ rawLin g h (φ x) ∧
      rawQuad g' h' x = weigh (jacmat φ x) *ᵥ rawQuad g h (φ x) := by
  refine response _ hd (hp.det hs hd) ?_
  filter_upwards [det_add_smul_nhds hd (h (φ x))] with t ht
  have hc : ContDiffAt ℝ 2 (t • h) (φ x) := contDiffAt_const.smul hh
  rw [← j2_smul, ← j2_smul, ← j2_add hg hc,
    ← j2_add (hp.cd hs hg) ((hq.smul t).cd hs hc)]
  exact rawEin_pull hs (hp.add (hq.smul t)) (hg.add hc) ht

section
omit [CovarianceAPI]

lemma chr_rate (ha : a ≠ 0) (G : Jet1 H) :
    chr (a • G) = chr G := by
  refine Matrix.ext fun i p => ?_
  induction p using ix_induction with
  | _ j k =>
    simp only [chr_ix,Prod.smul_fst,Prod.smul_snd,map_smul,mat_inv_real_smul,Matrix.smul_apply,
      Pi.smul_apply,smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp

lemma Pull.gamma (hp : Pull a φ x g' g) (ha : a ≠ 0) :
    chr (j1 g' x) = chr (j1 (fun y => pullMat (jacmat φ y) *ᵥ g (φ y)) x) := by
  have he : g' =ᶠ[𝓝 x] a^2 • (fun y => pullMat (jacmat φ y) *ᵥ g (φ y)) := by
    filter_upwards [hp] with y hy
    rw [hy,hauled,action_eq]; rfl
  rw [j1_congr he,j1_smul,chr_rate (pow_ne_zero _ ha)]

lemma Pull.binder_rule (hp : Pull a φ x g' g) (hs : Switch a φ x) (hy : Pins φ x Y' Y) :
    B (g' x) (Y' x) * pullMat (jacmat φ x) =
      weigh (jacmat φ x) * B (g (φ x)) (Y (φ x)) := by
  obtain ⟨c,hc,he⟩ := Eventually.self_of_nhds hy
  rw [hp.eq,B_scale hs.ne,← action_eq,B_matrix hs.det,he,B_smul hc]

lemma Pull.weight_rule (hp : Pull a φ x g' g) (hs : Switch a φ x) (hy : Pins φ x Y' Y) :
    a^2 • |(jacmat φ x).det| • (A (g' x) (Y' x) * (jacmat φ x)⁻¹) =
      (jacmat φ x)ᵀ * A (g (φ x)) (Y (φ x)) := by
  obtain ⟨c,hc,he⟩ := Eventually.self_of_nhds hy
  rw [hp.eq,A_scale hs.ne,Matrix.smul_mul,smul_comm,smul_inv_smul₀ (pow_ne_zero _ hs.ne),
    A_matrix hs.det,he,A_smul hc]

lemma germ_binder (hs : Switch a φ x) (hp : Pull a φ x g' g)
    (hq : Pull a φ x h' h) (hy : Pins φ x Y' Y) :
    binder g' Y' h' =ᶠ[𝓝 x]
      a^2 • (fun y => weigh (jacmat φ y) *ᵥ binder g Y h (φ y)) := by
  filter_upwards [hs.nhds,hp.nhds,hq.nhds,hy.nhds] with y hs hp hq hy
  simp only [binder, Pi.smul_apply,hq.eq]
  rw [mulVec_smul,mulVec_mulVec,action_eq,hp.binder_rule hs hy,mulVec_mulVec]

lemma ReadyRaw.binder_cd (hr : ReadyRaw g Y x) (hh : ContDiffAt ℝ 2 h x) :
    ContDiffAt ℝ 2 (binder g Y h) x :=
  (smooth_B hr.cd hr.cdY hr.lor hr.time).matrix_mulVec hh

lemma ReadyRaw.C_cd (hr : ReadyRaw g Y x) (hh : ContDiffAt ℝ 2 h x) :
    ContDiffAt ℝ 1 (rawC g Y h) x := by
  have ha : ContDiffAt ℝ 2 (fun y => A (g y) (Y y)) x :=
    smooth_A hr.cd hr.cdY hr.lor hr.time
  exact (ha.of_le (by decide)).matrix_mulVec
    (dvg_cd (j1_cd hr.cd le_rfl) (j1_cd (hr.binder_cd hh) le_rfl) hr.det)

end

lemma rawC_pull (hs : Switch a φ x) (hp : Pull a φ x g' g)
    (hq : Pull a φ x h' h) (hy : Pins φ x Y' Y)
    (hr : ReadyRaw g Y (φ x)) (hh : ContDiffAt ℝ 2 h (φ x)) :
    rawC g' Y' h' x = (jacmat φ x)ᵀ *ᵥ rawC g Y h (φ x) := by
  rw [rawC,j1_congr (germ_binder hs hp hq hy),j1_smul,dvg_smul,
    dvg,hp.gamma hs.ne,← dvg,
    dvg_pullMat (hs.cd.of_le (by decide)) hs.det (hr.cd.of_le (by decide)) hr.det
      ((hr.binder_cd hh).of_le (by decide)), mulVec_smul,mulVec_smul,mulVec_mulVec,
    ← smul_mulVec,← smul_mulVec,hp.weight_rule hs hy,← mulVec_mulVec]
  rfl

lemma rawZ_pull (hs : Switch a φ x) (hp : Pull a φ x g' g) (hy : Pins φ x Y' Y)
    {v v' : VField} (he : v' =ᶠ[𝓝 x] (fun y => (jacmat φ y)ᵀ *ᵥ v (φ y)))
    (hr : ReadyRaw g Y (φ x)) (hv : ContDiffAt ℝ 1 v (φ x)) :
    rawZ g' Y' v' x = weigh (jacmat φ x) *ᵥ rawZ g Y v (φ x) := by
  rw [rawZ,j1_congr he,killing,hp.gamma hs.ne,← killing,
    killing_pullMat (hs.cd.of_le (by decide)) hs.det (hr.cd.of_le (by decide)) hr.det hv,
    mulVec_mulVec, hp.binder_rule hs hy, ← mulVec_mulVec]
  rfl

lemma rawFix_pull (hs : Switch a φ x) (hp : Pull a φ x g' g)
    (hq : Pull a φ x h' h) (hy : Pins φ x Y' Y)
    (hr : ReadyRaw g Y (φ x)) (hh : ContDiffAt ℝ 2 h (φ x)) :
    rawFix g' Y' h' x = weigh (jacmat φ x) *ᵥ rawFix g Y h (φ x) := by
  refine rawZ_pull hs hp hy ?_ hr (hr.C_cd hh)
  filter_upwards [hs.nhds,hp.nhds,hq.nhds,hy.nhds,hs.cd.continuousAt.eventually hr.nhds,
    hs.cd.continuousAt.eventually (hh.eventually (by decide))]
    with y hs hp hq hy hr hh using rawC_pull hs hp hq hy hr hh

end

/-! ### Physical normalization -/

lemma ReadyRaw.panel_cd (hr : ReadyRaw g Y x) (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (panel g Y) x := by
  refine (block_cd (rj1_cd hx hr.cd le_rfl) (hr.cdY.of_le (by decide))
    hr.lor hr.time).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with y hy using panel_eq g Y hy

lemma physical_C (hx : x ≠ 0) (hr : ReadyRaw g Y x) (hh : ContDiffAt ℝ 2 h x) :
    gaugeC (panel g Y) h x = rad x • rawC g Y h x := by
  have he : (fun y => (panel g Y y).B *ᵥ h y) =ᶠ[𝓝 x] binder g Y h := by
    filter_upwards [eventually_ne_nhds hx] with y hy using by
      simp only [binder,panel_B g Y hy]
  rw [gaugeC_physical hx (panel_adapted g Y hx)
    ((hr.panel_cd hx).differentiableAt one_ne_zero) (hh.differentiableAt (by decide)),
    panel_A g Y hx, j1_congr he]
  rfl

lemma physical_fix (hx : x ≠ 0) (hr : ReadyRaw g Y x) (hh : ContDiffAt ℝ 2 h x) :
    gaugeZ (panel g Y) (gaugeC (panel g Y) h) x = rad x ^ 2 • rawFix g Y h x := by
  have he : gaugeC (panel g Y) h =ᶠ[𝓝 x] (fun y => rad y • rawC g Y h y) := by
    filter_upwards [eventually_ne_nhds hx, hr.nhds, hh.eventually (by decide)]
      with y hy hr hh using physical_C hy hr hh
  rw [gaugeZ_congr .rfl he,gaugeZ_physical hx (panel_adapted g Y hx)
    ((hr.C_cd hh).differentiableAt one_ne_zero), panel_B g Y hx]
  rfl

lemma physical_P (hx : x ≠ 0) (hr : ReadyRaw g Y x) (hh : ContDiffAt ℝ 2 h x) :
    P g Y h x = rad x ^ 2 • (rawLin g h x + rawFix g Y h x) := by
  rw [P,Pi.add_apply,gravLin_physical hx hr.det,physical_fix hx hr hh,← smul_add]
  rfl

lemma physical_F (hx : x ≠ 0) (hr : ReadyRaw g Y x) (hh : ContDiffAt ℝ 2 h x) :
    F g Y h x = rad x ^ 2 • (rawEin (g+h) x - rawEin g x + rawFix g Y h x) := by
  rw [F,Pi.add_apply,Pi.sub_apply,grav_physical hx,grav_physical hx,physical_fix hx hr hh,
    ← smul_sub,← smul_add]
  rfl

lemma jscale_add (a t : ℝ) (G V : Jet2 H) :
    scaleJet2 a G + t • scaleJet2 a V = scaleJet2 a (G + t • V) := by
  simp only [scaleJet2,scaleJet1,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_add,smul_comm _ t]; rfl

lemma quadJet_scale (a : ℝ) {G : Jet2 H} (hd : (mat G.1.1).det ≠ 0) (V : Jet2 H) :
    quadJet (scaleJet2 a G) (scaleJet2 a V) = a^2 • quadJet G V := by
  rw [← one_mulVec (quadJet G V),← smul_mulVec]
  refine (response (G' := scaleJet2 a G) _ hd hd (.of_forall fun t => ?_)).2
  rw [smul_mulVec,one_mulVec,jscale_add,ein_scale_zero]

lemma physical_quad (hx : x ≠ 0) (hd : (mat (g x)).det ≠ 0) (h : Fabric) :
    quad g h x = rad x ^ 2 • rawQuad g h x := by
  rw [quad_eq g h hx,rj2,rj2,rawQuad]
  exact quadJet_scale (G := j2 g x) (rad x) hd (j2 h x)

/-! ### Physical-coordinate nondivergence form -/

def rawBlock (g : Fabric) (Y : VField) : BlockField :=
  fun x => block (j1 g x) (Y x)

lemma rawBlock_cd {n : ℕ∞ω} (hg : ContDiffAt ℝ (n+1) g x) (hy : ContDiffAt ℝ n Y x)
    (hl : Lorentz (mat (g x))) (ht : bil (mat (g x)) (Y x) (Y x) < 0) :
    ContDiffAt ℝ n (rawBlock g Y) x :=
  block_cd (j1_cd hg le_rfl) hy hl ht

lemma ReadyRaw.block_cd (hr : ReadyRaw g Y x) :
    ContDiffAt ℝ 1 (rawBlock g Y) x :=
  rawBlock_cd hr.cd (hr.cdY.of_le (by decide)) hr.lor hr.time

open Render.Gravity

lemma rawZ_eq (g : Fabric) (Y v : VField) (x : X) :
    rawZ g Y v x = zJet 0 (rawBlock g Y x) (j1 v x) := by
  simp only [zJet, rawBlock, block_gamma, block_B, Pi.zero_apply, zero_smul, sub_zero]
  rfl

-- Identical product rule to `Render.gaugeC_eq`, unscaled.

lemma cJet_eq {b : BlockField} (hb : DifferentiableAt ℝ b x) (hh : DifferentiableAt ℝ h x) :
    cJet (j1 b x) (j1 h x) =
      (b x).A *ᵥ ((b x).gamma *ᵥ ((b x).B *ᵥ h x) +
        ∑ i, q i *ᵥ pd i (fun y => (b y).B *ᵥ h y) x) := by
  rw [cJet,cLow,add_mulVec,sum_mulVec, ← mulVec_mulVec,add_assoc, ← Finset.sum_add_distrib]
  refine congrArg _ (congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_))
  rw [cTop, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_add]
  change _ = _ *ᵥ pd i (fun y => (Block.bMap ∘ b) y *ᵥ h y) x
  rw [pd_matrix_mulVec (Block.bMap.differentiableAt.comp x hb) hh,Function.comp_def,pd_clm_comp _ hb]
  rfl

lemma rawC_eq (hr : ReadyRaw g Y x) (hh : DifferentiableAt ℝ h x) :
    rawC g Y h x = cJet (j1 (rawBlock g Y) x) (j1 h x) := by
  rw [cJet_eq (hr.block_cd.differentiableAt one_ne_zero) hh]
  simp only [rawBlock,block_gamma,block_A,block_B]
  rfl

lemma raw_expand [Gravity.API] (hr : ReadyRaw g Y x)
    (hb : ContDiffAt ℝ 2 (rawBlock g Y) x) (hh : ContDiffAt ℝ 2 h x) :
    rawLin g h x + rawFix g Y h x =
      -(∑ i, ∑ j, linA (g x) (rawBlock g Y x) i j *ᵥ pd i (pd j h) x) -
      (∑ i, linB (j1 g x) (j1 (rawBlock g Y) x) i *ᵥ pd i h x) -
      linC 0 (j2 g x) (j2 (rawBlock g Y) x) *ᵥ h x := by
  have he : rawC g Y h =ᶠ[𝓝 x] (fun y => cJet (j1 (rawBlock g Y) y) (j1 h y)) := by
    filter_upwards [hr.nhds,hh.eventually (by decide)] with y hr hh using
      rawC_eq hr (hh.differentiableAt (by decide))
  rw [rawFix,rawZ_eq,j1_congr he]
  exact Gravity.API.lin_expand_physical hr.det hb hh

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse
