module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Mantle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.CovarianceMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Defs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Einstein pair: the overlap

Chamber notation for residual-free, physical operators (Ha5):

* `seam`, `gland`, `dGland`: twice the log scale in a chamber, physical metric
  from chamber reduced variables, and physical metric variation.
* `weft`, `dWeft`, `rip`: physical Einstein-Euler density (Λ=0),
  linearization and density divergence.
* `drape`: infinitesimal gauge from vector field, in reduced variables.
* `Cuff`, `DCuff`, `Seamless`: consistency of chamber metrics,
  variations, stresses on the full overlap.

We give local forms of the overlap identities (`*_switch`),
and their versions on the full overlap (`Cuff.*`), from covariance of
the packed operators. No reduced wave / physical equation identification
is needed here.

The same consistency relations express precisely when extension to the
physical cylinder is possible through both chambers.
We prove this, including extension of increments via the explicit maps
`plant` and `dPlant`. We also prove that these extensions preserve convergence
and echoing. The statements `tendsCAt_plant` and `contDiffAt_plant` give more
local versions.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching

open _root_.Matrix SmoothBranching.WJ _root_.Set _root_.Filter SmoothBranching.World SmoothBranching.Cyl Branching.EAlg SmoothBranching.EAlg EAlg.Reduced
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

local notation "Z" => V 4
local notation "G" => Ten ℝ
local notation "RunG" => Ground G

def seam (c : Ch) (z : Z) : ℝ := 2 * scaleLog c z

def gland (c : Ch) (u : RunG) (z : Z) : G :=
  phys (seam c z) (u.uncurry z)

def dGland (c : Ch) (u du : RunG) (z : Z) : G :=
  Real.exp (theta (seam c z) (u.uncurry z)) •
    (Reduced.lift (u.uncurry z) *ᵥ du.uncurry z)

def weft (c : Ch) (u : RunG) (z : Z) : G :=
  ein 0 (j2 (gland c u) z)

def dWeft (c : Ch) (u du : RunG) (z : Z) : G :=
  fderiv ℝ (ein 0) (j2 (gland c u) z) (j2 (dGland c u du) z)

def rip (c : Ch) (u t : RunG) (z : Z) : Z :=
  dvg (j1 (gland c u) z) (j1 t.uncurry z)

def drape (c : Ch) (u : RunG) (w : Ground Z) (z : Z) : G :=
  (Reduced.lift (u.uncurry z))⁻¹ *ᵥ
    ((Real.exp (theta (seam c z) (u.uncurry z)))⁻¹ • lie (j1 (gland c u) z) (j1 w.uncurry z))

def westOverlap : Set Z := {z | rad (sp z) ∈ Icc 0.123 0.133}
def overlap : Set Z := {z | radF (sp z) ∈ Icc 0.123 0.133}

def Cuff (u v : RunG) : Prop :=
  EqOn (gland .e v)
    (fun z => pullMat (jacmat switchF z) *ᵥ gland .i u (switchF z)) overlap

def DCuff (u v du dv : RunG) : Prop :=
  EqOn (dGland .e v dv)
    (fun z => pullMat (jacmat switchF z) *ᵥ dGland .i u du (switchF z)) overlap

def Seamless (f g : RunG) : Prop :=
  EqOn g.uncurry (fun z => weigh (jacmat switchF z) *ᵥ f.uncurry (switchF z)) overlap

attribute [irreducible] weft dWeft rip drape

variable {r : ℝ} {u v du dv : RunG} {z : Z} {s : Set Z}

section Boundary

theorem closure_sp_band {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hz : rad (sp z) ∈ Icc a b) :
    z ∈ closure (interior {x : Z | rad (sp x) ∈ Icc a b}) := by
  have hn : sp z ≠ 0 := by
    intro e
    have h := ha.trans_le hz.1
    rw [e, rad_zero] at h
    exact lt_irrefl _ h
  let f (r : ℝ) := tx (z 0) (r • dir (sp z))
  have hc : Continuous f :=
    continuous_const.tx (continuous_id.smul continuous_const)
  have h : MapsTo f (Ioo a b) (interior {x : Z | rad (sp x) ∈ Icc a b}) := by
    intro r hr
    have hs : IsOpen {x : Z | rad (sp x) ∈ Ioo a b} :=
      isOpen_Ioo.preimage (continuous_rad.comp continuous_id.sp)
    have hsub : {x : Z | rad (sp x) ∈ Ioo a b} ⊆ {x : Z | rad (sp x) ∈ Icc a b} :=
      fun _ hx => Ioo_subset_Icc_self hx
    refine interior_maximal hsub hs ?_
    change rad (sp (tx _ _)) ∈ Ioo a b
    rw [sp_tx, rad_smul, rad_dir hn, mul_one, abs_of_pos (ha.trans hr.1)]
    exact hr
  have he : f (rad (sp z)) = z := by simp [f]
  exact he ▸ h.closure hc ((closure_Ioo hab.ne).symm ▸ hz)

theorem closure_sp_bandF {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 0.175)
    (hz : radF (sp z) ∈ Icc a b) :
    z ∈ closure (interior {x : Z | radF (sp x) ∈ Icc a b}) := by
  simp only [radF_mem_iff ha hab.le hb] at hz ⊢
  exact closure_sp_band (rflip_pos (ha.trans hab)) (rflip_antitone ha (ha.trans hab) hab) hz

theorem closure_westOverlap (hz : z ∈ westOverlap) :
    z ∈ closure (interior westOverlap) :=
  closure_sp_band (by norm_num) (by norm_num) hz

theorem closure_overlap (hz : z ∈ overlap) :
    z ∈ closure (interior overlap) :=
  closure_sp_bandF (by norm_num) (by norm_num) (by norm_num) hz

private theorem closure_ball {a : ℝ} (ha : 0 < a) (hz : rad (sp z) ≤ a) :
    z ∈ closure (interior {x : Z | rad (sp x) ≤ a}) := by
  rcases le_or_gt (a/2) (rad (sp z)) with h|h
  · have hs : {x : Z | rad (sp x) ∈ Icc (a/2) a} ⊆ {x : Z | rad (sp x) ≤ a} := fun _ hx => hx.2
    exact closure_mono (interior_mono hs) (closure_sp_band (by linarith) (by linarith) ⟨h,hz⟩)
  · have hs : IsOpen {x : Z | rad (sp x) < a} :=
      isOpen_lt (continuous_rad.comp continuous_id.sp) continuous_const
    have hsub : {x : Z | rad (sp x) < a} ⊆ {x : Z | rad (sp x) ≤ a} :=
      fun x hx => (show rad (sp x) < a from hx).le
    exact subset_closure (interior_maximal hsub hs (h.trans (by linarith)))

theorem closure_sp_ki (hz : sp z ∈ ki) :
    z ∈ closure (interior {x : Z | sp x ∈ ki}) :=
  closure_ball (by norm_num) hz

theorem closure_sp_ke (hr : 0.18 ≤ r) (hz : sp z ∈ ke r) :
    z ∈ closure (interior {x : Z | sp x ∈ ke r}) := by
  rw [ke_eq hr] at hz ⊢
  exact closure_ball (rflip_pos (by norm_num)) hz

theorem belt_westOverlap (h : z ∈ westOverlap) : OnBelt (rad (sp z)) :=
  ⟨lt_of_lt_of_le (by norm_num) h.1, h.2.trans_lt (by norm_num)⟩

theorem belt_overlap (h : z ∈ overlap) : OnBelt (radF (sp z)) :=
  ⟨lt_of_lt_of_le (by norm_num) h.1, h.2.trans_lt (by norm_num)⟩

theorem switchI_overlap (h : z ∈ westOverlap) : switchI z ∈ overlap := by
  rwa [overlap, mem_ofPred, radF_switchI (belt_westOverlap h)]

theorem switchF_overlap (h : z ∈ overlap) : switchF z ∈ westOverlap := by
  rwa [westOverlap, mem_ofPred, rad_switchF (belt_overlap h)]

theorem ki_overlap (h : z ∈ westOverlap) : sp z ∈ ki := h.2

theorem ke_overlap (hr : 0.133 ≤ r) (h : z ∈ overlap) : sp z ∈ ke r :=
  ⟨h.1, h.2.trans hr⟩

end Boundary

section One

variable (c : Ch) {f : RunG} {w : Ground Z} {n : ℕ∞ω}

theorem grad_seam (z) : grad (seam c) z = Pi.single 0 (2 * c.sgn) := by
  funext i
  unfold grad seam scaleLog
  have e : pd i (fun y => y 0) z = pd i id z 0 := pd_apply differentiableAt_id 0
  rw [pd_const_mul, pd_const_mul, e, pd_id]
  simp [Pi.single_apply, eq_comm]

theorem mat_gland (u z) :
    mat (gland c u z) = Real.exp (seam c z) • decode (u.uncurry z) :=
  mat_phys ..

theorem mat_dGland (u du z) :
    mat (dGland c u du z) =
      Real.exp (seam c z) • fderiv ℝ decode (u.uncurry z) (du.uncurry z) := by
  rw [dGland, theta, Real.exp_add, map_smul, mul_smul, fderiv_decode]

theorem gland_sliced :
    Sliced (mat (gland c u z)) ↔ Reduced.Good (u.uncurry z) := by
  rw [mat_gland, sliced_smul_iff (Real.exp_pos _), sliced_decode]

theorem gland_det (hg : Reduced.Good (u.uncurry z)) :
    (mat (gland c u z)).det ≠ 0 :=
  ((gland_sliced c).mpr hg).det_ne

theorem gland_inj (hg : Reduced.Good (v.uncurry z)) :
    gland c u z = gland c v z ↔ u.uncurry z = v.uncurry z := by
  rw [← mat_injective.eq_iff, mat_gland, mat_gland, smul_right_inj (Real.exp_ne_zero _)]
  refine ⟨fun h => ?_, congrArg _⟩
  have hg' : Reduced.Good (u.uncurry z) := by rwa [← sliced_decode, h, sliced_decode]
  exact (encode_decode hg').symm.trans ((congrArg encode h).trans (encode_decode hg))

theorem dGland_inj (hg : Reduced.Good (u.uncurry z)) :
    dGland c u du z = dGland c u dv z ↔ du.uncurry z = dv.uncurry z := by
  rw [dGland, dGland, smul_right_inj (Real.exp_ne_zero _)]
  exact (mv_inj (lift_det hg)).eq_iff

theorem eq_drape_iff (hg : Reduced.Good (u.uncurry z)) :
    du.uncurry z = drape c u w z ↔
      dGland c u du z = lie (j1 (gland c u) z) (j1 w.uncurry z) := by
  rw [drape, dGland]
  constructor
  · intro e
    rw [e, mv_inv (lift_det hg), smul_inv_smul₀ (Real.exp_ne_zero _)]
  · intro e
    rw [← e, inv_smul_smul₀ (Real.exp_ne_zero _), inv_mv (lift_det hg)]

theorem seam_cd : ContDiffAt ℝ n (seam c) z :=
  contDiffAt_const.mul (contDiffAt_const.mul (contDiff_apply ℝ ℝ 0).contDiffAt)

theorem gland_cd (hu : ContDiffAt ℝ n u.uncurry z) :
    ContDiffAt ℝ n (gland c u) z :=
  phys_cd (seam_cd c) hu

theorem dGland_cd (hu : ContDiffAt ℝ n u.uncurry z)
    (hd : ContDiffAt ℝ n du.uncurry z) :
    ContDiffAt ℝ n (dGland c u du) z :=
  (theta_cd (seam_cd c) hu).exp.fun_smul ((lift_cd hu).matrix_mulVec hd)

theorem weft_cd (hu : ContDiffAt ℝ (n+2) u.uncurry z)
    (hg : Reduced.Good (u.uncurry z)) :
    ContDiffAt ℝ n (weft c u) z := by
  unfold weft
  exact ein_cd contDiffAt_const (j2_cd (gland_cd c hu) le_rfl) (gland_det c hg)

theorem dWeft_cd (hu : ContDiffAt ℝ (n+2) u.uncurry z)
    (hd : ContDiffAt ℝ (n+2) du.uncurry z) (hg : Reduced.Good (u.uncurry z)) :
    ContDiffAt ℝ n (dWeft c u du) z := by
  unfold dWeft
  have he : ContDiffAt ℝ (n+1) (ein 0) (j2 (gland c u) z) :=
    ein_cd contDiffAt_const contDiffAt_id (gland_det c hg)
  exact ((he.fderiv_right le_rfl).fun_comp z (j2_cd (gland_cd c hu) le_rfl)).clm_apply
    (j2_cd (dGland_cd c hu hd) le_rfl)

theorem rip_cd (hu : ContDiffAt ℝ (n+1) u.uncurry z)
    (hf : ContDiffAt ℝ (n+1) f.uncurry z) (hg : Reduced.Good (u.uncurry z)) :
    ContDiffAt ℝ n (rip c u f) z := by
  unfold rip
  exact dvg_cd (j1_cd (gland_cd c hu) le_rfl) (j1_cd hf le_rfl) (gland_det c hg)

theorem drape_cd (hu : ContDiffAt ℝ (n+1) u.uncurry z)
    (hw : ContDiffAt ℝ (n+1) w.uncurry z) (hg : Reduced.Good (u.uncurry z)) :
    ContDiffAt ℝ n (drape c u w) z := by
  unfold drape
  have h : ContDiffAt ℝ n u.uncurry z := hu.of_le le_self_add
  exact ((lift_cd h).matrix_inv (lift_det hg)).matrix_mulVec
    (((theta_cd (seam_cd c) h).exp.inv (Real.exp_ne_zero _)).fun_smul
      (lie_cd (j1_cd (gland_cd c hu) le_rfl) (j1_cd hw le_rfl)))

end One

section Linear

variable (c : Ch) {f g : RunG} {a b : Ground Z}

theorem dGland_add (u du dv z) :
    dGland c u (du + dv) z = dGland c u du z + dGland c u dv z := by
  simp [dGland, Ground.uncurry, mulVec_add, smul_add]

theorem dGland_smul (r : ℝ) (u du z) :
    dGland c u (r • du) z = r • dGland c u du z := by
  simp [dGland, Ground.uncurry, mulVec_smul, smul_comm _ r]

theorem dWeft_add (hu : ContDiffAt ℝ 2 u.uncurry z)
    (hd : ContDiffAt ℝ 2 du.uncurry z) (hd' : ContDiffAt ℝ 2 dv.uncurry z) :
    dWeft c u (du + dv) z = dWeft c u du z + dWeft c u dv z := by
  unfold dWeft
  rw [show dGland c u (du + dv) = dGland c u du + dGland c u dv from
      funext (dGland_add c u du dv),
    j2_add (dGland_cd c hu hd) (dGland_cd c hu hd'), map_add]

theorem dWeft_smul (r : ℝ) (u du z) :
    dWeft c u (r • du) z = r • dWeft c u du z := by
  unfold dWeft
  rw [show dGland c u (r • du) = r • dGland c u du from funext (dGland_smul c r u du),
    j2_smul, map_smul]

theorem rip_add (u)
    (hf : ContDiffAt ℝ 1 f.uncurry z) (hg : ContDiffAt ℝ 1 g.uncurry z) :
    rip c u (f + g) z = rip c u f z + rip c u g z := by
  unfold rip
  rw [show (f + g).uncurry = f.uncurry + g.uncurry from rfl,
    j1_add (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero), dvg_add]

theorem rip_smul (r : ℝ) (u f z) : rip c u (r • f) z = r • rip c u f z := by
  unfold rip
  rw [show (r • f).uncurry = r • f.uncurry from rfl, j1_smul, dvg_smul]

theorem drape_add (u)
    (ha : ContDiffAt ℝ 1 a.uncurry z) (hb : ContDiffAt ℝ 1 b.uncurry z) :
    drape c u (a + b) z = drape c u a z + drape c u b z := by
  unfold drape
  rw [show (a + b).uncurry = a.uncurry + b.uncurry from rfl,
    j1_add (ha.differentiableAt one_ne_zero) (hb.differentiableAt one_ne_zero),
    lie_add, smul_add, mulVec_add]

theorem drape_smul (r : ℝ) (u a z) : drape c u (r • a) z = r • drape c u a z := by
  unfold drape
  rw [show (r • a).uncurry = r • a.uncurry from rfl, j1_smul,
    lie_smul, smul_comm _ r, mulVec_smul]

@[simp] theorem dGland_zero (u z) : dGland c u 0 z = 0 := by
  simpa only [zero_smul] using dGland_smul c 0 u 0 z

@[simp] theorem dWeft_zero (u z) : dWeft c u 0 z = 0 := by
  simpa only [zero_smul] using dWeft_smul c 0 u 0 z

@[simp] theorem rip_zero (u z) : rip c u 0 z = 0 := by
  simpa only [zero_smul] using rip_smul c 0 u 0 z

@[simp] theorem drape_zero (u z) : drape c u 0 z = 0 := by
  simpa only [zero_smul] using drape_smul c 0 u 0 z

theorem dGland_sub (u du dv z) :
    dGland c u (du - dv) z = dGland c u du z - dGland c u dv z := by
  simp only [dGland, Ground.uncurry, Pi.sub_apply, mulVec_sub, smul_sub]

theorem dWeft_sub (hu : ContDiffAt ℝ 2 u.uncurry z)
    (hd : ContDiffAt ℝ 2 du.uncurry z) (hd' : ContDiffAt ℝ 2 dv.uncurry z) :
    dWeft c u (du - dv) z = dWeft c u du z - dWeft c u dv z := by
  rw [sub_eq_add_neg, dWeft_add _ hu hd (dv := -dv) hd'.neg, ← neg_one_smul ℝ dv, dWeft_smul,
    neg_one_smul, sub_eq_add_neg]

theorem rip_sub (u)
    (hf : ContDiffAt ℝ 1 f.uncurry z) (hg : ContDiffAt ℝ 1 g.uncurry z) :
    rip c u (f - g) z = rip c u f z - rip c u g z := by
  rw [sub_eq_add_neg, rip_add _ _ hf (g := -g) hg.neg, ← neg_one_smul ℝ g, rip_smul,
    neg_one_smul, sub_eq_add_neg]

theorem drape_sub (u)
    (ha : ContDiffAt ℝ 1 a.uncurry z) (hb : ContDiffAt ℝ 1 b.uncurry z) :
    drape c u (a - b) z = drape c u a z - drape c u b z := by
  rw [sub_eq_add_neg, drape_add _ _ ha (b := -b) hb.neg, ← neg_one_smul ℝ b, drape_smul,
    neg_one_smul, sub_eq_add_neg]

end Linear

section Local

variable (c : Ch) {f g : RunG} {a b : Ground Z}

theorem gland_congr (h : u.uncurry z = v.uncurry z) :
    gland c u z = gland c v z := by rw [gland, gland, h]

theorem dGland_congr (h : u.uncurry z = v.uncurry z) (e : du.uncurry z = dv.uncurry z) :
    dGland c u du z = dGland c v dv z := by
  rw [dGland, dGland, h, e]

section
variable (hz : z ∈ closure (interior s))
  (hu : ContDiffAt ℝ 2 u.uncurry z) (hv : ContDiffAt ℝ 2 v.uncurry z)
  (h : EqOn u.uncurry v.uncurry s)
include hz hu hv h

theorem weft_congr : weft c u z = weft c v z := by
  unfold weft
  rw [j2_closure (gland_cd c hu) (gland_cd c hv) hz (fun _ hx => gland_congr c (h hx))]

theorem dWeft_congr
    (hd : ContDiffAt ℝ 2 du.uncurry z) (hd' : ContDiffAt ℝ 2 dv.uncurry z)
    (e : EqOn du.uncurry dv.uncurry s) :
    dWeft c u du z = dWeft c v dv z := by
  unfold dWeft
  rw [j2_closure (gland_cd c hu) (gland_cd c hv) hz (fun _ hx => gland_congr c (h hx)),
    j2_closure (dGland_cd c hu hd) (dGland_cd c hv hd') hz
      (fun _ hx => dGland_congr c (h hx) (e hx))]
end

variable (hz : z ∈ closure (interior s))
  (hu : ContDiffAt ℝ 1 u.uncurry z) (hv : ContDiffAt ℝ 1 v.uncurry z)
  (h : EqOn u.uncurry v.uncurry s)
include hz hu hv h

theorem rip_congr
    (hf : ContDiffAt ℝ 1 f.uncurry z) (hg : ContDiffAt ℝ 1 g.uncurry z)
    (e : EqOn f.uncurry g.uncurry s) :
    rip c u f z = rip c v g z := by
  unfold rip
  rw [j1_closure (gland_cd c hu) (gland_cd c hv) hz (fun _ hx => gland_congr c (h hx)),
    j1_closure hf hg hz e]

theorem drape_congr
    (ha : ContDiffAt ℝ 1 a.uncurry z) (hb : ContDiffAt ℝ 1 b.uncurry z)
    (e : EqOn a.uncurry b.uncurry s) :
    drape c u a z = drape c v b z := by
  have hz' : u.uncurry z = v.uncurry z := congrArg Prod.fst (j1_closure hu hv hz h)
  unfold drape
  rw [hz', j1_closure (gland_cd c hu) (gland_cd c hv) hz
        (fun _ hx => gland_congr c (h hx)), j1_closure ha hb hz e]

end Local

/-! ## Across the switchF -/

section Transfer

variable [CovarianceAPI] (hbelt : OnBelt (radF (sp z)))
include hbelt

section SecondOrder

variable
  (hz : z ∈ closure (interior s))
  (hu : ContDiffAt ℝ 2 u.uncurry (switchF z))
  (hv : ContDiffAt ℝ 2 v.uncurry z)
  (hg : Reduced.Good (u.uncurry (switchF z)))
  (he : EqOn (gland .e v)
    (fun y => pullMat (jacmat switchF y) *ᵥ gland .i u (switchF y)) s)
include hz hu hv hg he

theorem weft_switch :
    weft .e v z = weigh (jacmat switchF z) *ᵥ weft .i u (switchF z) := by
  unfold weft
  exact ein_overlap (contDiff_switchF.of_le (by decide)).contDiffAt (over_eiP hbelt).det
    (gland_cd _ hu) (gland_cd _ hv) (gland_det _ hg) hz he 0

theorem dWeft_switch
    (hd : ContDiffAt ℝ 2 du.uncurry (switchF z))
    (hd' : ContDiffAt ℝ 2 dv.uncurry z)
    (h : EqOn (dGland .e v dv)
      (fun y => pullMat (jacmat switchF y) *ᵥ dGland .i u du (switchF y)) s) :
    dWeft .e v dv z = weigh (jacmat switchF z) *ᵥ dWeft .i u du (switchF z) := by
  unfold dWeft
  exact ein_lin_overlap (contDiff_switchF.of_le (by decide)).contDiffAt (over_eiP hbelt).det
    (gland_cd _ hu) (gland_cd _ hv) (gland_det _ hg) hz he
    (dGland_cd _ hu hd) (dGland_cd _ hv hd') h 0

end SecondOrder

variable
  (hz : z ∈ closure (interior s))
  (hu : ContDiffAt ℝ 1 u.uncurry (switchF z))
  (hv : ContDiffAt ℝ 1 v.uncurry z)
  (hg : Reduced.Good (u.uncurry (switchF z)))
  (he : EqOn (gland .e v)
    (fun y => pullMat (jacmat switchF y) *ᵥ gland .i u (switchF y)) s)
include hz hu hv hg he

theorem rip_switch {f g : RunG}
    (hf : ContDiffAt ℝ 1 f.uncurry (switchF z))
    (hf' : ContDiffAt ℝ 1 g.uncurry z)
    (h : EqOn g.uncurry
      (fun y => weigh (jacmat switchF y) *ᵥ f.uncurry (switchF y)) s) :
    rip .e v g z = |(jacmat switchF z).det| •
      ((jacmat switchF z)⁻¹ *ᵥ rip .i u f (switchF z)) := by
  unfold rip
  exact dvg_overlap (contDiff_switchF.of_le (by decide)).contDiffAt (over_eiP hbelt).det
    (gland_cd _ hu) (gland_cd _ hv) (gland_det _ hg) hz he hf hf' h

theorem drape_switch {a b : Ground Z}
    (ha : ContDiffAt ℝ 1 a.uncurry (switchF z))
    (hb : ContDiffAt ℝ 1 b.uncurry z)
    (h : EqOn b.uncurry
      (fun y => (jacmat switchF y)⁻¹ *ᵥ a.uncurry (switchF y)) s)
    (hd : du.uncurry (switchF z) = drape .i u a (switchF z))
    (hgv : Reduced.Good (v.uncurry z)) :
    dv.uncurry z = drape .e v b z ↔
      dGland .e v dv z = pullMat (jacmat switchF z) *ᵥ dGland .i u du (switchF z) := by
  rw [eq_drape_iff _ hg] at hd
  rw [eq_drape_iff _ hgv]
  rw [hd, lie_overlap (contDiff_switchF.of_le (by decide)).contDiffAt (over_eiP hbelt).det
    (gland_cd _ hu) (gland_cd _ hv) (gland_det _ hg) hz he ha hb h]

end Transfer

section Cuff

variable [CovarianceAPI]
  (h : Cuff u v)
  (hu : ContDiff ℝ 2 u.uncurry)
  (hv : ContDiff ℝ 2 v.uncurry)
  (hg : ∀ z, sp z ∈ ki → Reduced.Good (u.uncurry z))

include h hu hv hg

theorem Cuff.weft_eq (hz : z ∈ overlap) :
    weft .e v z = weigh (jacmat switchF z) *ᵥ weft .i u (switchF z) :=
  weft_switch (belt_overlap hz) (closure_overlap hz) hu.contDiffAt hv.contDiffAt
    (hg _ (ki_overlap (switchF_overlap hz))) h

theorem Cuff.dWeft_eq
    (hd : ContDiff ℝ 2 du.uncurry) (hd' : ContDiff ℝ 2 dv.uncurry)
    (he : DCuff u v du dv) (hz : z ∈ overlap) :
    dWeft .e v dv z = weigh (jacmat switchF z) *ᵥ dWeft .i u du (switchF z) :=
  dWeft_switch (belt_overlap hz) (closure_overlap hz) hu.contDiffAt hv.contDiffAt
    (hg _ (ki_overlap (switchF_overlap hz))) h hd.contDiffAt hd'.contDiffAt he

theorem Cuff.rip_eq {f g : RunG}
    (hf : ContDiff ℝ 1 f.uncurry) (hf' : ContDiff ℝ 1 g.uncurry)
    (he : Seamless f g) (hz : z ∈ overlap) :
    rip .e v g z = |(jacmat switchF z).det| •
      ((jacmat switchF z)⁻¹ *ᵥ rip .i u f (switchF z)) :=
  rip_switch (belt_overlap hz) (closure_overlap hz) (hu.contDiffAt.of_le (by decide))
    (hv.contDiffAt.of_le (by decide)) (hg _ (ki_overlap (switchF_overlap hz)))
    h hf.contDiffAt hf'.contDiffAt he

theorem Cuff.drape_iff {a b : Ground Z}
    (ha : ContDiff ℝ 1 a.uncurry) (hb : ContDiff ℝ 1 b.uncurry)
    (he : EqOn b.uncurry
      (fun y => (jacmat switchF y)⁻¹ *ᵥ a.uncurry (switchF y)) overlap)
    (hd : EqOn du.uncurry (drape .i u a) westOverlap)
    (hgv : ∀ z ∈ overlap, Reduced.Good (v.uncurry z)) :
    EqOn dv.uncurry (drape .e v b) overlap ↔ DCuff u v du dv :=
  forall_congr' fun _ => forall_congr' fun hz =>
    drape_switch (belt_overlap hz) (closure_overlap hz) (hu.contDiffAt.of_le (by decide))
      (hv.contDiffAt.of_le (by decide)) (hg _ (ki_overlap (switchF_overlap hz)))
      h ha.contDiffAt hb.contDiffAt he (hd (switchF_overlap hz)) (hgv _ hz)

end Cuff

section Linear

variable {f g f' g' : RunG}

theorem DCuff.zero (u v) : DCuff u v 0 0 := by
  intro z _
  dsimp only
  rw [dGland_zero, dGland_zero, mulVec_zero]

theorem DCuff.add (h : DCuff u v f g) (h' : DCuff u v f' g') :
    DCuff u v (f + f') (g + g') := by
  intro z hz
  dsimp only
  rw [dGland_add, dGland_add, h hz, h' hz, mulVec_add]

theorem DCuff.smul (h : DCuff u v f g) (r : ℝ) :
    DCuff u v (r • f) (r • g) := by
  intro z hz
  dsimp only
  rw [dGland_smul, dGland_smul, h hz, mulVec_smul]

theorem DCuff.sub (h : DCuff u v f g) (h' : DCuff u v f' g') :
    DCuff u v (f - f') (g - g') := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h.add (h'.smul (-1))

theorem DCuff.congr (h : DCuff u v f g)
    (hf : EqOn f.uncurry f'.uncurry westOverlap) (hg : EqOn g.uncurry g'.uncurry overlap) :
    DCuff u v f' g' := by
  intro z hz
  dsimp only
  rw [← dGland_congr _ rfl (hg hz), ← dGland_congr _ rfl (hf (switchF_overlap hz))]
  exact h hz

theorem Seamless.zero : Seamless 0 0 := by
  intro z _
  exact (mulVec_zero (weigh (jacmat switchF z))).symm

theorem Seamless.add (h : Seamless f g) (h' : Seamless f' g') :
    Seamless (f + f') (g + g') := by
  intro z hz
  change g.uncurry z + g'.uncurry z =
    _ *ᵥ (f.uncurry (switchF z) + f'.uncurry (switchF z))
  rw [h hz, h' hz, mulVec_add]

theorem Seamless.smul (h : Seamless f g) (r : ℝ) :
    Seamless (r • f) (r • g) := by
  intro z hz
  change r • g.uncurry z = _ *ᵥ (r • f.uncurry (switchF z))
  rw [h hz, mulVec_smul]

theorem Seamless.sub (h : Seamless f g) (h' : Seamless f' g') :
    Seamless (f - f') (g - g') := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h.add (h'.smul (-1))

theorem Seamless.congr (h : Seamless f g)
    (hf : EqOn f.uncurry f'.uncurry westOverlap) (hg : EqOn g.uncurry g'.uncurry overlap) :
    Seamless f' g' := by
  intro z hz
  dsimp only
  rw [← hg hz, ← hf (switchF_overlap hz)]
  exact h hz

end Linear

/-! ## Gluing

A general frame gluing calculation will also apply to sewing stress pairs.
-/

local notation "Frames" => (Ch → Z → Mat 10 10)

namespace Mantle

section Mask

variable {a b : ℝ} {x : Z} {n : ℕ∞ω}

theorem mask_apply (hx : x ∈ X) :
    mask a b x = Real.smoothTransition ((cut b - lat x) / (cut b - cut a)) :=
  indicator_of_mem hx _

theorem mask_cd (hn : n ≤ ∞) (hx : x ∈ X) : ContDiffAt ℝ n (mask a b) x := by
  have hc := contDiffAt_lat (k := n) hx
  refine ((Real.smoothTransition.contDiff.of_le hn).contDiffAt.fun_comp x
    (((contDiffAt_const (c := cut b)).sub hc).div_const (cut b - cut a))).congr_of_eventuallyEq ?_
  exact (isOpen_X.eventually_mem hx).mono fun _ hy => mask_apply hy

theorem mask_dy (k : ℤ) (x : Z) :
    mask a b (dy k x) = mask a b x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [mask_apply ((dy_eq_zero k).not.mpr hx), mask_apply hx, lat_dy]

theorem mask_one (ha : 0 < a) (hab : a < b) (hx : x ∈ X)
    (hy : lat x ≤ cut a) : mask a b x = 1 := by
  have hs := cut_strictMonoOn ha (ha.trans hab) hab
  rw [mask_apply hx]
  exact Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr hs)).mpr (sub_le_sub_left hy _))

theorem mask_zero (ha : 0 < a) (hab : a < b) (hx : x ∈ X)
    (hy : cut b ≤ lat x) : mask a b x = 0 := by
  have hs := cut_strictMonoOn ha (ha.trans hab) hab
  rw [mask_apply hx]
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (sub_pos.mpr hs).le)

theorem sum_one (hx : x ∈ X) : west x + east x = 1 := by
  rw [east, Pi.sub_apply, add_sub_cancel, indicator_of_mem hx]

theorem west_one (hx : x ∈ X) (hy : lat x ≤ cut 0.127) : west x = 1 :=
  mask_one (by norm_num) (by norm_num) hx hy

theorem west_zero (hx : x ∈ X) (hy : cut 0.129 ≤ lat x) : west x = 0 :=
  mask_zero (by norm_num) (by norm_num) hx hy

theorem east_zero_left (hx : x ∈ X) (hy : lat x ≤ cut 0.127) : east x = 0 := by
  have hs := sum_one hx
  rwa [west_one hx hy, add_eq_left] at hs

theorem low_dom (hb : 0 < b) (hx : x ∈ X) (hy : lat x ≤ cut b) : x ∈ domI :=
  mem_domI_of_lat hx (hy.trans_lt (cut_lt_one hb))

theorem west_support (hx : x ∈ X) :
    west =ᶠ[𝓝 x] 0 ∨ x ∈ domI ∧ rad (sp (toI x)) ≤ 0.129 := by
  by_cases hy : lat x ≤ cut 0.129
  · have hd := low_dom (by norm_num) hx hy
    right; refine ⟨hd, ?_⟩
    rwa [← lat_ofI_le (radiusAt_half.le.trans (by norm_num)), ofI_toI hd]
  left
  have hc := (contDiffAt_lat (k := 0) hx).continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds (lt_of_not_ge hy)), isOpen_X.eventually_mem hx]
    with w hw hw'
  exact west_zero hw' (le_of_lt hw)

theorem east_support (hx : x ∈ X) :
    east =ᶠ[𝓝 x] 0 ∨ x ∈ domD ∧ radF (sp (toF x)) ∈ Icc 0.127 0.204 := by
  by_cases hy : cut 0.127 ≤ lat x
  · have hd := mem_domD_of_cut_le hy
    right; refine ⟨hd, ?_, (radF_lt _).le.trans (by norm_num)⟩
    rwa [← le_lat_ofF (by norm_num) (by norm_num), ofF_toF hd]
  left
  have hc := (contDiffAt_lat (k := 0) hx).continuousAt
  filter_upwards [hc.eventually (gt_mem_nhds (lt_of_not_ge hy)), isOpen_X.eventually_mem hx]
    with w hw hw'
  exact east_zero_left hw' (le_of_lt hw)

theorem east_cd (hn : n ≤ ∞) (hx : x ∈ X) : ContDiffAt ℝ n east x := by
  unfold east west
  refine ContDiffAt.sub (contDiffAt_const.congr_of_eventuallyEq (f := fun _ => 1) ?_) (mask_cd hn hx)
  exact (isOpen_X.eventually_mem hx).mono fun _ hy => indicator_of_mem hy _

@[simp] theorem mask_origin : mask a b 0 = 0 :=
  indicator_of_notMem (show 0 ∉ X from fun h => h rfl) _

end Mask

section Glue

/-- A physical field has the prescribed components in two frames. -/
structure Fit (f : Frames) (r : ℝ) (g a b : Fabric) : Prop where
  i (z : Z) : sp z ∈ ki → a z = f .i z *ᵥ g (ofI z)
  e (z : Z) : sp z ∈ ke r → b z = f .f z *ᵥ g (ofF z)

def Tight (f : Frames) (a b : Fabric) : Prop :=
  ∀ z ∈ overlap,
    (f .f z)⁻¹ *ᵥ b z = (f .i (switchF z))⁻¹ *ᵥ a (switchF z)

variable {f : Frames} {g a b : Fabric}

theorem glue_apply (f : Frames) (h : Fabric × Fabric) (x : Z) :
    glue f h x = west x • ((f .i (toI x))⁻¹ *ᵥ h.1 (toI x)) +
      east x • ((f .f (toF x))⁻¹ *ᵥ h.2 (toF x)) :=
  rfl

theorem glue_origin (f : Frames) (h : Fabric × Fabric) :
    glue f h 0 = 0 := by
  simp [glue_apply, west, east,X]

variable (hf : ∀ c z, (f c z).det ≠ 0)
include hf

theorem Fit.tight (h : Fit f r g a b) (hr : 0.133 ≤ r) : Tight f a b := by
  intro z hz
  rw [h.e z (ke_overlap hr hz), h.i _ (ki_overlap (switchF_overlap hz)),
    inv_mv (hf _ _), inv_mv (hf _ _)]
  rw [ofI_switchF (belt_overlap hz)]

theorem Tight.fit_glue (h : Tight f a b) (_hr : r ≤ 0.203) :
    Fit f r (glue f (a,b)) a b := by
  constructor
  · intro z hz
    change rad (sp z) ≤ 0.133 at hz
    have hs := sum_one (ofI_ne z)
    rw [glue_apply, toI_ofI]
    rcases le_or_gt 0.123 (rad (sp z)) with h'|h'
    · have hb := belt_westOverlap (z := z) ⟨h', hz⟩
      rw [toF_ofI hb, h _ (switchI_overlap ⟨h', hz⟩), switchF_switchI hb, ← add_smul,
        hs, one_smul, mv_inv (hf _ _)]
    · have hw := west_one (ofI_ne z)
        ((lat_ofI_le (radiusAt_half.le.trans (by norm_num))).mpr
          (h'.le.trans (by norm_num)))
      rw [hw, add_eq_left] at hs
      rw [hw, hs, one_smul, zero_smul, add_zero, mv_inv (hf _ _)]
  · intro z hz
    have hs := sum_one (ofF_ne z)
    rw [glue_apply, toF_ofF]
    rcases le_or_gt (radF (sp z)) 0.133 with h'|h'
    · have ho : z ∈ overlap := ⟨hz.1, h'⟩
      rw [toI_ofF (belt_overlap ho), ← h z ho, ← add_smul, hs, one_smul, mv_inv (hf _ _)]
    · have hw := west_zero (ofF_ne z)
        ((le_lat_ofF (by norm_num) (by norm_num)).mpr
          (le_trans (by norm_num) h'.le))
      rw [hw, zero_add] at hs
      rw [hw, hs, zero_smul, zero_add, one_smul, mv_inv (hf _ _)]

theorem tight_iff (d : Z → Mat 10 10) (he : ∀ z ∈ overlap, f .f z = d z * f .i (switchF z)) :
    Tight f a b ↔ EqOn b (fun z => d z *ᵥ a (switchF z)) overlap := by
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  dsimp only
  rw [← (mv_inj (hf .f z)).eq_iff, mv_inv (hf _ _)]
  rw [he z hz, ← mulVec_mulVec, mv_inv (hf _ _)]

end Glue

section FramesAux

def rawFrame : Frames :=
  fun c z => pullMat (jacmat (place c) z)

/-- From physical normalized stress to actual physical tensor-density in the chamber. -/
def stressFrame : Frames :=
  fun c z => (rad (place c z) ^ 2)⁻¹ • weigh (jacmat (place c) z)

variable (c : Ch)

theorem rawFrame_det (z) : (rawFrame c z).det ≠ 0 :=
  pullMat_det (jac_place_det _ _)

theorem metricFrame_det (z) : (metricFrame c z).det ≠ 0 :=
  pullMat_det (frame_det _ _)

theorem stressFrame_det (z) : (stressFrame c z).det ≠ 0 := by
  rw [stressFrame, det_smul]
  exact mul_ne_zero (pow_ne_zero _
    (inv_ne_zero (pow_ne_zero _ (rad_pos_iff.mpr (place_ne _ _)).ne')))
    (weigh_det (jac_place_det _ _))

theorem rawFrame_switch (z) (hz : z ∈ overlap) :
    rawFrame .f z = pullMat (jacmat switchF z) * rawFrame .i (switchF z) := by
  rw [rawFrame, (over_eiP (belt_overlap hz)).jac, pullMat_mul, rawFrame]

theorem stressFrame_switch (z) (hz : z ∈ overlap) :
    stressFrame .f z = weigh (jacmat switchF z) * stressFrame .i (switchF z) := by
  rw [stressFrame, (over_eiP (belt_overlap hz)).jac, weigh_mul, stressFrame, Matrix.mul_smul]
  rw [(over_eiP (belt_overlap hz)).eq]

theorem rawFrame_mul (g : Fabric) (z) :
    mat (rawFrame c z *ᵥ g (place c z)) = Real.exp (seam c z) • back c g z := by
  rw [rawFrame, mat_pullMat, seam, exp_back]
  rfl

theorem metricFrame_mul (g : Fabric) (z) :
    mat (metricFrame c z *ᵥ g (place c z)) = back c g z := by
  rw [metricFrame, mat_pullMat, back]
  rfl

theorem rawFrame_eq (z) :
    rawFrame c z = Real.exp (seam c z) • metricFrame c z := by
  refine ext_of_mulVec_single fun i => ?_
  let g : Fabric := fun _ => Pi.single i 1
  change _ *ᵥ g (place c z) = _ *ᵥ g (place c z)
  rw [← mat_injective.eq_iff, rawFrame_mul, smul_mulVec, map_smul, metricFrame_mul]

theorem gland_eq (u z) :
    gland c u z = Real.exp (seam c z) • rescaled u z := by
  conv_lhs => rw [← ten_mat (gland c u z), mat_gland, map_smul]
  rfl

theorem dGland_eq (u du z) :
    dGland c u du z = Real.exp (seam c z) • dRescaled u du z := by
  conv_lhs => rw [← ten_mat (dGland c u du z), mat_dGland, map_smul]
  rfl

private theorem inv_rawFrame_mul (z : Z) (m : G) :
    (rawFrame c z)⁻¹ *ᵥ (Real.exp (seam c z) • m) = (metricFrame c z)⁻¹ *ᵥ m := by
  rw [rawFrame_eq, mat_inv_real_smul, smul_mulVec, mulVec_smul, inv_smul_smul₀ (Real.exp_ne_zero _)]

theorem strip_raw (u v) : strip u v = glue rawFrame (gland .i u, gland .e v) := by
  rw [show gland .e = gland .f from rfl]
  funext x
  simp only [strip, glue_apply, gland_eq, inv_rawFrame_mul]

theorem dPlant_raw (u v du dv) :
    dPlant u v (du,dv) = glue rawFrame (dGland .i u du, dGland .e v dv) := by
  rw [show dGland .e = dGland .f from rfl]
  unfold dPlant
  funext x
  change glue metricFrame (dRescaled u du, dRescaled v dv) x = _
  simp only [glue_apply, dGland_eq, inv_rawFrame_mul]

theorem gland_raw_iff (g : Fabric) (u z) :
    gland c u z = rawFrame c z *ᵥ g (place c z) ↔
      back c g z = decode (u.uncurry z) := by
  rw [← mat_injective.eq_iff, mat_gland, rawFrame_mul,
    smul_right_inj (Real.exp_ne_zero _), eq_comm]

theorem dGland_raw_iff (g : Fabric) (u du z) :
    dGland c u du z = rawFrame c z *ᵥ g (place c z) ↔
      back c g z = fderiv ℝ decode (u.uncurry z) (du.uncurry z) := by
  rw [← mat_injective.eq_iff, mat_dGland, rawFrame_mul,
    smul_right_inj (Real.exp_ne_zero _), eq_comm]

theorem metricFrame_shift (z : Z) (t : ℝ) :
    metricFrame c (z + tx t 0) = metricFrame c z := by
  rw [metricFrame, frame_shift, metricFrame]

theorem metricFrame_cd : ContDiff ℝ ∞ (metricFrame c) :=
  contDiff_iff_contDiffAt.mpr fun _ => pullMat_cd (contDiff_frame c).contDiffAt

theorem pullMat_scale (A : Mat 4 4) (r : ℝ) :
    pullMat (r • A) = r ^ 2 • pullMat A := by
  refine ext_of_mulVec_single fun i => ?_
  rw [smul_mulVec, pullMat_mulVec, pullMat_mulVec, transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, map_smul, sq]

theorem weigh_scale (A : Mat 4 4) {r : ℝ} (hr : 0 < r) :
    weigh (r • A) = r ^ 2 • weigh A := by
  rw [weigh, weigh, det_smul, abs_mul, abs_of_pos (pow_pos hr _),
    Fintype.card_fin, mat_inv_real_smul, pullMat_scale, transpose_smul, smul_smul, smul_smul]
  rw [mul_right_comm, inv_pow, show r ^ 4 = r ^ 2 * r ^ 2 by ring,
    mul_inv_cancel_right₀ (pow_pos hr 2).ne']

theorem stressFrame_shift (z : Z) (t : ℝ) :
    stressFrame c (z + tx t 0) = stressFrame c z := by
  rw [stressFrame, stressFrame, jac_place_shift, weigh_scale _ (Real.exp_pos _),
    place_shift, rad_smul, abs_of_pos (Real.exp_pos _), mul_pow, _root_.mul_inv_rev,
    smul_smul, inv_mul_cancel_right₀ (pow_ne_zero _ (Real.exp_ne_zero _))]

theorem stressFrame_cd : ContDiff ℝ ∞ (stressFrame c) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  have hr := (contDiffAt_rad (place_ne c z)).fun_comp z (contDiff_place c).contDiffAt
  exact ((hr.pow 2).inv (pow_ne_zero _ (rad_pos_iff.mpr (place_ne _ _)).ne')).fun_smul
    (weigh_cd ((contDiff_place c).contDiffAt.jacmat (by simp)) (jac_place_det _ _))

end FramesAux

end Mantle

open Mantle

section
variable {g dg : Fabric}

theorem mantle_iff :
    Mantle r g u v ↔ Fit rawFrame r g (gland .i u) (gland .e v) :=
  ⟨fun h => ⟨fun z hz => (gland_raw_iff .i ..).mpr (h.i z hz),
              fun z hz => (gland_raw_iff .f ..).mpr (h.e z hz)⟩,
   fun h => ⟨fun z hz => (gland_raw_iff .i ..).mp (h.i z hz),
              fun z hz => (gland_raw_iff .f ..).mp (h.e z hz)⟩⟩

theorem dMantle_iff :
    DMantle r u v dg du dv ↔ Fit rawFrame r dg (dGland .i u du) (dGland .e v dv) :=
  ⟨fun h => ⟨fun z hz => (dGland_raw_iff .i ..).mpr (h.i z hz),
              fun z hz => (dGland_raw_iff .f ..).mpr (h.e z hz)⟩,
   fun h => ⟨fun z hz => (dGland_raw_iff .i ..).mp (h.i z hz),
              fun z hz => (dGland_raw_iff .f ..).mp (h.e z hz)⟩⟩

theorem cuff_tight : Cuff u v ↔ Tight rawFrame (gland .i u) (gland .e v) :=
  (tight_iff rawFrame_det _ rawFrame_switch).symm

theorem dCuff_tight : DCuff u v du dv ↔ Tight rawFrame (dGland .i u du) (dGland .e v dv) :=
  (tight_iff rawFrame_det _ rawFrame_switch).symm

theorem seamless_tight : Seamless u v ↔ Tight stressFrame u.uncurry v.uncurry :=
  (tight_iff stressFrame_det _ stressFrame_switch).symm

theorem Mantle.cuff (h : Mantle r g u v) (hr : 0.133 ≤ r) : Cuff u v :=
  cuff_tight.mpr ((mantle_iff.mp h).tight rawFrame_det hr)

theorem DMantle.dcuff (h : DMantle r u v dg du dv) (hr : 0.133 ≤ r) : DCuff u v du dv :=
  dCuff_tight.mpr ((dMantle_iff.mp h).tight rawFrame_det hr)

theorem Cuff.mantle (h : Cuff u v) (hr : r ≤ 0.203) :
    Mantle r (strip u v) u v := by
  rw [mantle_iff, strip_raw]
  exact (cuff_tight.mp h).fit_glue rawFrame_det hr

theorem DCuff.dmantle (h : DCuff u v du dv) (hr : r ≤ 0.203) :
    DMantle r u v (dPlant u v (du,dv)) du dv := by
  rw [dMantle_iff, dPlant_raw]
  exact (dCuff_tight.mp h).fit_glue rawFrame_det hr

theorem Mantle.plant_mantle (h : Mantle r g u v) (hr : r ∈ Icc 0.133 0.203)
    {u' v' : RunG} (h' : Cuff u' v') :
    Mantle r (plant g u v u' v') u' v' := by
  have h₀ := (h.cuff hr.1).mantle hr.2
  have h₁ := h'.mantle hr.2
  constructor
  · intro z hz
    rw [plant, gi, back_add, back_sub, Pi.add_apply, Pi.sub_apply, ← gi,
      h.i z hz, h₀.i z hz, h₁.i z hz, add_sub_cancel]
  · intro z hz
    rw [plant, geP, back_add, back_sub, Pi.add_apply, Pi.sub_apply, ← geP,
      h.e z hz, h₀.e z hz, h₁.e z hz, add_sub_cancel]

theorem Mantle.good_i (h : Mantle r g u v) (hb : Base g) (hz : sp z ∈ ki) :
    Reduced.Good (u.uncurry z) := by
  rw [← sliced_decode, ← h.i z hz]
  exact hb.sliced_i ((show rad (sp z) ≤ 0.133 from hz).trans (by norm_num))

theorem Mantle.good_e (h : Mantle r g u v) (hb : Base g) (hz : sp z ∈ ke r) :
    Reduced.Good (v.uncurry z) := by
  rw [← sliced_decode, ← h.e z hz]
  exact hb.sliced_eP (le_trans (by norm_num) hz.1)

end

/-! ## Extension, convergence, recentering -/

variable {n : ℕ∞ω} {x : Z}

namespace Mantle

/-- West/east sides where chamber fields might be needed. -/
def NeedI (x : Z) : Prop := x ∈ domI ∧ rad (sp (toI x)) ≤ 0.129

def NeedE (x : Z) : Prop := x ∈ domD ∧ radF (sp (toF x)) ∈ Icc 0.127 0.204

section Limits

variable {ι : Type*} {l : Filter ι} {F : Frames}
  {a b : Fabric} {aa bb : ι → Fabric}

private theorem tendsCAt_piece
    {φ : Z → Z} {m : Z → ℝ} {f : Z → Mat 10 10}
    (hf : ContDiff ℝ n f) (hd : ∀ z, (f z).det ≠ 0)
    (hm : ContDiffAt ℝ n m x)
    (h : m =ᶠ[𝓝 x] 0 ∨ (ContDiffAt ℝ n φ x ∧ TendsCAt n l aa a (φ x))) :
    TendsCAt n l (fun i y => m y • ((f (φ y))⁻¹ *ᵥ aa i (φ y)))
      (fun y => m y • ((f (φ y))⁻¹ *ᵥ a (φ y))) x := by
  rcases h with h|⟨hc,ht⟩
  · refine (contDiffAt_const (c := (0 : G))).tendsCAt.congr ?_ ?_
    · filter_upwards [tendsto_snd.eventually h] with y hy
      simp [hy]
    · filter_upwards [h] with y hy
      simp [hy]
  · have hs := (hf.contDiffAt.fun_comp x hc).matrix_inv (hd _)
    exact hm.tendsCAt.smul
      ((hs.tendsCAt.prodMk (hc.tendsCAt.andThen ht)).post
        (contDiffAt_fst.matrix_mulVec contDiffAt_snd))

theorem tendsCAt_glue
    (hn : n ≤ ∞) (hx : x ∈ X)
    (hf : ∀ c, ContDiff ℝ ∞ (F c)) (hd : ∀ c z, (F c z).det ≠ 0)
    (hi : NeedI x → TendsCAt n l aa a (toI x))
    (he : NeedE x → TendsCAt n l bb b (toF x)) :
    TendsCAt n l (fun i => glue F (aa i,bb i)) (glue F (a,b)) x :=
  (tendsCAt_piece ((hf .i).of_le hn) (hd _) (mask_cd hn hx)
    ((west_support hx).imp_right fun h =>
      ⟨(contDiffAt_toI h.1).of_le hn, hi h⟩)).add
    (tendsCAt_piece ((hf .f).of_le hn) (hd _) (east_cd hn hx)
      ((east_support hx).imp_right fun h =>
        ⟨(contDiffAt_toF h.1).of_le hn, he h⟩))

theorem tendsCOn_glue
    (hn : n ≤ ∞)
    (hf : ∀ c, ContDiff ℝ ∞ (F c)) (hd : ∀ c z, (F c z).det ≠ 0)
    (hi : TendsCOn n l aa a univ) (he : TendsCOn n l bb b univ) :
    TendsCOn n l (fun i => glue F (aa i,bb i)) (glue F (a,b)) X :=
  fun _ hx => tendsCAt_glue hn hx hf hd
    (fun _ => hi _ (mem_univ _)) (fun _ => he _ (mem_univ _))

variable {uu vv : ι → RunG}

theorem tendsCAt_rescaled
    (hu : TendsCAt n l (fun i => (uu i).uncurry) u.uncurry z) :
    TendsCAt n l (fun i => rescaled (uu i)) (rescaled u) z :=
  (hu.post (decode_cd contDiffAt_id)).clm ten

theorem tendsCAt_dRescaled
    (hu : TendsCAt n l (fun i => (uu i).uncurry) u.uncurry z)
    (hv : TendsCAt n l (fun i => (vv i).uncurry) v.uncurry z) :
    TendsCAt n l (fun i => dRescaled (uu i) (vv i)) (dRescaled u v) z := by
  have hd : ContDiffAt ℝ (n+1) decode (u.uncurry z) := decode_cd contDiffAt_id
  exact ((hu.post (hd.fderiv_right le_rfl)).clm_apply hv).clm ten

theorem tendsCAt_strip
    (hn : n ≤ ∞) (hx : x ∈ X)
    (hu : NeedI x → TendsCAt n l (fun i => (uu i).uncurry) u.uncurry (toI x))
    (hv : NeedE x → TendsCAt n l (fun i => (vv i).uncurry) v.uncurry (toF x)) :
    TendsCAt n l (fun i => strip (uu i) (vv i)) (strip u v) x :=
  tendsCAt_glue hn hx metricFrame_cd metricFrame_det
    (fun h => tendsCAt_rescaled (hu h)) (fun h => tendsCAt_rescaled (hv h))

end Limits

end Mantle

variable {g : Fabric} {u' v' : RunG}

section Limits

variable {ι : Type*} {l : Filter ι} {gg : ι → Fabric} {uu vv uu' vv' : ι → RunG}

theorem tendsCAt_plant
    (hn : n ≤ ∞) (hx : x ∈ X)
    (hg : TendsCAt n l gg g x)
    (hu : NeedI x → TendsCAt n l (fun i => (uu i).uncurry) u.uncurry (toI x))
    (hv : NeedE x → TendsCAt n l (fun i => (vv i).uncurry) v.uncurry (toF x))
    (hu' : NeedI x → TendsCAt n l (fun i => (uu' i).uncurry) u'.uncurry (toI x))
    (hv' : NeedE x → TendsCAt n l (fun i => (vv' i).uncurry) v'.uncurry (toF x)) :
    TendsCAt n l (fun i => plant (gg i) (uu i) (vv i) (uu' i) (vv' i)) (plant g u v u' v') x := by
  unfold plant
  exact hg.add ((tendsCAt_strip hn hx hu' hv').sub (tendsCAt_strip hn hx hu hv))

theorem tendsCOn_plant
    (hn : n ≤ ∞)
    (hg : TendsCOn n l gg g X)
    (hu : TendsCOn n l (fun i => (uu i).uncurry) u.uncurry univ)
    (hv : TendsCOn n l (fun i => (vv i).uncurry) v.uncurry univ)
    (hu' : TendsCOn n l (fun i => (uu' i).uncurry) u'.uncurry univ)
    (hv' : TendsCOn n l (fun i => (vv' i).uncurry) v'.uncurry univ) :
    TendsCOn n l (fun i => plant (gg i) (uu i) (vv i) (uu' i) (vv' i)) (plant g u v u' v') X := by
  intro x hx
  exact tendsCAt_plant hn hx (hg x hx)
    (fun _ => hu _ (mem_univ _))
    (fun _ => hv _ (mem_univ _))
    (fun _ => hu' _ (mem_univ _))
    (fun _ => hv' _ (mem_univ _))

theorem contDiffAt_plant
    (hn : n ≤ ∞) (hx : x ∈ X)
    (hg : ContDiffAt ℝ n g x)
    (hu : NeedI x → ContDiffAt ℝ n u.uncurry (toI x))
    (hv : NeedE x → ContDiffAt ℝ n v.uncurry (toF x))
    (hu' : NeedI x → ContDiffAt ℝ n u'.uncurry (toI x))
    (hv' : NeedE x → ContDiffAt ℝ n v'.uncurry (toF x)) :
    ContDiffAt ℝ n (plant g u v u' v') x := by
  exact (tendsCAt_plant (l := pure ()) (uu := fun _ => u) (vv := fun _ => v)
    (uu' := fun _ => u') (vv' := fun _ => v') hn hx hg.tendsCAt
    (fun h => (hu h).tendsCAt)
    (fun h => (hv h).tendsCAt)
    (fun h => (hu' h).tendsCAt)
    (fun h => (hv' h).tendsCAt)).contDiffAt

theorem contDiffOn_plant
    (hn : n ≤ ∞)
    (hg : ContDiffOn ℝ n g X)
    (hu : ContDiff ℝ n u.uncurry)
    (hv : ContDiff ℝ n v.uncurry)
    (hu' : ContDiff ℝ n u'.uncurry)
    (hv' : ContDiff ℝ n v'.uncurry) :
    ContDiffOn ℝ n (plant g u v u' v') X := by
  intro x hx
  exact (contDiffAt_plant hn hx (hg.contDiffAt (isOpen_X.mem_nhds hx))
    (fun _ => hu.contDiffAt)
    (fun _ => hv.contDiffAt)
    (fun _ => hu'.contDiffAt)
    (fun _ => hv'.contDiffAt)).contDiffWithinAt

theorem tendsCAt_dPlant
    (hn : n ≤ ∞) (hx : x ∈ X)
    (hu : NeedI x → TendsCAt n l (fun i => (uu i).uncurry) u.uncurry (toI x))
    (hv : NeedE x → TendsCAt n l (fun i => (vv i).uncurry) v.uncurry (toF x))
    (hu' : NeedI x → TendsCAt n l (fun i => (uu' i).uncurry) u'.uncurry (toI x))
    (hv' : NeedE x → TendsCAt n l (fun i => (vv' i).uncurry) v'.uncurry (toF x)) :
    TendsCAt n l (fun i => dPlant (uu i) (vv i) (uu' i,vv' i)) (dPlant u v (u',v')) x := by
  unfold dPlant
  exact tendsCAt_glue hn hx metricFrame_cd metricFrame_det
    (fun h => tendsCAt_dRescaled (hu h) (hu' h))
    (fun h => tendsCAt_dRescaled (hv h) (hv' h))

theorem tendsCOn_dPlant
    (hn : n ≤ ∞)
    (hu : TendsCOn n l (fun i => (uu i).uncurry) u.uncurry univ)
    (hv : TendsCOn n l (fun i => (vv i).uncurry) v.uncurry univ)
    (hu' : TendsCOn n l (fun i => (uu' i).uncurry) u'.uncurry univ)
    (hv' : TendsCOn n l (fun i => (vv' i).uncurry) v'.uncurry univ) :
    TendsCOn n l (fun i => dPlant (uu i) (vv i) (uu' i,vv' i)) (dPlant u v (u',v')) X := by
  intro x hx
  exact tendsCAt_dPlant hn hx
    (fun _ => hu _ (mem_univ _))
    (fun _ => hv _ (mem_univ _))
    (fun _ => hu' _ (mem_univ _))
    (fun _ => hv' _ (mem_univ _))

theorem contDiffAt_dPlant
    (hn : n ≤ ∞) (hx : x ∈ X)
    (hu : NeedI x → ContDiffAt ℝ n u.uncurry (toI x))
    (hv : NeedE x → ContDiffAt ℝ n v.uncurry (toF x))
    (hu' : NeedI x → ContDiffAt ℝ n u'.uncurry (toI x))
    (hv' : NeedE x → ContDiffAt ℝ n v'.uncurry (toF x)) :
    ContDiffAt ℝ n (dPlant u v (u',v')) x := by
  exact (tendsCAt_dPlant (l := pure ()) (uu := fun _ => u) (vv := fun _ => v)
    (uu' := fun _ => u') (vv' := fun _ => v') hn hx
    (fun h => (hu h).tendsCAt)
    (fun h => (hv h).tendsCAt)
    (fun h => (hu' h).tendsCAt)
    (fun h => (hv' h).tendsCAt)).contDiffAt

theorem contDiffOn_dPlant
    (hn : n ≤ ∞)
    (hu : ContDiff ℝ n u.uncurry)
    (hv : ContDiff ℝ n v.uncurry)
    (hu' : ContDiff ℝ n u'.uncurry)
    (hv' : ContDiff ℝ n v'.uncurry) :
    ContDiffOn ℝ n (dPlant u v (u',v')) X := by
  intro x hx
  exact (contDiffAt_dPlant hn hx
    (fun _ => hu.contDiffAt)
    (fun _ => hv.contDiffAt)
    (fun _ => hu'.contDiffAt)
    (fun _ => hv'.contDiffAt)).contDiffWithinAt

@[simp] theorem plant_origin (g u v u' v') :
    plant g u v u' v' 0 = g 0 := by
  simp [plant, strip, glue_origin]

@[simp] theorem dPlant_origin (u v h) :
    dPlant u v h 0 = 0 := by
  unfold dPlant
  exact glue_origin ..

theorem isCd_plant
    (hn : n ≤ ∞) (hg : IsCd n g)
    (hu : ContDiff ℝ n u.uncurry)
    (hv : ContDiff ℝ n v.uncurry)
    (hu' : ContDiff ℝ n u'.uncurry)
    (hv' : ContDiff ℝ n v'.uncurry) :
    IsCd n (plant g u v u' v') :=
  ⟨(plant_origin ..).trans hg.at_zero, fun hx =>
    contDiffAt_plant hn hx (hg.contDiffAt hx)
      (fun _ => hu.contDiffAt) (fun _ => hv.contDiffAt)
      (fun _ => hu'.contDiffAt) (fun _ => hv'.contDiffAt)⟩

theorem isCd_dPlant
    (hn : n ≤ ∞)
    (hu : ContDiff ℝ n u.uncurry)
    (hv : ContDiff ℝ n v.uncurry)
    (hu' : ContDiff ℝ n u'.uncurry)
    (hv' : ContDiff ℝ n v'.uncurry) :
    IsCd n (dPlant u v (u',v')) :=
  ⟨dPlant_origin .., fun hx =>
    (contDiffOn_dPlant hn hu hv hu' hv').contDiffAt (isOpen_X.mem_nhds hx)⟩

end Limits

namespace Mantle

theorem plus_tx (z : Z) (t : ℝ) :
    z + tx t 0 = tx (z 0 + t) (sp z) := by
  rw [← tx_sp z, ← tx_add, add_zero, tx_zero, sp_tx]

theorem uncurry_shift {α : Type*} {w w' : Ground α} {P : ℝ}
    (hw : ∀ t, w (t + P) = w' t) (z : Z) :
    w.uncurry (z + tx P 0) = w'.uncurry z := by
  rw [plus_tx, Ground.uncurry_tx, hw]
  rfl

theorem glue_shift {F : Frames} {a b a' b' : Fabric} (k : ℤ)
    (hf : ∀ c z t, F c (z + tx t 0) = F c z)
    (ha : ∀ z, a (z + tx (-shift k) 0) = a' z)
    (hb : ∀ z, b (z + tx (shift k) 0) = b' z)
    (x : Z) :
    glue F (a,b) (dy k x) = glue F (a',b') x := by
  by_cases hx : x = 0
  · rw [hx, dy_of_zero, glue_origin, glue_origin]
  rw [glue_apply, glue_apply]
  have hw : west (dy k x) = west x := mask_dy k x
  have he : east (dy k x) = east x := by
    rw [east, Pi.sub_apply, Pi.sub_apply, hw, indicator_of_mem (show dy k x ∈ X from
      (dy_eq_zero k).not.mpr hx), indicator_of_mem (show x ∈ X from hx)]
  rw [hw, he]
  apply congrArg₂ (· + ·)
  · by_cases hd : x ∈ domI
    · rw [dy, ← exp_shift, toI_exp_smul hd, sub_eq_add_neg, ← plus_tx, hf]
      dsimp only
      rw [ha]
    · have hw0 : west x = 0 :=
        ((west_support hx).resolve_right fun h => hd h.1).eq_of_nhds
      rw [hw0, zero_smul, zero_smul]
  · by_cases hd : x ∈ domD
    · rw [dy, ← exp_shift, toF_exp_smul hd, ← plus_tx, hf]
      dsimp only
      rw [hb]
    · have he0 : east x = 0 :=
        ((east_support hx).resolve_right fun h => hd h.1).eq_of_nhds
      rw [he0, zero_smul, zero_smul]

theorem rescaled_shift {P : ℝ}
    (hu : ∀ t, u (t + P) = u' t) (z) :
    rescaled u (z + tx P 0) = rescaled u' z := by
  rw [rescaled, rescaled, uncurry_shift hu]

theorem dRescaled_shift {P : ℝ}
    (hu : ∀ t, u (t + P) = u' t)
    (hv : ∀ t, v (t + P) = v' t) (z) :
    dRescaled u v (z + tx P 0) = dRescaled u' v' z := by
  simp only [dRescaled, LinearMap.coe_mk, AddHom.coe_mk, uncurry_shift hu, uncurry_shift hv]

theorem echo_strip {p : ℕ}
    (hu : Function.Periodic u (shift p))
    (hv : Function.Periodic v (shift p)) :
    Echo p (strip u v) :=
  glue_shift p metricFrame_shift (rescaled_shift hu.neg) (rescaled_shift hv)

end Mantle

variable {p : ℕ}

theorem echo_plant
    (hg : Echo p g)
    (hu : Function.Periodic u (shift p))
    (hv : Function.Periodic v (shift p))
    (hu' : Function.Periodic u' (shift p))
    (hv' : Function.Periodic v' (shift p)) :
    Echo p (plant g u v u' v') := by
  intro x
  simp only [plant, Pi.add_apply, Pi.sub_apply]
  rw [hg x, echo_strip hu hv x, echo_strip hu' hv' x]

theorem dPlant_shift {du' dv' : RunG} (k : ℤ)
    (hu : ∀ t, u (t + -shift k) = u' t)
    (hv : ∀ t, v (t + shift k) = v' t)
    (hd : ∀ t, du (t + -shift k) = du' t)
    (hd' : ∀ t, dv (t + shift k) = dv' t)
    (x : Z) :
    dPlant u v (du,dv) (dy k x) = dPlant u' v' (du',dv') x := by
  unfold dPlant
  exact glue_shift _ metricFrame_shift
    (dRescaled_shift hu hd) (dRescaled_shift hv hd') _

theorem echo_dPlant
    (hu : Function.Periodic u (shift p))
    (hv : Function.Periodic v (shift p))
    (hu' : Function.Periodic u' (shift p))
    (hv' : Function.Periodic v' (shift p)) :
    Echo p (dPlant u v (u',v')) :=
  dPlant_shift _ hu.neg hv hu'.neg hv'

/-! ## Periods and gauge identities -/

section Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem pd_shift (f : Z → E) (a : Z) (i) :
    pd i (fun z => f (z + a)) = fun z => pd i f (z + a) := by
  funext z
  rw [pd, pd, fderiv_comp_add_right]

private theorem j1_shift (f : Z → E) (a) :
    j1 f (z+a) = j1 (fun y => f (y+a)) z :=
  Prod.ext rfl (funext fun i => congrFun (pd_shift f a i).symm _)

private theorem j2_shift (f : Z → E) (a) :
    j2 f (z+a) = j2 (fun y => f (y+a)) z := by
  refine Prod.ext (j1_shift f a) ?_
  funext i j
  change pd i (pd j f) (z+a) = pd i (pd j _) z
  rw [pd_shift, pd_shift]

end Time

section Shift

variable {P : ℝ} (c : Ch)

private theorem theta_shift (g : G) (z : Z) (P : ℝ) :
    theta (seam c (z + tx P 0)) g = 2 * (c.sgn * P) + theta (seam c z) g := by
  simp only [theta, seam, scaleLog_shift]
  ring

variable (hu : ∀ t, u (t + P) = v t)
include hu

theorem gland_shift :
    (fun z => gland c u (z + tx P 0)) = Real.exp (2 * (c.sgn * P)) • gland c v := by
  funext z
  simp only [gland, phys, uncurry_shift hu, theta_shift, Pi.smul_apply,
    Real.exp_add, mul_smul]

theorem dGland_shift (hd : ∀ t, du (t + P) = dv t) :
    (fun z => dGland c u du (z + tx P 0)) =
      Real.exp (2 * (c.sgn * P)) • dGland c v dv := by
  funext z
  simp only [dGland, uncurry_shift hu, uncurry_shift hd, theta_shift, Pi.smul_apply,
    Real.exp_add, mul_smul]

theorem weft_shift (hg : Reduced.Good (v.uncurry z)) :
    weft c u (z + tx P 0) = weft c v z := by
  unfold weft
  rw [j2_shift, gland_shift c hu, j2_smul,
    ein_smul (z := j2 (gland c v) z) (Real.exp_ne_zero _) (gland_det c hg), mul_zero]

omit hu in
private theorem dein_shift {r : ℝ} (hr : r ≠ 0) {p : Jet2 G}
    (hg : (mat p.1.1).det ≠ 0) (q : Jet2 G) :
    fderiv ℝ (ein 0) (r • p) (r • q) = fderiv ℝ (ein 0) p q := by
  have he : ContDiffAt ℝ 1 (ein 0) (r • p) :=
    ein_cd contDiffAt_const contDiffAt_id (det_ne_smul hr hg)
  have hd : (fun a => ein 0 (r • a)) =ᶠ[𝓝 p] ein 0 := by
    filter_upwards [eventually_det_ne (p := fun a : Jet2 G => a.1.1)
      (continuous_fst.fst.tendsto p) hg] with a ha
    rw [ein_smul hr ha, mul_zero]
  have hc := (he.differentiableAt one_ne_zero).hasFDerivAt.comp p
    ((hasFDerivAt_id p).const_smul r)
  rw [← hd.fderiv_eq]
  exact DFunLike.congr_fun hc.fderiv.symm q

theorem dWeft_shift (hd : ∀ t, du (t + P) = dv t) (hg : Reduced.Good (v.uncurry z)) :
    dWeft c u du (z + tx P 0) = dWeft c v dv z := by
  unfold dWeft
  rw [j2_shift, gland_shift c hu, j2_smul, j2_shift,
    dGland_shift c hu hd, j2_smul]
  exact dein_shift (p := j2 (gland c v) z) (Real.exp_ne_zero _) (gland_det c hg) _

theorem rip_shift {f g : RunG} (h : ∀ t, f (t + P) = g t) (z) :
    rip c u f (z + tx P 0) = rip c v g z := by
  unfold rip
  rw [j1_shift, gland_shift c hu, j1_smul, j1_shift, funext (uncurry_shift h)]
  unfold dvg
  rw [chr_metric_smul (Real.exp_ne_zero _)]

theorem drape_shift {a b : Ground Z} (h : ∀ t, a (t + P) = b t) (z) :
    drape c u a (z + tx P 0) = drape c v b z := by
  unfold drape
  rw [uncurry_shift hu, theta_shift, Real.exp_add,
    j1_shift, gland_shift c hu, j1_smul, j1_shift, funext (uncurry_shift h),
    lie_smul_left, _root_.mul_inv_rev, mul_smul, inv_smul_smul₀ (Real.exp_ne_zero _)]

end Shift

section Bianchi
variable [GeometryAPI] {c : Ch}

theorem weft_bianchi {f : RunG}
    (hz : z ∈ closure (interior s))
    (hu : ContDiffAt ℝ 3 u.uncurry z) (hg : Reduced.Good (u.uncurry z))
    (hf : ContDiffAt ℝ 1 f.uncurry z)
    (he : EqOn (weft c u) f.uncurry s) :
    rip c u f z = 0 := by
  rw [rip, ← j1_closure (weft_cd c hu hg) hf hz he]
  unfold weft
  exact dvg_ein (gland_cd c hu) (gland_det c hg) _

theorem dWeft_bianchi {f : RunG}
    (hz : z ∈ closure (interior s))
    (hu : ContDiffAt ℝ 3 u.uncurry z)
    (hd : ContDiffAt ℝ 3 du.uncurry z)
    (hg : Reduced.Good (u.uncurry z))
    (hf : ContDiffAt ℝ 1 f.uncurry z)
    (hv : weft c u z = 0)
    (he : EqOn (dWeft c u du) f.uncurry s) :
    rip c u f z = 0 := by
  rw [rip, ← j1_closure (dWeft_cd c hu hd hg) hf hz he]
  have h := dvg_fderiv_ein (gland_cd c hu) (dGland_cd c hu hd) (gland_det c hg) 0
  unfold weft at hv
  unfold dWeft
  rwa [hv, mulVec_zero, add_zero] at h

/-- Infinitesimal action is in the kernel in vacuum. -/
theorem drape_vacuum {a : Ground Z}
    (hz : z ∈ closure (interior s))
    (hu : ContDiffAt ℝ 4 u.uncurry z)
    (ha : ContDiffAt ℝ 4 a.uncurry z)
    (hd : ContDiffAt ℝ 2 du.uncurry z)
    (hg : Reduced.Good (u.uncurry z))
    (hv : EqOn (weft c u) 0 s)
    (he : EqOn du.uncurry (drape c u a) s) :
    dWeft c u du z = 0 := by
  have hc : ContinuousAt (dWeft c u du) z :=
    (dWeft_cd c (n := 0) (hu.of_le (by decide)) hd hg).continuousAt
  have hy := hu.continuousAt.eventually (isOpen_good.mem_nhds hg)
  have h := (mem_closure_iff_frequently.mp hz).and_eventually
    ((hu.eventually (by decide)).and ((ha.eventually (by decide)).and hy))
  refine tendsto_nhds_unique_of_frequently_eq hc tendsto_const_nhds (h.mono ?_)
  rintro x ⟨hx, hu', ha', hg'⟩
  have hs := mem_interior_iff_mem_nhds.mp hx
  have he' : dGland c u du =ᶠ[𝓝 x]
      (fun y => lie (j1 (gland c u) y) (j1 a.uncurry y)) :=
    mem_of_superset (inter_mem hs (hu'.continuousAt (isOpen_good.mem_nhds hg')))
      fun _ ht => (eq_drape_iff c ht.2).mp (he ht.1)
  rw [dWeft, j2_congr he']
  apply fderiv_ein_lie (gland_cd c hu') ha' (gland_det c hg')
  unfold weft at hv
  exact mem_of_superset hs (fun _ ht => hv ht)

end Bianchi

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
