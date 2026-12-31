module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Background comparisons

The coefficients in normalized variables, including their first time
derivative (divided by mass), depend smoothly on a compact set of
parameters. These include two jets of the bar metric at annulus and
long time scale. We give the comparison theory under `Shape`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Calculator Ultra.Grow
open Filter Topology
open Cal (SmoothNear)
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Ultra

theorem R_sq (x : X3) : (R x)^2 = 1 + x ⬝ᵥ x := Real.sq_sqrt (sqR_pos _).le

theorem rad_sq (x : X3) : (rad x)^2 = x ⬝ᵥ x :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem rad_smul {c : ℝ} (h : 0 ≤ c) (x) : rad (c • x) = c * rad x := by
  rw [rad, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h, rad]

theorem smooth_rad {x} (h : 0 < rad x) : SmoothNear rad x := by
  unfold rad dotProduct
  bill_track
  change x ⬝ᵥ x ≠ 0
  rw [← rad_sq]; positivity

def factor (q : ℝ) (x : X3) := 1 + q / (2 * rad x)

def site (m c : ℝ) (g : X4 → M4) : Scene :=
  ⟨m,-3*m^2,fun x => (factor c x)⁻¹,g⟩

def af := site 0 1 schwarz
def hyp (m : ℝ) := site m 0 (hyper m)
def Data.scene (d : Data) (θ : X4) := site d.m 1 (d.atAngle d.gBar θ)

abbrev Tag := ℝ × Jet Plate × Plate

def Slide (m : ℝ) (x : X4) (t : ℝ) := tx (x 0 + t/m) (sp x)

@[simp] theorem Slide_zero (m x) : Slide m x 0 = x := by simp [Slide]

def Scene.tag (s : Scene) (a : ℝ) (x : X4) : Tag :=
  ((s.tab x).1, s.double x, fderiv ℝ (fun t => s.plate (Slide a x t)) 0 1)

/-- Parameters: direction, inverse radius parameter (or zero),
squared mass-radius, and relative spatial/time scale. -/
abbrev Prism := X3 × ℝ × ℝ × ℝ

def dir (x : X3) := (R x)⁻¹ • x

def prism (m c a : ℝ) (x : X3) : Prism :=
  (dir x, c / R x, (m*R x)^2, a*R x)

def scan (a : ℝ) (x y : X4) := x + tx (y 0 / a) (R (sp x) • sp y)
def readoutG (a : ℝ) (x : X4) (g : X4 → M4) (y : X4) := g (scan a x y)
def strip (a : ℝ) (x : X4) (g : X4 → M4) := jet (jet (readoutG a x g)) 0

@[simp] theorem scan_zero (a x) : scan a x 0 = x := by
  have e : tx 0 (0:X3) = 0 := tx_sp (0:X4)
  simp [scan, show sp (0:X4) = 0 from rfl, e]

theorem smooth_readoutG (a) {x g} (h : SmoothNear g x) : SmoothNear (readoutG a x g) 0 := by
  have e : SmoothNear g (scan a x 0) := by simpa
  refine e.comp ?_
  unfold scan
  bill_track

namespace Prism
open scoped TensorRing.Gen
variable {m c a : ℝ} {x : X4}

def depth (p : Prism) : ℝ := 1 - p.2.2.1/4 * (p.1 ⬝ᵥ p.1)
def speed (p : Prism) : X4 := tx (p.2.2.2*depth p) (fun _ => depth p)
def move (p : Prism) (t : ℝ) (y : X4) : X4 := fun i => t * axis 0 i + speed p i * y i

/-- Wall ratio and smearing weight from parameters. -/
def paint (r : Prism × X4) : ℝ × ℝ :=
  let p := r.1
  let v := sp r.2
  (1-p.2.2.1/4*(2*(p.1 ⬝ᵥ v)+depth p*(v ⬝ᵥ v)),
   (factor p.2.1 (p.1+depth p • v))⁻¹)

theorem depth_prism (m c a z₀) : depth (prism m c a z₀) = z m z₀ := by
  bill_entries [depth, prism, dir, z, dotProduct]
  tensor_ring! [mul_inv_cancel₀ (r_pos z₀).ne']

theorem focused_sp (m : ℝ) (x y : X4) :
    sp (focus (ℓ m (sp x)) x y) =
    R (sp x) • (dir (sp x) + z m (sp x) • sp y) := by
  rw [smul_add, dir, smul_smul, mul_inv_cancel₀ (r_pos _).ne', one_smul, smul_smul]
  rfl

theorem factor_scale {r : ℝ} (hr : 0 ≤ r) (q v) :
    factor q (r • v) = factor (q / r) v := by
  rw [factor, rad_smul hr, factor, div_div]
  ring

theorem paint_prism (m c a x y) :
    paint (prism m c a (sp x), y) =
    (wall m (sp x) (sp y),
     (factor c (sp (focus (ℓ m (sp x)) x y)))⁻¹) := by
  rw [focused_sp, factor_scale (r_pos _).le]
  simp only [paint, depth_prism]
  refine Prod.ext ?_ rfl
  bill_entries [prism, dir, dotProduct, wall, ℓ]
  tensor_ring! [mul_inv_cancel₀ (r_pos (sp x)).ne']

theorem scan_move (ha : a ≠ 0) (m c x t y) :
    scan a x (move (prism m c a (sp x)) t y) =
    focus (ℓ m (sp x)) (Slide a x t) y := by
  ext i
  cases i using Fin.cases <;>
    bill_entries [scan, sp, move, speed, axis, Pi.single_eq_same,
      Pi.single_eq_of_ne (Fin.succ_ne_zero _), depth_prism, focus, Slide, ℓ] <;>
    bill_entries [prism] <;> field_simp
  ring

theorem profile_site (ha : a ≠ 0) (m c x t g y) :
    (site m c g).profile (Slide a x t) y =
    let p := prism m c a (sp x)
    ((paint (p,y)).1, (paint (p,y)).2, readoutG a x g (move p t y)) := by
  have e : sp (Slide a x t) = sp x := sp_tx ..
  simp only [Scene.profile, Scene.ink, Scene.L, site, e, paint_prism, readoutG, scan_move ha]
  have e' : sp (focus (ℓ m (sp x)) (Slide a x t) y) =
      sp (focus (ℓ m (sp x)) x y) := by
    ext
    simp [focus, Slide, sp]
  rw [e']

@[bill_rule] theorem smooth_depth (p) : SmoothNear depth p := by
  unfold depth dotProduct; bill_track

@[bill_rule] theorem smooth_speed (p) : SmoothNear speed p := by
  unfold speed; bill_track

def Center (p : Prism) : Prop := 0 < rad p.1 ∧ factor p.2.1 p.1 ≠ 0

theorem smooth_paint {p} (h : Center p) : SmoothNear paint (p,0) := by
  unfold paint factor dotProduct
  bill_track [smooth_rad]
  all_goals simp only [show sp (0:X4) = 0 from rfl, smul_zero, add_zero]
  · exact h.1
  · exact mul_ne_zero two_ne_zero h.1.ne'
  · exact h.2

def showPlate (r : Prism × X4 × Jet M4) : Plate :=
  let p := r.1
  let y := r.2.1
  let j := r.2.2
  (((paint (p,y)).1,(paint (p,y)).2,j.1),
   fun i =>
     let d := fderiv ℝ paint (p,y) (0,axis i)
     (d.1,d.2,speed p i • j.2 i))

abbrev Window := Prism × Jet (Jet M4)

/-- Reconstruction of the tag, including time velocity. -/
def projectTag (u : Window) : Tag :=
  let r := (u.1, (0:X4), u.2.1)
  (-3*u.1.2.2.1,
    (showPlate r, fun i =>
      fderiv ℝ showPlate r (0,axis i,speed u.1 i • u.2.2 i)),
    fderiv ℝ showPlate r (0,0,u.2.2 0))

@[bill_rule]
theorem smooth_showPlate {r} (h : SmoothNear paint (r.1,r.2.1)) : SmoothNear showPlate r := by
  unfold showPlate; bill_track

theorem smooth_tag {u} (h : Center u.1) : SmoothNear projectTag u := by
  have a := smooth_paint h
  unfold projectTag; bill_track

theorem track_move (p t y i) :
    Track (move p t) y (axis i) (move p t y) (speed p i • axis i) := by
  unfold move; bill_track
  ext j
  by_cases h : j = i <;> simp [axis,h]

theorem track_moveT (p) : Track (fun t => move p t 0) 0 1 0 (axis 0) := by
  unfold move; bill_track <;> simp
  rfl

def windowField (p : Prism) (f : X4 → M4) (t : ℝ) (y : X4) : Ink :=
  ((paint (p,y)).1, (paint (p,y)).2, f (move p t y))

theorem jet_window {p f t y} (h : SmoothNear paint (p,y)) (k : SmoothNear f (move p t y)) :
    jet (windowField p f t) y = showPlate (p,y,jet f (move p t y)) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change step _ _ _ = _
  unfold windowField
  bill_diff [track_move]
  rw [map_smul]
  rfl

theorem jj_window {p f} (h : Center p) (k : SmoothNear f 0) :
    (jet (jet (windowField p f 0)) 0, fderiv ℝ (fun t => jet (windowField p f t) 0) 0 1) =
    (projectTag (p,jet (jet f) 0)).2 := by
  have a := smooth_paint h
  have z : move p 0 0 = 0 := (track_moveT p).val
  refine Prod.ext ?_ ?_
  · have e : Tendsto (move p 0) (𝓝 0) (𝓝 0) := by
      simpa only [z] using (track_move p 0 0 0).smooth.continuousAt.tendsto
    have id : jet (windowField p f 0) =ᶠ[𝓝 0] fun y =>
        showPlate (p,y,jet f (move p 0 y)) := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually a.eventually,
        e.eventually k.eventually] with y ha hk using jet_window ha hk
    dsimp only
    rw [jet_congr id]
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [jet,z]; rfl
    · have t : Track (move p 0) 0 (axis i) 0 (speed p i • axis i) :=
        (track_move ..).change z rfl
      change step _ _ _ = _
      bill_diff
      rw [map_smul]
      rfl
  · have t := track_moveT p
    have e : Tendsto (fun r => move p r 0) (𝓝 0) (𝓝 0) := by
      simpa only [z] using t.smooth.continuousAt.tendsto
    refine (step_congr ((e.eventually k.eventually).mono fun _ g => jet_window a g)).trans ?_
    bill_diff
    rfl

def pane (m c a : ℝ) (g : X4 → M4) (x : X4) : Window :=
  (prism m c a (sp x), strip a x g)

theorem project_pane (ha : a ≠ 0) (hp : Center (prism m c a (sp x)))
    {g} (hg : SmoothNear g x) :
    (site m c g).tag a x = projectTag (pane m c a g x) := by
  have e (t) : (site m c g).profile (Slide a x t) =
      windowField (prism m c a (sp x)) (readoutG a x g) t :=
    funext (profile_site ha m c x t g)
  refine Prod.ext ?_ ?_
  · simp only [Scene.tag, Scene.tab, site, pane, projectTag, prism]
    ring
  · have z := e 0
    rw [Slide_zero] at z
    simp only [Scene.tag, Scene.double, Scene.plate, e, z]
    exact jj_window hp (smooth_readoutG a hg)
end Prism

/-! ## Diagonal models -/

def roundG (n b : ℝ) : M4 := Matrix.diagonal (tx (-n^2) (fun _ => b))

theorem round_state (n b : ℝ) : roundG n b = metric (b • (1:M3),n,0) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [roundG, Matrix.diagonal_apply, Matrix.one_apply, metric]
  exact fun h => False.elim (Fin.succ_ne_zero _ h.symm)

theorem round_chart {n b} (hn : 0 < n) (hb : b ≠ 0) : Chart (roundG n b) := by
  rw [round_state]
  exact Proper.chart ⟨det_smul_ne hb (by simp), hn⟩

variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

@[bill_rule]
theorem smooth_roundG {n b : E → ℝ} {x}
    (h : SmoothNear n x) (k : SmoothNear b x) :
    SmoothNear (fun y => roundG (n y) (b y)) x := by
  simp only [round_state]
  bill_track

theorem rad_cont : Continuous rad := by
  unfold rad dotProduct
  fun_prop

theorem norm_le_rad (x) : ‖x‖ ≤ rad x := by
  unfold rad
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem rad_nonneg (x) : 0 ≤ rad x := Real.sqrt_nonneg _

theorem rad_le_R (x) : rad x ≤ R x := Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)

theorem R_sq' (x) : (R x)^2 = 1 + (rad x)^2 := by rw [R_sq, rad_sq]

theorem one_le_R (x) : 1 ≤ R x := by
  nlinarith only [R_sq' x, r_pos x, sq_nonneg (rad x)]

theorem edge_large : 1.5 < edge := by
  unfold edge
  nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 3 from by norm_num), Real.sqrt_nonneg 3]

theorem z_eq (m x) : z m x = 1 - (m*rad x)^2/4 := by rw [z,mul_pow,rad_sq]; ring

theorem z_le_one (m x) : z m x ≤ 1 := by
  rw [z_eq]; exact sub_le_self _ (by positivity)

theorem dil_range {m x} (hp : 0 ≤ m) (h : m ≤ 1) (hz : 0 ≤ z m x) :
    m * R x ∈ Set.Icc (0:ℝ) 3 := by
  have pp := mul_nonneg hp (r_pos x).le
  refine ⟨pp, le_of_sq_le_sq ?_ (by norm_num)⟩
  rw [z_eq] at hz
  rw [mul_pow, R_sq']
  nlinarith only [hz,h,hp]

namespace Prism
open scoped Ultra.Auction

def box : Set Prism := ({v | 0.6 ≤ rad v} ∩ Metric.closedBall 0 1) ×ˢ
  (Set.Icc 0 1 ×ˢ (Set.Icc 0 9 ×ˢ Set.Icc 0 3))

theorem compact : IsCompact box :=
  ((isCompact_closedBall ..).inter_left (isClosed_le continuous_const rad_cont)).prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

theorem box_factor {p} (h : p ∈ box) :
    0 < rad p.1 ∧ 0 < factor p.2.1 p.1 ∧ factor p.2.1 p.1 < 2 := by
  have r : 0.6 ≤ rad p.1 := h.1.1
  unfold factor
  aprice [r,h.2.1.1,h.2.1.2]

theorem box_prism {m c a x}
    (hx : 1.5 < rad x) (hm : m*R x ∈ Set.Icc (0:ℝ) 3)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (ha : a*R x ∈ Set.Icc (0:ℝ) 3) :
    prism m c a x ∈ box := by
  have r := r_pos x
  have e : rad (dir x) = rad x / R x := by
    rw [dir, rad_smul (by positivity), div_eq_inv_mul]
  refine ⟨⟨?_, ?_⟩, ⟨div_nonneg hc.1 r.le,
    (div_le_one r).mpr (hc.2.trans (one_le_R x))⟩,
    ⟨sq_nonneg _, ?_⟩,ha⟩
  · change 0.6 ≤ rad (dir x)
    rw [e, le_div_iff₀ r]
    refine le_of_sq_le_sq ?_ (rad_nonneg _)
    rw [mul_pow, R_sq']
    nlinarith only [hx]
  · change dir x ∈ _
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_le_rad (dir x)).trans ?_
    rw [e]; exact (div_le_one r).mpr (rad_le_R _)
  · exact (pow_le_pow_left₀ hm.1 hm.2 2).trans (by norm_num)

theorem box_center {p} (h : p ∈ box) : Center p :=
  ⟨(box_factor h).1, (box_factor h).2.1.ne'⟩

def template (p : Prism) (y : X4) : M4 :=
  let v := p.1 + sp y
  let u := factor p.2.1 v
  roundG ((2-u) / u * (1+p.2.2.1/4 * (v ⬝ᵥ v))) (u^4)

def pane0 (p : Prism) : Window := (p, jet (jet (template p)) 0)

theorem smooth_family_jet {f : E → X4 → F} {p}
    (h : SmoothNear (fun q : E × X4 => f q.1 q.2) p) :
    SmoothNear (fun q : E × X4 => jet (f q.1) q.2) p := by
  have h₁ : SmoothNear
      (fun q : E × X4 => fderiv ℝ (f q.1) q.2) p := by
    refine smooth_partial (f := fun q : E × X4 => f q.1) ?_ (by bill_track)
    refine h.comp (x := (p,p.2)) (g := fun p : (E × X4) × X4 => (p.1.1,p.2)) ?_
    bill_track
  unfold jet; bill_track

theorem smooth_template {p} (h : Center p) :
    SmoothNear (fun r : Prism × X4 => template r.1 r.2) (p,0) := by
  unfold template factor dotProduct
  bill_track [smooth_rad]
  all_goals simp only [show sp (0:X4) = 0 from rfl, add_zero]
  · exact h.1
  · exact mul_ne_zero two_ne_zero h.1.ne'
  · exact h.2

theorem smooth_pane0 {p} (h : Center p) : SmoothNear pane0 p := by
  have e := smooth_family_jet (f := fun p => jet (template p))
    (smooth_family_jet (smooth_template h))
  have a : SmoothNear (fun p => jet (jet (template p)) 0) p :=
    e.comp (g := fun p => (p,0)) (by bill_track)
  unfold pane0; bill_track

def tag0 (p : Prism) : Tag := projectTag (pane0 p)

theorem smooth_tag0 {p} (h : Center p) : SmoothNear tag0 p :=
  (smooth_tag (u := pane0 p) h).comp (smooth_pane0 h)

theorem nice {p} (h : p ∈ box) : Nice (tag0 p).2.1.1.1 := by
  change Nice ((paint (p,0)).1,(paint (p,0)).2,template p 0)
  simp only [paint, template, show sp (0:X4) = 0 from rfl, add_zero, dotProduct_zero,
    smul_zero, mul_zero, sub_zero]
  obtain ⟨_,f,g⟩ := box_factor h
  refine ⟨one_ne_zero, inv_ne_zero f.ne', round_chart
    (mul_pos (div_pos (sub_pos.mpr g) f) ?_) (pow_ne_zero _ f.ne')⟩
  rw [← rad_sq]
  have h₁ : 0 ≤ p.2.2.1 := h.2.2.1.1
  positivity
end Prism

def Quite (t : Tag) : Prop := Nice t.2.1.1.1

theorem exists_rack :
    ∃ K : Set Tag, IsCompact K ∧ Prism.tag0 '' Prism.box ⊆ interior K ∧
      K ⊆ {t | Quite t} := by
  apply exists_compact_between
  · exact Prism.compact.image_of_continuousOn (fun p hp =>
      (Prism.smooth_tag0 (Prism.box_center hp)).continuousAt.continuousWithinAt)
  · exact isOpen_iff_mem_nhds.mpr (fun t h => continuousAt_snd.fst.fst.fst (Nice.near h))
  · rintro _ ⟨p,h,rfl⟩; exact Prism.nice h

/-- A fixed compact parameter set under the chart condition. -/
def rack := exists_rack.choose

theorem rack_compact : IsCompact rack := exists_rack.choose_spec.1

theorem rack_interior {p} (h : p ∈ Prism.box) : Prism.tag0 p ∈ interior rack :=
  exists_rack.choose_spec.2.1 ⟨p,h,rfl⟩

theorem rack_quite {t} (h : t ∈ rack) : Quite t := exists_rack.choose_spec.2.2 h

theorem scan_sp (a x y) :
    sp (scan a x y) = R (sp x) • (dir (sp x) + sp y) := by
  rw [smul_add, dir, smul_smul, mul_inv_cancel₀ (r_pos _).ne', one_smul]
  ext; simp [scan,sp]

theorem ψ_factor {x} (h : 1.5 ≤ rad x) : ψ x = factor 1 x := by
  rw [ψ,softRad, Real.smoothTransition.one_of_one_le (by linarith), one_mul, factor]
  ring

@[bill_rule] theorem smooth_hyper (m x) : SmoothNear (hyper m) x := by
  change SmoothNear (fun y => roundG (2-z m (sp y)) 1) x
  bill_track

theorem smooth_schwarz {x} (h : 1.5 < rad (sp x)) : SmoothNear schwarz x := by
  have t : SmoothNear (fun y => ψ (sp y)) x := by
    have u : SmoothNear (fun y : X4 => factor 1 (sp y)) x := by
      unfold factor; bill_track [smooth_rad]
      · linarith only [h]
      · apply mul_ne_zero two_ne_zero; linarith only [h]
    apply u.congr
    exact ((rad_cont.continuousAt.comp
      (track_sp x 0).smooth.continuousAt).eventually (lt_mem_nhds h)).mono
        fun _ e => (ψ_factor (le_of_lt e)).symm
  change SmoothNear (fun y => roundG ((2-ψ (sp y))/ψ (sp y)) ((ψ (sp y))^4)) x
  bill_track
  rw [ψ_factor h.le, factor]
  have := rad_nonneg (sp x)
  positivity

theorem jj_congr {f g : X4 → E} {x} (e : f =ᶠ[𝓝 x] g) :
    jet (jet f) x = jet (jet g) x :=
  jet_congr ((eventually_eventually_nhds.mpr e).mono fun _ => jet_congr)

theorem strip_hyp (m a x) :
    strip a x (hyper m) = (Prism.pane0 (prism m 0 a (sp x))).2 := by
  apply jj_congr
  filter_upwards with y
  change roundG _ _ = _
  simp only [Prism.template, prism, scan_sp, factor, z, zero_div, add_zero, one_pow]
  congr 1
  rw [smul_dotProduct,dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

@[bill_rule] theorem smooth_scan (a x y) : SmoothNear (scan a x) y := by
  unfold scan; bill_track

theorem strip_af {x} (h : 1.5 < rad (sp x)) (a) :
    strip a x schwarz = (Prism.pane0 (prism 0 1 a (sp x))).2 := by
  apply jj_congr
  have b : Tendsto (scan a x) (𝓝 0) (𝓝 x) := by
    simpa using (smooth_scan a x 0).continuousAt.tendsto
  filter_upwards [b.eventually
    ((rad_cont.continuousAt.comp (track_sp x 0).smooth.continuousAt).eventually
      (lt_mem_nhds h))] with y hy
  change roundG _ _ = _
  rw [lapseS, ψ_factor (le_of_lt hy), scan_sp, Prism.factor_scale (r_pos _).le]
  simp [Prism.template, prism]

theorem hyp_pane (m a x) :
    Prism.pane m 0 a (hyper m) x = Prism.pane0 (prism m 0 a (sp x)) :=
  Prod.ext rfl (strip_hyp ..)

theorem af_pane {x} (h : 1.5 < rad (sp x)) (a) :
    Prism.pane 0 1 a schwarz x = Prism.pane0 (prism 0 1 a (sp x)) :=
  Prod.ext rfl (strip_af h _)

structure Data.Ready (d : Data) (p : Params) : Prop where
  mass : 0 < d.m
  small : d.m ≤ 1
  time : 0 < d.δ
  regular : Regular d.gBar p (shell d.m)
  compact (x) : x ∈ shell d.m → (d.scene p.2).tag d.m (d.pt p x) ∈ rack

@[simp] theorem Data.sp_pt (d : Data) (p x) : sp (d.pt p x) = x := sp_tx ..

theorem Data.par_pt {d : Data} (h : d.δ ≠ 0) (p x) :
    d.par p.2 (d.pt p x 0) = p := by simp [par, pt, mul_div_cancel_left₀ _ h]

theorem Data.pt_par {d : Data} (h : d.δ ≠ 0) (θ y) :
    d.pt (d.par θ (y 0)) (sp y) = y := by simp [pt, par, mul_div_cancel₀ _ h]

theorem atAngle_test {d : Data} (h : d.δ ≠ 0) {f p U} (r : Regular f p U) {x} (hx : x ∈ U) :
    Scene.TestG (d.atAngle f p.2) (d.pt p x) := by
  let g := fun y : X4 => (d.par p.2 (y 0), sp y)
  have s : SmoothNear g (d.pt p x) := by unfold g Data.par; bill_track
  have e : g (d.pt p x) = (p,x) := Prod.ext (Data.par_pt h ..) (d.sp_pt p x)
  refine ⟨Cal.SmoothNear.comp (f := Function.uncurry f) ?_ s, ?_⟩
  · rw [e]; exact (r _ hx).1
  · have a := s.continuousAt.tendsto
    rw [e] at a
    exact a.eventually (r _ hx).2

theorem Scene.open_of_quite {s : Scene} {a x} (k : Quite (s.tag a x))
    (hx : 0 < s.Z x) (hg : TestG s.bar x) (hw : SmoothNear s.w (sp x)) :
    s.OpenAt x := by
  change Nice (s.profile x 0) at k
  rw [s.profile_zero] at k
  refine ⟨hx,?_,⟨hx.ne', k.w,k.bar⟩,hg.sym⟩
  have t := hg.smooth
  unfold Scene.ink; bill_track

theorem weight_smooth (m : ℝ) {c : ℝ} (hc : 0 ≤ c) (g) {x} (h : edge ≤ rad x) :
    SmoothNear (site m c g).w x := by
  simp only [site, factor]
  have hx := (show (0:ℝ) < 1.5 from by norm_num).trans (edge_large.trans_le h)
  bill_track [smooth_rad]
  · exact hx
  · positivity
  · positivity

theorem exterior_shell {m x} (h : x ∈ exterior m) : x ∈ shell m :=
  ⟨le_of_not_ge h.2, (show 0 < z m x from h.1).le⟩

theorem Data.Ready.at_point {d p} (h : Data.Ready d p)
    {x} (hx : x ∈ exterior d.m) :
    (d.scene p.2).OpenAt (d.pt p x) := by
  have a := exterior_shell hx
  apply Scene.open_of_quite (rack_quite (h.compact x a))
  · rw [Scene.Z, d.sp_pt]; exact hx.1
  · exact atAngle_test h.time.ne' h.regular a
  · rw [d.sp_pt]
    exact weight_smooth _ zero_le_one _ a.1

/-! ## Passage to limits -/

theorem jet_sub {f g : X4 → E} {x} (h : SmoothNear f x) (k : SmoothNear g x) :
    jet (fun y => f y - g y) x = jet f x - jet g x :=
  Prod.ext rfl (funext fun _ => ((h.track _).sub (k.track _)).slope)

theorem strip_sub {x f g} (h : SmoothNear f x) (k : SmoothNear g x) (a) :
    strip a x (f-g) = strip a x f - strip a x g := by
  have u := smooth_readoutG a h
  have v := smooth_readoutG a k
  unfold strip
  rw [← jet_sub (smooth_jet u) (smooth_jet v)]
  apply jet_congr
  exact (u.eventually.and v.eventually).mono fun _ e => jet_sub e.1 e.2

theorem JA_jet {b : Budget} {n : Hy ℕ} {f : Hy (X4 → E)} {x : Hy X4} {A : Hy ℝ}
    (h : JetAt b (n+1) A f x) : JetAt b n A (jet f) x := by
  refine (h.of_le (.of_forall (Nat.le_succ _))).prodMk (JetAt.pi ?_)
  intro i
  simpa only [one_mul] using
    h.fderiv.clm_apply_const (c := axis i) (B := 1) (by ugrow [])

theorem strip_bound {x : Hy X4} {f g : Hy (X4 → M4)}
    (h : Ev (SmoothNear f x)) (k : Ev (SmoothNear g x)) (a : Hy ℝ) :
    ‖strip a x f - strip a x g‖ ≲ ann a 2 (f-g) x := by
  have j : JetAt Budget.base 2 (ann a 2 (f-g) x) (readoutG a x (f-g)) 0 := by
    refine ⟨?_, .refl _⟩
    filter_upwards [h,k] with i hi ki
    have u : SmoothNear (f-g) x := by
      change SmoothNear (fun y => f y - g y) x
      bill_track
    exact (smooth_readoutG a u).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have u := (JA_jet (n := 0) (JA_jet j)).val
  have e : Ev (strip a x (f-g) = strip a x f - strip a x g) :=
    (h.and k).mono fun b => strip_sub b.1 b.2 a
  exact (Budget.bound_base.mp u).congr (e.mono fun g => congrArg norm g) (.of_forall rfl)

omit [NormedSpace ℝ E] in
theorem near_sub {x y : Hy E} {a : E} (h : Near (𝓝 a) x) (k : ‖y-x‖ ≺ 1) :
    Near (𝓝 a) y :=
  h.trans_dist ((near_zero_iff.mpr k).congr
    (.of_forall (by intro; rw [dist_comm, dist_eq_norm_sub])))

omit [NormedSpace ℝ E] in
theorem tiny_sub {x y : Hy E} {a : E} (h : Near (𝓝 a) x) (k : Near (𝓝 a) y) :
    ‖x-y‖ ≺ 1 :=
  near_zero_iff.mp (by simpa using (h.sub k).norm)

omit [NormedSpace ℝ E] in
theorem bound_near {x : Hy E} {a : E} (h : Near (𝓝 a) x) : ‖x‖ ≲ 1 := by
  obtain ⟨C,_,e⟩ := h.bounded
  ugrow [e]

open Prism (pane tag0)

variable {d : Hy Data} {p : Hy Params} {x : Hy X3} {q : Prism}

theorem Shape.small (h : Shape d p) : Ev (d.m ≤ 1) := by ugrow [h.tiny]

structure View (d : Hy Data) (p : Hy Params) (x : Hy X3) (q : Prism) : Prop where
  shape : Shape d p
  shell : Ev (x ∈ shell d.m)
  box : q ∈ Prism.box
  param : Near (𝓝 q) (prism d.m 1 d.m x)

theorem Shape.view (h : Shape d p) (hx : Ev (x ∈ shell d.m)) : ∃ q, View d p x q := by
  have e : Ev (prism d.m 1 d.m x ∈ Prism.box) := by
    filter_upwards [h.mass, h.small, hx] with _ hp hs g
    have a := dil_range hp.le hs g.2
    exact Prism.box_prism (edge_large.trans_le g.1) a ⟨zero_le_one,le_rfl⟩ a
  obtain ⟨q,b,n⟩ := near_of_isCompact Prism.compact e
  exact ⟨q,h,hx,b,n⟩

namespace View
variable (h : View d p x q)
include h

theorem prismAF (near : d.m * R x ≺ 1) : Near (𝓝 q) (prism 0 1 d.m x) := by
  have a := h.param
  have b := a.snd.snd.fst
  replace b : Near (𝓝 q.2.2.1) ((0 * R x)^2) :=
    near_sub b (by
      change ‖(0 * R x)^2 - (d.m * R x)^2‖ ≺ 1
      ugrow [near])
  exact a.fst.prodMk (a.snd.fst.prodMk (b.prodMk a.snd.snd.snd))

theorem prismHyp (far : 1 ≺ R x) : Near (𝓝 q) (prism d.m 0 d.m x) := by
  have a := h.param
  have b : Near (𝓝 q.2.1) (0 / R x) :=
    near_sub a.snd.fst (by
      change ‖0 / R x - 1 / R x‖ ≺ 1
      ugrow [far])
  exact a.fst.prodMk (b.prodMk a.snd.snd)

theorem base : Ev (1.5 < rad (sp (d.pt p x))) := by
  simp only [Data.sp_pt]
  exact h.shell.mono fun g => edge_large.trans_le g.1

theorem bar : Ev (SmoothNear (d.scene p.2).bar (d.pt p x)) := by
  filter_upwards [h.shape.regular,h.shape.time,h.shell] with _ r t s
  exact (atAngle_test t.ne' r s).smooth

theorem paneAF (near : d.m * R x ≺ 1) :
    Near (𝓝 q.pane0) (pane 0 1 d.m schwarz (d.pt p x)) := by
  refine ((h.prismAF near).map_nhds
    (Prism.smooth_pane0 (Prism.box_center h.box)).continuousAt).congr ?_
  filter_upwards [h.base] with _ b
  rw [af_pane b, Data.sp_pt]

theorem paneHyp (far : 1 ≺ R x) :
    Near (𝓝 q.pane0) (pane d.m 0 d.m (hyper d.m) (d.pt p x)) := by
  simp only [hyp_pane, Data.sp_pt]
  exact (h.prismHyp far).map_nhds (Prism.smooth_pane0 (Prism.box_center h.box)).continuousAt

theorem paneHere :
    Near (𝓝 q.pane0) (pane d.m 1 d.m (d.scene p.2).bar (d.pt p x)) := by
  simp only [pane, Data.sp_pt]
  refine h.param.prodMk ?_
  by_cases hx : R x ≲ 1
  · have near : d.m * R x ≺ 1 := by ugrow [hx,h.shape.tiny]
    exact near_sub (h.paneAF near).snd
      ((strip_bound h.bar (h.base.mono smooth_schwarz) _).trans_strict
        (h.shape.inner x h.shell hx))
  · exact near_sub (h.paneHyp hx).snd
      ((strip_bound h.bar (.of_forall (smooth_hyper ..)) _).trans_strict
        (h.shape.outer x h.shell hx))

omit h in
theorem center_near (b : Prism.Center q) : ∀ᶠ p in 𝓝 q, p.Center := by
  have a : SmoothNear (fun p : Prism => factor p.2.1 p.1) q := by
    unfold factor; bill_track [smooth_rad]
    · exact b.1
    · exact mul_ne_zero two_ne_zero b.1.ne'
  exact Eventually.and ((rad_cont.continuousAt.comp continuousAt_fst).eventually
    (lt_mem_nhds b.1)) (a.continuousAt.eventually (eventually_ne_nhds b.2))

theorem tag_of {m c : Hy ℝ} {g : Hy (X4 → M4)}
    (p0 : Near (𝓝 q.pane0) (pane m c d.m g (d.pt p x)))
    (hg : Ev (SmoothNear g (d.pt p x))) :
    Near (𝓝 (tag0 q)) ((site m c g).tag d.m (d.pt p x)) := by
  have b : q.pane0.1.Center := Prism.box_center h.box
  refine (p0.map_nhds (Prism.smooth_tag b).continuousAt).congr ?_
  filter_upwards [h.shape.mass,p0.fst.ev (center_near b),hg] with _ a k l
    using (Prism.project_pane a.ne' k l).symm

theorem tagHere : Near (𝓝 (tag0 q)) ((d.scene p.2).tag d.m (d.pt p x)) :=
  h.tag_of h.paneHere h.bar

theorem tagAF (near : d.m * R x ≺ 1) : Near (𝓝 (tag0 q)) (af.tag d.m (d.pt p x)) :=
  h.tag_of (h.paneAF near) (h.base.mono smooth_schwarz)

theorem tagHyp (far : 1 ≺ R x) : Near (𝓝 (tag0 q)) ((hyp d.m).tag d.m (d.pt p x)) :=
  h.tag_of (h.paneHyp far) (.of_forall (smooth_hyper ..))
end View

theorem Shape.ready (h : Shape d p) : Ev (d.Ready p) := by
  have e : Ev (∀ x, x ∈ shell d.m → (d.scene p.2).tag d.m (d.pt p x) ∈ rack) := by
    rw [ev_forall]
    intro x
    rw [ev_imp]; intro hx
    obtain ⟨q,v⟩ := h.view hx
    exact v.tagHere.mem (mem_interior_iff_mem_nhds.mp (rack_interior v.box))
  filter_upwards [h.mass,h.small,h.time,h.regular,e] with _ a b c r k using ⟨a,b,c,r,k⟩

/-! ## Stationary comparisons -/

def Steady (s : Scene) : Prop := ∀ y, s.bar y = s.bar (tx 0 (sp y))

theorem Steady.profile {s} (h : Steady s) {x y} (e : sp x = sp y) :
    s.profile x = s.profile y := by
  have k (u) : sp (focus (s.L x) x u) = sp (focus (s.L y) y u) := by
    change sp x + s.L x • sp u = sp y + s.L y • sp u
    rw [Scene.L,Scene.L,e]
  funext u
  rw [Scene.profile, Scene.ink, h (focus (s.L x) x u)]
  rw [Scene.profile, Scene.ink, h (focus (s.L y) y u), k, e]

theorem Steady.stopped {s} (h : Steady s) (a x) : (s.tag a x).2.2 = 0 := by
  have e (t) : s.plate (Slide a x t) = s.plate x := by
    have b : sp (Slide a x t) = sp x := sp_tx ..
    rw [Scene.plate, h.profile b, Scene.plate]
  simp [Scene.tag, e]

theorem af_steady : Steady af := by
  intro y; change schwarz y = schwarz _; simp [schwarz]

theorem hyp_steady (m) : Steady (hyp m) := by
  intro y; change hyper m y = hyper m _; simp [hyper]

theorem lip_near {x y : Hy E} {a : E} {f : E → F} (h : SmoothNear f a)
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 a) y) : ‖f x - f y‖ ≲ ‖x-y‖ := by
  obtain ⟨C,t,ht,fCt⟩ := (h.contDiffAt.of_le (by simp)).exists_lipschitzOnWith
  have k : Ev (‖f x - f y‖ ≤ C * ‖x-y‖) := by
    filter_upwards [hx.mem ht, hy.mem ht] with _ p q
    simpa only [dist_eq_norm_sub] using fCt.dist_le_mul x p y q
  ugrow [k]

/-- Shared standard reference and discrepancy rate. -/
structure Pair {U : Type} [NormedAddCommGroup U]
    (r : Hy ℝ) (a : U) (x y : Hy U) : Prop where
  left : Near (𝓝 a) x
  right : Near (𝓝 a) y
  diff : ‖x-y‖ ≲ r

section
variable {r : Hy ℝ} {x y : Hy E} {a : E}

theorem Pair.map (h : Pair r a x y) {f : E → F} (hf : SmoothNear f a) :
    Pair r (f a) (f x) (f y) :=
  ⟨h.left.map_nhds hf.continuousAt,h.right.map_nhds hf.continuousAt,
    (lip_near hf h.left h.right).trans h.diff⟩

omit [NormedSpace ℝ E]

theorem Pair.congr (h : Pair r a x y) {x' y' : Hy E}
    (e : Ev (x = x')) (g : Ev (y = y')) : Pair r a x' y' := by
  refine ⟨h.left.congr e, h.right.congr g, h.diff.congr ?_ (.of_forall rfl)⟩
  filter_upwards [e,g] with _ u v; rw [u,v]

theorem pair_of_right (h : Near (𝓝 a) y) (d : ‖x-y‖ ≲ r) (t : r ≺ 1) :
    Pair r a x y :=
  ⟨near_sub h (d.trans_strict t), h, d⟩
end

def station (v : X4 → M4) := site 0 1 v
def roundLead (μ : ℝ) := site 0 1 (leading μ)

theorem eye_shell {m x} (hp : 0 ≤ m) (hx : x ∈ eye m) : x ∈ shell m := by
  refine ⟨hx.1,?_⟩
  rw [z_eq]
  nlinarith only [hx.2, mul_nonneg hp (rad_nonneg x)]

structure Look (d : Hy Data) (p : Hy Params) (x : Hy X3) (q)
    (v : Hy (X4 → M4)) (μ : Hy ℝ) : Prop extends View d p x q where
  ref : Pilot d p v μ
  eye : Ev (x ∈ eye d.m)

namespace Look
variable {v : Hy (X4 → M4)} {μ : Hy ℝ}
variable (h : Look d p x q v μ)
include h

theorem regular : Ev (Scene.TestG v (d.pt p x)) := by
  filter_upwards [h.eye,h.ref.regular] with _ i g
  have a := g (d.pt p x) (by rw [Data.sp_pt]; exact i)
  exact ⟨a.1,a.2⟩

private theorem project {m c : Hy ℝ} {g : Hy (X4 → M4)} {b : Prism}
    (hb : b ∈ Prism.box)
    (p0 : Near (𝓝 b.pane0) (pane m c d.m g (d.pt p x)))
    (hg : Ev (SmoothNear g (d.pt p x))) :
    Ev (Prism.projectTag (pane m c d.m g (d.pt p x)) = (site m c g).tag d.m (d.pt p x)) := by
  have b0 : b.pane0.1.Center := Prism.box_center hb
  filter_upwards [h.shape.mass,p0.fst.ev (View.center_near b0),hg] with _ a k l
    using (Prism.project_pane a.ne' k l).symm

private theorem pair {m c m' c' r : Hy ℝ} {g g' : Hy (X4 → M4)} {b : Prism}
    (hb : b ∈ Prism.box)
    (p0 : Pair r b.pane0 (pane m c d.m g (d.pt p x)) (pane m' c' d.m g' (d.pt p x)))
    (hg : Ev (SmoothNear g (d.pt p x))) (hg' : Ev (SmoothNear g' (d.pt p x))) :
    Pair r b.tag0 ((site m c g).tag d.m (d.pt p x)) ((site m' c' g').tag d.m (d.pt p x)) :=
  (p0.map (Prism.smooth_tag (Prism.box_center hb))).congr
    (h.project hb p0.left hg) (h.project hb p0.right hg')

theorem smooth : Ev (SmoothNear v (d.pt p x)) := h.regular.mono Scene.TestG.smooth

theorem close (near : d.m * R x ≺ 1) :
    Pair ((d.m * R x)^2) q.tag0 ((station v).tag d.m (d.pt p x))
      ((d.scene p.2).tag d.m (d.pt p x)) := by
  refine h.pair h.box (pair_of_right h.paneHere ?_ (by ugrow [near])) h.smooth h.bar
  have u : ‖strip d.m (d.pt p x) v - strip d.m (d.pt p x) (d.atAngle d.gBar p.2)‖ ≲
      (d.m * R x)^2 :=
    ((strip_bound h.bar h.smooth d.m).trans (h.ref.near x h.eye)).congr
      (.of_forall (norm_sub_rev ..)) (.of_forall rfl)
  simp only [pane, prism, Data.sp_pt, zero_mul, zero_pow (by decide : (2:ℕ) ≠ 0),
    Prod.mk_sub_mk, sub_self, zero_sub]
  vgrow [u]

def edgeBox (q : Prism) : Prism := (q.1,0,0,q.2.2.2)

theorem edge_box : edgeBox q ∈ Prism.box :=
  ⟨h.box.1,⟨le_rfl,zero_le_one⟩,⟨le_rfl,by norm_num [edgeBox]⟩,h.box.2.2.2⟩

theorem pane_flat :
    Near (𝓝 (edgeBox q).pane0) (pane 0 0 d.m (hyper 0) (d.pt p x)) := by
  simp only [hyp_pane, Data.sp_pt]
  apply Near.map_nhds _ (Prism.smooth_pane0 (Prism.box_center h.edge_box)).continuousAt
  simp only [prism, zero_div, zero_mul, zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact h.param.fst.prodMk ((Near.const _).prodMk ((Near.const _).prodMk h.param.snd.snd.snd))

omit h in
private theorem smooth_leading (ν) {y} (k : 0 < rad (sp y)) :
    SmoothNear (leading ν) y := by
  unfold leading; bill_track [smooth_rad]
  · exact k
  · exact k.ne'

theorem lead : Ev (SmoothNear (leading μ) (d.pt p x)) :=
  h.base.mono fun b => smooth_leading μ (lt_trans (by norm_num) b)

private def face (p : X3 × ℝ) (y : X4) : M4 :=
  hyper 0 y + (2*p.2/rad (p.1 + sp y)) • (1 : M4)

omit h in
private theorem smooth_face {p : X3 × ℝ} (hp : 0 < rad p.1) :
    SmoothNear (fun p => jet (jet (face p)) 0) p := by
  have k : SmoothNear (fun r : (X3 × ℝ) × X4 => face r.1 r.2) (p,0) := by
    unfold face; bill_track [smooth_rad]
    all_goals simp only [show sp (0:X4) = 0 from rfl, add_zero]
    · exact hp
    · exact hp.ne'
  exact (Prism.smooth_family_jet (f := fun p => jet (face p))
    (Prism.smooth_family_jet k)).comp (x := p) (g := fun p => (p,0)) (by bill_track)

omit h in
private theorem strip_lead (ν a y) :
    strip a y (leading ν) = jet (jet (face (dir (sp y), ν/R (sp y)))) 0 := by
  apply jj_congr
  filter_upwards with w
  rw [readoutG, leading, scan_sp, rad_smul (r_pos _).le, face]
  simp [hyper,z,div_eq_mul_inv]
  ring

omit h in
private theorem strip_flat (a y) :
    strip a y (hyper 0) = jet (jet (face (dir (sp y), 0))) 0 := by
  simpa [show leading 0 = hyper 0 by funext; simp [leading]] using strip_lead 0 a y

private theorem pane_lead (far : 1 ≺ R x) :
    Pair (1 / R x) (edgeBox q).pane0
      (pane 0 1 d.m (leading μ) (d.pt p x)) (pane 0 0 d.m (hyper 0) (d.pt p x)) := by
  have a : Pair (1 / R x) (q.1,(0:ℝ)) (dir x,μ / R x) (dir x,0) := by
    refine pair_of_right (h.param.fst.prodMk (Near.const 0)) ?_ (by ugrow [far])
    change ‖(dir x, μ / R x) - (dir x,0)‖ ≲ _
    simp only [Prod.mk_sub_mk, sub_self, sub_zero]
    vgrow [h.ref.mass]
  have e := (a.map (smooth_face (Prism.box_center h.box).1)).diff
  refine pair_of_right h.pane_flat ?_ (by ugrow [far])
  simp only [pane, strip_lead, strip_flat, prism, Data.sp_pt, zero_div,
    Prod.mk_sub_mk, sub_self, sub_zero]
  vgrow [e]

theorem lead_flat (far : 1 ≺ R x) :
    Pair (1 / R x) (edgeBox q).tag0
      ((roundLead μ).tag d.m (d.pt p x)) ((hyp 0).tag d.m (d.pt p x)) :=
  h.pair h.edge_box (h.pane_lead far) h.lead (.of_forall (smooth_hyper ..))

theorem trail (far : 1 ≺ R x) :
    Pair (1 / (R x)^2) (edgeBox q).tag0
      ((station v).tag d.m (d.pt p x)) ((roundLead μ).tag d.m (d.pt p x)) := by
  have u := (strip_bound h.smooth h.lead d.m).trans (h.ref.decay x h.eye)
  refine h.pair h.edge_box
    (pair_of_right (h.pane_lead far).left ?_ (by ugrow [far])) h.smooth h.lead
  simp only [pane, Prod.mk_sub_mk, sub_self]
  vgrow [u]

theorem stationRack : Ev ((station v).tag d.m (d.pt p x) ∈ rack) := by
  by_cases e : R x ≲ 1
  · exact (h.close (by ugrow [e,h.shape.tiny])).left.mem
      (mem_interior_iff_mem_nhds.mp (rack_interior h.box))
  · exact (h.trail e).left.mem
      (mem_interior_iff_mem_nhds.mp (rack_interior h.edge_box))
end Look

theorem Shape.look (h : Shape d p) {v μ} (g : Pilot d p v μ)
    (hx : Ev (x ∈ eye d.m)) : ∃ q, Look d p x q v μ := by
  obtain ⟨q,l⟩ := h.view ((h.mass.and hx).mono fun b => eye_shell b.1.le b.2)
  exact ⟨q,l,g,hx⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill
