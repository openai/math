module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Profile.Reel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APICassette
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Stereo

Realize the Bondi solution in the end chart:

* Descend from the frame bundle to a smooth metric; likewise descend the scalar
  used for the radial gauge.
* Change gauge (`record`) and check geometry and vacuum.
* Exact scri and parity behavior.
* Detect the early signal in the axial drift.

The gauge change is a small radial displacement, equal to zero off the kicks.
During the kicks, its time derivative needn't be small (it will substantially
simplify the mass coefficient).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Profile.Player

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff
open scoped FastInstances
open _root_.Matrix
open scoped Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {m : Player} {r : Reel} {p z : V 4} {y : Y}

/-! ## Descent -/

def speaker (g : Pack Bulk) (y : Y) :=
  swatch y (g.hereH y) (g.E y) (g.hereQ y) (g.F y)

lemma speaker_cd {g : Pack Bulk} (hg : SmoothPack g y) (hy : 0 < 1 + y.v) :
    ContDiffAt ℝ ∞ (speaker g) y := by
  have v := (Y.cd_v (k := ∞)).contDiffAt (x := y)
  have ang (a : V 4) (i : Fin 2) :
      ContDiffAt ℝ ∞ (fun z => slip z (g.hereQ z) a i) y :=
    (((contDiffAt_const.add v).inv hy.ne').mul
      ((Y.cd_col _).contDiffAt.dotProduct contDiffAt_const)).sub
        ((v.mul contDiffAt_const).mul (hg.Q i))
  have rad (a : V 4) : ContDiffAt ℝ ∞ (fun z : Y => radial z.frame a) y :=
    (Y.cd_col 0).contDiffAt.dotProduct contDiffAt_const
  have term (a b : V 4) (i : Fin 2) := (ang a i).mul
    (((hg.H i 0).mul (ang b 0)).add ((hg.H i 1).mul (ang b 1)))
  have pair (a b : V 4) : ContDiffAt ℝ ∞ (fun z => g.pair z a b) y :=
    (hg.E.mul (((contDiffAt_const.mul (rad b)).add
      ((rad a).mul contDiffAt_const)).sub
      (((contDiffAt_const.mul (v.pow _)).mul hg.F).mul contDiffAt_const))).add
      ((term a b 0).add (term a b 1))
  exact contDiffAt_matrix.mpr fun _ _ => pair _ _

def reorient (O : Two ℝ) (y : Y) : Y := ((y.u, turn O y.frame, y.par), y.v)

lemma inner_turn {O : Two ℝ} (hO : OrthB O) (x z : Row ℝ) :
    innerR (mv (flp O) x) (mv (flp O) z) = innerR x z := by
  have h := hO.rows
  simp only [mv, flp, innerR_eq]
  have a := h 0 0
  have b := h 0 1
  have c := h 1 1
  simp [rd] at a b c
  rarith [a * (x 0 * z 0), b * (x 0 * z 1 + x 1 * z 0), c * (x 1 * z 1)]

lemma speaker_turn {g : Pack Bulk} {O} (hO : OrthB O)
    (e : Pack.MatchAt O y (reorient O y) g g) :
    speaker g (reorient O y) = speaker g y := by
  let r := reorient O y
  have ha (a : V 4) : slip r (g.hereQ r) a = mv (flp O) (slip y (g.hereQ y) a) := by
    funext i
    have q : g.hereQ r i = O 0 i * g.hereQ y 0 + O 1 i * g.hereQ y 1 := (e.Q i).symm
    have s : screen r a i = (1 + y.v)⁻¹ * ((turn O y.frame i.succ) ⬝ᵥ sp a) := rfl
    simp only [mv, flp, innerR_eq, slip, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      s, turn_screen, add_dotProduct, smul_dotProduct, q, show r.v = y.v from rfl]
    simp only [screen, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rarith
  have hb (x : Row ℝ) :
      mv (g.hereH r) (mv (flp O) x) = mv (flp O) (mv (g.hereH y) x) := by
    funext i
    have hh : g.hereH r i =
        mv (flp O) (O 0 i • g.hereH y 0 + O 1 i • g.hereH y 1) :=
      funext fun j => (e.H i j).symm
    rw [mv, hh, inner_turn hO]
    simp only [innerR_eq, mv, flp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rarith
  refine bil_ext fun a b => ?_
  change bil (speaker g r) _ _ = _
  rw [speaker, speaker, bil_swatch, bil_swatch, blanket, blanket, ha, ha, hb,
    inner_turn hO, ← e.E, ← e.F]
  rfl

variable {t : ℝ}

/- Pick a frame over each point. -/

open Classical in
def cover (p z : V 4) :=
  hoist (if h : ∃ R : Fr, R.Valid ∧ R 0 = dir (sp z) then h.choose else 0) p z

lemma cover_spec (hp : ‖p‖ < 2) (hz : z ∈ strip t) :
    Fits t p (cover p z) ∧ project (cover p z) = z := by
  have h := Fr.exists_valid (rad_dir (rad_pos_iff.mp (strip_rad hz)))
  rw [cover, dite_eq_left h]
  exact ⟨fits_hoist hz hp h.choose_spec.1, project_hoist p h.choose_spec.2⟩

lemma cover_same (hy : Fits t p y) :
    ∃ O, OrthB O ∧ cover p (project y) = reorient O y := by
  obtain ⟨hc, e⟩ := cover_spec hy.norm_lt hy.mem
  have d := hc.project_dir
  rw [e, hy.project_dir] at d
  obtain ⟨O, ho, hr⟩ := hy.valid.same_head hc.valid d
  refine ⟨O, ho, Prod.ext (Prod.ext rfl (Prod.ext hr.symm (hc.par.trans hy.par.symm))) ?_⟩
  exact hy.project_v

def raw (m : Player) (r : Reel) (p z : V 4) := speaker (m.pack r) (cover p z)
def warpAt (r : Reel) (x : X) := atY x r.score.gauge
def lens (r : Reel) (p z : V 4) := warpAt r (cover p z).1

lemma warpAt_cd (r : Reel) : ContDiff ℝ ∞ (warpAt r) := r.score.gauge.cd

lemma Small.raw_eq (h : m.Small r) (hy : Fits r.endTime p y) :
    m.raw r p (project y) = speaker (m.pack r) y := by
  obtain ⟨O, ho, e⟩ := cover_same hy
  rw [raw, e]
  exact speaker_turn ho (h.ready.canonical.turn O ho _ _ _ _ hy.box hy.valid)

lemma Small.lens_eq (h : m.Small r) (hy : Fits r.endTime p y) :
    lens r p (project y) = warpAt r y.1 := by
  obtain ⟨O, ho, e⟩ := cover_same hy
  rw [lens, e]
  exact ((Link.right_compare r.score h.ok.end_pos y.par ho).gauge _ _ hy.box.1.1).symm

def normal (z : V 4) := dir (sp z)

lemma normal_cd (hz : 0 < rad (sp z)) : ContDiffAt ℝ ∞ normal z :=
  (contDiffAt_dir (rad_pos_iff.mp hz)).comp _ contDiff_sp.contDiffAt

lemma v_cd (hz : 0 < rad (sp z)) : ContDiffAt ℝ ∞ Align.v z :=
  ((contDiffAt_rad (rad_pos_iff.mp hz)).comp _ contDiff_sp.contDiffAt).sub contDiffAt_const

def headset (s : ℝ) (a : V 4 × V 4) :=
  hoist (sail s (normal a.2)) a.1 a.2

def Clear (s : ℝ) (z : V 4) := 0 < rad (sp z) ∧ 1 + s * normal z 0 ≠ 0

lemma Clear.eventually {s} (h : Clear s z) : ∀ᶠ z' in 𝓝 z, Clear s z' :=
  (((continuous_rad.comp (contDiff_sp (m := ∞)).continuous).continuousAt.eventually
    (lt_mem_nhds h.1))).and
    ((continuousAt_const.add (continuousAt_const.mul
      (contDiffAt_pi.mp (normal_cd h.1) 0).continuousAt)).eventually_ne h.2)

lemma Clear.cd {s} (h : Clear s z) (p) : ContDiffAt ℝ ∞ (headset s) (p, z) :=
  ((contDiffAt_pi.mp contDiffAt_snd _).prodMk
    ((((sail_cd (n := normal z) h.2).comp z (normal_cd h.1)).comp (p, z) contDiffAt_snd).prodMk
      contDiffAt_fst)).prodMk ((v_cd h.1).comp (p, z) contDiffAt_snd)

lemma Clear.fits {s} (h : Clear s z) (hs : s ^ 2 = 1) (hp : ‖p‖ < 2) (hz : z ∈ strip t) :
    Fits t p (headset s (p, z)) :=
  fits_hoist hz hp (sail_valid hs (rad_dir (rad_pos_iff.mp h.1)) h.2)

lemma headset_eq (s p z) : project (headset s (p, z)) = z :=
  project_hoist _ (sail_head _ (normal z))

lemma clear_exists (hz : 0 < rad (sp z)) : ∃ s, s ^ 2 = 1 ∧ Clear s z :=
  let ⟨s, h, h'⟩ := sail_cover (normal z)
  ⟨s, h, hz, h'⟩

lemma headset_section (hp : ‖p‖ < 2) (hz : z ∈ strip t) :
    ∃ s, ContDiffAt ℝ ∞ (headset s) (p, z) ∧
      ∀ᶠ a in 𝓝 (p, z), Fits t a.1 (headset s a) := by
  obtain ⟨s, hs, h⟩ := clear_exists (strip_rad hz)
  refine ⟨s, h.cd _, ?_⟩
  filter_upwards [(continuous_snd.continuousAt (x := (p, z))).eventually h.eventually,
    (continuous_snd.continuousAt (x := (p, z))).eventually
    ((open_strip _).eventually_mem hz),
    (continuous_fst.norm.continuousAt.eventually (gt_mem_nhds hp))] with a ha hz hp
  exact ha.fits hs hp hz

lemma Small.raw_cd (h : m.Small r) (hp : ‖p‖ < 2) (hz : z ∈ strip r.endTime) :
    ContDiffAt ℝ ∞ (Function.uncurry (m.raw r)) (p, z) := by
  obtain ⟨s, hs, he⟩ := headset_section hp hz
  have hy := he.self_of_nhds
  refine ((speaker_cd (h.ready.canonical.smooth hy.box) hy.pos).comp _ hs)
    |>.congr_of_eventuallyEq ?_
  filter_upwards [he] with ⟨p, z⟩ ha
  simpa only [headset_eq] using! h.raw_eq ha

lemma Small.lens_cd (h : m.Small r) (hp : ‖p‖ < 2) (hz : z ∈ strip r.endTime) :
    ContDiffAt ℝ ∞ (Function.uncurry (lens r)) (p, z) := by
  obtain ⟨s, hs, he⟩ := headset_section hp hz
  refine (((warpAt_cd r).contDiffAt.comp _ hs.fst)).congr_of_eventuallyEq ?_
  filter_upwards [he] with ⟨p, z⟩ ha
  simpa only [headset_eq] using! h.lens_eq ha

lemma Small.framed (h : m.Small r) (hp : ‖p‖ < 2) :
    Framed r.endTime p (m.pack r) (m.raw r p) where
  norm_lt := hp
  smooth hz := (h.raw_cd hp hz).comp _ ((contDiffAt_const (c := p)).prodMk contDiffAt_id)
  pair hy a b := by rw [h.raw_eq hy]; exact bil_swatch ..

lemma Small.sound [RicAPI] (h : m.Small r) (hp : ‖p‖ < 2) :
    Sound r.endTime p (m.pack r) (m.raw r p) :=
  RicAPI.sound h.ready.canonical (h.framed hp)

/-! ## Radial gauge on the harbor -/

def radialVec (z : V 4) := tx 0 (normal z)

/-- Compactifying factor goes from v to v times this factor. -/
def speed (r : Reel) (p z : V 4) := 1 + Align.v z ^ 2 * lens r p z

def slope (r : Reel) (p z : V 4) := 1 + 3 * Align.v z ^ 2 * lens r p z

def shift (r : Reel) (p z : V 4) :=
  z + (Align.v z ^ 3 * lens r p z) • radialVec z

/-- Output compact metric. -/
def record (m : Player) (r : Reel) (p z : V 4) :=
  ((speed r p z)⁻¹) ^ 2 • Coord.pullback (shift r p) (m.raw r p) z

lemma shift_time (r p z) : shift r p z 0 = z 0 := by simp [shift, radialVec]

lemma radialVec_cd (hz : 0 < rad (sp z)) : ContDiffAt ℝ ∞ radialVec z :=
  contDiffAt_const.tx (normal_cd hz)

lemma harbor_v (hz : z ∈ harbor t) : |Align.v z| < 3 / 5 := by
  rcases hz.2 with ⟨a, b⟩
  exact abs_lt.mpr ⟨lt_trans (by norm_num) a, b.trans (by norm_num)⟩

lemma channel (hz : z ∈ harbor t) : z ∈ strip t :=
  ⟨hz.1.2, (harbor_v hz).trans (by norm_num)⟩

lemma channel_rad (hz : z ∈ harbor t) : 0 < rad (sp z) :=
  strip_rad (channel hz)

lemma water (t) : IsOpen (harbor t) :=
  (isOpen_Ioo.preimage (continuous_apply _)).inter
    (isOpen_Ioo.preimage Align.continuous_v)

/-- A valid observation point. -/
structure Spot (m : Player) (r : Reel) (p z : V 4) : Prop where
  small : m.Small r
  par : ‖p‖ < 2
  mem : z ∈ harbor r.endTime

namespace Spot
variable (h : m.Spot r p z)
include h

lemma strip_mem : z ∈ strip r.endTime := channel h.mem

lemma radius : 0 < rad (sp z) := strip_rad h.strip_mem

lemma exists_frame : ∃ y, Fits r.endTime p y ∧ project y = z :=
  exists_fits h.strip_mem h.par

lemma near : ∀ᶠ z' in 𝓝 z, m.Spot r p z' :=
  ((water _).eventually_mem h.mem).mono fun _ hz => { h with mem := hz }

lemma lens_joint : ContDiffAt ℝ ∞ (Function.uncurry (lens r)) (p, z) :=
  h.small.lens_cd h.par h.strip_mem

lemma speed_joint : ContDiffAt ℝ ∞ (Function.uncurry (speed r)) (p, z) :=
  contDiffAt_const.add ((((v_cd h.radius).comp (p, z) contDiffAt_snd).pow _).mul h.lens_joint)

lemma shift_joint : ContDiffAt ℝ ∞ (Function.uncurry (shift r)) (p, z) :=
  contDiffAt_snd.add (((((v_cd h.radius).comp (p, z) contDiffAt_snd).pow _).mul
    h.lens_joint).smul ((radialVec_cd h.radius).comp (p, z) contDiffAt_snd))

lemma shift_cd : ContDiffAt ℝ ∞ (shift r p) z :=
  h.shift_joint.comp z ((contDiffAt_const (c := p)).prodMk contDiffAt_id)

lemma lens_bound : |lens r p z| ≤ 1 / 100 := by
  obtain ⟨y, hy, rfl⟩ := h.exists_frame
  rw [h.small.lens_eq hy]
  exact h.small.gauge hy.box.1

lemma stretch : |Align.v z ^ 2 * lens r p z| ≤ 1 / 100 := by
  have u := harbor_v h.mem
  rw [abs_mul, abs_pow]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _)
    (u.le.trans (by norm_num)))).trans h.lens_bound

lemma speed_low : 1 / 2 ≤ speed r p z := by
  unfold speed
  rarith [(abs_le.mp h.stretch).1]

lemma speed_pos : 0 < speed r p z := lt_of_lt_of_le (by norm_num) h.speed_low

lemma slope_pos : 0 < slope r p z := by
  unfold slope
  rarith [(abs_le.mp h.stretch).1]

lemma target_v : |Align.v z * speed r p z| < 2 / 3 := by
  have u : speed r p z ≤ 101 / 100 := by rw [speed]; rarith [(abs_le.mp h.stretch).2]
  rw [abs_mul, abs_of_pos h.speed_pos]
  exact (mul_le_mul (harbor_v h.mem).le u h.speed_pos.le (by norm_num)).trans_lt (by norm_num)

end Spot

/-- Frame after shift. -/
def forward (r : Reel) (y : Y) : Y := (y.1, y.v + y.v ^ 3 * warpAt r y.1)

namespace Spot

lemma forward_project (h : m.Spot r p (project y)) (hy : Fits r.endTime p y) :
    shift r p (project y) = project (forward r y) := by
  refine same_vec (shift_time _ _ _ ) ?_ -- last time defeq
  rw [shift, sp_add, sp_smul, radialVec, sp_tx, normal, hy.project_dir, hy.project_v,
    h.small.lens_eq hy]
  simp only [project, sp_tx]
  rw [← add_smul, add_assoc]; rfl

lemma forward_v (h : m.Spot r p (project y)) (hy : Fits r.endTime p y) :
    (forward r y).v = Align.v (project y) * speed r p (project y) := by
  rw [speed, hy.project_v, h.small.lens_eq hy]
  change y.v + _ * _ = _
  rarith

lemma forward_fits (h : m.Spot r p (project y)) (hy : Fits r.endTime p y) :
    Fits r.endTime p (forward r y) :=
  ⟨⟨hy.box.1, (h.forward_v hy).symm ▸ h.target_v⟩, hy.valid, hy.par⟩

variable (h : m.Spot r p z)
include h

lemma target : shift r p z ∈ strip r.endTime := by
  obtain ⟨y, hy, rfl⟩ := h.exists_frame
  rw [h.forward_project hy]
  exact (h.forward_fits hy).mem

lemma v_shift : Align.v (shift r p z) = Align.v z * speed r p z := by
  obtain ⟨y, hy, rfl⟩ := h.exists_frame
  rw [h.forward_project hy, (h.forward_fits hy).project_v, h.forward_v hy]

lemma normal_shift : normal (shift r p z) = normal z := by
  obtain ⟨y, hy, rfl⟩ := h.exists_frame
  rw [h.forward_project hy, normal, (h.forward_fits hy).project_dir,
    normal, hy.project_dir]
  rfl

lemma joint : ContDiffAt ℝ ∞ (Function.uncurry (m.record r)) (p, z) := by
  have hj : ContDiffAt ℝ ∞ (fun a : V 4 × V 4 => fderiv ℝ (shift r a.1) a.2) (p, z) :=
    ContDiffAt.fderiv (f := fun a : V 4 × V 4 => shift r a.1)
      (h.shift_joint.comp ((p, z), z) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
      contDiffAt_snd le_rfl
  have j : ContDiffAt ℝ ∞ (fun a : V 4 × V 4 => jacmat (shift r a.1) a.2) (p, z) :=
    contDiffAt_matrix.mpr fun i k =>
      contDiffAt_pi.mp (hj.clm_apply (contDiffAt_const (c := Pi.single k 1))) i
  exact ((h.speed_joint.inv h.speed_pos.ne').pow 2).smul
    (((h.small.raw_cd h.par h.target).comp (f := fun a : V 4 × V 4 => (a.1, shift r a.1 a.2))
      (p, z) (contDiffAt_fst.prodMk h.shift_joint)).pull j)

lemma smooth : ContDiffAt ℝ ∞ (m.record r p) z :=
  h.joint.comp z ((contDiffAt_const (c := p)).prodMk contDiffAt_id)

lemma differential : HasFDerivAt (shift r p) (fderiv ℝ (shift r p) z) z :=
  (h.shift_cd.differentiableAt (by simp)).hasFDerivAt

end Spot

/-! ## Differential on the radial and time vectors -/

def ray (x : X) (v : ℝ) := project (x, v)

lemma ray_deriv (x v) : HasDerivAt (ray x) (tv x.frame) v := by
  have e := ((cd_project (k := 1)).contDiffAt (x := (x, v))).differentiableAt one_ne_zero
  rw [show tv x.frame = _ from (df_project_v (x, v)).symm]
  exact e.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const v x).prodMk (hasDerivAt_id v))

lemma ray_fits (hy : Fits t p y) : ∀ᶠ v in 𝓝 y.v, Fits t p (y.1, v) :=
  (continuous_id.abs.continuousAt.eventually (gt_mem_nhds hy.box.2)).mono
    fun _ hv => ⟨⟨hy.box.1, hv⟩, hy.valid, hy.par⟩

lemma radialVec_fit (hy : Fits t p y) : radialVec (project y) = tv y.frame := by
  rw [radialVec, normal, hy.project_dir, tv]

lemma Spot.d_radial (h : m.Spot r p z) :
    fderiv ℝ (shift r p) z (radialVec z) = slope r p z • radialVec z := by
  obtain ⟨y, hy, rfl⟩ := h.exists_frame
  let f (v : ℝ) := v + v ^ 3 * warpAt r y.1
  have df : HasDerivAt f (slope r p (project y)) y.v := by
    rw [slope, hy.project_v, h.small.lens_eq hy]
    simpa using! (hasDerivAt_id y.v).add
      (((hasDerivAt_id y.v).pow 3).mul_const (warpAt r y.1))
  have e : shift r p ∘ ray y.1 =ᶠ[𝓝 y.v] ray y.1 ∘ f := by
    filter_upwards [ray_fits hy, (ray_deriv y.1 y.v).continuousAt.eventually h.near]
      with v hy hv
    exact hv.forward_project hy
  rw [radialVec_fit hy]
  exact (h.differential.comp_hasDerivAt y.v (ray_deriv y.1 y.v)).unique
    (((ray_deriv y.1 _).scomp _ df).congr_of_eventuallyEq e)

lemma Spot.d_time_vec (h : m.Spot r p (project y)) (hy : Fits r.endTime p y) :
    fderiv ℝ (shift r p) (project y) tu =
      tu + (y.v ^ 3 * dt (warpAt r) y.1) • tv y.frame := by
  let x (u : ℝ) : X := (u, y.frame, y.par)
  let z (u : ℝ) := project (x u, y.v)
  have dx : HasDerivAt x (1, 0) y.u :=
    (hasDerivAt_id y.u).prodMk (hasDerivAt_const _ _)
  have dz : HasDerivAt z tu y.u := by
    rw [← df_project_u y]
    have c := ((cd_project (k := 1)).contDiffAt (x := y)).differentiableAt one_ne_zero
    exact c.hasFDerivAt.comp_hasDerivAt _ (dx.prodMk (hasDerivAt_const _ y.v))
  have d : HasDerivAt (warpAt r ∘ x) (dt (warpAt r) y.1) y.u :=
    ((warpAt_cd r).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ dx
  refine (h.differential.comp_hasDerivAt y.u dz).unique
    ((dz.add ((d.const_mul _).smul_const _)).congr_of_eventuallyEq ?_)
  filter_upwards [gt_mem_nhds hy.box.1.1] with u hu
  have hx : Fits r.endTime p (x u, y.v) :=
    ⟨⟨⟨hu, hy.box.1.2⟩, hy.box.2⟩, hy.valid, hy.par⟩
  change shift _ _ (project _) = _
  rw [shift, hx.project_v, h.small.lens_eq hx, radialVec_fit hx]; rfl

lemma d_normal (hz : 0 < rad (sp z)) (a) :
    fderiv ℝ normal z a =
      (rad (sp z))⁻¹ • (sp a - (normal z ⬝ᵥ sp a) • normal z) := by
  have hh := rad_pos_iff.mp hz
  rw [normal, ← fderiv_dir hh]
  exact DFunLike.congr_fun ((differentiableAt_dir hh).hasFDerivAt.comp z
    (txCLE 3).symm.hasFDerivAt.snd).fderiv a

namespace Spot
variable (h : m.Spot r p z)
include h

lemma d_head (a) : fderiv ℝ (shift r p) z a 0 = a 0 := by
  let f : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hh := f.hasFDerivAt.comp z h.differential
  exact DFunLike.congr_fun (hh.unique (f.hasFDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall (shift_time r p)))) a

lemma d_out (a) :
    fderiv ℝ normal (shift r p z) (fderiv ℝ (shift r p) z a) =
      fderiv ℝ normal z a := by
  have hd := (normal_cd (strip_rad h.target)).differentiableAt (by simp)
  exact DFunLike.congr_fun ((hd.hasFDerivAt.comp z h.differential).congr_of_eventuallyEq
    (show normal =ᶠ[𝓝 z] _ from h.near.mono fun _ h => h.normal_shift.symm)).fderiv.symm a

lemma det : (jacmat (shift r p) z).det ≠ 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨a, ne, ha⟩
  rw [jacmat_mulVec] at ha
  have t := h.d_head a
  have d := (h.d_out a).symm
  rw [ha] at t d
  rw [map_zero, d_normal h.radius, smul_eq_zero] at d
  have f := sub_eq_zero.mp (d.resolve_left (inv_ne_zero h.radius.ne'))
  have e : a = (normal z ⬝ᵥ sp a) • radialVec z :=
    same_vec (by rw [← t]; simp [radialVec]) (by rw [sp_smul, radialVec, sp_tx]; exact f)
  rw [e, map_smul, h.d_radial, smul_comm, ← e, smul_eq_zero] at ha
  exact ne (ha.resolve_left h.slope_pos.ne')

lemma d_scri (hv : Align.v z = 0) (a) : fderiv ℝ (shift r p) z a = a := by
  have g := ((h.lens_joint.comp (f := fun z => (p, z)) z
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt
  have v := ((v_cd h.radius).differentiableAt (by simp)).hasFDerivAt
  have e := (hasFDerivAt_id (𝕜 := ℝ) z).add (((v.pow 3).mul g).smul
    ((radialVec_cd h.radius).differentiableAt (by simp)).hasFDerivAt)
  rw [h.differential.unique e]
  simp [hv]

end Spot

/-! ## Geometry in the new gauge -/

lemma record_pair (m : Player) (r p z a b) :
    bil (m.record r p z) a b =
      (speed r p z)⁻¹ ^ 2 * bil (m.raw r p (shift r p z))
        (fderiv ℝ (shift r p) z a) (fderiv ℝ (shift r p) z b) := by
  rw [record, Coord.pullback, smul_bil, bil_pull, jacmat_mulVec, jacmat_mulVec]

namespace Spot

lemma readout (h : m.Spot r p (project y)) (hy : Fits r.endTime p y) (a b) :
    bil (m.record r p (project y)) a b =
      (speed r p (project y))⁻¹ ^ 2 * (m.pack r).pair (forward r y)
        (fderiv ℝ (shift r p) (project y) a) (fderiv ℝ (shift r p) (project y) b) := by
  rw [record_pair, h.forward_project hy, (h.small.framed h.par).pair (h.forward_fits hy)]

variable (h : m.Spot r p z)
include h

lemma scri_eq (hv : Align.v z = 0) : m.record r p z = m.raw r p z := by
  apply bil_ext
  intro a b
  rw [record_pair, h.d_scri hv, h.d_scri hv]
  simp [shift, speed, hv]

lemma phys_eq :
    Align.endPhys (m.record r p) z =
      Coord.pullback (shift r p) (Align.endPhys (m.raw r p)) z := by
  rw [Align.endPhys, record, Coord.pullback, Coord.pullback, Align.endPhys,
    smul_pull, smul_smul, h.v_shift, mul_pow, mul_inv, inv_pow]

variable [RicAPI]

lemma lorentz : Lorentz (m.record r p z) :=
  (((h.small.sound h.par).lorentz h.target).pull h.det).smul
    (pow_pos (inv_pos.mpr h.speed_pos) _)

lemma metric : Coord.IsMetricAt 2 (m.record r p) z :=
  ⟨h.smooth.of_le (by decide), h.near.mono (fun _ h => h.lorentz.isSymm), h.lorentz.det_ne⟩

lemma weyl [CurvatureAPI] [ConformalAPI] (hv : Align.v z = 0) :
    Coord.weyl (m.record r p) z = 0 := by
  have s := h.small.sound h.par
  have g : Coord.IsMetricAt 2 (m.raw r p) (shift r p z) :=
    ⟨((h.small.framed h.par).smooth h.target).of_le (by decide),
      ((open_strip _).eventually_mem h.target).mono (fun _ hz => (s.lorentz hz).isSymm),
      (s.lorentz h.target).det_ne⟩
  have u : ContDiffAt ℝ ∞ (fun x => (speed r p x)⁻¹) z :=
    (h.speed_joint.inv h.speed_pos.ne').comp (f := Prod.mk p) z
      (contDiffAt_const.prodMk contDiffAt_id)
  have f : ContDiffAt ℝ 3 (shift r p) z := h.shift_cd.of_le (by decide)
  rw [h.metric.conformal_weyl (g.pullback f h.det) (u.of_le (by decide))
    (inv_ne_zero h.speed_pos.ne') (Eventually.of_forall fun _ => rfl),
    g.weyl_pullback f h.det, s.weyl h.target (by rw [h.v_shift, hv, zero_mul])]
  suffices ∀ A : Mat 4 4, pull4 0 A = 0 by rw [this, smul_zero]
  intro A; ext; simp [pull4, eval4]

lemma ricci [CurvatureAPI] (hv : Align.v z ≠ 0) :
    Coord.ricci (Align.endPhys (m.record r p)) z = 0 := by
  have s := h.small.sound h.par
  have ne : Align.v (shift r p z) ≠ 0 :=
    h.v_shift.symm ▸ mul_ne_zero hv h.speed_pos.ne'
  have lor {x} (hx : x ∈ strip r.endTime) (hne : Align.v x ≠ 0) :
      Lorentz (Align.endPhys (m.raw r p) x) :=
    (s.lorentz hx).smul (inv_pos.mpr (sq_pos_of_ne_zero hne))
  have cd : ContDiffAt ℝ ∞ (Align.endPhys (m.raw r p)) (shift r p z) :=
    (((v_cd (strip_rad h.target)).pow _).inv (pow_ne_zero _ ne)).smul
      ((h.small.framed h.par).smooth h.target)
  have g : Coord.IsMetricAt 2 (Align.endPhys (m.raw r p)) (shift r p z) := by
    refine ⟨cd.of_le (by decide), ?_, (lor h.target ne).det_ne⟩
    filter_upwards [(open_strip _).eventually_mem h.target,
      Align.continuous_v.continuousAt.eventually_ne ne]
    exact fun _ hx hv => (lor hx hv).isSymm
  rw [Coord.ricci_congr (show _ =ᶠ[𝓝 z] Coord.pullback (shift r p) (Align.endPhys (m.raw r p))
      from h.near.mono fun _ h => h.phys_eq),
    g.ricci_pullback (h.shift_cd.of_le (by decide)) h.det,
    Coord.pullback, s.ricci h.target ne, zero_pull]

lemma radial_pair : ∃ d > 0, ∀ a, bil (m.record r p z) a (radialVec z) = d * a 0 := by
  obtain ⟨y, hy, rfl⟩ := h.exists_frame
  have f := h.forward_fits hy
  refine ⟨_, mul_pos (pow_pos (inv_pos.mpr h.speed_pos) 2)
    (mul_pos h.slope_pos ((h.small.sound h.par).pos f)), fun a => ?_⟩
  have eq : radialVec (project y) = tv (forward r y).frame := radialVec_fit hy
  rw [record_pair, h.d_radial, eq, bil_smul_right, h.forward_project hy,
    (h.small.framed h.par).pair f, Pack.pair, blanket_tv f.valid, h.d_head]
  rarith

lemma radial : ∃ d > 0, m.record r p z *ᵥ tx 0 (dir (sp z)) = tx d 0 := by
  obtain ⟨d, hd, e⟩ := h.radial_pair
  refine ⟨d, hd, ?_⟩
  change _ *ᵥ radialVec z = _
  funext i
  rw [← one_mul ((m.record r p z *ᵥ radialVec z) i), ← single_dotProduct, ← bil, e]
  cases i using Fin.cases <;> simp [Ne.symm (Fin.succ_ne_zero _)]

end Spot

/-! ## Early and boundary conditions -/

lemma slip_plain (y : Y) (a) : slip y 0 a = screen y a := by simp [slip]

lemma schwarz [Align.EndAPI] (hy : Fits t p y)
    {f} (hf : f = 1 / 2 - y.v ∨ y.v = 0) (a b) :
    bil (Align.schwEnd (project y)) a b = blanket y rd 1 0 f a b := by
  simp only [Align.EndAPI.bil_schwEnd, hy.project_dir, hy.project_v, hy.project_rad,
    blanket, slip_plain, rd_mv, screen_dot hy.valid, radial]
  rcases hf with rfl|h
  · rarith
  · rw [h]; rarith

lemma undo (off : ∀ᶠ z' in 𝓝 z, lens r p z' = 0) (m : Player) :
    m.record r p z = m.raw r p z := by
  have e : shift r p =ᶠ[𝓝 z] id := off.mono fun x hx => by simp [shift, hx]
  refine bil_ext fun a b => ?_
  rw [record_pair, e.fderiv_eq, e.eq_of_nhds]
  simp [speed, off.self_of_nhds]

namespace Spot
variable (h : m.Spot r p z)
include h

lemma solo (hu : z 0 < r.solo) : m.record r p z = m.raw r p z := by
  refine undo ?_ _
  filter_upwards [h.near, (continuous_apply _).continuousAt.eventually (gt_mem_nhds hu)]
    with z h hu
  obtain ⟨y, hy, rfl⟩ := h.exists_frame
  rw [h.small.lens_eq hy]
  exact (h.small.ok.solo_mode _ le_rfl).gauge_off hu

lemma late (hu : (24 / 5) * r.U < z 0) : m.record r p z = m.raw r p z := by
  refine undo ?_ _
  filter_upwards [h.near, (continuous_apply _).continuousAt.eventually (lt_mem_nhds hu)]
    with z h hu
  obtain ⟨y, hy, rfl⟩ := h.exists_frame
  rw [h.small.lens_eq hy]
  exact h.small.ok.gauge_off _ fun b => lt_of_lt_of_le (by norm_num : (1 : ℝ) / 4 < 1)
    ((h.small.ok.late_beat hu.le b).trans (le_abs_self _))

variable [Align.EndAPI]

lemma before (hu : z 0 < 0) : m.record r p z = Align.schwEnd z := by
  rw [h.solo (hu.trans h.small.ok.solo_pos)]
  obtain ⟨y, hy, rfl⟩ := h.exists_frame
  have j := h.small.ready.canonical.still hy.box hu.le
  have H : (m.pack r).hereH y = rd := funext fun _ => funext (j.H _)
  have Q : (m.pack r).hereQ y = 0 := funext j.Q
  refine bil_ext fun a b => ?_
  rw [(h.small.framed h.par).pair hy, Pack.pair, H, Q, j.E, j.F]
  exact (schwarz hy (.inl rfl) ..).symm

lemma scri (hv : Align.v z = 0) : m.record r p z = Align.schwEnd z := by
  rw [h.scri_eq hv]
  obtain ⟨⟨x, v⟩, hy, rfl⟩ := h.exists_frame
  obtain rfl : v = 0 := hy.project_v.symm.trans hv
  have j := h.small.ready.canonical.low hy.box.1
  have H : (m.pack r).hereH (x, 0) = rd := funext fun _ => funext fun _ => (j.H _ _).val
  have Q : (m.pack r).hereQ (x, 0) = 0 := funext fun _ => (j.Q _).val
  refine bil_ext fun a b => ?_
  rw [(h.small.framed h.par).pair hy, Pack.pair, H, Q, j.E.val]
  exact (schwarz hy (.inr rfl) ..).symm

end Spot

def blade (R : Fr) (a : V 3) : Row ℝ := fun i => R i.succ ⬝ᵥ a

lemma slip_space (y q a) :
    slip y q (tx 0 a) = (1 + y.v)⁻¹ • blade y.frame a := by
  funext i; simp [slip, screen, blade]

lemma pair_space (g : Pack Bulk) (y a b) :
    g.pair y (tx 0 a) (tx 0 b) =
      (1 + y.v)⁻¹ ^ 2 * innerR (blade y.frame a) (mv (g.hereH y) (blade y.frame b)) := by
  rw [Pack.pair, blanket, slip_space, slip_space, mv_smul,
    innerR_smul, innerR_comm, innerR_smul, innerR_comm]
  change _ * (0 * _ + _ * 0 - _ * (0 * 0)) + _ = _
  rarith

lemma matrix_stationary {H : ℝ → Two ℝ} (a b) (hv : H 0 = rd)
    (d : ∀ i j, HasDerivAt (fun v => H v i j) 0 0) :
    HasDerivAt (fun v => (1 + v)⁻¹ ^ 2 * innerR a (mv (H v) b)) (-2 * innerR a b) 0 := by
  have row (i) : HasDerivAt (fun v => a i * mv (H v) b i) 0 0 := by
    simpa using! ((((d i 0).mul_const (b 0)).add
      ((d i 1).mul_const (b 1))).const_mul (a i))
  have w : HasDerivAt (fun v => innerR a (mv (H v) b)) 0 0 := by
    simpa using! (row 0).add (row 1)
  simpa [hv, rd_mv] using! ((((hasDerivAt_id (0 : ℝ)).const_add 1).inv (by simp)).pow 2).mul w

lemma Spot.after [Align.EndAPI] (h : m.Spot r p z) (hθ : r.θ = 0) (hv : Align.v z = 0)
    (hu : 4.8 * r.U < z 0) : Align.EndNormalized (m.record r p) z := by
  refine ⟨fun a b => by rw [h.scri hv]; exact (Align.EndAPI.normalized_schwEnd hv).value a b,
    ?_⟩
  rw [show (4.8 : ℝ) = 24 / 5 by norm_num] at hu
  obtain ⟨⟨x, v⟩, hy, rfl⟩ := h.exists_frame
  obtain rfl : v = 0 := hy.project_v.symm.trans hv
  have can := h.small.ready.canonical
  have j := can.low hy.box.1
  rw [show sp (project (x, 0)) = x.frame 0 by
    rw [project, sp_tx]; change (1 + (0 : ℝ)) • x.frame 0 = _; simp]
  intro a b ha _
  have d := (((h.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    (ray_deriv x 0)).bil (hasDerivAt_const 0 (tx 0 a)) (hasDerivAt_const 0 (tx 0 b)))
  have e : innerR (blade x.frame a) (blade x.frame b) = a ⬝ᵥ b := by
    have h := (show x.frame.Valid from hy.valid).dot a b
    rw [ha, zero_mul, zero_add] at h
    exact h
  simp only [bil_zero_left, bil_zero_right, add_zero] at d
  rw [← e]
  refine d.unique ((matrix_stationary (H := fun v => (m.pack r).hereH (x, v)) _ _
    (funext fun _ => funext fun _ => (j.H _ _).val) ?_).congr_of_eventuallyEq ?_)
  · intro i k
    have dv := v_deriv (((can.smooth hy.box).H i k).differentiableAt (by simp))
    rw [(j.H i k).d1, h.small.ok.shear_late hθ hu.le] at dv
    exact dv
  · filter_upwards [ray_fits hy, (ray_deriv x 0).continuousAt.eventually h.near]
      with v hf hh
    change bil (m.record r p (project _)) _ _ = _
    unfold ray at hh
    rw [hh.late hu, (h.small.framed h.par).pair hf, pair_space]

/-! ## Stereo comparisons

Symmetry and short-time uniqueness in this construction descend through the same
mechanism, lifting spatial isometries to the frame bundles.
-/

lemma wider {s} (hs : t ≤ s) (hz : z ∈ harbor t) : z ∈ harbor s :=
  ⟨⟨hz.1.1, hz.1.2.trans_le hs⟩, hz.2⟩

lemma wider_strip {s} (hs : t ≤ s) (hz : z ∈ strip t) : z ∈ strip s :=
  ⟨hz.1.trans_le hs, hz.2⟩

lemma fits_time {s} (hy : Fits t p y) (hs : y.u < s) : Fits s p y :=
  ⟨⟨⟨hs, hy.box.1.2⟩, hy.box.2⟩, hy.valid, hy.par⟩

lemma wider_fits {s} (hs : t ≤ s) (hy : Fits t p y) : Fits s p y :=
  fits_time hy (hy.box.1.1.trans_le hs)

abbrev Mix := V 3 →ₗ[ℝ] V 3

def remix (A : Mix) : V 4 →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap.comp
    (((ContinuousLinearMap.id ℝ ℝ).prodMap A.toContinuousLinearMap).comp
      (txCLE 3).symm.toContinuousLinearMap)

lemma remix_def (A z) : remix A z = tx (z 0) (A (sp z)) := rfl
lemma remix_time (A z) : remix A z 0 = z 0 := rfl
lemma remix_sp (A z) : sp (remix A z) = A (sp z) := sp_tx ..

def reread (A : Mix) (q : V 4) (y : Y) : Y := ((y.u, fun i => A (y.frame i), q), y.v)

lemma reread_project (A q y) : remix A (project y) = project (reread A q y) := by
  rw [remix_def, project_time, project, sp_tx, map_smul]; rfl

lemma reread_def (A q y) : reread A q y = (reframe A rd q y.1, y.v) := by
  simp [reframe, reread, turn_rd]

structure Duet (m : Player) (t : ℝ) (r s : Reel) (p q : V 4) (A : Mix) : Prop where
  lt : 0 < t
  left : m.Small r
  right : m.Small s
  lp : ‖p‖ < 2
  rq : ‖q‖ < 2
  untilL : t ≤ r.endTime
  untilR : t ≤ s.endTime
  dot v w : A v ⬝ᵥ A w = v ⬝ᵥ w
  agrees : ∃ P Q, (Link.left lt p q A).Compare r.score s.score P Q

variable {s : Reel} {q : V 4}

namespace Duet
variable {A : Mix} (d : m.Duet t r s p q A)
include d

lemma fits (hy : Fits t p y) : Fits t q (reread A q y) :=
  have h : (reread A q y).frame.Valid :=
    fun _ _ => (d.dot ..).trans (hy.valid _ _)
  ⟨⟨⟨hy.box.1.1, h.norm_lt, d.rq⟩, hy.box.2⟩, h, rfl⟩

lemma v_eq (hz : z ∈ strip t) : Align.v (remix A z) = Align.v z := by
  obtain ⟨y, hy, rfl⟩ := exists_fits hz d.lp
  rw [reread_project A q, (d.fits hy).project_v, hy.project_v]; rfl

lemma lens_same (hz : z ∈ strip t) : lens s q (remix A z) = lens r p z := by
  obtain ⟨⟨⟨u, R, a⟩, v⟩, hy, rfl⟩ := exists_fits hz d.lp
  obtain rfl : a = p := hy.par
  obtain ⟨_, _, e⟩ := d.agrees
  rw [reread_project A q, d.left.lens_eq (wider_fits d.untilL hy),
    d.right.lens_eq (wider_fits d.untilR (d.fits hy)), reread_def]
  exact (e.gauge _ _ hy.box.1.1).symm

lemma radial_move (hz : z ∈ strip t) : radialVec (remix A z) = remix A (radialVec z) := by
  obtain ⟨y, hy, rfl⟩ := exists_fits hz d.lp
  rw [reread_project A q, radialVec_fit hy, radialVec_fit (d.fits hy),
    remix_def, tv, tv, sp_tx]; rfl

lemma shift_move (hz : z ∈ strip t) : shift s q (remix A z) = remix A (shift r p z) := by
  rw [shift, shift, d.lens_same hz, d.v_eq hz, d.radial_move hz, map_add, map_smul]

lemma pack_same (hy : Fits t p y) :
    Pack.MatchAt rd y (reread A q y) (m.pack r) (m.pack s) := by
  rw [reread_def]
  obtain ⟨_, _, e⟩ := d.agrees
  exact d.left.ready.compare d.right.ready (l := Link.left d.lt p q A)
    d.untilL d.untilR e hy.par hy.box (show box t (reframe A rd q y.1, y.v) by
      rw [← reread_def]; exact (d.fits hy).box)

lemma raw_move (hz : z ∈ strip t) (a b) :
    bil (m.raw s q (remix A z)) (remix A a) (remix A b) = bil (m.raw r p z) a b := by
  obtain ⟨y, hy, rfl⟩ := exists_fits hz d.lp
  have e := d.pack_same hy
  have H : (m.pack r).hereH y = (m.pack s).hereH (reread A q y) :=
    funext fun i => funext (rowsRel_rd.mp (rowsRel_rd.mp e.H i))
  have Q : (m.pack r).hereQ y = (m.pack s).hereQ (reread A q y) :=
    funext (rowsRel_rd.mp e.Q)
  have rad c : radial (reread A q y).frame (remix A c) = radial y.frame c := by
    rw [radial, remix_sp]
    exact d.dot ..
  have scr c : screen (reread A q y) (remix A c) = screen y c := by
    funext i
    rw [screen, screen, remix_sp]
    exact congrArg (_ * ·) (d.dot ..)
  rw [reread_project A q,
    (d.left.framed d.lp).pair (wider_fits d.untilL hy),
    (d.right.framed d.rq).pair (wider_fits d.untilR (d.fits hy)),
    Pack.pair, Pack.pair, H, Q, e.E, e.F]
  simp only [blanket, slip, rad, scr, remix_time]
  rfl

lemma safe (hz : z ∈ harbor t) : remix A z ∈ harbor t :=
  ⟨hz.1, by rw [d.v_eq (channel hz)]; exact hz.2⟩

lemma stereo (hz : z ∈ harbor t) (a b) :
    bil (m.record s q (remix A z)) (remix A a) (remix A b) =
      bil (m.record r p z) a b := by
  have l : m.Spot r p z := ⟨d.left, d.lp, wider d.untilL hz⟩
  have u : m.Spot s q (remix A z) := ⟨d.right, d.rq, wider d.untilR (d.safe hz)⟩
  have near : shift s q ∘ remix A =ᶠ[𝓝 z] remix A ∘ shift r p :=
    ((open_strip t).eventually_mem (channel hz)).mono fun _ => d.shift_move
  have df c : fderiv ℝ (shift s q) (remix A z) (remix A c) =
      remix A (fderiv ℝ (shift r p) z c) :=
    DFunLike.congr_fun ((u.differential.comp z (remix A).hasFDerivAt).unique
      (((remix A).hasFDerivAt.comp z l.differential).congr_of_eventuallyEq near)) c
  have mem : shift r p z ∈ strip t := ⟨by rw [shift_time]; exact hz.1.2, l.target.2⟩
  rw [record_pair, record_pair, df, df, d.shift_move (channel hz),
    d.raw_move mem, speed, speed, d.v_eq (channel hz), d.lens_same (channel hz)]

end Duet

lemma remix_id (z) : remix LinearMap.id z = z := tx_sp z
lemma remix_flip (z) : remix (-LinearMap.id) z = Seed.turn z := (turn_eq z).symm

open Real (sin cos)

def pan (a : ℝ) : Mix where
  toFun v := vec3 (cos a * v 0 - sin a * v 1) (sin a * v 0 + cos a * v 1) (v 2)
  map_add' v w := by apply vecExt3 <;> simp <;> rarith
  map_smul' r v := by apply vecExt3 <;> simp <;> rarith

lemma remix_pan (a z) : remix (pan a) z = Ax.rot a z :=
  ext4 rfl rfl rfl rfl

namespace Small

variable (h : m.Small r) (hp : ‖p‖ < 2)
include h hp

lemma reverse : m.Duet r.endTime r r p p (-LinearMap.id) :=
  ⟨h.ok.end_pos, h, h, hp, hp, le_rfl, le_rfl, fun _ _ => by simp,
    _, _, Link.parity_compare ..⟩

lemma rotate (a : ℝ) : m.Duet r.solo r r p p (pan a) := by
  refine ⟨h.ok.solo_pos, h, h, hp, hp, h.ok.solo_end.le, h.ok.solo_end.le, ?_,
    _, _, Link.axial_compare (fun _ => rfl) ?_ _ (h.ok.solo_mode p le_rfl)⟩
  · intro v w
    simp [dotProduct, Fin.sum_univ_three, pan]
    rarith [Real.sin_sq_add_cos_sq a * (v 0 * w 0 + v 1 * w 1)]
  · intro v w
    simp [pan]
    rarith [Real.sin_sq_add_cos_sq a * (v 0 * w 1 - v 1 * w 0)]

lemma parity (hz : z ∈ harbor r.endTime) :
    pull (m.record r p (Seed.turn z)) CEFE.parityQ = m.record r p z := by
  refine bil_ext fun a b => ?_
  rw [bil_pull]
  have e := (h.reverse hp).stereo hz a b
  simp only [remix_flip] at e
  exact e

lemma axial (hz : z ∈ harbor r.solo) (u) :
    pull (m.record r p (Ax.rot u z)) (Ax.rotM u) = m.record r p z := by
  refine bil_ext fun a b => ?_
  rw [bil_pull, Ax.rotM_mulVec, Ax.rotM_mulVec]
  simpa only [remix_pan] using (h.rotate hp u).stereo hz a b

/-- Recover the same early metric if changing parameters leaves the solo precursor
unchanged (application: alternative choice of boost time, with boost switched off). -/
lemma rewind (g : m.Small s) (hq : ‖q‖ < 2)
    (u : r.U = s.U) (a : r.h = s.h) (o : r.θ * p 0 = 0) (o' : s.θ * q 0 = 0)
    (hz : z ∈ harbor r.solo) : m.record s q z = m.record r p z := by
  have v : r.solo = s.solo := by simp [Reel.solo, Reel.span_eq, u, a]
  have d : m.Duet r.solo r s p q LinearMap.id := by
    refine ⟨h.ok.solo_pos, h, g, hp, hq, h.ok.solo_end.le, v.trans_le g.ok.solo_end.le,
      fun _ _ => rfl, _, _, Link.causality _
        (h.ok.solo_mode p le_rfl) (g.ok.solo_mode q v.le) r.lead s.lead ?_⟩
    intro z _
    exact (r.intro_base z p o).trans (by
      simp only [Reel.width, u, a]; exact (s.intro_base z q o').symm)
  exact bil_ext fun _ _ => by simpa only [remix_id] using d.stereo hz _ _

end Small

/-! ## Signal detection on the equator -/

def equator (n : V 3) : Fr :=
  vec3 n (vec3 (-n 1) (n 0) 0) (vec3 0 0 1)

structure Longitude (R : Fr) : Prop where
  zero : R 0 2 = 0
  east : R 1 = vec3 (-(R 0 1)) (R 0 0) 0
  north : R 2 = vec3 0 0 1

lemma fits_longitude (hz : z ∈ strip t) (hp : ‖p‖ < 2) (he : z 3 = 0) :
    ∃ y, Fits t p y ∧ Longitude y.frame ∧ project y = z := by
  let n := dir (sp z)
  have u : n ⬝ᵥ n = 1 := rad_eq_one.mp (rad_dir (rad_pos_iff.mp (strip_rad hz)))
  have e : n 2 = 0 := by change _ * z 3 = _; rw [he, mul_zero]
  have v : (equator n).Valid := by
    simp [dotProduct, Fin.sum_univ_three, e] at u
    intro i j
    fin_cases i <;> fin_cases j <;> simp [equator, dotProduct, Fin.sum_univ_three, e]
      <;> rarith [u]
  exact ⟨_, fits_hoist hz hp v, ⟨e, rfl, rfl⟩, project_hoist p rfl⟩

lemma Longitude.signal (l : Longitude y.frame) (h : y.frame.Valid) :
    atY y.1 (hoop 0 1 0) = 1 := by
  change y.frame 0 0 * y.frame 1 1 - y.frame 0 1 * y.frame 1 0 = _
  rw [l.east, vec3_1, vec3_0, mul_neg, sub_neg_eq_add]
  simpa [dotProduct, Fin.sum_univ_three, l.zero] using h 0 0

lemma Longitude.axis (l : Longitude y.frame) : Ax.axis (project y) = leg y 0 := by
  rw [leg, Fin.succ_zero_eq_one, l.east]
  refine ext4 rfl ?_ rfl ?_
  · exact (mul_neg ..).symm
  · exact (mul_zero _).symm

def mirror (z : V 4) := remix (-LinearMap.id) (remix (pan Real.pi) z)

lemma mirror_tx (u v) : mirror (tx u v) = tx u (vec3 (v 0) (v 1) (-v 2)) := by
  simp [mirror, remix_def, pan]
  congr 1
  apply vecExt3 <;> simp

lemma Longitude.mirror_point (l : Longitude y.frame) :
    mirror (project y) = project y := by
  rw [project, mirror_tx]
  congr 1
  exact vecExt3 rfl rfl (by simp [l.zero])

lemma Longitude.mirror_east (l : Longitude y.frame) : mirror (leg y 0) = leg y 0 := by
  rw [leg, mirror_tx, Fin.succ_zero_eq_one, l.east]
  congr 1
  exact vecExt3 rfl rfl (by simp)

lemma Longitude.mirror_north (l : Longitude y.frame) :
    mirror (leg y 1) = -(leg y 1) := by
  rw [leg, mirror_tx, Fin.succ_one_eq_two, l.north]
  apply same_vec
  · simp
  · rw [sp_tx, sp_neg, sp_tx]
    apply vecExt3 <;> simp

namespace Small

variable (h : m.Small r) (hp : ‖p‖ < 2)
include h hp

lemma mirror_symm (hz : z ∈ harbor r.solo) (a b) :
    bil (m.record r p (mirror z)) (mirror a) (mirror b) =
      bil (m.record r p z) a b :=
  let rot := h.rotate hp Real.pi
  ((h.reverse hp).stereo (wider h.ok.solo_end.le (rot.safe hz)) _ _).trans
    (rot.stereo hz a b)

lemma spot (hz : z ∈ harbor r.solo) : m.Spot r p z :=
  ⟨h, hp, wider h.ok.solo_end.le hz⟩

omit hp in
lemma tune_in (hy : Fits r.solo p y) (l : Longitude y.frame)
    (hz : project y ∈ harbor r.solo) :
    drift (m.record r p) (project y) = y.v * (m.pack r).Q 0 y ∧
      DifferentiableAt ℝ (drift (m.record r p)) (project y) := by
  have s := h.spot hy.norm_lt hz
  have wy := wider_fits h.ok.solo_end.le hy
  have eq a b :
      bil (m.record r p (project y)) a b = (m.pack r).pair y a b :=
    (s.solo hz.1.2).symm ▸ (h.framed hy.norm_lt).pair wy a b
  have H i j :
      bil (m.record r p (project y)) (leg y i) (leg y j) = (m.pack r).hereH y i j :=
    (eq _ _).trans (blanket_screen hy.valid hy.pos.ne' ..)
  have zero : (m.pack r).hereH y 1 0 = 0 := by
    have e := h.mirror_symm hy.norm_lt hz (leg y 1) (leg y 0)
    rw [l.mirror_point, l.mirror_north, l.mirror_east, bil_neg_left, H] at e
    rarith [e]
  have den : bil (m.record r p (project y)) (Ax.axis (project y)) (Ax.axis (project y)) ≠ 0 := by
    rw [l.axis, H]
    exact (h.diag wy.box 0).ne'
  constructor
  · rw [drift, div_eq_iff den, l.axis, H, show Ax.dt = tu from ext4 rfl rfl rfl rfl, eq,
      Pack.pair, blanket, radial_leg hy.valid, radial_tu, slip_tu, slip_leg hy.valid hy.pos.ne',
      mv_rd]
    simp [innerR_eq, flp, leg, zero, Pack.hereQ]
  · have ax := (Ax.contDiff_axis (k := ∞)).contDiffAt (x := project y)
    exact (((s.smooth.bil (contDiffAt_const (c := Ax.dt)) ax).neg.div
      (s.smooth.bil ax ax) den).differentiableAt (by simp))

lemma loud (armed : r.Armed p) (hz : z ∈ harbor r.solo) (he : z 3 = 0)
    (hv : 0.25 ≤ Align.v z) :
    atY (z 0, p) r.intro / 10 ≤ shearDrift (m.record r p) z := by
  obtain ⟨y, hy, l, rfl⟩ := fits_longitude (channel hz) hp he
  obtain rfl := hy.par
  rw [hy.project_v, show (0.25 : ℝ) = 1 / 4 by norm_num] at hv
  obtain ⟨d, hd, dd⟩ := h.opens hy.box armed hy.valid l.zero (l.signal hy.valid) hv
  have dr := ray_deriv y.1 y.v
  have e : drift (m.record r y.par) ∘ ray y.1 =ᶠ[𝓝 y.v]
      fun v => v * (m.pack r).Q 0 (y.1, v) := by
    filter_upwards [ray_fits hy, dr.continuousAt.eventually ((water _).eventually_mem hz)]
      with v hy hz
    exact (h.tune_in hy l hz).1
  rw [shearDrift, hy.project_dir]
  exact hd.trans_eq ((dd.congr_of_eventuallyEq e).unique
    ((h.tune_in hy l hz).2.hasFDerivAt.comp_hasDerivAt _ dr))

/-! ## Delivery -/

lemma launch (armed : r.Armed p) (ht : t ≤ r.solo) {start strength}
    (peak : ∀ u, start ≤ u → u < t → strength ≤ atY (u, p) r.intro) :
    Opening t start (0.1 * strength) (m.record r p) where
  parity hz := h.parity hp (wider (ht.trans h.ok.solo_end.le) hz)
  axial hz := h.axial hp (wider ht hz)
  opens hz he hv := by
    have lo := h.loud hp armed (wider ht hz) he hv.1
    constructor
    · exact le_trans (div_nonneg (r.intro_nn armed _) (by norm_num)) lo
    · intro hs
      rw [show (0.1 : ℝ) = 1 / 10 by norm_num]
      rarith [peak _ hs hz.1.2, lo]

variable [RicAPI] [Align.EndAPI] [CurvatureAPI] [ConformalAPI]

lemma sails (ht : t ≤ r.endTime) : Sails t (m.record r p) :=
  have s {z} (hz : z ∈ harbor t) : m.Spot r p z := ⟨h, hp, wider ht hz⟩
  { cd hz := (s hz).smooth
    lorentz hz := (s hz).lorentz
    weyl hz := (s hz).weyl
    ricci hz := (s hz).ricci
    radial hz := (s hz).radial
    before hz := (s hz).before }

lemma wake (hθ : r.θ = 0) : Wake r.U (m.record r p) where
  toSails := h.sails hp (le_refl _)
  parity := h.parity hp
  scri hz := Spot.scri ⟨h, hp, hz⟩
  after hz := Spot.after ⟨h, hp, hz⟩ hθ

end Small

lemma tap_room (p : Tap) : ‖p.val‖ < 2 := p.property.trans_lt (by norm_num)

lemma Small.runs (h : m.Small r) :
    Seed.Runs (fun p : Tap => m.record r p.val) (harbor r.endTime) := by
  filter_upwards [(water _).mem_nhdsSet.mpr Subset.rfl] with z hz
  intro p
  have s : m.Spot r p.val z := ⟨h, tap_room _, hz⟩
  have a : TendsCAt ∞ (𝓝 p) (fun q x => (q.val, x)) (fun x => (p.val, x)) z :=
    (tendsCAt_const continuous_subtype_val.continuousAt).prodMk contDiffAt_id.tendsCAt
  exact a.andThen s.joint.tendsCAt

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Profile.Player
