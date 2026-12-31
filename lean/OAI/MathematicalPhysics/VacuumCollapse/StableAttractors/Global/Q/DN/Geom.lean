module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Match
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticalBand
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Common
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.FrameCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.FaceDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticsFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ProjectionFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ZoomFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorConformal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Basis and tetrad calculus

Geometric identities for moving between [V]'s optical spacetimes
and our lifted system (Bridge). Contents:

* Basis geometry: linear algebra, rotation and section metrics, zoom.
* Matrix calculus for the lifted frame: metric descent, shear and transport,
  structure equations, Bianchi and the conformal vacuum criterion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Geom

open scoped Accelerate FastAdditive

set_option autoImplicit false

/-!
## Basis geometry

Pointwise basis geometry. Frames are columns.
`bg` is the background frame; `changeMat` the transition to the state frame (`basis`).
-/

@[expose] public section
noncomputable section

open scoped Entries TensRing

section Basis

/-- Columns of the reference round frame, as angular vectors. -/
def sky (x : Shell) : Mat 3 2 :=
  Mat.tp (screen x.2)

/-- The two reference angular vectors, lifted to spacetime. -/
def rays (x : Shell) : Mat 4 2 :=
  Mat.tp fun i => Opt.A (project x) (screen x.2 i)

/-- Background frame (L, ∂u, reference angular frame). -/
def bg (x : Shell) : Mat 4 :=
  Mat.tp ![Opt.L (project x), Opt.U (project x), (rays x).col 0, (rays x).col 1]

/-- First two components of b (i.e. dropping the vertical one). -/
def bh (s : State) : X 2 := fun i => b s i.castSucc

/-- Reference section metric. -/
def skyMetric (x : Shell) (g : Mat 4) : Mat 2 := g.pull (rays x)

/-- Matrix of the last two standard basis vectors. -/
def iota : Mat 4 2 := ![![0, 0], ![0, 0], ![1, 0], ![0, 1]]

open Formal (Dir)

/-- The projected direction in tetrad coordinates. -/
def leg : Dir → X 4
  | .L => ![1, 0, 0, 0]
  | .N => ![0, 1, 0, 0]
  | .e i => iota.col i
  | .V => 0

/-- Matrix expressing the tetrad in the background columns. Note the transpose
convention on horiz: observer frame index first (row), reference index second. -/
def changeMat (s : State) : Mat 4 :=
  Mat.tp ![leg .L, (f s)⁻¹ • (leg .N + iota.mv (bh s)),
    iota.mv (horiz s 0), iota.mv (horiz s 1)]

/-- Hypotheses on an individual bundle point. -/
structure Here (x : Shell) : Prop where
  neg : x.1.1 < 0
  unit : ‖x.2‖ = 1

variable {x : Shell} {s : State} {g : Mat 4}

theorem fpos (s : State) : 0 < f s := Real.exp_pos _

theorem det_horiz (s : State) : (horiz s).det = det s := by
  entries (defs := [det, horiz])

theorem mink_inv : mink.inv = mink :=
  Mat.inv_eq_left_inv (by entries (defs := [mink]))

theorem mink_symm : mink.Symm := by entries (defs := [mink])

theorem mink_lorentz : IsLorentz mink := by
  let v : X 4 := ![1, 1, 0, 0]
  refine ⟨mink_symm, v, ?_, fun w hw h => ?_⟩
  · rw [show mink.bil v v = -2 by entries (defs := [mink, v])]
    norm_num
  rw [show mink.bil w w = (Mat.one 4).bil w w by entries (defs := [mink, v]) [h]]
  exact Mat.PosDef.one.pos w hw

theorem basis_L (x s) : (basis x s).mv (leg .L) = Opt.L (project x) := by
  entries (defs := [basis, leg])

theorem ray_sky (x v) : Opt.A (project x) ((sky x).mv v) = (rays x).mv v := by
  entries (defs := [Opt.A, rays, sky])

/-- Coordinates of the square frame. -/
theorem bg_mv (x) (v : X 4) :
    (bg x).mv v = v 0 • Opt.L (project x) + v 1 • Opt.U (project x) +
        Opt.A (project x) ((sky x).mv ![v 2, v 3]) := by
  rw [ray_sky]
  entries (defs := [bg, Mat.col])

theorem basis_eq (x s) : basis x s = (bg x).mm (changeMat s) := by
  have sh : shift x s = (sky x).mv (bh s) := by
    entries (defs := [shift, bh, sky])
  have sc (i) : scr x s i = (sky x).mv (horiz s i) := by
    entries (defs := [scr, sky])
  rw [basis, sh, sc, sc, ray_sky, ray_sky, ray_sky]
  entries (defs := [bg, changeMat, Mat.col, iota, leg])

theorem rays_frame (x) (s) :
    (rays x).mm (horiz s).tp = (basis x s).mm iota := by
  rw [basis_eq]
  entries (defs := [bg, Mat.col, iota, changeMat, leg])

theorem rays_pull (x) (g s) :
    (skyMetric x g).pull (horiz s).tp = (g.pull (basis x s)).pull iota := by
  rw [skyMetric, ← Mat.pull_mm, ← Mat.pull_mm, rays_frame]

theorem sect_sky (x g u v) :
    Opt.sect (project x) g ((sky x).mv u) ((sky x).mv v) = (skyMetric x g).bil u v := by
  rw [Opt.sect, ray_sky, ray_sky, skyMetric, Mat.pull_bil]

namespace Here
variable (h : Here x)
include h

theorem u : ret (project x) = x.1.1 := ret_project h.neg h.unit
theorem y : uncY (project x) = x.1.2 := uncY_project h.neg h.unit
theorem θ : Opt.dir (project x) = theta x.2 := dir_project h.neg h.unit
theorem ret_neg : ret (project x) < 0 := h.u.trans_lt h.neg

theorem screen_tan (i) : Opt.dir (project x) ⬝ᵥ screen x.2 i = 0 :=
  h.θ.symm ▸ theta_dot_screen h.unit _

theorem sky_ortho : (sky x).tp.mm (sky x) = Mat.one 2 := by
  funext i j
  exact screen_dot h.unit i j

theorem sky_tan (v : X 2) : Opt.dir (project x) ⬝ᵥ (sky x).mv v = 0 := by
  have hd : (sky x).tp.mv (Opt.dir (project x)) = 0 := by
    funext i
    exact (dotProduct_comm ..).trans (h.screen_tan i)
  rw [← Mat.dot_tp_mv, hd, dotProduct_zero]

theorem sky_full {v : X 3} (hv : Opt.dir (project x) ⬝ᵥ v = 0) :
    (sky x).mv ((sky x).tp.mv v) = v := by
  refine Eq.trans ?_ (screen_sum h.unit (h.θ ▸ hv))
  entries (defs := [sky])

theorem bg_du (v : X 4) :
    Opt.du (project x) ⬝ᵥ (bg x).mv v = v 1 := by
  rw [bg_mv, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    Opt.du_L h.ret_neg, Opt.du_U h.ret_neg, Opt.du_A h.ret_neg (h.sky_tan _),
    smul_zero, zero_add, add_zero, smul_eq_mul, mul_one]

theorem bg_dy (v : X 4) :
    Opt.dy (project x) ⬝ᵥ (bg x).mv v = -v 0 := by
  rw [bg_mv, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    Opt.dy_L h.ret_neg, Opt.dy_U h.ret_neg, Opt.dy_A h.ret_neg (h.sky_tan _),
    smul_zero, add_zero, add_zero, smul_eq_mul, mul_neg_one]

theorem bg_det : (bg x).det ≠ 0 := by
  refine Mat.det_ne_of_ker fun v hv => ?_
  have hy := h.bg_dy v
  have hu := h.bg_du v
  rw [hv, dotProduct_zero] at hy hu
  rw [bg_mv, ← hu, neg_eq_zero.mp hy.symm, zero_smul, zero_smul, zero_add,
    zero_add, ← Opt.A_zero (project x)] at hv
  have hs := Opt.A_injective h.ret_neg hv
  apply_fun (sky x).tp.mv at hs
  rw [← Mat.mm_mv, h.sky_ortho, Mat.one_mv, Mat.mv_zero] at hs
  entries [hs, hy, hu]

theorem basis_det (hd : 0 < det s) : (basis x s).det ≠ 0 := by
  have ht : (changeMat s).det = (f s)⁻¹ * (horiz s).det := by
    entries (defs := [changeMat, iota, leg])
  rw [basis_eq, Mat.det_mm, ht, det_horiz]
  exact mul_ne_zero h.bg_det (mul_ne_zero (inv_ne_zero (fpos s).ne') hd.ne')

theorem basis_isometry (hd : 0 < det s) : (metric x s).pull (basis x s) = mink :=
  Mat.inv_pull_cancel _ (h.basis_det hd)

end Here

/-- The given state determines the metric at the given point. -/
structure Point (x : Shell) (g : Mat 4) (s : State) : Prop extends Here x where
  pos : 0 < det s
  eq : g = metric x s

theorem Here.point (h : Here x) (hd : 0 < det s) : Point x (metric x s) s :=
  ⟨h, hd, rfl⟩

theorem Here.du_frame (h : Here x) (s v) :
    Opt.du (project x) ⬝ᵥ (basis x s).mv v = (f s)⁻¹ * v 1 := by
  rw [basis_eq, Mat.mm_mv, h.bg_du]
  entries (defs := [changeMat, iota, leg])

theorem Here.dy_frame (h : Here x) (s v) :
    Opt.dy (project x) ⬝ᵥ (basis x s).mv v = -v 0 := by
  rw [basis_eq, Mat.mm_mv, h.bg_dy]
  entries (defs := [changeMat, iota, leg])

theorem dotProduct_ext {d} {a b : X d} (h : ∀ v, v ⬝ᵥ a = v ⬝ᵥ b) : a = b := by
  funext i
  simpa only [single_dotProduct, one_mul] using h (Pi.single i 1)

namespace Point
variable (p : Point x g s)
include p

theorem basis_det : (basis x s).det ≠ 0 := p.toHere.basis_det p.pos

theorem horiz_det : (horiz s).det ≠ 0 := (det_horiz s).symm ▸ p.pos.ne'

theorem pull : g.pull (basis x s) = mink := p.eq.symm ▸ p.toHere.basis_isometry p.pos

theorem lorentz : IsLorentz g := by
  rw [p.eq]
  exact mink_lorentz.pull (by rw [Mat.det_inv]; exact inv_ne_zero p.basis_det)

theorem L_flat : g.mv (Opt.L (project x)) = (-f s) • Opt.du (project x) := by
  apply dotProduct_ext
  rintro r
  obtain ⟨v, rfl⟩ := Mat.mv_surjective p.basis_det r
  rw [← basis_L x s, ← Mat.bil_eq_dot, ← Mat.pull_bil, p.pull,
    dotProduct_smul, dotProduct_comm _ (Opt.du _), p.du_frame]
  entries (defs := [mink, leg]) [(fpos s).ne']

theorem opt_f : Opt.f (project x) g = f s := by
  rw [Opt.f, p.lorentz.symm.bil, Mat.bil_eq_dot, p.L_flat, dotProduct_smul,
    dotProduct_comm, Opt.du_U p.ret_neg, smul_eq_mul, mul_one, neg_neg]

theorem N_flat : g.mv ((basis x s).mv (leg .N)) = Opt.dy (project x) := by
  apply dotProduct_ext
  intro r
  obtain ⟨v, rfl⟩ := Mat.mv_surjective p.basis_det r
  rw [← Mat.bil_eq_dot, ← Mat.pull_bil, p.pull,
    dotProduct_comm _ (Opt.dy _), p.dy_frame]
  entries (defs := [mink, leg])

theorem basis_N : (basis x s).mv (leg .N) = Opt.N (project x) g := by
  rw [Opt.N, ← p.N_flat, Mat.inv_mv_mv p.lorentz.det]

theorem form : Opt.Form (project x) g where
  ret_neg := p.ret_neg
  lorentz := p.lorentz
  f_pos := p.opt_f.symm ▸ fpos s
  null := by
    rw [← p.basis_N, p.dy_frame]
    exact neg_zero
  L_flat := p.opt_f.symm ▸ p.L_flat

end Point

theorem Point.section_ortho (p : Point x g s) :
    (skyMetric x g).pull (horiz s).tp = Mat.one 2 := by
  rw [rays_pull, p.pull]
  entries (defs := [mink, iota])

namespace Here
variable (h : Here x)
include h

theorem sky_dot (u v) : (sky x).mv u ⬝ᵥ (sky x).mv v = u ⬝ᵥ v := by
  rw [← Mat.dot_tp_mv, ← Mat.mm_mv, h.sky_ortho, Mat.one_mv, dotProduct_comm]

theorem round_iff (g) :
    Opt.Round (project x) g ↔ skyMetric x g = Mat.one 2 := by
  constructor
  · intro hr
    refine Mat.ext_bil fun u v => ?_
    rw [← sect_sky, hr _ _ (h.sky_tan _) (h.sky_tan _), h.sky_dot, Mat.one_bil]
  · intro hr u v hu hv
    rw [← h.sky_full hu, ← h.sky_full hv, sect_sky, hr, h.sky_dot, Mat.one_bil]

theorem sky_pos (hg : Opt.Form (project x) g) : (skyMetric x g).PosDef := by
  refine ⟨hg.lorentz.symm.pull _, fun u hu => ?_⟩
  rw [← sect_sky]
  refine hg.sect_pos (h.sky_tan _) (fun he => hu ?_)
  rw [← Mat.one_mv u, ← h.sky_ortho, Mat.mm_mv, he, Mat.mv_zero]

end Here

theorem Point.round_iff (p : Point x g s) :
    Opt.Round (project x) g ↔ (horiz s).mm (horiz s).tp = Mat.one 2 := by
  have hd : (horiz s).tp.det ≠ 0 := by rw [Mat.det_tp]; exact p.horiz_det
  rw [p.toHere.round_iff, ← (Mat.pull_injective hd).eq_iff]
  rw [p.section_ortho, Mat.pull, Mat.tp_tp, Mat.one_mm, eq_comm]

/-- The shift components prescribed by the optical metric. -/
def drift (x : Shell) (g : Mat 4) : X 2 :=
  iota.tp.mv ((bg x).inv.mv (Opt.f (project x) g • Opt.N (project x) g))

theorem Point.shift_eq (p : Point x g s) : bh s = drift x g := by
  rw [drift, p.opt_f, ← p.basis_N, basis_eq, Mat.mm_mv, Mat.mv_smul,
    Mat.inv_mv_mv p.bg_det]
  entries (defs := [changeMat, iota, leg]) [(fpos s).ne']

/-- To give a Point with a metric in optical form, we need only the lapse and
shift conditions and the orthonormal-frame identity. -/
theorem Here.mkPoint (h : Here x) (hd : 0 < det s) (hg : Opt.Form (project x) g)
    (hf : Opt.f (project x) g = f s) (hb : bh s = drift x g)
    (he : (skyMetric x g).pull (horiz s).tp = Mat.one 2) :
    Point x g s := by
  let w := (bg x).inv.mv (Opt.f (project x) g • Opt.N (project x) g)
  have hw : (bg x).mv w = _ := Mat.mv_inv_mv h.bg_det _
  have hw0 := h.bg_dy w
  rw [hw, dotProduct_smul, hg.null, smul_zero] at hw0
  have hw1 := h.bg_du w
  rw [hw, dotProduct_smul, hg.du_N, smul_eq_mul, mul_inv_cancel₀ hg.f_pos.ne'] at hw1
  have nd : (basis x s).mv (leg .N) = Opt.N (project x) g := by
    change bh s = iota.tp.mv w at hb
    have hc : (changeMat s).mv (leg .N) = (f s)⁻¹ • w := by
      entries (defs := [iota, changeMat, leg]) [hb, hw0, hw1]
    rw [basis_eq, Mat.mm_mv, hc, Mat.mv_smul, hw, hf, inv_smul_smul₀ (fpos s).ne']

  let G := g.pull (basis x s)
  have lig (v) : G.bil (leg .L) v = -v 1 ∧ G.bil (leg .N) v = -v 0 := by
    unfold G
    rw [Mat.pull_bil, Mat.pull_bil, basis_L, hg.L_bil, h.du_frame, hf,
      neg_mul, ← mul_assoc, mul_inv_cancel₀ (fpos s).ne', one_mul, nd, hg.N_bil, h.dy_frame]
    exact ⟨rfl, rfl⟩
  have em : G.pull iota = Mat.one 2 := (rays_pull x g s).symm.trans he
  have sm : G.Symm := hg.lorentz.symm.pull _
  refine ⟨h, hd, Mat.pull_injective (h.basis_det hd) ?_⟩
  beta_reduce
  rw [h.basis_isometry hd]
  change G = mink
  entries (defs := [mink, iota, leg]) [sm, em, fun i : Fin 4 => lig ((Mat.one 4) i)]

/-! ### Invariant trace on the section -/

theorem Here.isPair_sky (h : Here x) (G : Mat 2) (hg : g.Symm) :
    Opt.IsPair (project x) g ((sky x).mv (G 0)) ((sky x).mv (G 1)) ↔
      (skyMetric x g).pull G.tp = Mat.one 2 := by
  constructor
  · rintro ⟨-, -, h0, h1, h2⟩
    rw [sect_sky] at h0 h1 h2
    have sm : (skyMetric x g).Symm := hg.pull _
    entries [h0, h1, h2, (sm.bil (G 1) (G 0)).trans h2]
  · intro hh
    refine ⟨h.sky_tan _, h.sky_tan _, ?_, ?_, ?_⟩ <;> rw [sect_sky] <;> entries [hh]

theorem Point.exists_pair (p : Point x g s) : ∃ a b, Opt.IsPair (project x) g a b :=
  ⟨_, _, (p.isPair_sky _ p.lorentz.symm).mpr p.section_ortho⟩

theorem trace_std (a b G : Mat 2) (h : a.pull G.tp = Mat.one 2) :
    a.trace b = (b.pull G.tp).tr := by
  have hd : G.tp.det ≠ 0 := by
    have hh := congrArg Mat.det h
    rw [Mat.det_pull, Mat.det_one] at hh
    intro hz
    rw [hz] at hh
    simp at hh
  rw [← Mat.trace_pull _ _ hd, h, Mat.trace, Mat.inv_one]
  entries

theorem Point.sect_trace (p : Point x g s) (k : Mat 4) {a b : X 3}
    (hp : Opt.IsPair (project x) g a b) :
    Opt.sect (project x) k a a + Opt.sect (project x) k b b =
      ((skyMetric x k).pull (horiz s).tp).tr := by
  let G : Mat 2 := ![(sky x).tp.mv a, (sky x).tp.mv b]
  have ea : (sky x).mv (G 0) = a := p.sky_full hp.tan₁
  have eb : (sky x).mv (G 1) = b := p.sky_full hp.tan₂
  rw [← ea, ← eb] at hp ⊢
  have h := (p.isPair_sky G p.lorentz.symm).mp hp
  rw [sect_sky, sect_sky, ← trace_std _ _ _ p.section_ortho, trace_std _ _ _ h]
  entries

/-! ### Scaling -/

def boost (D : ℝ) : Mat 4 :=
  ![![D⁻¹, 0, 0, 0], ![0, D, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

variable {D : ℝ}

theorem proj_zoom (hd : 0 < D) (x : Shell) :
    project (zoomShell D x) = zoom D (project x) := (zoom_basic hd.ne' ..).symm

theorem Here.zoomHere (h : Here x) (hd : 0 < D) : Here (zoomShell D x) :=
  ⟨mul_neg_of_pos_of_neg hd h.neg, h.unit⟩

theorem Here.bg_formula (h : Here x) :
    bg x = Mat.tp ![X.cons (-x.1.1) 0, X.cons x.1.2 (-theta x.2),
      (rays x).col 0, (rays x).col 1] := by
  rw [bg, Opt.L, Opt.U, h.u, h.y, h.θ]

theorem Here.bg_scale (h : Here x) (hd : 0 < D) :
    (jac (zoom D) (project x)).mm (bg x) = (bg (zoomShell D x)).mm (boost D) := by
  apply Mat.ext_mv
  intro v
  rw [Mat.mm_mv, jac_zoom_mv, h.bg_formula, (h.zoomHere hd).bg_formula]
  unfold rays Opt.A
  rw [proj_zoom hd, ret_zoom hd]
  dsimp only [zoomShell, zoomPlane]
  entries (defs := [boost, Mat.col, zoom]) [hd.ne']

theorem bg_iota (x : Shell) : (bg x).mm iota = rays x := by
  entries (defs := [bg, iota, Mat.col])

theorem Here.rays_scale (h : Here x) (hd : 0 < D) :
    (jac (zoom D) (project x)).mm (rays x) = rays (zoomShell D x) := by
  have hi : (boost D).mm iota = iota := by entries (defs := [boost, iota])
  rw [← bg_iota, ← Mat.mm_assoc, h.bg_scale hd, Mat.mm_assoc, hi, bg_iota]

theorem horiz_scale (D s) : horiz (scale D s) = horiz s :=
  funext fun _ => funext fun _ => E_scale ..

theorem Here.metric_scale (h : Here x) (hd : 0 < D) (hs : 0 < det s) :
    metric x (scale D s) = (metric (zoomShell D x) s).pull (jac (zoom D) (project x)) := by
  have hs' : 0 < det (scale D s) := by rwa [det_scale]
  have hb : (boost D).mm (changeMat (scale D s)) = (changeMat s).mm (boost D) := by
    have hh : bh (scale D s) = D • bh s := funext fun _ => b_scale ..
    unfold changeMat
    rw [horiz_scale, f_scale, hh]
    entries (defs := [boost, leg, iota])
  have hm : (jac (zoom D) (project x)).mm (basis x (scale D s)) =
      (basis (zoomShell D x) s).mm (boost D) := by
    rw [basis_eq, ← Mat.mm_assoc, h.bg_scale hd,
      basis_eq, Mat.mm_assoc, hb, Mat.mm_assoc]
  apply Mat.pull_injective (h.basis_det hs')
  beta_reduce
  rw [h.basis_isometry hs', ← Mat.pull_mm, hm, Mat.pull_mm, (h.zoomHere hd).basis_isometry hs]
  entries (defs := [boost, mink]) [hd.ne']

end Basis

/-!
## Matrix calculus for the lifted frame

Geometry on the shell with a double-null metric and a compatible state
(`Chart`). Tetrad, vertical motion, section metric derivatives, pulled
LC connection, Cartan structure equations and Bianchi in this frame.

* `tetrad` is `basis` from a state field.
* `Has`: C¹ and has a prescribed derivative in a frame direction.
* `Axial`: prescribed vertical gauge rotation.
* `descent`: a solution induces a metric.
* `shearOf`: full χ (not just STF) according to metric; cf. `read_trace`.
* `lc`: LC in frame, including vertical direction.
* `Closed`: projected bracket ↔ no horizontal torsion defect.
* `curv`: curvature with vertical bracket defect.
* `bianchi`: differential Bianchi in frame (vertical transport included).
* `decomp`, `canon`: Schouten-Weyl decomposition.
* `phys_vac`: criterion using frame Hessian and Schouten.
-/

open Formal (op Dir)
open Set

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- C¹ and has prescribed derivative along lifted leg r. -/
structure Has (v : Field) (r : Dir) (x : Shell) (g : Shell → T) (a : T) : Prop where
  reg : CAt 1 g x
  eq : op v r g x = a

variable {x : Shell} {v : Field} {r : Dir} {n : ℕ∞}
variable {g h : Shell → T} {a b : T} {s : Set Plane}

theorem act (v r) (hg : CAt 1 g x) : Has v r x g (op v r g x) := ⟨hg, rfl⟩

namespace Has

theorem diff (hg : Has v r x g a) : DifferentiableAt ℝ g x :=
  hg.reg.differentiableAt (by decide)

theorem const (v r x) (a : T) : Has v r x (fun _ => a) 0 :=
  ⟨contDiffAt_const, op_const ..⟩

theorem same (hg : Has v r x g a) (hh : Has v r x h b)
    (hs : Region s) (hx : x ∈ tube s) (he : EqOn g h (tube s)) : a = b := by
  rw [← hg.eq, ← hh.eq]
  exact tangent_all hs.1 _ hx rfl hg.reg hh.reg he

theorem change (hg : Has v r x g a) (e : a = b) : Has v r x g b := e ▸ hg

theorem add (hg : Has v r x g a) (hh : Has v r x h b) :
    Has v r x (fun z => g z + h z) (a+b) :=
  ⟨hg.reg.add hh.reg, by rw [op_add _ hg.diff hh.diff, hg.eq, hh.eq]⟩

theorem neg (hg : Has v r x g a) : Has v r x (fun z => -g z) (-a) :=
  ⟨hg.reg.neg, by rw [op_neg, hg.eq]⟩

theorem sub (hg : Has v r x g a) (hh : Has v r x h b) :
    Has v r x (fun z => g z - h z) (a-b) := by
  simp only [sub_eq_add_neg]
  exact hg.add hh.neg

theorem smul {l : Shell → ℝ} {c} (hl : Has v r x l c) (hg : Has v r x g a) :
    Has v r x (fun z => l z • g z) (c • g x + l x • a) :=
  ⟨hl.reg.smul hg.reg, by rw [op_smul _ hl.diff hg.diff, hl.eq, hg.eq]⟩

theorem mul {l m : Shell → ℝ} {c d} (hl : Has v r x l c) (hm : Has v r x m d) :
    Has v r x (fun z => l z * m z) (c * m x + l x * d) := hl.smul hm

theorem compose {f : T → U} (hg : Has v r x g a) (hf : CAt 1 f (g x)) :
    Has v r x (fun z => f (g z)) (fderiv ℝ f (g x) a) := by
  refine ⟨hf.comp x hg.reg, ?_⟩
  rw [← hg.eq, op_eq, op_eq, fderiv_fun_comp x (hf.differentiableAt (by decide)) hg.diff]
  rfl

theorem linear (hg : Has v r x g a) (M : T →L[ℝ] U) :
    Has v r x (fun z => M (g z)) (M a) :=
  (hg.compose M.contDiff.contDiffAt).change (by rw [M.fderiv])

variable {ι : Type} [Fintype ι]

theorem sum {G : ι → Shell → T} {A : ι → T} (hG : ∀ i, Has v r x (G i) (A i)) :
    Has v r x (fun z => ∑ i, G i z) (∑ i, A i) := by
  refine ⟨ContDiffAt.sum fun i _ => (hG i).reg, ?_⟩
  rw [Formal.op_sum (fun i => (hG i).diff)]
  simp only [fun i => (hG i).eq]

theorem at_i {G : Shell → ι → T} {A} (hG : Has v r x G A) (i) :
    Has v r x (fun z => G z i) (A i) :=
  hG.linear (ContinuousLinearMap.proj _)

theorem pi {G : Shell → ι → T} {A : ι → T}
    (hG : ∀ i, Has v r x (fun z => G z i) (A i)) : Has v r x G A := by
  have hr : CAt 1 G x := contDiffAt_pi.mpr fun i => (hG i).reg
  refine (act v r hr).change ?_
  funext i
  exact ((act v r hr).at_i i).eq.symm.trans (hG i).eq

theorem vec4 {p q : Shell → T} {c d : T}
    (hg : Has v r x g a) (hh : Has v r x h b)
    (hp : Has v r x p c) (hq : Has v r x q d) :
    Has v r x (fun z => ![g z, h z, p z, q z]) ![a, b, c, d] := by
  refine pi fun i => ?_
  fin_cases i
  · exact hg
  · exact hh
  · exact hp
  · exact hq

variable {d e f : ℕ} {M : Shell → Mat d e} {M' : Mat d e}

theorem entry (hM : Has v r x M M') (i j) :
    Has v r x (fun z => M z i j) (M' i j) := (hM.at_i i).at_i j

theorem tp (hM : Has v r x M M') :
    Has v r x (fun z => (M z).tp) M'.tp :=
  pi fun i => pi fun j => hM.entry j i

theorem mm {N : Shell → Mat e f} {N'} (hM : Has v r x M M') (hN : Has v r x N N') :
    Has v r x (fun z => (M z).mm (N z)) (M'.mm (N x) + (M x).mm N') := by
  refine pi fun i => pi fun j => ?_
  exact (sum fun k => (hM.entry i k).mul (hN.entry k j)).change Finset.sum_add_distrib

theorem mv {N : Shell → X e} {N'} (hM : Has v r x M M') (hN : Has v r x N N') :
    Has v r x (fun z => (M z).mv (N z)) (M'.mv (N x) + (M x).mv N') :=
  pi fun i => (sum fun k => (hM.entry i k).mul (hN.at_i k)).change Finset.sum_add_distrib

end Has

/-- Differential of pullback at metric `g` and basis `A`. -/
def variation {d e} (g : Mat d) (A : Mat d e) (k : Mat d) (B : Mat d e) :=
  k.pull A + (B.tp.mm (g.mm A) + A.tp.mm (g.mm B))

namespace Has

variable {d e : ℕ} {M : Shell → Mat d} {M' : Mat d}

theorem pull {N : Shell → Mat d e} {N'} (hM : Has v r x M M') (hN : Has v r x N N') :
    Has v r x (fun z => (M z).pull (N z)) (variation (M x) (N x) M' N') := by
  refine (hN.tp.mm (hM.mm hN)).change ?_
  rw [Mat.mm_add, variation, Mat.pull, add_left_comm]

theorem inv (hM : Has v r x M M') (hd : (M x).det ≠ 0) :
    Has v r x (fun z => (M z).inv) (-((M x).inv.mm (M'.mm (M x).inv))) := by
  refine (hM.compose ((Mat.smoothAt_inv hd).lower le_top)).change ?_
  rw [Mat.fderiv_inv hd, Mat.dInv]

end Has

def both {d} (C g : Mat d) := C.tp.mm g + g.mm C

theorem variation_right {d e} (g k : Mat d) (A : Mat d e) (C : Mat e) :
    variation g A k (A.mm C) = k.pull A + both C (g.pull A) := by
  simp only [variation, both, Mat.pull, Mat.tp_mm, Mat.mm_assoc]

theorem variation_frame {d e} (g : Mat d) (A : Mat d e) (C : Mat d) (D : Mat e) :
    variation g A (both C g) (A.mm D - C.mm A) = both D (g.pull A) := by
  simp only [variation, both, Mat.pull, Mat.tp_sub, Mat.tp_mm, Mat.sub_mm, Mat.mm_sub,
    Mat.add_mm, Mat.mm_add, Mat.mm_assoc]
  abel

theorem variation_zero {d e} (g k : Mat d) (A : Mat d e) :
    variation g A k 0 = k.pull A := by simp [variation]

/-- Pointwise basis applied to a state field. Also used off the tube. -/
def tetrad (v : Field) (x : Shell) : Mat 4 := basis x (v x)

theorem tetrad_eq (v) : tetrad v = fun x => (bg x).mm (changeMat (v x)) :=
  funext fun _ => basis_eq ..

/-- Tetrad column or zero (label V). -/
def projLeg (v : Field) (r : Dir) (x : Shell) : X 4 :=
  (tetrad v x).mv (leg r)

theorem project_reg (x : Shell) : CAt n project x := contDiff_project.contDiffAt

theorem Here.proj_dang (p : Here x) :
    ∀ j, dang j project x = ![(rays x).col 0, (rays x).col 1, 0] j := by
  have h (i) : dang i.castSucc project x = (rays x).col i := by
    rw [dang_castSucc, da_project p.neg p.unit]
    rfl
  intro j
  fin_cases j
  · exact h 0
  · exact h 1
  · exact (congrFun dang_two _).trans (dv_project p.neg p.unit)

theorem Here.proj (p : Here x) (v r) : Has v r x project (projLeg v r x) := by
  refine ⟨project_reg _, ?_⟩
  cases r <;> simp only [op, projLeg, tetrad_eq, leg, p.proj_dang, dv_project p.neg p.unit,
    du_project p.neg p.unit, dy_project p.neg p.unit, Mat.mv_zero]
  case L => entries (defs := [bg, changeMat, iota, leg])
  case N => entries (defs := [bg, changeMat, bh, Mat.col, iota, leg])
  case e i =>
    revert i
    entries (defs := [bg, changeMat, iota, Mat.col, horiz, leg])

/-- Infinitesimal rotation 1→2 of the screen. -/
def J : Mat 2 := ![![0, -1], ![1, 0]]

/-- Infinitesimal rotation extended by zero on first two coordinates. -/
def spin : Mat 4 := (iota.mm J).mm iota.tp

/-- Infinitesimal rotation action on screen matrices, [e,J].
(Not Q.vertical the quaternion vector.) -/
def vertical (e : Mat 2) := e.mm J - J.mm e

/-! ### Rays and background derivatives -/

theorem screen_reg (x : Shell) (i : Fin 2) : CAt n (fun z => screen z.2 i) x :=
  (contDiff_screen i).contDiffAt.comp x contDiffAt_snd

def rise : Mat 4 3 := fun i j => X.cons 0 (Mat.one 3 j) i

theorem rays_factor :
    rays = fun x => (-ret (project x)) • rise.mm (sky x) := by
  funext x
  entries (defs := [rays, Opt.A, rise, sky])

theorem sky_reg (x) : CAt n sky x :=
  CAt.tp (contDiffAt_pi.mpr (screen_reg x))

theorem Here.rays_reg (p : Here x) : CAt n rays x := by
  rw [rays_factor]
  exact ((Opt.contDiffAt_ret p.ret_neg).comp x (project_reg _)).neg.smul
    (CAt.mm (CAt.const rise) (sky_reg x))

theorem Here.proj_spin (p : Here x) (v) {m : X 4 → T} (hm : CAt 1 m (project x)) :
    Has v .V x (m ∘ project) 0 :=
  ((p.proj v .V).compose hm).change (by rw [projLeg, leg, Mat.mv_zero, map_zero])

theorem Here.proj_L (p : Here x) (v) : Has v .L x project (Opt.L (project x)) :=
  ⟨project_reg _, by rw [op, dy_project p.neg p.unit, neg_neg]⟩

private theorem rays_der {K : Mat 2} (h : Has v r x sky ((sky x).mm K))
    (u : Has v r x (ret ∘ project) 0) : Has v r x rays ((rays x).mm K) := by
  rw [rays_factor]
  refine (u.neg.smul ((Has.const _ _ _ rise).mm h)).change ?_
  rw [neg_zero, zero_smul, zero_add, Mat.zero_mm, zero_add,
    Mat.smul_mm, Mat.mm_assoc, Function.comp_apply]

theorem Here.rays_spin (p : Here x) (v) : Has v .V x rays ((rays x).mm J) := by
  refine rays_der ?_ ?_
  · have s : Has v .V x (fun z => screen z.2) ![screen x.2 1, -screen x.2 0] := by
      refine Has.pi fun i => ⟨screen_reg _ _, ?_⟩
      fin_cases i
      · exact dv_screen_zero x
      · exact dv_screen_one x
    exact s.tp.change (by entries (defs := [sky, J]))
  exact p.proj_spin v (Opt.contDiffAt_ret p.ret_neg)

theorem Here.rays_L (p : Here x) (v) : Has v .L x rays 0 := by
  rw [← Mat.mm_zero (rays x)]
  refine rays_der ?_ ?_
  · have s : Has v .L x (fun z => screen z.2) 0 := by
      have b : Has v .L x Prod.snd 0 := ⟨contDiffAt_snd, by rw [op_eq, fderiv_snd]; simp [vec]⟩
      refine Has.pi fun i => (b.compose (contDiff_screen i).contDiffAt).change ?_
      rw [map_zero]
      rfl
    rw [Mat.mm_zero]
    exact s.tp
  exact ((p.proj_L v).compose (Opt.contDiffAt_ret p.ret_neg)).change
    ((Opt.fderiv_ret ..).trans (Opt.du_L p.ret_neg))

theorem Here.bg_reg (p : Here x) : CAt n bg x := by
  refine CAt.tp (contDiffAt_pi.mpr fun i => ?_)
  fin_cases i
  · exact (Opt.contDiffAt_L p.ret_neg).comp x (project_reg _)
  · exact (Opt.contDiffAt_U p.ret_neg).comp x (project_reg _)
  · exact contDiffAt_pi.mpr fun j => p.rays_reg.entry j 0
  · exact contDiffAt_pi.mpr fun j => p.rays_reg.entry j 1

theorem Here.bg_spin (p : Here x) (v) : Has v .V x bg ((bg x).mm spin) := by
  have r := (p.rays_spin v).tp
  refine (Has.vec4 (p.proj_spin v (Opt.contDiffAt_L p.ret_neg))
    (p.proj_spin v (Opt.contDiffAt_U p.ret_neg)) (r.at_i 0) (r.at_i 1)).tp.change ?_
  entries (defs := [bg, spin, iota, Mat.col])

/-! ### Section metric -/

abbrev Space := X 4 → Mat 4

/-- Section metric in the reference frame. -/
def celestial (m : Space) (x : Shell) : Mat 2 := skyMetric x (m (project x))

/-- Its L rate. -/
def rate (m : Space) := celestial (fun z => fderiv ℝ m z (Opt.L z))

variable {m : Space}

theorem Here.cel_reg (p : Here x) (hm : CAt n m (project x)) : CAt n (celestial m) x :=
  CAt.pull (hm.comp x (project_reg x)) p.rays_reg

theorem Here.cel_spin (p : Here x) (v) (hm : CAt 1 m (project x)) :
    Has v .V x (celestial m) (vertical (celestial m x)) := by
  refine ((p.proj_spin v hm).pull (p.rays_spin v)).change ?_
  rw [variation_right, Mat.zero_pull, zero_add, both, show J.tp = -J by entries (defs := [J]),
    Mat.neg_mm, add_comm]
  exact (sub_eq_add_neg ..).symm

theorem Here.cel_L (p : Here x) (v) (hm : CAt 1 m (project x)) :
    Has v .L x (celestial m) (rate m x) :=
  (((p.proj_L v).compose hm).pull (p.rays_L v)).change (variation_zero ..)

theorem rate_base_reg (p : Here x) (hm : CAt (n+1) m (project x)) :
    CAt n (fun z => fderiv ℝ m z (Opt.L z)) (project x) :=
  (hm.fderiv_right (by exact_mod_cast le_refl (n+1))).clm_apply (Opt.contDiffAt_L p.ret_neg)

theorem Here.rate_reg (p : Here x) (hm : CAt (n+1) m (project x)) :
    CAt n (rate m) x := p.cel_reg (rate_base_reg p hm)

theorem Here.rate_spin (p : Here x) (v) (hm : CAt 2 m (project x)) :
    Has v .V x (rate m) (vertical (rate m x)) :=
  p.cel_spin v (rate_base_reg p hm)

/-! ### Tetrad vertical motion -/

/-- horiz for a field (E dropping the vertical part).
(Not Q.horizontal the quaternion vector.) -/
def horizontal (v : Field) (x : Shell) := horiz (v x)

theorem screen_joint {x : T} {v : T → State} (hv : CAt n v x) :
    CAt n (fun z => horiz (v z)) x :=
  CAt.mat_iff.mpr fun i j => coord_reg hv (.inr (.E i j.castSucc))

theorem horiz_reg (hv : CAt n v x) : CAt n (horizontal v) x :=
  screen_joint hv

theorem horiz_act (r) (hv : CAt 1 v x) :
    Has v r x (horizontal v) (horiz (op v r v x)) :=
  Has.pi fun i => Has.pi fun j =>
    ((act v r hv).linear (projection (.inr (.E i j.castSucc))))

/-- Vertical behavior for the tetrad coordinates alone. -/
structure Axial (v : Field) (x : Shell) : Prop where
  speed : Has v .V x (fun z => (f (v z))⁻¹) 0
  shift : Has v .V x (fun z => bh (v z)) (- J.mv (bh (v x)))
  screen : Has v .V x (horizontal v) (vertical (horizontal v x))

theorem face_axial (hv : CAt 1 v x) (hf : FaceAt v x) : Axial v x := by
  refine ⟨⟨fi_reg hv, ?_⟩, ?_, (horiz_act .V hv).change ?_⟩
  · rw [op_fi _ (hv.differentiableAt (by decide)), op, hf.spin]
    exact mul_zero _
  · have ha : Has v .V x (fun z => bh (v z)) (bh (op v .V v x)) :=
      Has.pi fun i => (act v _ hv).linear (projection (.inr (.b i.castSucc)))
    refine ha.change ?_
    rw [op, hf.spin]
    entries (defs := [bh, b, J, vB, rot3])
  · rw [op, hf.spin]
    entries (defs := [horizontal, vertical, horiz, E, J, vB, rot3, rot])

theorem bh_reg {x : T} {v : T → State} (hv : CAt n v x) :
    CAt n (fun z => bh (v z)) x :=
  contDiffAt_pi.mpr fun i => coord_reg hv (.inr (.b i.castSucc))

theorem change_reg {x : T} {v : T → State} (hv : CAt n v x) :
    CAt n (fun z => changeMat (v z)) x := by
  have hi : CAt n (fun _ => iota) x := CAt.const _
  have he (j) := hi.mv (contDiffAt_pi.mp (screen_joint hv) j)
  unfold changeMat
  refine CAt.tp (contDiffAt_pi.mpr fun j => ?_)
  fin_cases j
  · exact CAt.const (leg .L)
  · exact (fi_reg hv).smul ((CAt.const (leg .N)).add (hi.mv (bh_reg hv)))
  · exact he 0
  · exact he 1

theorem change_spin (ax : Axial v x) : Has v .V x (fun z => changeMat (v z))
    ((changeMat (v x)).mm spin - spin.mm (changeMat (v x))) := by
  have hi := Has.const v .V x iota
  have hu := (Has.const _ _ _ (leg .N)).add (hi.mv ax.shift)
  have he (i) := hi.mv (ax.screen.at_i i)
  refine (Has.vec4 (Has.const _ _ _ (leg .L)) (ax.speed.smul hu) (he 0) (he 1)).tp.change ?_
  entries (defs := [spin, J, iota, changeMat, leg, vertical, horizontal])

theorem Here.basis_reg (p : Here x) (z) :
    CAt n (Function.uncurry basis) (x, z) := by
  unfold Function.uncurry
  simp_rw [basis_eq]
  exact CAt.mm (p.bg_reg.comp (x, z) (f := Prod.fst) contDiffAt_fst) (change_reg contDiffAt_snd)

theorem Here.tet_reg (p : Here x) (hv : CAt n v x) : CAt n (tetrad v) x :=
  (p.basis_reg _).comp x (f := fun z => (z, v z)) (contDiffAt_id.prodMk hv)

theorem Here.tet_spin (p : Here x) (ax : Axial v x) :
    Has v .V x (tetrad v) ((tetrad v x).mm spin) := by
  rw [tetrad_eq]
  refine ((p.bg_spin v).mm (change_spin ax)).change ?_
  rw [Mat.mm_sub, Mat.mm_assoc, Mat.mm_assoc, add_sub_cancel]

theorem Has.inv_right {d} {M : Shell → Mat d} {K}
    (hM : Has v r x M ((M x).mm K)) (hd : (M x).det ≠ 0) :
    Has v r x (fun z => (M z).inv) (-(K.mm (M x).inv)) := by
  refine (hM.inv hd).change ?_
  rw [Mat.mm_assoc, ← Mat.mm_assoc, Mat.inv_mm_self hd, Mat.one_mm]

/-! ### Descent -/

theorem spin_skew : both spin mink = 0 := by entries (defs := [spin, iota, both, mink, J])

theorem Here.metric_reg (h : Here x) {z} (hd : 0 < det z) :
    CAt n (Function.uncurry metric) (x, z) :=
  (CAt.const mink).pull ((h.basis_reg z).matInv (h.basis_det hd))

theorem Point.tet_det (p : Point x (m (project x)) (v x)) :
    (tetrad v x).det ≠ 0 := p.basis_det

theorem Here.metric_spin (p : Here x) (hf : FaceAt v x) (hv : CAt 1 v x) :
    dv (fun z => metric z (v z)) x = 0 := by
  have t := (p.tet_spin (face_axial hv hf)).inv_right (p.basis_det hf.det_pos)
  refine ((Has.const _ _ _ mink).pull t).eq.trans ?_
  have h := variation_frame mink (tetrad v x).inv spin 0
  rw [spin_skew, Mat.mm_zero, zero_sub, both, Mat.tp_zero, Mat.zero_mm, Mat.mm_zero, zero_add] at h
  exact h

theorem here (hs : Region s) (hx : x ∈ tube s) : Here x :=
  ⟨(hs.2 _ hx.1).1, hx.2⟩

theorem base_proj (hs : Region s) (hx : x ∈ tube s) : project x ∈ base s :=
  project_mem (here hs hx).neg hx

/-- Regular fields and pointwise agreement. -/
structure Chart (n : ℕ∞) (m : Space) (v : Field) (s : Set Plane) : Prop where
  region : Region s
  reg : COn n v (tube s)
  point : ∀ x ∈ tube s, Point x (m (project x)) (v x)
  metric : ∀ z ∈ base s, MetricAt n m z

/-- A perfect solution gives a matching metric. No curvature hypotheses in
this conclusion; see Bridge for that. -/
theorem descent {k : ℕ} (hv : Sol k v s) (hk : 1 ≤ k) (hs : Region s) :
    ∃ m, Chart k m v s := by
  have hn : (1 : ℕ∞) ≤ k := by exact_mod_cast hk
  have hf (x) (hx : x ∈ tube s) := (hv.perfect x hx).out.toFaceAt
  have hd (x) (hx : x ∈ tube s) := (hf x hx).det_pos
  have hu := fun p hp => (hs.2 p hp).1
  obtain ⟨m, hm, he⟩ := exists_base hu hn
    (fun x hx => ((here hs hx).metric_reg (hd x hx)).comp x (f := fun z => (z, v z))
      (contDiffAt_id.prodMk (hv.smooth x hx)))
    (fun x hx => (here hs hx).metric_spin (hf x hx) ((hv.smooth x hx).lower hn))
  let g (z) := (2:ℝ)⁻¹ • (m z + (m z).tp)
  have hp (x) (hx : x ∈ tube s) : Point x (g (project x)) (v x) := by
    have p := (here hs hx).point (hd x hx)
    refine ⟨p.toHere, p.pos, ?_⟩
    have mval : m (project x) = metric x (v x) := (he hx).symm
    unfold g
    rw [mval, p.lorentz.symm.tp_eq, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]
  refine ⟨g, hs, hv.smooth, hp, fun z hz => ?_⟩
  refine ⟨(CAt.const (2:ℝ)⁻¹).smul ((hm z hz).add (hm z hz).tp), Filter.Eventually.of_forall ?_, ?_⟩
  · intro w
    rw [Mat.symm_iff_tp]
    unfold g
    rw [Mat.tp_smul, Mat.tp_add, Mat.tp_tp, add_comm]
  · obtain ⟨x, hx, rfl⟩ := surjOn_project hu hz
    exact (hp x hx).lorentz.det

theorem Chart.matchesRel (c : Chart n m v s) : Matches v m s :=
  fun x hx => (c.point x hx).eq

theorem Here.speed_reg (p : Here x) (hm : CAt n m (project x)) :
    CAt n (fun z => Opt.f z (m z)) (project x) :=
  (hm.bil (Opt.contDiffAt_L p.ret_neg) (Opt.contDiffAt_U p.ret_neg)).neg

def flowVec (m : Space) (z : X 4) : X 4 := Opt.f z (m z) • Opt.N z (m z)

theorem Here.flowVec_reg (p : Here x) (hm : MetricAt n m (project x)) :
    CAt n (flowVec m) (project x) :=
  (p.speed_reg hm.reg).smul ((hm.reg.matInv hm.det).mv (Opt.contDiffAt_dy p.ret_neg))

theorem Here.drift_reg (p : Here x) (hm : MetricAt n m (project x)) :
    CAt n (fun z => drift z (m (project z))) x :=
  (CAt.const iota.tp).mv ((p.bg_reg.matInv p.bg_det).mv
    ((p.flowVec_reg hm).comp x (project_reg x)))

theorem Here.drift_spin (p : Here x) (v) (hm : MetricAt 1 m (project x)) :
    Has v .V x (fun z => drift z (m (project z))) (- J.mv (drift x (m (project x)))) := by
  have hf := p.proj_spin v (p.flowVec_reg hm)
  refine ((Has.const _ _ _ iota.tp).mv
    (((p.bg_spin v).inv_right p.bg_det).mv hf)).change ?_
  simp only [Mat.zero_mv, Mat.mv_zero, zero_add, add_zero, Mat.neg_mv, Mat.mm_mv, Mat.mv_neg]
  rw [← Mat.mm_mv]
  rw [show iota.tp.mm spin = J.mm iota.tp by entries (defs := [iota, spin]), Mat.mm_mv]
  rfl

theorem Chart.lower {k} (c : Chart n m v s) (h : k ≤ n) : Chart k m v s :=
  ⟨c.region, fun _ hx => (c.reg _ hx).lower h, c.point, fun z hz =>
    let hm := c.metric z hz
    ⟨hm.reg.lower h, hm.symm, hm.det⟩⟩

theorem Chart.atProj (c : Chart n m v s) (hx : x ∈ tube s) : MetricAt n m (project x) :=
  c.metric _ (base_proj c.region hx)

theorem Chart.axial (c : Chart 1 m v s) (hx : x ∈ tube s)
    (hE : dv (horizontal v) x = vertical (horizontal v x)) : Axial v x := by
  have p := c.point x hx
  have hm := c.atProj hx
  have hv := c.reg x hx
  refine ⟨⟨fi_reg hv, ?_⟩, ?_, ⟨horiz_reg hv, hE⟩⟩
  · exact (act v .V (fi_reg hv)).same
      (p.proj_spin _ ((p.speed_reg hm.reg).inv p.form.f_pos.ne')) c.region hx
      (fun z hz => congrArg Inv.inv (c.point z hz).opt_f.symm)
  · have hb := bh_reg hv
    rw [p.shift_eq]
    exact ⟨hb, (act v .V hb).same (p.drift_spin _ hm) c.region hx
      (fun z hz => (c.point z hz).shift_eq)⟩

/-! ### Outgoing transport and χ -/

/-- Reference rate acting on horizontal frames (row form). -/
def logarithmic (m : Space) (x : Shell) : Mat 2 :=
  (2:ℝ)⁻¹ • ((rate m x).mm (celestial m x).inv)

/-- Half the section metric rate, in the frame given by E (full matrix, not just STF). -/
def shearOf (m : Space) (x : Shell) (E : Mat 2) : Mat 2 :=
  (2:ℝ)⁻¹ • (rate m x).pull E.tp

theorem orthogonal_inv {G E : Mat 2} (he : G.pull E.tp = Mat.one 2) (hd : E.det ≠ 0) :
    G.inv = E.tp.mm E := by
  have em : E.mm (G.mm E.tp) = Mat.one 2 := he
  refine Mat.inv_eq_right_inv ?_
  rw [← Mat.mm_assoc, ← Mat.inv_eq_right_inv em, Mat.inv_mm_self hd]

theorem shear_mm {E} (he : (celestial m x).pull E.tp = Mat.one 2) (hd : E.det ≠ 0) :
    (shearOf m x E).mm E = E.mm (logarithmic m x) := by
  simp only [shearOf, logarithmic, orthogonal_inv he hd, Mat.pull, Mat.tp_tp, Mat.smul_mm,
    Mat.mm_smul, Mat.mm_assoc]

/-- Linear transport on the horizontal frame part, or parallelism condition. -/
def Parallel (m : Space) (v : Field) (x : Shell) : Prop :=
  dy (horizontal v) x = (horizontal v x).mm (logarithmic m x)

abbrev chiMat (s : State) : Mat 2 := chi s

theorem horizontal_L (hf : Perfect v x) (hv : CAt 1 v x) :
    Has v .L x (horizontal v) ((-chiMat (v x)).mm (horizontal v x)) := by
  refine (horiz_act .L hv).change ?_
  rw [Mat.neg_mm]
  funext i j
  refine (hf.out.rowsL.E_eq i j.castSucc).trans ?_
  rw [ite_eq_right (show j.castSucc ≠ 2 from (Fin.castSucc_lt_last j).ne), add_zero]
  rfl

/-- When a solution matches a metric, χ agrees with the shear matrix.
Differentiate section orthonormality along L. -/
theorem read_shear (hs : Region s) (hp : ∀ z ∈ tube s, Point z (m (project z)) (v z))
    (hx : x ∈ tube s) (hm : CAt 1 m (project x))
    (hf : Perfect v x) (hv : CAt 1 v x) :
    shearOf m x (horizontal v x) = chiMat (v x) := by
  have p := hp x hx
  have e := ((p.cel_L _ hm).pull (horizontal_L hf hv).tp).same (Has.const _ _ _ _)
    hs hx (fun z hz => (hp z hz).section_ortho)
  have o : (celestial m x).pull (horizontal v x).tp = Mat.one 2 := p.section_ortho
  have c : (chiMat (v x)).Symm := chi_symm _
  rw [Mat.tp_mm, Mat.tp_neg, c.tp_eq, variation_right, o, both, Mat.one_mm, Mat.mm_one,
    Mat.tp_neg, c.tp_eq] at e
  unfold shearOf
  rw [eq_neg_of_add_eq_zero_left e, neg_add_rev, neg_neg, ← two_smul ℝ,
    inv_smul_smul₀ two_ne_zero]

theorem Chart.parallel (c : Chart 1 m v s) (hx : x ∈ tube s) (hf : Perfect v x) :
    Parallel m v x := by
  have p := c.point _ hx
  have hv := c.reg _ hx
  have e := (horizontal_L hf hv).eq
  have o : (celestial m x).pull (horizontal v x).tp = Mat.one 2 := p.section_ortho
  rw [← read_shear c.region c.point hx (c.atProj hx).reg hf hv, Mat.neg_mm,
    shear_mm o p.horiz_det] at e
  exact neg_injective e

variable {k : ℕ}

theorem point_sol (hs : Region s) (hv : Sol k v s) (hr : Matches v m s)
    (x) (hx : x ∈ tube s) : Point x (m (project x)) (v x) :=
  ⟨here hs hx, (hv.perfect x hx).out.det_pos, hr x hx⟩

theorem read_trace (hs : Region s) (hk : 1 ≤ k) (hv : Sol k v s) (hr : Matches v m s)
    (hx : x ∈ tube s) (hm : CAt 1 m (project x))
    {a b} (hp : Opt.IsPair (project x) (m (project x)) a b) :
    Opt.chiTrace m (project x) a b = trChi (v x) := by
  have p := point_sol hs hv hr x hx
  have q := read_shear hs (point_sol hs hv hr) hx hm (hv.perfect x hx)
    ((hv.smooth x hx).lower (by exact_mod_cast hk))
  rw [Opt.chiTrace, Opt.dSect, p.sect_trace _ hp]
  change ((rate m x).pull (horizontal v x).tp).tr / 2 = _
  have e : (chiMat (v x)).tr = trChi (v x) := by rw [Mat.tr, Fin.sum_univ_two]; rfl

  rw [← e, ← q, shearOf]
  generalize Mat.pull _ _ = M
  entries

/-! ### Pulled connection -/

def projectC (G : Arr3 4) (w : X 4) : Mat 4 :=
  fun i j => ∑ a, G i a j * w a

/-- Christoffel matrix along lifted leg (in base coordinates). -/
def spaceC (m : Space) (v : Field) (r : Dir) (x : Shell) :=
  projectC (christ m (project x)) (projLeg v r x)

/-- LC connection in tetrad coordinates, derivative along any lifted leg. -/
def lc (m : Space) (v : Field) (r : Dir) (x : Shell) : Mat 4 :=
  let t := tetrad v x
  t.inv.mm (op v r (tetrad v) x + (spaceC m v r x).mm t)

theorem Point.lc_eq (p : Point x (m (project x)) (v x)) (r) :
    op v r (tetrad v) x =
      (tetrad v x).mm (lc m v r x) - (spaceC m v r x).mm (tetrad v x) := by
  simp only [lc, ← Mat.mm_assoc, Mat.mm_inv p.tet_det, Mat.one_mm, add_sub_cancel_right]

theorem projLeg_reg (p : Here x) (hv : CAt n v x) (r) : CAt n (projLeg v r) x :=
  (p.tet_reg hv).mv (CAt.const _)

theorem projectC_reg {M : Shell → Arr3 4} {w} (hM : CAt n M x) (hw : CAt n w x) :
    CAt n (fun z => projectC (M z) (w z)) x :=
  CAt.mat_iff.mpr fun i j => ContDiffAt.sum fun a _ =>
    (CAt.entry (contDiffAt_pi.mp hM i) a j).mul (contDiffAt_pi.mp hw a)

theorem spaceC_reg (p : Here x) (hv : CAt n v x) (hm : MetricAt (n+1) m (project x)) (r) :
    CAt n (spaceC m v r) x :=
  projectC_reg ((christ_reg hm.reg hm.det).comp x (project_reg x)) (projLeg_reg p hv r)

theorem lc_reg (p : Point x (m (project x)) (v x)) (hv : CAt (n+1) v x)
    (hm : MetricAt (n+1) m (project x)) (r) : CAt n (lc m v r) x :=
  let hv' := hv.lower le_self_add
  let ha := p.tet_reg hv'
  (ha.matInv p.tet_det).mm ((op_reg _ hv' (p.tet_reg hv) le_rfl).add
    ((spaceC_reg p.toHere hv' hm _).mm ha))

/-- Directional combiner for base derivatives. -/
def dirBase (g : X 4 → T) (z w : X 4) : T := ∑ i, w i • pd i g z

theorem Here.base_act (p : Here x) (v r) {g : X 4 → T} (hg : CAt 1 g (project x)) :
    Has v r x (g ∘ project) (dirBase g (project x) (projLeg v r x)) :=
  ((p.proj v r).compose hg).change (fderiv_eq_sum ..)

theorem metric_act (p : Here x) (hm : MetricAt 1 m (project x)) (v r) :
    Has v r x (m ∘ project) (both (spaceC m v r x) (m (project x))) := by
  refine (p.base_act _ _ hm.reg).change ?_
  funext i j
  simp only [dirBase, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, both, spaceC, projectC,
    Pi.add_apply, Mat.mm_apply, Mat.tp_apply, pd_metric hm]
  tens_ring

theorem Chart.pull (c : Chart n m v s) (hx : x ∈ tube s) :
    (m (project x)).pull (tetrad v x) = mink :=
  (c.point x hx).pull

theorem Chart.step (c : Chart 1 m v s) (hx : x ∈ tube s) (r) :
    Has v r x (tetrad v)
      ((tetrad v x).mm (lc m v r x) - (spaceC m v r x).mm (tetrad v x)) :=
  let p := c.point x hx
  ⟨p.tet_reg (c.reg x hx), p.lc_eq r⟩

theorem Chart.skew (c : Chart 1 m v s) (hx : x ∈ tube s) (r) :
    both (lc m v r x) mink = 0 := by
  have p := c.point _ hx
  have h := ((metric_act p.toHere (c.atProj hx) v r).pull (c.step hx r)).same
    (Has.const _ _ _ _) c.region hx (fun z hz => c.pull hz)
  rwa [Function.comp_apply, variation_frame, c.pull hx] at h

theorem spaceC_V (m v x) : spaceC m v .V x = 0 := by
  rw [spaceC, projLeg, leg, Mat.mv_zero]
  entries (defs := [projectC])

theorem Point.lc_V (p : Point x (m (project x)) (v x)) (ax : Axial v x) :
    lc m v .V x = spin := by
  simp only [lc, spaceC_V, Mat.zero_mm, add_zero, (p.tet_spin ax).eq, ← Mat.mm_assoc,
    Mat.inv_mm_self p.tet_det, Mat.one_mm]

theorem dy_tet (p : Here x) (v) :
    (tetrad v x).tp.mv (Opt.dy (project x)) = -leg .L := by
  refine dotProduct_ext fun w => ?_
  rw [Mat.dot_tp_mv, tetrad, p.dy_frame]
  entries (defs := [leg])

def frameH (m : Space) (v : Field) (x : Shell) :=
  (hess m uncY (project x)).pull (tetrad v x)

theorem dy_act (p : Here x) (m v r) :
    Has v r x (Opt.dy ∘ project)
      ((hess m uncY (project x)).tp.mv (projLeg v r x)
        + (spaceC m v r x).tp.mv (Opt.dy (project x))) := by
  refine (p.base_act v r (Opt.contDiffAt_dy p.ret_neg)).change ?_
  rw [← nabla1_gradCov m (Opt.contDiffAt_uncY p.ret_neg)]
  change _ = (nabla1 m Opt.dy _).tp.mv _ + _
  funext i
  simp only [dirBase, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, nabla1, spaceC,
    projectC, Pi.add_apply, Mat.mv_apply, Mat.tp_apply]
  tens_ring

/-- Covariant derivative of dy in tetrad coordinates. -/
theorem Chart.hessian (c : Chart 1 m v s) (hx : x ∈ tube s) (r) :
    (frameH m v x).tp.mv (leg r) = (lc m v r x).tp.mv (leg .L) := by
  have p := c.point _ hx
  have h := (((c.step hx r).tp).mv (dy_act p.toHere m v r)).same
    (Has.const _ _ _ _) c.region hx (fun z hz => dy_tet (c.point z hz).toHere v)
  simp only [Function.comp_apply, Mat.tp_sub, Mat.tp_mm, Mat.sub_mv, Mat.mm_mv, Mat.mv_add,
    dy_tet p.toHere, projLeg, Mat.mv_neg] at h
  rw [frameH, Mat.tp_pull, Mat.pull, Mat.mm_mv, Mat.mm_mv]
  symm
  rwa [sub_add_eq_add_sub, ← add_assoc, add_sub_cancel_right, neg_add_eq_zero] at h

/-! ### Projected torsion -/

open Formal (read1 Key)

/-- Bracket prescription (combination of lifted frame legs). -/
def coeffT (v : Field) (x : Shell) (r t u : Dir) :=
  read1 v (Formal.bracket r t u) x

/-- Actual minus prescribed bracket in background coordinates. -/
def defect (v : Field) (x : Shell) (r t : Dir) (k : Key) :=
  read1 v (Formal.delta r t k) x

def mix (w : Dir → ℝ) (g : Dir → T) : T := ∑ r, w r • g r

/-- Antisymmetrize a connection matrix (in differentiation and operand slots).
Would obtain torsion after subtracting projected bracket. -/
def tors (G : Dir → Mat 4) (r t : Dir) := (G r).mv (leg t) - (G t).mv (leg r)

/-- All lc matrices at a point. -/
def core (m : Space) (v : Field) (x : Shell) : Dir → Mat 4 := (lc m v · x)

theorem mix_mv (M : Mat 4) (w : Dir → ℝ) (g : Dir → X 4) :
    M.mv (mix w g) = mix w (fun r => M.mv (g r)) := by
  unfold mix
  rw [← Mat.clm_apply, map_sum]
  simp only [map_smul, Mat.clm_apply]

theorem Chart.torsion (c : Chart 1 m v s) (hx : x ∈ tube s) (r t) :
    op v r (projLeg v t) x - op v t (projLeg v r) x =
      (tetrad v x).mv (tors (core m v x) r t) := by
  have hd (r t) : op v r (projLeg v t) x =
      (tetrad v x).mv ((lc m v r x).mv (leg t)) - (spaceC m v r x).mv (projLeg v t x) := by
    refine ((c.step hx r).mv (Has.const _ _ _ _)).eq.trans ?_
    rw [Mat.mv_zero, add_zero, Mat.sub_mv, Mat.mm_mv, Mat.mm_mv]
    rfl

  have hc : (spaceC m v r x).mv (projLeg v t x) = (spaceC m v t x).mv (projLeg v r x) := by
    funext i
    unfold spaceC Mat.mv projectC
    tens_ring [christ_symm (c.atProj hx)]
  rw [hd, hd, hc, sub_sub_sub_cancel_right, tors, Mat.mv_sub]
  rfl

/-- Base projection in background coordinates. Zero means purely vertical. -/
def horizVec (d : Key → ℝ) : X 4 := ![-d (.inl 1), d (.inl 0), d (.inr 0), d (.inr 1)]

theorem bg_horiz (p : Here x) (d : Key → ℝ) :
    ∑ k, d k • Formal.background k project x = (bg x).mv (horizVec d) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Formal.background, ite_true,
    one_ne_zero, ite_false, du_project p.neg p.unit, dy_project p.neg p.unit, p.proj_dang]
  entries (defs := [bg, horizVec, Mat.col])

theorem comm (hv : CAt 1 v x) (hg : CAt 2 g x) (r t) :
    op v r (op v t g) x - op v t (op v r g) x - mix (coeffT v x r t) (fun u => op v u g x) =
      ∑ k, defect v x r t k • Formal.background k g x :=
  Formal.commutator hv hg r t

theorem Chart.twice_project (c : Chart 1 m v s) (hx : x ∈ tube s) (r t) :
    op v r (op v t project) x = op v r (projLeg v t) x :=
  tangent_all c.region.1 _ hx rfl (op_reg _ (c.reg _ hx) (project_reg _) le_rfl)
    (projLeg_reg (here c.region hx) (c.reg _ hx) _) (fun _ hz => ((here c.region hz).proj _ _).eq)

/-- No torsion as computed with the prescribed bracket. -/
def Closed (m : Space) (v : Field) (x : Shell) : Prop :=
  ∀ r t, tors (core m v x) r t = mix (coeffT v x r t) leg

theorem Chart.closed_iff (c : Chart 1 m v s) (hx : x ∈ tube s) :
    Closed m v x ↔ ∀ r t, horizVec (defect v x r t) = 0 := by
  have p := c.point _ hx
  refine forall_congr' fun r => forall_congr' fun t => ?_
  have h := comm (c.reg _ hx) (project_reg _) r t
  rw [c.twice_project hx, c.twice_project hx, c.torsion hx, bg_horiz p.toHere,
    show (fun u => op v u project x) = _ from funext fun u => (p.proj _ u).eq] at h
  simp only [projLeg, ← mix_mv] at h
  rw [← (Mat.mv_injective p.tet_det).eq_iff, ← sub_eq_zero, h,
    ← Mat.mv_zero (bg x), (Mat.mv_injective p.bg_det).eq_iff, Mat.mv_zero]

/-- Bracket discrepancy's vertical coefficient (in background coordinates). -/
def vert (v x r t) := defect v x r t (.inr 2)

theorem pure_vertical {d} (he : horizVec d = 0) (k : Key) :
    d k = if k = .inr 2 then d (.inr 2) else 0 := by
  rcases k with j | j <;> fin_cases j
  · exact congrFun he 1
  · exact neg_eq_zero.mp (congrFun he 0)
  · exact congrFun he 2
  · exact congrFun he 3
  · rfl

theorem Chart.vertical_comm (c : Chart 1 m v s) (hx : x ∈ tube s)
    (h : Closed m v x) (hg : CAt 2 g x) (r t) :
    op v r (op v t g) x - op v t (op v r g) x - mix (coeffT v x r t) (fun u => op v u g x) =
      vert v x r t • op v .V g x := by
  have he := (c.closed_iff hx).mp h r t
  rw [comm (c.reg _ hx) hg, Finset.sum_eq_single (Sum.inr 2)]
  · rw [Formal.background, dang_two]
    rfl
  · intro k _ hk
    rw [pure_vertical he k, ite_eq_right hk, zero_smul]
  · exact fun hh => (hh (Finset.mem_univ _)).elim

def raw (v : Field) (x : Shell) (r t : Dir) (k : Key) :=
  read1 v (Formal.rawBracket r t k) x

theorem Chart.torsion_raw (c : Chart 1 m v s) (hx : x ∈ tube s) (r t) :
    (changeMat (v x)).mv (tors (core m v x) r t) = horizVec (raw v x r t) := by
  have p := c.point _ hx
  have h := Formal.commutator_raw (c.reg _ hx) (project_reg _) r t
  rw [c.twice_project hx, c.twice_project hx, c.torsion hx,
    bg_horiz p.toHere (fun k => read1 v (Formal.rawBracket r t k) x),
    tetrad_eq, Mat.mm_mv] at h
  exact Mat.mv_injective p.bg_det h

theorem Chart.tors_ee (c : Chart 1 m v s) (hx : x ∈ tube s) (i j) :
    tors (core m v x) (.e i) (.e j) 1 = 0 := by
  have h := congrFun (c.torsion_raw hx (.e i) (.e j)) 1
  have hz : raw v x (.e i) (.e j) (.inl 0) = 0 := by
    simp [raw, Formal.rawBracket, Formal.dComponent, Formal.strike, read1]
  refine (mul_eq_zero.mp ?_).resolve_left (inv_ne_zero (fpos (v x)).ne')
  entries (defs := [changeMat, horizVec, iota, leg]) [hz, h]

theorem raw_L (v x i) :
    horizVec (raw v x .L (.e i)) = iota.mv (horiz (op v .L v x) i) := by
  have hz (a) : raw v x .L (.e i) (.inl a) = 0 := by
    simp [raw, Formal.rawBracket, Formal.dComponent, Formal.strike, read1]
  have he (j) : raw v x .L (.e i) (.inr j) = E (op v .L v x) i j := by
    simp [raw, Formal.rawBracket, Formal.dComponent, Formal.strike, read1,
      Formal.cross3, Formal.component]
    rfl
  entries (defs := [horizVec, iota, horiz]) [hz, he]

abbrev shear (m : Space) (v : Field) (x : Shell) := shearOf m x (horizontal v x)

theorem Chart.tors_L (c : Chart 1 m v s) (hx : x ∈ tube s) (hp : Parallel m v x) (i) :
    tors (core m v x) .L (.e i) = -iota.mv (shear m v x i) := by
  have p := c.point _ hx
  have o : (celestial m x).pull (horizontal v x).tp = Mat.one 2 := p.section_ortho
  have hs : horiz (op v .L v x) = - (shear m v x).mm (horizontal v x) := by
    rw [← (horiz_act .L (c.reg _ hx)).eq, op, hp]
    exact congrArg Neg.neg (shear_mm o p.horiz_det).symm
  apply Mat.mv_injective p.tet_det
  rw [tetrad_eq, Mat.mm_mv, Mat.mm_mv, c.torsion_raw hx, raw_L, hs]
  congr 1
  revert i
  entries (defs := [changeMat, iota, horizontal, leg])

/-! ### Curvature equation -/

/-- Connection curvature computed using the prescribed bracket. -/
def bracketCurv (v : Field) (x : Shell) (G : Dir → Shell → Mat 4) (r t : Dir) :=
  op v r (G t) x - op v t (G r) x + ((G r x).mm (G t x) - (G t x).mm (G r x))
    - mix (coeffT v x r t) (fun u => G u x)

/-- Contract the last two slots. -/
def last (R : Arr4 4) (u w : X 4) : Mat 4 := fun i j => (R i j).bil u w

theorem Has.pC {G : Shell → Arr3 4} {G'} {w : Shell → X 4} {w'}
    (hG : Has v r x G G') (hw : Has v r x w w') :
    Has v r x (fun z => projectC (G z) (w z)) (projectC G' (w x) + projectC (G x) w') :=
  Has.pi fun i => Has.pi fun j =>
    (Has.sum fun k => ((hG.at_i i).entry k j).mul (hw.at_i k)).change Finset.sum_add_distrib

theorem projectC_mix (G : Arr3 4) (w : Dir → ℝ) (a : Dir → X 4) :
    projectC G (mix w a) = mix w (fun u => projectC G (a u)) := by
  funext i j
  simp only [mix, projectC, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  tens_ring

theorem space_alg (G : X 4 → Arr3 4) (z a b p q) :
    (projectC (dirBase G z a) b + projectC (G z) p)
    - (projectC (dirBase G z b) a + projectC (G z) q)
    + ((projectC (G z) a).mm (projectC (G z) b)
      - (projectC (G z) b).mm (projectC (G z) a))
    - projectC (G z) (p-q)
    = last (curvature G z) a b := by
  funext i j
  simp only [projectC, dirBase, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.add_apply, Pi.sub_apply, Mat.mm_apply, last, curvature, Mat.bil]
  tens_ring

theorem Chart.twoOne (c : Chart 2 m v s) : Chart 1 m v s := c.lower (by decide)

theorem Chart.space_curv (c : Chart 2 m v s) (hx : x ∈ tube s)
    (h : Closed m v x) (r t) :
    bracketCurv v x (spaceC m v) r t =
      last (curvature (christ m) (project x)) (projLeg v r x) (projLeg v t x) := by
  have p := here c.region hx
  have hm := c.atProj hx
  have hv := c.twoOne.reg x hx
  have ok (r t) : op v r (spaceC m v t) x = _ :=
    ((p.base_act v r (christ_reg (k := 1) hm.reg hm.det)).pC
      (act _ _ (projLeg_reg p hv t))).eq
  have hc : op v r (projLeg v t) x - op v t (projLeg v r) x =
      mix (coeffT v x r t) (fun u => projLeg v u x) := by
    rw [c.twoOne.torsion hx, h, mix_mv]
    rfl
  rw [bracketCurv, ok, ok]
  unfold spaceC
  rw [← projectC_mix, ← hc]
  exact space_alg ..

theorem Chart.twice_tetrad (c : Chart 2 m v s) (hx : x ∈ tube s) (r t) :
    let A := tetrad v x
    let DA := A.mm (lc m v r x) - (spaceC m v r x).mm A
    op v r (op v t (tetrad v)) x =
      DA.mm (lc m v t x) + A.mm (op v r (lc m v t) x) -
        ((op v r (spaceC m v t) x).mm A + (spaceC m v t x).mm DA) := by
  have p := c.point _ hx
  have hv := c.twoOne.reg _ hx
  have hm := c.atProj hx
  have hs := c.twoOne.step hx r
  exact (act v r (op_reg t hv (p.tet_reg (c.reg _ hx)) (by decide))).same
    ((hs.mm (act _ _ (lc_reg (n := 1) p (c.reg _ hx) hm _))).sub
      ((act _ _ (spaceC_reg p.toHere hv hm _)).mm hs)) c.region hx
    (fun _ hz => (c.point _ hz).lc_eq _)

theorem mix_mm (w : Dir → ℝ) (A : Mat 4) (F G : Dir → Mat 4) :
    mix w (fun u => A.mm (F u) - (G u).mm A) =
      A.mm (mix w F) - (mix w G).mm A := by
  funext i j
  simp only [mix, Mat.mm_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  tens_ring

/-- Tetrad conjugation identity by differentiating the gauge transfer law. -/
theorem Chart.conjugate (c : Chart 2 m v s) (hx : x ∈ tube s) (r t) :
    op v r (op v t (tetrad v)) x - op v t (op v r (tetrad v)) x -
      mix (coeffT v x r t) (fun u => op v u (tetrad v) x) =
    (tetrad v x).mm (bracketCurv v x (lc m v) r t) -
      (bracketCurv v x (spaceC m v) r t).mm (tetrad v x) := by
  have p := c.point _ hx
  rw [c.twice_tetrad hx, c.twice_tetrad hx,
    show (fun u => op v u (tetrad v) x) = _ from funext p.lc_eq, mix_mm]
  funext i j
  simp only [bracketCurv, Mat.mm_apply, Pi.sub_apply, Pi.add_apply]
  tens_ring

theorem Chart.curv_intertwine (c : Chart 2 m v s) (hx : x ∈ tube s)
    (h : Closed m v x) (r t) :
    (tetrad v x).mm (bracketCurv v x (lc m v) r t - vert v x r t • lc m v .V x) =
      (last (curvature (christ m) (project x)) (projLeg v r x) (projLeg v t x)).mm
        (tetrad v x) := by
  have p := c.point _ hx
  have hc := c.conjugate hx r t
  rw [c.twoOne.vertical_comm hx h (p.tet_reg (c.reg _ hx)), p.lc_eq, spaceC_V,
    Mat.zero_mm, sub_zero, c.space_curv hx h] at hc
  rw [Mat.mm_sub, Mat.mm_smul, hc, sub_sub_cancel]

theorem last_riem (m : Space) (z : X 4) (A : Mat 4) (u w : X 4) :
    last ((riem m z).pull A) u w =
      A.tp.mm ((m z).mm ((last (curvature (christ m) z) (A.mv u) (A.mv w)).mm A)) := by
  funext i j
  unfold last Arr4.pull Arr4.eval riem Mat.mm Mat.bil Mat.mv Mat.tp Mat.col
  tens_ring

def frameR (m : Space) (v : Field) (x : Shell) : Arr4 4 :=
  (riem m (project x)).pull (tetrad v x)

/-- Curvature in tetrad coordinates. The term involving `vert` captures actual
vs prescribed bracket difference, in case only the horizontal torsion is known. -/
theorem Chart.curv (c : Chart 2 m v s) (hx : x ∈ tube s)
    (h : Closed m v x) (r t) :
    mink.mm (bracketCurv v x (lc m v) r t - vert v x r t • lc m v .V x) =
      last (frameR m v x) (leg r) (leg t) := by
  rw [← c.pull hx, Mat.pull, Mat.mm_assoc, Mat.mm_assoc, c.curv_intertwine hx h,
    frameR, last_riem]
  rfl

/-! ### Tetrad Bianchi identity -/

/-- Insert B in each of four slots (infinitesimal pullback). -/
def allFour (B : Mat 4) (R : Arr4 4) : Arr4 4 :=
  fun i j k l => ∑ a, (B a i * R a j k l + B a j * R i a k l +
    B a k * R i j a l + B a l * R i j k a)

theorem Has.pull_four {R : Shell → Arr4 4} {R'} {A : Shell → Mat 4} {B C}
    (hR : Has v r x R R')
    (hA : Has v r x A ((A x).mm B - C.mm (A x))) :
    Has v r x (fun z => (R z).pull (A z))
      ((R' - allFour C (R x)).pull (A x) + allFour B ((R x).pull (A x))) := by
  refine Has.pi fun i => Has.pi fun j => Has.pi fun k => Has.pi fun l => ?_
  refine (Has.sum fun a => Has.sum fun b =>
    ((hA.entry a i).mul (hA.entry b j)).mul
      (Has.sum fun c => Has.sum fun d =>
        ((((hR.at_i a).at_i b).entry c d).mul (hA.entry c k)).mul (hA.entry d l))).change ?_
  dsimp only [allFour, Arr4.pull, Arr4.eval, Mat.bil, Mat.col, Pi.add_apply, Pi.sub_apply,
    Mat.mm_apply]
  tens_ring

def covBase (m : Space) (z w : X 4) : Arr4 4 :=
  fun i j k l => ∑ a, w a * nabla4 m (riem m) z a i j k l

theorem dir_riem (m : Space) (z w : X 4) :
    dirBase (riem m) z w - allFour (projectC (christ m z) w) (riem m z) = covBase m z w := by
  funext i j k l
  simp only [dirBase, allFour, covBase, nabla4, projectC, Pi.sub_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  tens_ring

/-- Covariant derivative of Riemann in tetrad coordinates. -/
def covR (m : Space) (v : Field) (x : Shell) (r : Dir) : Arr4 4 :=
  op v r (frameR m v) x - allFour (lc m v r x) (frameR m v x)

/-- Corresponds to covariant derivative on the base. -/
theorem Chart.covariant (c : Chart 3 m v s) (hx : x ∈ tube s) (r) :
    CAt 1 (frameR m v) x ∧
    covR m v x r = (covBase m (project x) (projLeg v r x)).pull (tetrad v x) := by
  have p := here c.region hx
  have hm := c.atProj hx
  have h := (p.base_act v r (riem_reg (k := 1) hm.reg hm.det)).pull_four
    ((c.lower (by decide)).step hx _)
  rw [Function.comp_apply, spaceC, dir_riem] at h
  exact ⟨h.reg, sub_eq_iff_eq_add.mpr h.eq⟩

theorem Chart.bianchi (c : Chart 3 m v s) (hx : x ∈ tube s) (r t u) :
    last (covR m v x r) (leg t) (leg u) + last (covR m v x t) (leg u) (leg r) +
      last (covR m v x u) (leg r) (leg t) = 0 := by
  rw [(c.covariant hx r).2, (c.covariant hx t).2, (c.covariant hx u).2]
  funext i j
  dsimp only [last, Arr4.pull, Arr4.eval, Mat.col, Mat.bil, covBase, projLeg, Mat.mv_apply,
    Pi.add_apply, Pi.zero_apply]
  tens_ring [riem_bianchi (c.atProj hx)]

/-! ### Bridge to physical vacuum -/

/-- Physical vacuum in optical gauge ↔ Hessian equation. -/
theorem vacuum {z : X 4} (hg : MetricAt 2 m z) (hf : Opt.Form z (m z))
    (hy : 0 < uncY z) :
    StableAttractors.ric (Opt.phys m) z = 0 ↔ hess m uncY z = (-uncY z) • schouten m z := by
  have p : (Opt.phys m z).IsMetric := hg.isMetric.smul (pow_ne_zero _ (inv_ne_zero hy.ne'))
  have n : (m z).inv.bil (gradCov uncY z) (gradCov uncY z) = 0 := hf.dy_null
  rw [ric_zero_iff_schouten_zero (by decide) p]
  unfold Opt.phys
  rw [schouten_conformal (by decide) hg (Opt.contDiffAt_uncY hf.ret_neg) hy.ne',
    n, zero_div, zero_smul, sub_zero, add_comm, add_eq_zero_iff_eq_neg,
    inv_smul_eq_iff₀ hy.ne', smul_neg, neg_smul]

def frameS (m : Space) (v : Field) (x : Shell) :=
  (schouten m (project x)).pull (tetrad v x)

def frameW (m : Space) (v : Field) (x : Shell) :=
  (StableAttractors.weyl m (project x)).pull (tetrad v x)

theorem Chart.phys_vac (c : Chart 2 m v s) (hx : x ∈ tube s) (hy : 0 < x.1.2) :
    StableAttractors.ric (Opt.phys m) (project x) = 0 ↔
      frameH m v x = (-x.1.2) • frameS m v x := by
  have p := c.point x hx
  rw [vacuum (c.atProj hx) p.form (p.y.symm ▸ hy), p.y,
    frameH, frameS, ← Mat.smul_pull]
  exact (Mat.pull_injective p.tet_det).eq_iff.symm

theorem Chart.weyl_zero (c : Chart n m v s) (hx : x ∈ tube s) :
    StableAttractors.weyl m (project x) = 0 ↔ frameW m v x = 0 := by
  have p := c.point x hx
  rw [← (Arr4.pull_injective p.tet_det).eq_iff]
  simp only [frameW, Arr4.zero_pull]

theorem Chart.decomp (c : Chart n m v s) (hx : x ∈ tube s) :
    frameR m v x = frameW m v x + kulkarni mink (frameS m v x) := by
  rw [frameW, StableAttractors.weyl, Arr4.sub_pull, ← kulkarni_pull, c.pull hx, frameS, sub_add_cancel]
  rfl

theorem Chart.frameS_symm (c : Chart 2 m v s) (hx : x ∈ tube s) :
    (frameS m v x).Symm :=
  (schouten_symm (c.atProj hx)).pull _

/-- Trace against mink in slots 1,3. -/
def traceR (W : Arr4 4) : Mat 4 :=
  fun j l => ∑ i, ∑ k, mink i k * W i j k l

/-- Algebraic Weyl tensor for our basis. -/
def Canon (W : Arr4 4) : Prop :=
  (∀ i j k l, W i j k l = -W j i k l) ∧
  (∀ i j k l, W i j k l = W k l i j) ∧
  (∀ i j k l, W i j k l + W i k l j + W i l j k = 0) ∧
  traceR W = 0

theorem Chart.canon (c : Chart 2 m v s) (hx : x ∈ tube s) :
    Canon (frameW m v x) := by
  have hm := c.atProj hx
  unfold frameW Arr4.pull Arr4.eval Mat.bil Mat.col
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j k l; tens_ring [weyl_skew_left hm]
  · intro i j k l; tens_ring [weyl_exchange hm]
  · intro i j k l; tens_ring [weyl_cyclic hm]
  · have p := c.point _ hx
    have hd := p.tet_det
    have gi : (m (project x)).inv =
        (tetrad v x).mm (mink.mm (tetrad v x).tp) := by
      rw [← Mat.pull_inv_cancel (m (project x)) hd, c.pull hx, Mat.inv_pull,
        mink_inv, Mat.inv_inv hd, Mat.pull, Mat.tp_tp]
    have tw := trace_weyl (by decide) hm
    rw [gi] at tw
    unfold Mat.mm Mat.tp at tw
    funext i j
    simp only [traceR, Pi.zero_apply]
    tens_ring [tw]

/-! ### Interior density -/

def positive (s : Set Plane) := {x ∈ tube s | 0 < x.1.2}

theorem dense_positive (hs : Region s) : tube s ⊆ closure (positive s) := by
  have hs' : interior s ⊆ {p | 0 < p.2} := by
    have h : s ⊆ (univ : Set ℝ) ×ˢ Ici (0 : ℝ) :=
      fun p hp => ⟨trivial, (hs.2 _ hp).2⟩
    have hi := interior_mono h
    rw [interior_prod_eq, interior_Ici] at hi
    exact fun _ hp => (hi hp).2
  intro x hx
  have h : MapsTo (fun p => (p, x.2)) (interior s) (positive s) :=
    fun _ hp => ⟨⟨interior_subset hp, hx.2⟩, hs' hp⟩
  exact h.closure (continuous_id.prodMk continuous_const) (hs.1 hx.1)

omit [NormedSpace ℝ T] in
theorem extend_eq (hs : Region s) (hx : x ∈ tube s)
    (hg : ContinuousAt g x) (hh : ContinuousAt h x) (e : EqOn g h (positive s)) :
    g x = h x :=
  tendsto_nhds_unique_of_frequently_eq hg hh
    ((mem_closure_iff_frequently.mp (dense_positive hs hx)).mono (fun _ h => e h))

theorem hess_dn (hs : Region s) (hk : 2 ≤ k) (hm : Opt.DNOn k m s) {z}
    (hz : z ∈ base s) : hess m uncY z = (-uncY z) • schouten m z := by
  obtain ⟨x, hx, rfl⟩ := surjOn_project (fun p hp => (hs.2 p hp).1) hz
  have metric (y) (hy : y ∈ tube s) : MetricAt 2 m (project y) :=
    (hm _ (base_proj hs hy)).metric.lower (by exact_mod_cast hk)
  have g := metric x hx
  have r := (here hs hx).ret_neg
  have p := project_reg (n := 0) x
  have l := (hess_reg (k := 0) (g.reg.lower (by decide)) g.det
    (Opt.contDiffAt_uncY r)).comp x p
  have q := ((Opt.contDiffAt_uncY r).neg.smul
    (schouten_reg (k := 0) g.reg g.det)).comp x p
  refine extend_eq hs hx l.continuousAt q.continuousAt ?_
  rintro y ⟨hy, hy'⟩
  have h := hm _ (base_proj hs hy)
  have hy0 : 0 < uncY (project y) := (here hs hy).y.symm ▸ hy'
  exact (vacuum (metric _ hy) h.form hy0).mp (h.vac hy0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Geom
