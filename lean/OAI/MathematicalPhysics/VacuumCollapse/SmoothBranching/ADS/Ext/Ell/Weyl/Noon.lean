module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Year
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Lantern
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Outgoing clocks on the normalized stationary end

We pass from the two-term metric to its EF and compact forms.
Calculations exploit the *angular projector* in Cartesian coordinates.

Compare ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Ultra
open scoped _root_.ContDiff
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open _root_.Filter Topology
open scoped FastInstances.Normed

open Align Ax Seed.Chamber
open Loom Weyl.Frame Ultra.Frame Egg
open scoped _root_.Matrix
open _root_.Matrix (vecMulVec)

variable {k : ℕ∞ω}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : E} {n : X}

/-! ### Angular algebra -/

namespace Frame
lemma tx_equal {v w : Z} (ht : v 0 = w 0) (hs : sp v = sp w) : v = w := by
  rw [← tx_sp v, ht, hs, tx_sp]

lemma sp_dt : sp dt = 0 := vecExt3 rfl rfl rfl

lemma dt_time : dt 0 = 1 := rfl

lemma split_dot (v w : Z) : v ⬝ᵥ w = v 0*w 0 + sp v ⬝ᵥ sp w :=
  Fin.sum_univ_succ _

lemma dot_ray (n v) : ray n ⬝ᵥ v = n ⬝ᵥ sp v := by
  rw [split_dot, ray, tx_zero, sp_tx, zero_mul, zero_add]

lemma dot_unit (hn : rad n = 1) : n ⬝ᵥ n = 1 := by rw [← rad_sq, hn, one_pow]

lemma az_time (n) : az n 0 = 0 := rfl

lemma az_ray (n) : az n ⬝ᵥ ray n = 0 := by
  simp [az, axis, dotProduct, Fin.sum_univ_four, mul_comm]

lemma top_dot {p : Z} (hp : p 0 = 0) (v) : p ⬝ᵥ v = sp p ⬝ᵥ sp v := by
  rw [split_dot, hp, zero_mul, zero_add]

lemma bil_floor (v w) : bil floor v w = sp v ⬝ᵥ sp w := by
  rw [floor, sqr, sub_bil, bil_one, bil_vecMulVec, dt_dotProduct, dt_dotProduct,
    split_dot, add_sub_cancel_left]

lemma outer_vec (p q v : Z) : vecMulVec p q *ᵥ v = (q ⬝ᵥ v) • p := by
  rw [Matrix.vecMulVec_mulVec]
  exact funext fun _ => mul_comm _ _

lemma floor_vec (v) : floor *ᵥ v = tx 0 (sp v) := by
  rw [floor, Matrix.sub_mulVec, Matrix.one_mulVec, sqr, outer_vec, dt_dotProduct]
  apply tx_equal
  · simp [dt_time]
  · simp [sp_sub, sp_smul, sp_dt]

lemma angular_vec (n v) : angular n *ᵥ v = tx 0 (sp v - (n ⬝ᵥ sp v) • n) := by
  rw [angular, Matrix.sub_mulVec, floor_vec, sqr, outer_vec, dot_ray, ray]
  apply tx_equal
  · simp
  · simp [sp_sub, sp_smul]

lemma bil_sqr (p v w) : bil (sqr p) v w = (p ⬝ᵥ v) * (p ⬝ᵥ w) := bil_vecMulVec ..

lemma bil_cross (p q v w) : bil (cross p q) v w =
    (p ⬝ᵥ v) * (q ⬝ᵥ w) + (q ⬝ᵥ v) * (p ⬝ᵥ w) := by
  rw [cross, add_bil, bil_vecMulVec, bil_vecMulVec]

lemma bil_angular (n v w) : bil (angular n) v w =
    sp v ⬝ᵥ sp w - (n ⬝ᵥ sp v)*(n ⬝ᵥ sp w) := by
  rw [angular, sub_bil, bil_floor, bil_sqr, dot_ray, dot_ray]

end Frame

/-! ### EF clock -/

namespace Gate

def sign (o : Bool) : ℝ := if o then 1 else -1

lemma sign_sq (o) : sign o * sign o = 1 := by cases o <;> simp [sign]

def du (n : X) := dt - ray n

def row (u : ℝ) (n : X) := du n + (delta u 0)⁻¹ • ray n

def jac (o : Bool) (u : ℝ) (n : X) := floor + sign o • vecMulVec dt (row u n)

/-- EF reference, with mass divided by radius. -/
def calm (u : ℝ) (n : X) := eta 4 + (2*u) • sqr (du n)

def turn (o : Bool) (u : ℝ) (n : X) := (-2 * sign o) • cross (row u n) (az n)

lemma dot_du (n v) : du n ⬝ᵥ v = v 0 - n ⬝ᵥ sp v := by
  rw [du, sub_dotProduct, dt_dotProduct, dot_ray]

lemma dot_row (u n v) : row u n ⬝ᵥ v =
    v 0 - n ⬝ᵥ sp v + (delta u 0)⁻¹ * (n ⬝ᵥ sp v) := by
  rw [row, add_dotProduct, dot_du, smul_dotProduct, dot_ray, smul_eq_mul]

lemma jac_vec (o u n v) :
    jac o u n *ᵥ v = tx (sign o * (row u n ⬝ᵥ v)) (sp v) := by
  rw [jac, Matrix.add_mulVec, Matrix.smul_mulVec, floor_vec, outer_vec]
  apply tx_equal
  · simp [dt_time]
  · simp [sp_add, sp_smul, sp_dt]

lemma pull_schwarz (o n) {u} (hd : delta u 0 ≠ 0) :
    pull (schwarz u n) (jac o u n) = calm u n := by
  apply bil_ext
  intro v w
  rw [bil_pull, schwarz, calm, jac_vec, jac_vec]
  simp only [add_bil, sub_bil, bil_angular, smul_bil, bil_sqr, bil_eta, dt_dotProduct,
    dot_ray, dot_row, dot_du, tx_zero, sp_tx]
  rw [mul_mul_mul_comm (sign o), sign_sq, one_mul, show 2*u = 1-delta u 0 by simp [delta]]
  field_simp
  ring

lemma pull_current (o u n) :
    pull (current n) (jac o u n) = turn o u n := by
  apply bil_ext
  intro v w
  rw [bil_pull, current, turn, jac_vec, jac_vec]
  simp only [smul_bil, bil_cross, dt_dotProduct, tx_zero, top_dot (az_time n), sp_tx]
  ring

lemma jac_twirl (o t u n) :
    Leads (rotM t) (jac o u n) (jac o u (twirl t n)) := by
  refine (Leads.floor_rot _).add ((Leads.outer (dt_rot t) ?_).smul _)
  rw [row, row, ray_twirl, du, du, ray_twirl, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_smul, ← dt_rot]

lemma cd_jac (o) {u : E → ℝ} {n : E → X}
    (hu : ContDiffAt ℝ k u x) (hn : ContDiffAt ℝ k n x) (hd : delta (u x) 0 ≠ 0) :
    ContDiffAt ℝ k (fun y => jac o (u y) (n y)) x := by
  have d : ContDiffAt ℝ k (fun y => delta (u y) 0) x :=
    (contDiffAt_const.sub (contDiffAt_const.mul hu)).add contDiffAt_const
  have r : ContDiffAt ℝ k (fun y => row (u y) (n y)) x :=
    (contDiffAt_const.sub (cd_ray hn)).add ((d.inv hd).smul (cd_ray hn))
  exact contDiffAt_const.add ((contDiffAt_const (c := sign o)).smul (cd_outer contDiffAt_const r))

lemma cast_eq (M o) : Lantern.castTime M o =
    fun p => tx (sign o * (p 0 + massDelay M (srad p))) (sp p) := by
  funext p
  cases o <;> simp [Lantern.castTime, sign, sub_eq_add_neg, add_comm]

section

variable [EndAPI] {M : ℝ} {p : Z} (hp : 0 < srad p) (hd : 2*M < srad p)
include hp hd

lemma cd_cast (o) : ContDiffAt ℝ ∞ (Lantern.castTime M o) p := by
  rw [cast_eq]
  exact (contDiffAt_const.mul ((contDiffAt_apply ℝ ℝ 0 p).add
    ((EndAPI.smooth_massDelay (x := (M, srad p)) hd).comp p
      (contDiffAt_const.prodMk (contDiffAt_srad hp))))).tx contDiffAt_id.sp

lemma jac_cast_vec (o w) :
    jacmat (Lantern.castTime M o) p *ᵥ w =
      tx (sign o * (w 0 + (2*M/(srad p-2*M)) * (dr p ⬝ᵥ w))) (sp w) := by
  have hr : ContDiffAt ℝ ∞ srad p := contDiffAt_srad hp
  have d := (EndAPI.hasDerivAt_massDelay hd).comp_hasFDerivAt p
    ((hr.differentiableAt (by simp)).hasFDerivAt)
  have t := ((hasFDerivAt_apply 0 p).add d).const_mul (sign o)
  have g := (txCLE 3).hasFDerivAt.comp p (t.prodMk (spCLM 3).hasFDerivAt)
  rw [cast_eq, jacmat_mulVec, ← fderiv_srad hp]
  exact DFunLike.congr_fun g.fderiv w

lemma jac_cast (o) : jacmat (Lantern.castTime M o) p =
    jac o (M*(dial p).1) (dial p).2 := by
  have e : delta (M*(dial p).1) 0 = (srad p - 2*M) / srad p := by
    change 1 - 2*(M*(srad p)⁻¹) + 0 = _
    field_simp
    ring
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [jac_cast_vec hp hd, jac_vec, dot_row, e, inv_div,
    show dr p = ray (dial p).2 from rfl, dot_ray]
  congr 2
  have := sub_pos.mpr hd
  field_simp
  ring

end

lemma calm_unit (p) : calm (dial p).1 (dial p).2 = schw p := by
  have e : du (dial p).2 = tx 1 (-dir (sp p)) := by
    apply tx_equal
    · simp [du, dt_time, ray]
    · simp [du, sp_sub, sp_dt, ray, dial, Sight.compass]
  rw [calm, e]
  simp only [schw, div_eq_mul_inv]
  rfl

lemma lorentz_calm [EndAPI] {s} (hs : 0 ≤ s) (hn : rad n = 1) :
    Lorentz (calm s n) := by
  rcases hs.eq_or_lt with rfl|hs
  · simpa only [calm, mul_zero, zero_smul, add_zero] using lorentz_eta 4
  let p := tx 0 (s⁻¹ • n)
  have hp : 0 < rad (sp p) := by
    simp [p, rad_smul, hn, hs.ne']
  have e : dial p = (s, n) := by rw [dial, sp_tx, Sight.compass_ray hs hn]
  have eq := calm_unit p
  rw [e] at eq
  exact (show calm s n = _ from eq).symm ▸ (EndAPI.sliced_schw hp).toLorentz

end Gate

lemma Loom.Leads.pull_rot {t g g' j j'} (hg : Leads (rotM t) g g')
    (hj : Leads (rotM t) j j') :
    Leads (rotM t) (pull g j) (pull g' j') := by
  have e : (rotM t)ᵀ * rotM t = 1 := Drum.rot_orth t
  have f (b) : (rotM t)ᵀ * (rotM t*b) = b := by rw [← mul_assoc, e, one_mul]
  rw [hg, hj, Leads, pull, pull, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [mul_assoc, f]

lemma Shelf.cast {p} (hp : Shelf p) (M o) : Shelf (Lantern.castTime M o p) := by
  simpa only [Shelf, Lantern.castTime, srad, sp_tx]

lemma Shelf.shift {p} (hp : Shelf p) (t) : Shelf (shiftT t p) := by
  simpa only [Shelf, shiftT, srad, sp_tx]

lemma Shelf.rot {p} (hp : Shelf p) (t) : Shelf (rot t p) := by
  simpa only [Shelf, srad_rot]

lemma delta_hoop {p : Face} (hp : Hoop p) {M : ℝ} (hM : M ∈ Set.Ioo (0:ℝ) 2) :
    delta (M*p.1) 0 ≠ 0 := by
  have e : M*p.1 ≤ 2*lip :=
    (mul_le_mul_of_nonneg_left hp.1.2 hM.1.le).trans
      (mul_le_mul_of_nonneg_right hM.2.le (by norm_num [lip]))
  unfold delta
  unfold lip at e
  linarith

lemma delta_one {p : Face} (hp : Hoop p) : delta (1*p.1) 0 ≠ 0 :=
  delta_hoop hp ⟨zero_lt_one, one_lt_two⟩

open Gate

namespace Folio

variable (f : Folio 3)

def frame (o : Bool) (p : Face) := Gate.jac o (f.mass*p.1) p.2

def tail (o : Bool) (p : Face) := pull (f.error p) (f.frame o p)

def swift (o : Bool) (p : Face) := pull (f.face p) (f.frame o p)

def swiftEF (o : Bool) := Coord.pullback (Lantern.castTime f.mass o) f.native

lemma swift_eq (o p) (hd : delta (f.mass*p.1) 0 ≠ 0) :
    f.swift o p = calm (f.mass*p.1) p.2 +
      (f.spin*p.1^2) • turn o (f.mass*p.1) p.2 + p.1^3 • f.tail o p := by
  rw [swift, face, base, first, frame, add_pull, add_pull, smul_pull,
    pull_current, pull_schwarz _ _ hd, smul_pull]; rfl

lemma native_cast (M o p) : f.native (Lantern.castTime M o p) = f.native p := by
  rw [native, dial, Lantern.castTime, sp_tx]; rfl

variable {f} {p : Z} {m : Mantle}

lemma Anchor.swift {a} (h : f.Anchor) (o) (ha : Hoop a) :
    f.swift o a = calm a.1 a.2 := by
  rw [Folio.swift, h.face ha.span ha.2, base, first, zero_mul, zero_smul, add_zero,
    frame, h.mass, pull_schwarz _ _ (delta_one ha), one_mul]

namespace Frontispiece

variable (h : f.Frontispiece m)
include h

lemma swift_symm (o a) : (f.swift o a).IsSymm := (h.symm a).pull _
lemma tail_symm (o a) : (f.tail o a).IsSymm := (h.error_symm a).pull _

lemma mass_small (hp : Shelf p) : 2*f.mass < srad p := by
  have e : 4 < srad p := lt_trans (by norm_num [lip]) hp
  linarith [h.mass.2]

variable [EndAPI]

lemma ef (o) (hp : Shelf p) : f.swiftEF o p = f.swift o (dial p) := by
  rw [swiftEF, Coord.pullback, jac_cast hp.pos (h.mass_small hp), native_cast]
  rfl

lemma ef_toric (o) (hp : Shelf p) : ToricAt (f.swiftEF o) p where
  time t := by rw [h.ef o (hp.shift t), h.ef o hp, dial, shiftT, sp_tx]; rfl
  axial t := by
    rw [h.ef o (hp.rot t), h.ef o hp]
    have g : Leads (rotM t) (f.face (dial p)) (f.face (dial (rot t p))) :=
      (h.toric hp).axial t
    have j : Leads (rotM t) (f.frame o (dial p)) (f.frame o (dial (rot t p))) := by
      rw [dial_rot]
      exact jac_twirl ..
    exact g.pull_rot j

end Frontispiece

end Folio

/-- An ordinary vacuum point with Lorentz signature. -/
structure Still (g : Field) (p : Z) : Prop extends Coord.IsMetricAt ∞ g p where
  ricci : Coord.ricci g p = 0
  lorentz : Lorentz (g p)

lemma Still.vacuum {g p} (h : Still g p) : Vacuum 0 g p where
  cd := h.contDiffAt
  lorentz := h.lorentz
  ricci := h.ricci.trans (zero_smul ..).symm

lemma Still.pullback [CurvatureAPI] {g : Field} {f : Z → Z} {p}
    (h : Still g (f p)) (hf : ContDiffAt ℝ ∞ f p)
    (hd : (jacmat f p).det ≠ 0) :
    Still (Coord.pullback f g) p where
  toIsMetricAt := h.toIsMetricAt.pullback (hf.of_le (by simp)) hd
  ricci := by
    rw [(h.toIsMetricAt.of_le (by decide : (2:ℕ∞ω) ≤ ∞)).ricci_pullback
      (hf.of_le (by decide)) hd, Coord.pullback, h.ricci, zero_pull]
  lorentz := h.lorentz.pull hd

namespace Folio

/-- Add Lorentz signature in EF. -/
structure South (f : Folio 3) (m : Mantle) : Prop extends f.Frontispiece m where
  swift_lorentz (o) {p : Z} : Shelf p → Lorentz (f.swift o (dial p))

namespace South

variable {f : Folio 3} {m : Mantle} (h : f.South m) {p : Z}
include h

lemma native_still (hp : Shelf p) : Still f.native p where
  toIsMetricAt := (h.quiet hp).toIsMetricAt.real
  ricci :=
    have g := h.quiet hp
    (EE.Spot.ricci_real g.nice g.det_ne).symm.trans g.vac
  lorentz := (lorentz_pull_iff.mp (h.swift_lorentz true hp)).1

lemma ef_still [EndAPI] [CurvatureAPI] (o) (hp : Shelf p) : Still (f.swiftEF o) p := by
  have d := h.mass_small hp
  refine (h.native_still (hp.cast f.mass o)).pullback (cd_cast hp.pos d o) ?_
  rw [jac_cast hp.pos d]
  exact (lorentz_pull_iff.mp (h.swift_lorentz o hp)).2

end South
end Folio

variable {c : Warp} {Q : Prop}

namespace Binding

variable {f : Hy (Run → Folio 3)} (h : Binding c f) {a : Face}
include h

lemma frame (o) (ha : Hoop a) : Weave Q c (fun i => (f i).frame o) a :=
  ((h.weave_params (x := a) (Q := Q)).fst.pair .id).mapAt
    (g := fun b : ℝ × Face => Gate.jac o (b.1*b.2.1) b.2.2)
    (h.anchor_params.fst.pair .self)
    (cd_jac o (contDiffAt_fst.mul contDiffAt_snd.fst) contDiffAt_snd.snd (delta_one ha))

lemma tail (o) (ha : Hoop a) : Weave (a.1 ∈ through) c (fun i => (f i).tail o) a :=
  (h.frame o ha).pull (h.error ha.span ha.ne)

lemma swift (o) (ha : Hoop a) : Weave (a.1 ∈ through) c (fun i => (f i).swift o) a :=
  (h.frame o ha).pull (h.face ha.span ha.ne)

lemma blur_swift (i o) (ha : Hoop a) {z : Hy Face} (hz : z ≈ₛ a) :
    (f i).swift o z ≈ₛ calm a.1 a.2 :=
  (h.swift o ha).blur
    (Blur.self.congr (h.anchor.mono fun h => (h.swift o ha).symm)) i hz

end Binding

lemma Year.south [EndAPI] {f : Hy (Run → Folio 3)} {m : Hy (Run → Mantle)}
    (h : Year c m f) (i) : Ev ((f i).South (m i)) := by
  have e : Ev (∀ o p, Shelf p → Lorentz ((f i).swift o (dial p))) := by
    refine ev_finite fun o => ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    obtain ⟨a, ha, hb⟩ := Blur.compact compact_hoop (hp.mono fun h => h.hoop)
    have hl := lorentz_calm (Blur.self.le hb.fst (hp.mono fun h => h.range.inv.le)) ha.2
    filter_upwards [h.page i, (h.blur_swift i o ha hb).ev hl.eventually_symm] with _ g l
    exact l (g.swift_symm ..)
  exact ((h.page i).and e).mono fun k => ⟨k.1, fun o p => k.2 o p⟩

/-! ### Reciprocal pullback

Work on the compactified cylinder with direction n, reciprocal
radius s and R=1+s. The Jacobian of the map into EF variables,
scaled by s², is U. It has rank one at scri; the angular columns
carry a factor s.
-/

namespace Noon

def R (p : Face) := 1+p.1

def dv (p : Face) := ray p.2

def wheel (p : Face) := (R p)⁻¹ • az p.2

def sky (p : Face) :=
  cross dt (dv p) - p.1^2 • sqr dt + ((R p)^2)⁻¹ • angular p.2

def pole (p : Face) := -(dt+dv p)

def deck (p : Face) := p.1 • sqr dt + (R p)⁻¹ • angular p.2

def U (p : Face) := vecMulVec (pole p) (dv p) + p.1 • deck p

def rake (M : ℝ) (p : Face) :=
  (delta (M*p.1) 0)⁻¹ • dv p - p.1^2 • dt

def dome (o : Bool) (p : Face) (M J : ℝ) (e : Quad) :=
  sky p + (2*M*p.1^3) • sqr dt +
    (2*sign o*J*p.1) • cross (rake M p) (wheel p) + p.1 • pull e (U p)

def look (z : Z) : Face := (v z, dir (sp z))

def clear (z : Z) : Prop := |v z| < 0.01

def model : Field := sky ∘ look

lemma symm_sky (p) : (sky p).IsSymm :=
  ((symm_cross ..).sub ((symm_sqr _).smul _)).add ((symm_angular _).smul _)

lemma symm_dome (o p M J) {e} (he : Matrix.IsSymm e) : (dome o p M J e).IsSymm :=
  (((symm_sky _).add ((symm_sqr _).smul _)).add ((symm_cross ..).smul _)).add
    ((he.pull _).smul _)

lemma R_ne {p} (hp : Hoop p) : R p ≠ 0 := by unfold R; linarith [hp.1.1]

section
variable {p : Face}

lemma cd_R : ContDiffAt ℝ k R p := contDiffAt_const.add contDiffAt_fst
lemma cd_dv : ContDiffAt ℝ k dv p := cd_ray contDiffAt_snd

variable (hp : Hoop p)
include hp

lemma cd_wheel : ContDiffAt ℝ k wheel p :=
  (cd_R.inv (R_ne hp)).smul (cd_az contDiffAt_snd)

lemma cd_sky : ContDiffAt ℝ k sky p :=
  ((cd_cross contDiffAt_const cd_dv).sub
    ((contDiffAt_fst.pow 2).smul contDiffAt_const)).add
    (((cd_R.pow 2).inv (pow_ne_zero _ (R_ne hp))).smul (cd_angular contDiffAt_snd))

omit hp in
lemma cd_pole : ContDiffAt ℝ k pole p :=
  (contDiffAt_const.add cd_dv).neg

lemma cd_deck : ContDiffAt ℝ k deck p :=
  (contDiffAt_fst.smul contDiffAt_const).add
    ((cd_R.inv (R_ne hp)).smul (cd_angular contDiffAt_snd))

lemma cd_U : ContDiffAt ℝ k U p :=
  (cd_outer cd_pole cd_dv).add (contDiffAt_fst.smul (cd_deck hp))

end

lemma cd_pull {e j : E → Quad} (he : ContDiffAt ℝ k e x) (hj : ContDiffAt ℝ k j x) :
    ContDiffAt ℝ k (fun y => pull (e y) (j y)) x :=
  (hj.matrix_transpose.matrix_mul he).matrix_mul hj

lemma cd_dome (o) {M J : E → ℝ} {p : E → Face} {e : E → Quad}
    (hp : ContDiffAt ℝ k p x) (hm : ContDiffAt ℝ k M x) (hj : ContDiffAt ℝ k J x)
    (he : ContDiffAt ℝ k e x) (hx : Hoop (p x)) (hd : delta (M x*(p x).1) 0 ≠ 0) :
    ContDiffAt ℝ k (fun y => dome o (p y) (M y) (J y) (e y)) x :=
  have d : ContDiffAt ℝ k (fun y => delta (M y*(p y).1) 0) x :=
    (contDiffAt_const.sub (contDiffAt_const.mul (hm.mul hp.fst))).add contDiffAt_const
  have r : ContDiffAt ℝ k (fun y => rake (M y) (p y)) x :=
    ((d.inv hd).smul (cd_dv.comp x hp)).sub ((hp.fst.pow 2).smul contDiffAt_const)
  ((((cd_sky hx).comp x hp).add
    (((contDiffAt_const.mul hm).mul (hp.fst.pow 3)).smul contDiffAt_const)).add
    (((contDiffAt_const.mul hj).mul hp.fst).smul
      (cd_cross r ((cd_wheel hx).comp x hp)))).add
    (hp.fst.smul (cd_pull he ((cd_U hx).comp x hp)))

/-! ### The end annulus -/

lemma R_look (z) : R (look z) = srad z := one_add_v _

namespace clear

variable {z : Z} (hz : clear z)

lemma of_there (h : Lantern.there z) : clear z := h.trans_lt (by norm_num)

include hz

lemma pos : 0 < srad z := by
  rw [srad, ← one_add_v]
  linarith [(abs_lt.mp hz).1]

lemma ne : sp z ≠ 0 := rad_pos_iff.mp hz.pos

lemma unit : rad (look z).2 = 1 := rad_dir hz.ne

lemma hoop : Hoop (look z) :=
  ⟨⟨(lt_trans (by norm_num) (abs_lt.mp hz).1).le,
    (lt_trans (abs_lt.mp hz).2 (by norm_num [lip])).le⟩, hz.unit⟩

lemma small : (look z).1 ≤ 0.05 :=
  (lt_trans (abs_lt.mp hz).2 (by norm_num)).le

lemma germ : ∀ᶠ y in 𝓝 z, clear y :=
  continuous_v.abs.continuousAt.eventually (gt_mem_nhds hz)

lemma cd : ContDiffAt ℝ k look z :=
  ((contDiffAt_srad hz.pos).sub contDiffAt_const).prodMk
    ((contDiffAt_dir hz.ne).comp _ contDiffAt_id.sp)

lemma shelf (hs : 0 < v z) : Shelf (ef z) := by
  rw [Shelf, srad, ef_radius hs]
  exact (inv_lt_inv₀ (by norm_num [lip]) hs).mpr
    (lt_trans (abs_lt.mp hz).2 (by norm_num [lip]))

end clear

lemma dial_ef {z} (hs : 0 < v z) : dial (ef z) = look z := by
  rw [dial, Sight.compass, ef_radius hs, inv_inv, ef_dir hs]; rfl

lemma cd_model {z} (hz : clear z) : ContDiffAt ℝ k model z :=
  (cd_sky hz.hoop).comp z hz.cd

lemma schwEnd_eq (z) : schwEnd z = model z + (2*v z^3) • sqr dt := by
  have ht : (tx 1 0 : Z) = dt := tx_equal rfl (by rw [sp_dt, sp_tx])
  unfold schwEnd
  rw [ht, show v z^2 * (2*v z-1) = 2*v z^3 - v z^2 by ring]
  change _ = sky (look z) + _
  rw [sky, R_look]
  simp only [dv, look, cross, ray, angular, floor, sqr, srad, sub_smul]
  abel

lemma dome_schw (o z) : dome o (look z) 1 0 0 = schwEnd z := by
  simp [dome, zero_pull, schwEnd_eq, model, look]

/-! ### Positive-radius calculation -/

lemma jac_scaled [EndAPI] {z} (hs : 0 < v z) :
    v z ^ 2 • jacmat ef z = U (look z) := by
  have h (w) : (v z^2 • jacmat ef z) *ᵥ w = U (look z) *ᵥ w := by
    rw [Matrix.smul_mulVec, EndAPI.jacmat_ef hs, U, pole, deck, R_look]
    simp only [look, dv, Matrix.add_mulVec, Matrix.smul_mulVec, outer_vec,
      angular_vec, sqr, dot_ray, dt_dotProduct, srad]
    apply tx_equal
    · simp only [Pi.smul_apply, tx_zero, Pi.add_apply, Pi.neg_apply, dt_time, ray, smul_eq_mul]
      field_simp
      ring
    · simp only [sp_smul, sp_add, sp_neg, sp_tx, sp_dt, ray, smul_zero, zero_add]
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_neg, ← neg_smul]
      congr 2 <;> field_simp
  exact Matrix.ext_of_mulVec_single fun _ => h _

section
variable {p : Face} (hn : rad p.2 = 1)
include hn

omit hn in
lemma U_transpose (p w) : (U p)ᵀ *ᵥ w =
    (pole p ⬝ᵥ w) • dv p + p.1 •
      (p.1 • (w 0 • dt) + (R p)⁻¹ • (angular p.2 *ᵥ w)) := by
  rw [U, deck]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_vecMulVec,
    sqr, (symm_angular _).eq, Matrix.add_mulVec, Matrix.smul_mulVec, outer_vec, dt_dotProduct]

omit hn in
lemma U_dt (p) : (U p)ᵀ *ᵥ dt = -dv p + p.1^2 • dt := by
  simp [U_transpose, pole, dv, dot_ray, dt_time, angular_vec, sp_dt, pow_two, smul_smul]

lemma U_ray : (U p)ᵀ *ᵥ ray p.2 = -dv p := by
  rw [U_transpose, pole, dv, neg_dotProduct, add_dotProduct, dt_dotProduct, dot_ray, angular_vec]
  simp [ray, dot_unit hn]

lemma U_du : (U p)ᵀ *ᵥ du p.2 = p.1^2 • dt := by
  rw [du, Matrix.mulVec_sub, U_dt, U_ray hn, add_sub_cancel_left]

lemma U_row (M) : (U p)ᵀ *ᵥ row (M*p.1) p.2 = -rake M p := by
  rw [row, Matrix.mulVec_add, Matrix.mulVec_smul, U_du hn, U_ray hn, rake,
    smul_neg, neg_sub, sub_eq_add_neg]

end

lemma angular_az (n) : angular n *ᵥ az n = az n := by
  rw [angular, floor, sqr, sqr, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    outer_vec, dt_dotProduct, az_time, outer_vec, dotProduct_comm, az_ray]
  simp

lemma U_az (p) : (U p)ᵀ *ᵥ az p.2 = p.1 • wheel p := by
  have e := (dotProduct_comm ..).trans (az_ray p.2)
  simp [U_transpose, pole, dv, add_dotProduct, az_time, angular_az, wheel, e]

lemma pull_calm {p : Face} (hn : rad p.2 = 1) (u) :
    pull (calm u p.2) (U p) =
      pull (eta 4) (U p) + (2*u*p.1^4) • sqr dt := by
  rw [calm, add_pull, smul_pull, sqr, pull_vecMulVec, U_du hn, Matrix.smul_vecMulVec,
    Matrix.vecMulVec_smul, smul_smul, smul_smul, mul_assoc, ← pow_add]
  rfl

lemma pull_turn {p : Face} (hn : rad p.2 = 1) (M o) :
    pull (turn o (M*p.1) p.2) (U p) = (2*sign o*p.1) • cross (rake M p) (wheel p) := by
  rw [turn, smul_pull, cross, cross, add_pull, pull_vecMulVec, pull_vecMulVec, U_row hn, U_az,
    Matrix.neg_vecMulVec, Matrix.vecMulVec_neg, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec,
    ← neg_add, ← smul_add, smul_neg, smul_smul, ← neg_smul]
  congr 1
  ring

variable [EndAPI] {z : Z}

lemma scri_U (hs : 0 < v z) (g : Field) :
    v z^2 • scriPull g z = pull (g (ef z)) (U (look z)) := by
  rw [scriPull, Coord.pullback, ← jac_scaled hs, pull_smul, smul_smul]
  simp [sq]

lemma sky_pull (hz : clear z) (hs : 0 < v z) :
    pull (eta 4) (U (look z)) = (look z).1^2 • sky (look z) := by
  have h := scri_U hs schw
  rw [EndAPI.scriPull_schw hs, ← calm_unit, dial_ef hs, pull_calm hz.unit, schwEnd_eq,
    smul_add, smul_smul] at h
  have e : v z^2*(2*v z^3) = 2*(look z).1*(look z).1^4 := by simp [look]; ring
  rw [e] at h
  exact (add_right_cancel h).symm

lemma scri_eta (hz : clear z) (hs : 0 < v z) :
    scriPull (fun _ => eta 4) z = model z := by
  apply smul_right_injective _ (pow_ne_zero 2 hs.ne')
  dsimp only
  rw [scri_U hs, sky_pull hz hs]
  rfl

omit [EndAPI] in
lemma dome_pull {p : Face} (hn : rad p.2 = 1)
    (hs : pull (eta 4) (U p) = p.1^2 • sky p) (M J o e) :
    pull (calm (M*p.1) p.2 + (J*p.1^2) • turn o (M*p.1) p.2 + p.1^3 • e) (U p) =
      p.1^2 • dome o p M J e := by
  rw [add_pull, add_pull, pull_calm hn, hs, smul_pull, pull_turn hn, smul_pull, dome]
  simp only [smul_add, smul_smul]
  congr 3
  · congr 1; ring
  · ring

end Noon

open Noon

namespace Folio

variable (f : Folio 3)

def sun (o : Bool) (p : Face) := dome o p f.mass f.spin (f.tail o p)

def endMetric (o : Bool) := f.sun o ∘ look

lemma time (o z) : StationaryAt (f.endMetric o) z := by
  intro t
  simp [endMetric, look, v, shiftT]

variable {f} {z : Z} {m : Mantle}

lemma Anchor.sun {p} (h : f.Anchor) (o) (hp : Hoop p) :
    f.sun o p = dome o p 1 0 0 := by
  rw [Folio.sun, tail, h.zero hp.span hp.2, zero_pull, h.mass, h.spin]

lemma Anchor.endMetric (h : f.Anchor) (o) (hz : clear z) :
    f.endMetric o z = schwEnd z :=
  (h.sun o hz.hoop).trans (dome_schw o z)

namespace Frontispiece

variable (h : f.Frontispiece m)
include h

lemma match_end [EndAPI] (o) (hz : clear z) (hs : 0 < v z) :
    scriPull (f.swiftEF o) z = f.endMetric o z := by
  apply smul_right_injective _ (pow_ne_zero 2 hs.ne')
  dsimp only
  rw [scri_U hs, h.ef o (hz.shelf hs), dial_ef hs, swift_eq _ _ _ (delta_hoop hz.hoop h.mass)]
  exact dome_pull hz.unit (sky_pull hz hs) ..

lemma sun_symm (o p) : (f.sun o p).IsSymm :=
  symm_dome _ _ _ _ (h.tail_symm ..)

lemma tail_cd (o) (hz : clear z) : ContDiffAt ℝ ω (f.tail o) (look z) :=
  cd_pull (h.analytic hz.hoop hz.small)
    (cd_jac o (contDiffAt_const.mul contDiffAt_fst)
      contDiffAt_snd (delta_hoop hz.hoop h.mass))

lemma end_cd (o) (hz : clear z) : ContDiffAt ℝ ω (f.endMetric o) z :=
  (cd_dome o contDiffAt_id contDiffAt_const contDiffAt_const
    (h.tail_cd o hz) hz.hoop (delta_hoop hz.hoop h.mass)).comp z hz.cd

end Frontispiece

end Folio

/-- Lines in the reciprocal collar. -/
def Noon.line (t : ℝ) (n : X) (s : ℝ) : Z := tx t ((1+s) • n)

lemma Noon.cd_line (t n) : ContDiff ℝ k (line t n) :=
  contDiff_const.tx ((contDiff_const.add contDiff_id).smul contDiff_const)

lemma Noon.look_line (t) {s} (hs : -1 < s) (hn : rad n = 1) :
    look (line t n s) = (s, n) := by
  have e : 0 < 1+s := by linarith
  simp [look, line, v, rad_smul, hn, abs_of_pos e, dir_smul e, show dir n = n by simp [dir, hn]]

lemma Noon.line_look (z) : line (z 0) (look z).2 (v z) = z := by
  rw [line, one_add_v, look]
  simp only [rad_smul_dir, tx_sp]

lemma lorentz_sky_ref [EndAPI] (o) {p} (hp : Hoop p) :
    Lorentz (dome o p 1 0 0) := by
  rcases p with ⟨s, n⟩
  have e := Noon.look_line 0 (s := s) (lt_of_lt_of_le (by norm_num) hp.1.1) hp.2
  rw [← e, dome_schw]
  apply EndAPI.lorentz_schwEnd
  rw [← srad, ← R_look, e]
  change 0 < 1+s
  linarith [show -0.05 ≤ s from hp.1.1]

structure Folio.High (f : Folio 3) (m : Mantle) : Prop extends f.South m where
  lorentz (o) {z} : clear z → Lorentz (f.endMetric o z)

namespace Binding

variable {f : Hy (Run → Folio 3)} (h : Binding c f) {a : Face}
include h

lemma anchor_tail (o) (ha : Hoop a) : (f 0).tail o a ≈ₛ 0 :=
  Blur.self.congr (h.anchor.mono fun h => by rw [Folio.tail, h.zero ha.span ha.2, zero_pull])

lemma sun (o) (ha : Hoop a) : Weave (a.1 ∈ through) c (fun i => (f i).sun o) a :=
  (Weave.id.pair (h.weave_params.pair (h.tail o ha))).mapAt
    (g := fun b : Face × (ℝ × ℝ) × Quad => dome o b.1 b.2.1.1 b.2.1.2 b.2.2)
    (Blur.self.pair (h.anchor_params.pair (h.anchor_tail o ha)))
    (cd_dome o contDiffAt_fst contDiffAt_snd.fst.fst contDiffAt_snd.fst.snd
      contDiffAt_snd.snd ha (delta_one ha))

lemma blur_sun (i o) (ha : Hoop a) {p : Hy Face} (hp : p ≈ₛ a) :
    (f i).sun o p ≈ₛ dome o a 1 0 0 :=
  (h.sun o ha).blur
    (Blur.self.congr (h.anchor.mono fun h => (h.sun o ha).symm)) i hp

end Binding

lemma Year.high [EndAPI] {f : Hy (Run → Folio 3)} {m : Hy (Run → Mantle)}
    (h : Year c m f) (i) : Ev ((f i).High (m i)) := by
  have e : Ev (∀ o z, clear z → Lorentz ((f i).endMetric o z)) := by
    refine ev_finite fun o => ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    obtain ⟨a, ha, hb⟩ := Blur.compact compact_hoop (hz.mono fun h => h.hoop)
    filter_upwards [h.page i,
      (h.blur_sun i o ha hb).ev (lorentz_sky_ref o ha).eventually_symm] with _ g l
    exact l (g.sun_symm ..)
  exact ((h.south i).and e).mono fun k => ⟨k.1, fun o z => k.2 o z⟩

/-! ### Analytic continuation of physical vacuum -/

namespace Noon

open Coord
variable {g : Field} {z : Z}

lemma clear.v_cd (hz : clear z) : ContDiffAt ℝ k v z := hz.cd.fst

lemma metric_endPhys (hz : clear z) (hg : IsMetricAt k g z) (hne : v z ≠ 0) :
    IsMetricAt k (endPhys g) z where
  contDiffAt := ((hz.v_cd.pow 2).inv (pow_ne_zero 2 hne)).smul hg.contDiffAt
  eventually_isSymm := hg.eventually_isSymm.mono fun _ h => h.smul _
  det_ne := by
    rw [endPhys, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero 2 hne))) hg.det_ne

lemma warp_endPhys (g) (hne : v z ≠ 0) :
    ∀ᶠ y in 𝓝 z, g y = v y ^ 2 • endPhys g y :=
  (continuous_v.continuousAt.eventually_ne hne).mono fun _ h =>
    (smul_inv_smul₀ (pow_ne_zero 2 h) _).symm

def obstruction (g : Field) (z : Z) :=
  (2*v z^2) • schouten g z +
    ((2*v z) • hessian g v z - (∑ i, pd i v z * gradUp g v z i) • g z)

lemma obstruction_cd (hz : clear z) (hg : IsMetricAt ω g z) :
    ContDiffAt ℝ ω (obstruction g) z := by
  have a : ContDiffAt ℝ ω v z := hz.v_cd
  have d i : ContDiffAt ℝ ω (pd i v) z := a.pd i le_top
  have r : ContDiffAt ℝ ω (gradUp g v) z :=
    (hg.contDiffAt.matrix_inv hg.det_ne).matrix_mulVec (contDiffAt_pi.mpr d)
  have h : ContDiffAt ℝ ω (hessian g v) z := by
    unfold hessian
    refine contDiffAt_matrix.mpr fun i j => ((d j).pd i le_top).sub ?_
    exact .sum fun b _ => (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp
      (hg.christ_contDiffAt le_top) b) i) j).mul (d b)
  have q : ContDiffAt ℝ ω (fun y => ∑ i, pd i v y * gradUp g v y i) z :=
    .sum fun i _ => (d i).mul (contDiffAt_pi.mp r i)
  exact ((contDiffAt_const.mul (a.pow 2)).smul (hg.schouten_contDiffAt le_top)).add
    (((contDiffAt_const.mul a).smul h).sub (q.smul hg.contDiffAt))

lemma obstruction_zero [ConformalAPI] (hz : clear z) (hg : IsMetricAt 2 g z)
    (hne : v z ≠ 0) :
    obstruction g z = 0 ↔ ricci (endPhys g) z = 0 := by
  have hp := metric_endPhys hz hg hne
  rw [obstruction, ← hg.conformal_schouten hp hz.v_cd hne (warp_endPhys g hne),
    ← smul_add, add_sub_cancel, smul_eq_zero_iff_right
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hne))]
  simpa using hp.schouten_eq_iff 0

def arc := Set.Ioo (-0.01:ℝ) 0.01

lemma clear_iff : clear z ↔ v z ∈ arc := abs_lt

lemma v_line (t) (hn : rad n = 1) {s} (hs : s ∈ arc) :
    v (line t n s) = s :=
  congrArg Prod.fst (look_line t (lt_trans (by norm_num) hs.1) hn)

lemma clear_line (t) (hn : rad n = 1) {s} (hs : s ∈ arc) :
    clear (line t n s) := by rwa [clear_iff, v_line _ hn hs]

lemma extend {g : Z → E}
    (hg : ∀ z, clear z → ContDiffAt ℝ ω g z)
    (he : ∀ z, clear z → 0 < v z → g z = 0) (hz : clear z) : g z = 0 := by
  let f := line (z 0) (look z).2
  have a : AnalyticOnNhd ℝ (g ∘ f) arc :=
    fun s hs => ((hg _ (clear_line _ hz.unit hs)).comp s (cd_line ..).contDiffAt).analyticAt
  rw [← line_look z]
  refine a.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo
    (show (0.005:ℝ) ∈ arc from ⟨by norm_num, by norm_num⟩) ?_ (clear_iff.mp hz)
  filter_upwards [Ioo_mem_nhds (by norm_num : (0:ℝ) < 0.005)
    (by norm_num : (0.005:ℝ) < 0.01)] with s hs
  have h : s ∈ arc := ⟨lt_trans (by norm_num) hs.1, hs.2⟩
  exact he _ (clear_line _ hz.unit h) (hs.1.trans_eq (v_line _ hz.unit h).symm)

end Noon

namespace Folio.High

open Coord
variable {f : Folio 3} {m : Mantle} (h : f.High m) (o : Bool) {z : Z}
include h

lemma metric (hz : clear z) : IsMetricAt ω (f.endMetric o) z :=
  ⟨h.end_cd o hz, .of_forall fun _ => h.sun_symm .., (h.lorentz o hz).det_ne⟩

variable [EndAPI] [CurvatureAPI]

lemma vacuum_pos (hz : clear z) (hs : 0 < v z) :
    ricci (endPhys (f.endMetric o)) z = 0 := by
  have e : endPhys (f.endMetric o) =ᶠ[𝓝 z] pullback ef (f.swiftEF o) := by
    filter_upwards [hz.germ, continuous_v.continuousAt.eventually (lt_mem_nhds hs)] with y hy hp
    rw [endPhys, ← h.toFrontispiece.match_end o hy hp]
    exact endPhys_scriPull _ hp.ne'
  rw [ricci_congr e]
  exact ((h.ef_still o (hz.shelf hs)).pullback (EndAPI.smooth_ef hs)
    (EndAPI.det_ef_ne_zero hs)).ricci

lemma vacuum [ConformalAPI] (hz : clear z) (hne : v z ≠ 0) :
    ricci (endPhys (f.endMetric o)) z = 0 :=
  (obstruction_zero hz ((h.metric o hz).of_le le_top) hne).mp
    (Noon.extend
      (fun _ hy => obstruction_cd hy (h.metric o hy))
      (fun _ hy hp => (obstruction_zero hy ((h.metric o hy).of_le le_top) hp.ne').mpr
        (h.vacuum_pos o hy hp)) hz)

end Folio.High

namespace Noon

open Coord

variable {z : Z}

lemma clear_of_zero (hz : v z = 0) : clear z := by rw [clear, hz]; norm_num

lemma schwEnd_zero (hz : v z = 0) : schwEnd z = model z := by simp [schwEnd_eq, hz]

omit [NormedSpace ℝ E] in
lemma positive_limit (hz : v z = 0) {g : Z → E}
    (hc : ContinuousAt g z) (he : ∀ᶠ y in 𝓝 z, 0 < v y → g y = 0) :
    g z = 0 := by
  have a := clear_of_zero hz
  have l : Tendsto (line (z 0) (look z).2) (𝓝[>] 0) (𝓝 z) := by
    have t := (cd_line (k := ω) (z 0) (look z).2).continuous.tendsto (v z)
    rw [line_look, hz] at t
    exact t.mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique_of_eventuallyEq (hc.tendsto.comp l) tendsto_const_nhds
  filter_upwards [l.eventually he, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (show arc ∈ 𝓝 0 from Ioo_mem_nhds
      (by norm_num) (by norm_num))] with s h hs ha
  exact h (by rw [v_line _ a.unit ha]; exact hs)

variable [EndAPI]

lemma metric_model (hz : v z = 0) : IsMetricAt ω model z :=
  have a := clear_of_zero hz
  ⟨cd_model a, .of_forall fun _ => symm_sky _,
    by rw [← schwEnd_zero hz]; exact (EndAPI.lorentz_schwEnd a.pos).det_ne⟩

variable [CurvatureAPI] [ConformalAPI]

lemma model_flat (hz : v z = 0) : weyl model z = 0 := by
  have h := metric_model hz
  apply positive_limit hz ((h.weyl_contDiffAt (s := ω) le_top).continuousAt)
  filter_upwards [(clear_of_zero hz).germ, h.eventually (by decide)] with y hy m hp
  have a : IsMetricAt 2 (fun _ => eta 4) (ef y) :=
    ⟨contDiffAt_const, .of_forall (fun _ => (lorentz_eta _).isSymm), (lorentz_eta _).det_ne⟩
  have d := (EndAPI.smooth_ef hp).of_le (by decide : (3:ℕ∞ω) ≤ ∞)
  have j := EndAPI.det_ef_ne_zero hp
  have e : ∀ᶠ z in 𝓝 y, model z = v z^2 • pullback ef (fun _ => eta 4) z := by
    filter_upwards [hy.germ, continuous_v.continuousAt.eventually (lt_mem_nhds hp)]
      with z hz hp
    exact (scri_eta hz hp).symm
  rw [(m.of_le le_top).conformal_weyl (a.pullback d j) hy.v_cd hp.ne' e,
    a.weyl_pullback d j, weyl_const]
  suffices ∀ A : Quad, pull4 0 A = 0 by rw [Pi.zero_apply, this, smul_zero]
  intro A
  funext i j k l
  simp [pull4, eval4]

end Noon

/-! ### Interface with the end

Here we reduce `Lantern` validity to checking normalization
and vanishing of compact Weyl at zero; also obtain the comparison
estimates.
-/

namespace Noon

def renew (q : ℝ × Z) := line (q.2 0) (look q.2).2 q.1

lemma renew_v (z) : renew (v z, z) = z := line_look z

lemma cd_renew {z} (hz : clear z) : ContDiffAt ℝ k renew (v z, z) :=
  (contDiffAt_pi.mp contDiffAt_snd 0).tx
    ((contDiffAt_const.add contDiffAt_fst).smul (((hz.cd (k := k)).comp (v z, z) contDiffAt_snd).snd))

def factor (f : Z → E) (z : Z) := Pin.time.div (f ∘ renew) (v z, z)

lemma cd_factor [CompleteSpace E] {z} (hz : clear z)
    {f : Z → E} (hf : ContDiffAt ℝ ω f z) (h0 : ∀ y, v y = 0 → f y = 0) :
    ContDiffAt ℝ ∞ (factor f) z := by
  have h : ContDiffAt ℝ (sheen True) (f ∘ renew) (v z, z) :=
    ((show ContDiffAt ℝ ω f (renew (v z, z)) from (renew_v z).symm ▸ hf).comp
      (v z, z) (cd_renew hz)).of_le le_top
  refine ((Pin.time.cd_div h ?_).comp (f := fun x => (v x, x)) z
    (hz.v_cd.prodMk contDiffAt_id)).of_le sheen_ge
  filter_upwards [continuous_snd.continuousAt.eventually hz.germ] with q hq e
  change q.1 = 0 at e
  apply h0
  rw [renew, e, v_line _ hq.unit (by constructor <;> norm_num)]

lemma factor_eq {z} {f : Z → E} (h0 : v z = 0 → f z = 0) :
    v z • factor f z = f z := by
  have e : (f ∘ renew) (v z, z) = f z := congrArg f (renew_v _)
  exact (Pin.time.cancel (a := (v z, z)) (fun h => e.trans (h0 h))).trans e

end Noon

namespace Folio

def lantern (f : Folio 3) : Lantern where
  mass := f.mass
  g := f.native
  compact := f.endMetric
  W o := factor (Coord.weyl (f.endMetric o))

structure Lit (f : Folio 3) (m : Mantle) : Prop extends f.High m where
  zero (o z) : v z = 0 → Coord.weyl (f.endMetric o) z = 0
  norm (o z) : v z = 0 → EndNormalized (f.endMetric o) z

namespace Lit

variable [EndAPI] [CurvatureAPI] [ConformalAPI] {f : Folio 3} {m : Mantle}
  (h : f.Lit m)
include h

lemma valid (o) {z} (hz : clear z) :
    EndValid (f.endMetric o) (f.lantern.W o) z where
  radius := hz.pos
  cd := (h.end_cd o hz).of_le le_top
  cd_W := cd_factor hz ((h.metric o hz).weyl_contDiffAt le_top) (h.zero o)
  lorentz := h.lorentz o hz
  weyl := (factor_eq (h.zero o z)).symm
  ricci := h.vacuum o hz
  normalized := h.norm o z

lemma good : f.lantern.Good where
  vac _ hp := (h.native_still (.of_here hp)).vacuum
  toric _ hp := h.toric (.of_here hp)
  vac_ef o _ hp := (h.ef_still o (.of_here hp)).vacuum
  toric_ef o _ hp := h.ef_toric o (.of_here hp)
  valid o _ hz := h.valid o (.of_there hz)
  time o z _ := time f o z
  match_end o _ hz hp := (h.match_end o (.of_there hz) hp).symm

end Lit
end Folio

lemma dial_zoom {s : ℝ} (hs : 0 < s) (p : Z) : dial p =
    (s*(rad (s • sp p))⁻¹, dir (s • sp p)) := by
  rw [rad_smul, abs_of_pos hs, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs.ne',
    one_mul, dir_smul hs]
  rfl

lemma jet_dial {p : Hy Z} (hp : Ev (Shelf p)) :
    AllJetAt Budget.base 1 dial p := by
  obtain ⟨a, ha, h⟩ := Blur.compact compact_hoop (hp.mono fun hp => hp.hoop)
  change Hoop a at ha
  let s : Hy ℝ := (dial p).1
  have hl : AllJetAt Budget.base 1 (fun x => s • sp x) p :=
    AllJetAt.of_clm (L := s • spCLM 3)
      (Budget.base.of_bound (h.fst.smul (Blur.self (a := spCLM 3))).bounded)
      (Budget.base.of_bound h.snd.bounded)
  let f := fun q : Face => (q.1*(rad q.2)⁻¹, dir q.2)
  have c := (Sight.cd_compass ha.ne).comp a contDiffAt_snd
  have cd : Silk True f a :=
    .analytic ((contDiffAt_fst.mul c.fst).prodMk c.snd)
  have j := (AllJetAt.const (c := s) (Budget.base.of_bound h.fst.bounded)).prodMk hl
  refine (j.comp_left (cd.jet h)).congr ?_
  exact hp.mono fun hp => .of_forall (dial_zoom hp.range.inv)

lemma jet_look {z : Hy Z} (hz : Ev (clear z)) :
    AllJetAt Budget.base 1 look z := by
  obtain ⟨a, ha, h⟩ := Blur.compact compact_hoop (hz.mono fun h => h.hoop)
  change Hoop a at ha
  have hv : sp z ≈ₛ R a • a.2 := by
    refine ((h.map (cd_R (k := ω)).continuousAt).smul h.snd).congr (.of_forall ?_)
    intro
    rw [R_look, look]
    exact rad_smul_dir _
  have hn := smul_ne_zero (R_ne ha) ha.ne
  have j : AllJetAt Budget.base 1 sp z :=
    AllJetAt.of_clm (L := spCLM 3) (Budget.base.of_bound (Blur.self (a := spCLM 3)).bounded)
      (Budget.base.of_bound hv.bounded)
  exact j.comp_left ((Silk.analytic (P := True)
    (((contDiffAt_rad hn).sub (contDiffAt_const (c := 1))).prodMk (contDiffAt_dir hn))).jet hv)

namespace Year

variable [EndAPI] {f : Hy (Run → Folio 3)} {m : Hy (Run → Mantle)}
  (h : Year c m f) {b : Budget} {C : Hy ℝ}
include h

lemma near (j : Hop) (hj : c.ε j ≲[b] C) :
    Lantern.Near b C (f j.succ).lantern (f j.castSucc).lantern where
  mass := by
    have g := h.params.fst.delta j Blur.self
    refine .trans (.of_abs_le (.of_forall ?_)) ((b.of_bound g).trans hj)
    intro; rw [Real.norm_eq_abs, abs_abs]; exact le_rfl
  ef o p hp := by
    have hs : Ev (Shelf p) := hp.mono fun hp => .of_here hp
    obtain ⟨a, ha, hb⟩ := Blur.compact compact_hoop (hs.mono fun h => h.hoop)
    have d := (jet_dial hs).comp_left ((h.swift o ha).gap j hb)
    refine ((d.mono_budget (Budget.base_le b)).mono hj).congr ?_
    filter_upwards [h.page j.succ, h.page j.castSucc, hs] with _ s t hs
    filter_upwards [hs.germ] with p hp
    exact congrArg₂ (· - ·) (s.ef o hp) (t.ef o hp)
  compact o z hz := by
    have hs : Ev (clear z) := hz.mono fun hz => .of_there hz
    obtain ⟨a, ha, hb⟩ := Blur.compact compact_hoop (hs.mono fun h => h.hoop)
    exact (((jet_look hs).comp_left ((h.sun o ha).gap j hb)).mono_budget
      (Budget.base_le b)).mono hj

lemma near_model (hc : c.ε 0 ≲[b] C) :
    Lantern.NearModel b C (f 1).lantern where
  ef o p hp := by
    refine ((h.near 0 hc).ef o p hp).congr ?_
    filter_upwards [hp, h.anchor, h.page 0] with _ hp a g
    filter_upwards [(Shelf.of_here hp).germ] with z hz
    have e : (f 0).swiftEF o z = schw z := by
      rw [g.ef o hz, a.swift o hz.hoop, calm_unit]
    change (f 1).swiftEF o z - schw z = (f 1).swiftEF o z - (f 0).swiftEF o z
    rw [e]
  compact o z hz := by
    refine ((h.near 0 hc).compact o z hz).congr ?_
    filter_upwards [hz, h.anchor] with _ hz a
    filter_upwards [(clear.of_there hz).germ] with y hy
    change (f 1).endMetric o y - schwEnd y =
      (f 1).endMetric o y - (f 0).endMetric o y
    rw [a.endMetric o hy]

end Year
/-!
## Compact Weyl vanishes at scri

We calculate modulo curvature-invisible errors in the two-jet, comparing
with a flat model in a gauge frozen at one boundary point. The mass term
is itself invisible, the spin term an axial gauge, and the full higher
remainder needs only its cubic order and regularity. Thus no peeling
theorem or PDE for boundary data is required.
-/

open Coord

variable {z : Z}

/-! ### Curvature-invisible discrepancies -/

namespace Zenith

private lemma curl_eq (A B T : Z) (u : Quad) (d : Fin 4 → Quad)
    (g h : Fin 4 → Fin 4 → Quad)
    (e : ∀ i j, g i j - h i j =
      A j • (B i • sqr A + A i • cross A T) +
      A i • (B j • sqr A + A j • cross A T)) :
    EE.riemannUp u d g = EE.riemannUp u d h := by
  unfold EE.riemannUp
  congr 1
  funext i j k l
  suffices EE.christ u (g k) i l j - EE.christ u (g l) i k j =
      EE.christ u (h k) i l j - EE.christ u (h l) i k j by
    simp only [EE.curl, EE.dChrist, EE.linChrist, Pi.add_apply]
    rw [add_sub_add_comm, this, ← add_sub_add_comm]
  unfold EE.christ
  rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_sub, ← mul_sub]
  congr 1
  simp only [show ∀ i j, g i j = _ from fun i j => sub_eq_iff_eq_add.mp (e i j),
    cross, sqr, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

section Wedge

variable {g h r : Field} {s : Z → ℝ}
  (hg : IsMetricAt ω g z) (hh : IsMetricAt ω h z)
  (hs : ContDiffAt ℝ ω s z) (hr : ContDiffAt ℝ ω r z)
  (he : g - h =ᶠ[𝓝 z] s • r)

private lemma diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Z → E} (hf : ContDiffAt ℝ ω f z) :
    DifferentiableAt ℝ f z := hf.differentiableAt (by decide)

private lemma dp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Z → E} (hf : ContDiffAt ℝ ω f z) (i) :
    DifferentiableAt ℝ (pd i f) z :=
  diff (hf.pd i le_top)

private lemma spot_real (hg : IsMetricAt ω g z) : EE.Spot.IsMetricAt g z :=
  EE.Spot.isMetricAt_real.mpr ((hg.eventually (by decide)).mono fun _ m => m.of_le le_top)

include hg hh hs hr he

private lemma first_eq (i) :
    pd i g z - pd i h z = pd i s z • r z + s z • pd i r z := by
  rw [← pd_sub (diff hg.contDiffAt) (diff hh.contDiffAt), he.pd_eq,
    pd_smul (diff hs) (diff hr)]

variable (s₀ : s z = 0) (r₀ : r z = 0)
include s₀ r₀

private lemma second_eq (i j) :
    pd i (pd j g) z - pd i (pd j h) z =
      pd j s z • pd i r z + pd i s z • pd j r z := by
  have e : pd j g - pd j h =ᶠ[𝓝 z] pd j s • r + s • pd j r := by
    filter_upwards [hg.eventually (by decide), hh.eventually (by decide),
      hs.eventually (by decide), hr.eventually (by decide), he.eventuallyEq_nhds]
      with _ a b c d e
    exact first_eq a b c d e j
  rw [← pd_sub (dp hg.contDiffAt _) (dp hh.contDiffAt _), e.pd_eq,
    pd_add ((dp hs _).smul (diff hr)) ((diff hs).smul (dp hr _)),
    pd_smul (dp hs _) (diff hr), pd_smul (diff hs) (dp hr _),
    r₀, s₀, smul_zero, zero_add, zero_smul, add_zero]

/-- The discrepancy and its first derivative vanish; each second derivative
has the normal in at least three slots. -/
lemma same_weyl (A B T : Z) (a : ∀ i, pd i s z = A i)
    (b : ∀ i, pd i r z = B i • sqr A + A i • cross A T) :
    weyl g z = weyl h z := by
  have e : g z = h z := sub_eq_zero.mp
    (he.self_of_nhds.trans (by rw [Pi.smul_apply', s₀, zero_smul]))
  have u := (spot_real hg).nice
  have w := (spot_real hh).nice
  have d : EE.Spot.dm g z = EE.Spot.dm h z := by
    funext i
    rw [EE.Spot.dm_real u, EE.Spot.dm_real w, ← sub_eq_zero,
      first_eq hg hh hs hr he, s₀, r₀, smul_zero, zero_smul, add_zero]
  have up : riemannUp g z = riemannUp h z := by
    rw [← EE.Spot.riemannUp_real u hg.det_ne, ← EE.Spot.riemannUp_real w hh.det_ne,
      EE.Spot.riemannUp, EE.Spot.riemannUp, e, d]
    refine curl_eq A B T _ _ _ _ fun i j => ?_
    rw [EE.Spot.ddm_real u, EE.Spot.ddm_real w,
      second_eq hg hh hs hr he s₀ r₀, a, a, b, b]
  have lo : riemann g z = riemann h z := by
    funext i j k l
    simp only [riemann, up, e]
  simp only [weyl, lo, schouten, scalar, ricci, up, e]

end Wedge

/-! ### Boundary shape

At a particular boundary point we specify constants `a l`.
The `b` coefficient may vary off the point (`b z = l`), while
the axial coefficient is a fixed constant `a`. The last coefficient
only needs to have a factor of the normal (as a tensor) at the point.
-/

def spin (p : Face) := cross (dv p) (wheel p)
def normal (p : Face) := sqr (dv p)
def chord (p : Face) (a b : ℝ) (r : Quad) :=
  a • spin p + b • normal p + p.1 • r
def form (p : Face) (a b : ℝ) (r : Quad) :=
  sky p + p.1 • chord p a b r

def Shape (g : Field) (z : Z) (a l : ℝ) : Prop :=
  ∃ (b : Z → ℝ) (r : Field),
    ContDiffAt ℝ ω b z ∧ ContDiffAt ℝ ω r z ∧ b z = l ∧
    (∃ t, r z = cross (dv (look z)) t) ∧
    g =ᶠ[𝓝 z] fun y => form (look y) a (b y) (r y)

lemma deriv_v (hz : clear z) (w) :
    fderiv ℝ v z w = dv (look z) ⬝ᵥ w := by
  change fderiv ℝ (fun y => srad y - 1) z w = _
  rw [fderiv_sub_const, fderiv_srad hz.pos]; rfl

lemma pd_v (hz : clear z) (i) : pd i v z = dv (look z) i := by
  rw [pd, deriv_v hz]; simp

lemma cd_normal (hz : clear z) : ContDiffAt ℝ ω (normal ∘ look) z :=
  cd_sqr (cd_dv.comp _ hz.cd)

variable {g h : Field} {a l : ℝ}

lemma cross_sub (n y z) : cross n y - cross n z = cross n (y-z) := by
  ext
  simp only [cross, Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.sub_apply]
  ring

lemma Shape.same (hz : v z = 0) (sg : Shape g z a l) (sh : Shape h z a l)
    (hg : IsMetricAt ω g z) (hh : IsMetricAt ω h z) : weyl g z = weyl h z := by
  obtain ⟨b, r, hb, hr, b₀, ⟨t, ht⟩, e⟩ := sg
  obtain ⟨b', r', hb', hr', b₀', ⟨t', ht'⟩, e'⟩ := sh
  have hc := clear_of_zero hz
  have hv : ContDiffAt ℝ ω v z := hc.v_cd
  have hn := cd_normal hc
  have d : (b-b') z = 0 := sub_eq_zero.mpr (b₀.trans b₀'.symm)
  have db : ContDiffAt ℝ ω (b-b') z := hb.sub hb'
  have dr : ContDiffAt ℝ ω (r-r') z := hr.sub hr'
  have dw : ContDiffAt ℝ ω ((b-b') • (normal ∘ look) + v • (r-r')) z :=
    (db.smul hn).add (hv.smul dr)
  refine same_weyl hg hh hv dw
    ?_ hz ?_ _ (fun i => pd i (b-b') z) (t-t') (pd_v hc) ?_
  · filter_upwards [e, e'] with y ey ey'
    change g y - h y = (look y).1 •
      ((b y-b' y) • normal (look y) + (look y).1 • (r y-r' y))
    rw [ey, ey', form, form, add_sub_add_left_eq_sub, ← smul_sub,
      chord, chord, add_sub_add_comm, add_sub_add_left_eq_sub, sub_smul, smul_sub]
  · rw [Pi.add_apply, Pi.smul_apply', Pi.smul_apply', d, hz, zero_smul, zero_smul, add_zero]
  · intro i
    rw [pd_add (diff (db.smul hn)) (diff (hv.smul dr)),
      pd_smul (diff db) (diff hn), pd_smul (diff hv) (diff dr),
      d, hz, zero_smul, zero_smul, add_zero, add_zero, pd_v hc,
      Pi.sub_apply, ht, ht', cross_sub]
    rfl

lemma shape_schw (hz : v z = 0) : Shape schwEnd z 0 0 := by
  refine ⟨fun _ => 0, fun y => (2*v y) • sqr dt, contDiffAt_const,
    ((contDiffAt_const.mul (clear_of_zero hz).v_cd).smul contDiffAt_const),
    rfl, ⟨0, ?_⟩, .of_forall fun y => ?_⟩
  · ext; simp [hz, cross]
  · dsimp only
    rw [schwEnd_eq, form, chord, zero_smul, zero_smul, add_zero, zero_add,
      smul_smul, smul_smul, show (look y).1 * (look y).1 * (2 * v y) = 2*v y^3 by
        simp only [look]; ring]
    rfl

lemma Shape.value (s : Shape g z a l) (hz : v z = 0) : g z = model z := by
  obtain ⟨_, _, _, _, _, _, e⟩ := s
  rw [e.self_of_nhds]
  dsimp only
  rw [form, show (look z).1 = 0 from hz, zero_smul, add_zero]; rfl

lemma dv_tangent {x} (hx : sp z ⬝ᵥ x = 0) :
    dv (look z) ⬝ᵥ tx 0 x = 0 := by
  rw [dv, dot_ray, sp_tx, look, dir, smul_dotProduct, hx, smul_zero]

lemma Shape.tangent (s : Shape g z a l) (hz : v z = 0) (w)
    {x y} (hx : sp z ⬝ᵥ x = 0) (hy : sp z ⬝ᵥ y = 0) :
    bil (fderiv ℝ g z w) (tx 0 x) (tx 0 y) =
      bil (fderiv ℝ model z w) (tx 0 x) (tx 0 y) := by
  obtain ⟨b, r, hb, hr, _, _, e⟩ := s
  let p := fun y => chord (look y) a (b y) (r y)
  change g =ᶠ[𝓝 z] model + v • p at e
  have h := clear_of_zero hz
  have d : ContDiffAt ℝ ω (spin ∘ look) z :=
    (cd_cross cd_dv (cd_wheel h.hoop)).comp _ h.cd
  have t : ContDiffAt ℝ ω p z :=
    (((contDiffAt_const (c := a)).smul d).add (hb.smul (cd_normal h))).add (h.v_cd.smul hr)
  have q : bil (p z) (tx 0 x) (tx 0 y) = 0 := by
    simp [p, chord, show (look z).1 = 0 from hz, add_bil, smul_bil, spin, normal,
      bil_cross, bil_sqr, dv_tangent hx, dv_tangent hy]
  rw [e.fderiv_eq, fderiv_add (diff (cd_model h)) (diff (h.v_cd.smul t)),
    fderiv_smul (diff h.v_cd) (diff t), hz, zero_smul, zero_add,
    add_apply, ContinuousLinearMap.smulRight_apply,
    add_bil, smul_bil, q, mul_zero, add_zero]

lemma Shape.normalized [EndAPI] (s : Shape g z a l) (hz : v z = 0) :
    EndNormalized g z where
  value x y := by
    rw [s.value hz, ← (shape_schw hz).value hz]
    exact (EndAPI.normalized_schwEnd hz).value ..
  radial x y hx hy := by
    rw [s.tangent hz _ hx hy, ← (shape_schw hz).tangent hz _ hx hy]
    exact (EndAPI.normalized_schwEnd hz).radial _ _ hx hy

/-! ### Algebra -/

lemma cross_add (n x y) : cross n (x+y) = cross n x + cross n y := by
  rw [← sub_eq_iff_eq_add, cross_sub, add_sub_cancel_right]

lemma cross_smul (n x) (c : ℝ) : cross n (c • x) = c • cross n x := by
  rw [cross, cross, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_add]

lemma cross_self (n) : cross n n = (2:ℝ) • sqr n := (two_smul ..).symm

lemma cross_comm (x y) : cross x y = cross y x := add_comm ..

/-- Pullback under a rank-one change. -/
lemma rank {e : Quad} (he : e.IsSymm) (j : Quad) (x n : Z) (c d : ℝ) :
    pull e (c • vecMulVec x n + d • j) =
      (c^2 * bil e x x) • sqr n + (c*d) • cross n (jᵀ *ᵥ e *ᵥ x) + d^2 • pull e j := by
  have t (w) : (jᵀ *ᵥ e *ᵥ x) ⬝ᵥ w = bil e (j *ᵥ w) x := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]; rfl
  apply bil_ext
  intro u w
  rw [bil_pull, Matrix.add_mulVec, Matrix.add_mulVec]
  simp only [add_bil, smul_bil, bil_cross, bil_sqr, bil_pull, t,
    Matrix.smul_mulVec, outer_vec, bil_add_left, bil_add_right, bil_smul_left, bil_smul_right]
  rw [he.bil_comm x (j *ᵥ w)]
  ring

/-! ### The shape of the compactified end -/

def slip (M : ℝ) (p : Face) := 2*M * (delta (M*p.1) 0)⁻¹

def tip (p : Face) (e : Quad) := bil e (pole p) (pole p)

def pen (M a : ℝ) (p : Face) (e : Quad) :=
  (deck p)ᵀ *ᵥ e *ᵥ pole p + (a * slip M p) • wheel p

def stroke (M a : ℝ) (p : Face) (e : Quad) :=
  cross (dv p) (pen M a p e) +
    p.1 • (pull e (deck p) + (2*M) • sqr dt - a • cross dt (wheel p))

lemma rake_spin (M) (p) (hd : delta (M*p.1) 0 ≠ 0) :
    cross (rake M p) (wheel p) =
      (1+p.1*slip M p) • spin p - p.1^2 • cross dt (wheel p) := by
  have d : (delta (M*p.1) 0)⁻¹ = 1+p.1*slip M p := by
    unfold slip
    field_simp
    unfold delta
    ring
  rw [rake, cross_comm, ← cross_sub, cross_smul, cross_smul, d,
    cross_comm (wheel p), cross_comm (wheel p)]
  rfl

lemma dome_form (o p M J) (hd : delta (M*p.1) 0 ≠ 0) {e : Quad} (he : e.IsSymm) :
    dome o p M J e =
      form p (2*sign o*J) (tip p e) (stroke M (2*sign o*J) p e) := by
  have h := rank he (deck p) (pole p) (dv p) 1 p.1
  rw [one_smul, one_pow, one_mul, one_mul] at h
  rw [dome, U, h, rake_spin M p hd, form, chord, stroke, pen, cross_add, cross_smul]
  unfold spin normal tip
  ext
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma cd_tip {p} {e : Face → Quad} (he : ContDiffAt ℝ ω e p) :
    ContDiffAt ℝ ω (fun q => tip q (e q)) p :=
  cd_pole.dotProduct (he.matrix_mulVec cd_pole)

lemma cd_stroke {p} (hp : Hoop p) (M a) (hd : delta (M*p.1) 0 ≠ 0)
    {e : Face → Quad} (he : ContDiffAt ℝ ω e p) :
    ContDiffAt ℝ ω (fun q => stroke M a q (e q)) p := by
  have d : ContDiffAt ℝ ω (fun q : Face => delta (M*q.1) 0) p :=
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_fst))).add
      contDiffAt_const
  have s : ContDiffAt ℝ ω (slip M) p := contDiffAt_const.mul (d.inv hd)
  have t : ContDiffAt ℝ ω (fun q => pen M a q (e q)) p :=
    ((cd_deck hp).matrix_transpose.matrix_mulVec (he.matrix_mulVec cd_pole)).add
      ((contDiffAt_const.mul s).smul (cd_wheel hp))
  exact (cd_cross cd_dv t).add (contDiffAt_fst.smul
    (((cd_pull he (cd_deck hp)).add contDiffAt_const).sub
      ((contDiffAt_const (c := a)).smul (cd_cross contDiffAt_const (cd_wheel hp)))))

lemma shape_end {f : Folio 3} {m : Mantle} (h : f.Frontispiece m)
    (o) (hz : v z = 0) : ∃ a l, Shape (f.endMetric o) z a l := by
  let a := 2*sign o*f.spin
  have hc := clear_of_zero hz
  have ht := h.tail_cd o hc
  refine ⟨a, _, _, _, (cd_tip ht).comp z hc.cd,
    (cd_stroke hc.hoop f.mass a (delta_hoop hc.hoop h.mass) ht).comp z hc.cd, rfl,
    ⟨pen f.mass a (look z) (f.tail o (look z)), ?_⟩, hc.germ.mono fun y hy => dome_form _ _ _ _
      (delta_hoop hy.hoop h.mass) (h.tail_symm ..)⟩
  dsimp only [Function.comp_apply]
  rw [stroke, show (look z).1 = 0 from hz, zero_smul, add_zero]

/-! ### A flat comparator

Move along the axial and temporal Killing fields for time v²/2.
The motion is fixed through first order on scri.
-/

def kill (a l : ℝ) (z : Z) := a • axis z + (l/2) • dt

def motion (a l : ℝ) (p : ℝ × Z) :=
  Ax.rot (a*p.1) p.2 + p.1 • ((l/2) • dt)

lemma cd_motion (a l) : ContDiff ℝ ω (motion a l) :=
  (contDiff_rot (contDiff_const.mul contDiff_fst) contDiff_snd).add
    (contDiff_fst.smul contDiff_const)

lemma axis_eq (z) : axis z = az (sp z) := rfl

lemma step (a l t z) :
    HasDerivAt (fun u => motion a l (u, z)) (rotM (a*t) *ᵥ kill a l z) t := by
  have e := (rot_deriv (a*t) z).scomp t ((hasDerivAt_id' t).const_mul a)
  refine (e.add ((hasDerivAt_id' t).smul_const ((l/2) • dt))).congr_deriv ?_
  rw [kill, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← dt_rot,
    mul_one, axis_eq, axis_eq, twirl_sp, az_twirl, one_smul]

lemma velocity (a l t z u w) :
    fderiv ℝ (motion a l) (t, z) (u, w) = rotM (a*t) *ᵥ (u • kill a l z + w) := by
  have d := ((cd_motion a l).differentiable (by decide) (t, z)).hasFDerivAt
  rw [Matrix.mulVec_add, Matrix.mulVec_smul,
    show (u, w) = (u, (0:Z)) + ((0:ℝ), w) by simp, map_add]
  congr 1
  · have h := d.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t z)
    exact DFunLike.congr_fun (h.unique (step a l t z).hasFDerivAt) u
  · have h := DFunLike.congr_fun (d.comp z (hasFDerivAt_prodMk_right t z)).fderiv.symm w
    refine h.trans ?_
    change fderiv ℝ (fun y => Ax.rot (a*t) y + t • ((l/2) • dt)) z w = _
    rw [fderiv_add_const, ← jacmat_mulVec, jacmat_rot]

def beat (z : Z) := v z * v z * 2⁻¹

def shift (a l : ℝ) := motion a l ∘ fun z => (beat z, id z)

def diff_map (a l : ℝ) (z : Z) :=
  v z • vecMulVec (kill a l z) (dv (look z)) + 1

lemma cd_beat (hz : clear z) : ContDiffAt ℝ ω beat z :=
  (hz.v_cd.mul hz.v_cd).mul contDiffAt_const

lemma cd_shift (a l) (hz : clear z) : ContDiffAt ℝ ω (shift a l) z :=
  (cd_motion ..).contDiffAt.comp z ((cd_beat hz).prodMk contDiffAt_id)

lemma speed (hz : clear z) (w) :
    fderiv ℝ beat z w = v z * (dv (look z) ⬝ᵥ w) := by
  have d := (diff hz.v_cd).hasFDerivAt
  have h := (d.mul d).mul_const 2⁻¹
  refine (DFunLike.congr_fun h.fderiv w).trans ?_
  simp [deriv_v hz]
  ring

lemma jac_vec (a l) (hz : clear z) (w) :
    jacmat (shift a l) z *ᵥ w =
      (rotM (a*beat z) * diff_map a l z) *ᵥ w := by
  have d := diff (cd_beat hz)
  rw [shift, jacmat_mulVec, fderiv_comp z
    ((cd_motion ..).differentiable (by decide) _) (d.prodMk differentiableAt_id),
    d.fderiv_prodMk differentiableAt_id, fderiv_id]
  change fderiv ℝ (motion a l) (beat z, z) (fderiv ℝ beat z w, w) = _
  rw [velocity, speed hz, ← Matrix.mulVec_mulVec, diff_map, Matrix.add_mulVec,
    Matrix.smul_mulVec, outer_vec, Matrix.one_mulVec, smul_smul]

lemma jac (a l) (hz : clear z) :
    jacmat (shift a l) z = rotM (a*beat z) * diff_map a l z :=
  Matrix.ext_of_mulVec_single fun _ => jac_vec _ _ hz _

lemma fixed (a l) (hz : v z = 0) : shift a l z = z := by
  simp [shift, motion, beat, hz]

lemma fixed_jac (a l) (hz : v z = 0) : jacmat (shift a l) z = 1 := by
  rw [jac _ _ (clear_of_zero hz)]
  simp [beat, diff_map, hz]

lemma turn_look (a l t z) :
    look (motion a l (t, z)) = ((look z).1, twirl (a*t) (look z).2) := by
  have e : sp (motion a l (t, z)) = twirl (a*t) (sp z) := by
    simp [motion, sp_add, sp_smul, sp_dt, twirl_sp]
  rw [look, v, dir, e, rad_twirl, ← twirl_smul]; rfl

lemma turn_sky (w p) : Leads (rotM w) (sky p) (sky (p.1, twirl w p.2)) :=
  ((Leads.crossed (dt_rot w) (ray_twirl w p.2)).sub
    ((Leads.square (dt_rot w)).smul _)).add ((twirl_angular w p.2).smul _)

lemma turn_model (a l z) :
    pull (model (shift a l z)) (rotM (a*beat z)) = model z := by
  change pull (sky (look (motion a l (beat z, z)))) _ = sky (look z)
  have e : (rotM (a*beat z))ᵀ * rotM (a*beat z) = 1 := Drum.rot_orth (a*beat z)
  rw [turn_look, turn_sky, pull, ← mul_assoc, ← mul_assoc, e,
    one_mul, mul_assoc, e, mul_one]

def echo (a l : ℝ) := pullback (shift a l) model

lemma sky_dt (p) : sky p *ᵥ dt = dv p - p.1^2 • dt := by
  rw [sky, cross, sqr]
  simp [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, outer_vec,
    angular_vec, dv, dt_time, dot_ray, sp_dt]

lemma sky_az (p) : sky p *ᵥ az p.2 = ((R p)^2)⁻¹ • az p.2 := by
  rw [sky, cross, sqr]
  simp [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, outer_vec,
    angular_az, az_time, dv, show ray p.2 ⬝ᵥ az p.2 = 0 by rw [dotProduct_comm, az_ray]]

lemma axis_scale (z) : axis z = R (look z) • az (look z).2 := by
  have h (s : ℝ) (x : X) : az (s • x) = s • az x := by
    apply ext4
    · simp [az_time]
    · exact (mul_neg s (x 1)).symm
    · rfl
    · exact (mul_zero s).symm
  rw [axis_eq, ← h, R_look, srad, look, rad_smul_dir]

lemma sky_kill (a l) (hz : clear z) : sky (look z) *ᵥ kill a l z =
    a • wheel (look z) + (l/2) • (dv (look z) - (look z).1^2 • dt) := by
  have h : R (look z) * ((R (look z))^2)⁻¹ = (R (look z))⁻¹ := by
    have := R_ne hz.hoop
    field_simp
  rw [kill, axis_scale, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_smul, sky_dt, sky_az, wheel,
    smul_smul (R (look z)), h]

def cost (a l : ℝ) (z) := bil (sky (look z)) (kill a l z) (kill a l z)

def price (a l : ℝ) (z) :=
  cost a l z • normal (look z) - ((look z).1 * (l/2)) • cross (dv (look z)) dt

lemma echo_eq (a l) (hz : clear z) :
    echo a l z = form (look z) a l (price a l z) := by
  rw [echo, pullback, jac _ _ hz, pull_mul, turn_model]
  change pull (sky (look z)) ((look z).1 • _ + 1) = _
  have h := rank (symm_sky (look z)) 1 (kill a l z) (dv (look z)) (look z).1 1
  rw [one_smul, Matrix.transpose_one, Matrix.one_mulVec, pull_one] at h
  rw [h, sky_kill _ _ hz, form, chord, price, cross_add, cross_smul,
    cross_smul, ← cross_sub, cross_self, cross_smul]
  unfold cost spin normal
  ext
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma cd_price (a l) (hz : clear z) : ContDiffAt ℝ ω (price a l) z := by
  have k : ContDiffAt ℝ ω (kill a l) z :=
    ((contDiffAt_const (c := a)).smul contDiff_axis.contDiffAt).add contDiffAt_const
  have p : ContDiffAt ℝ ω (cost a l) z :=
    k.dotProduct ((cd_model hz).matrix_mulVec k)
  exact (p.smul (cd_normal hz)).sub ((hz.cd.fst.mul contDiffAt_const).smul
    (cd_cross (cd_dv.comp _ hz.cd) contDiffAt_const))

lemma shape_echo (a l) (hz : v z = 0) : Shape (echo a l) z a l := by
  have h := clear_of_zero hz
  refine ⟨_, price a l, contDiffAt_const, cd_price _ _ h, rfl,
    ⟨(cost a l z/2) • dv (look z), ?_⟩, h.germ.mono fun _ => echo_eq a l⟩
  rw [price, show (look z).1 = 0 from hz, zero_mul, zero_smul, sub_zero,
    cross_smul, cross_self, smul_smul, div_mul_cancel₀ _ two_ne_zero]
  rfl

variable [EndAPI] [CurvatureAPI] [ConformalAPI]

lemma Shape.flat (s : Shape g z a l) (hz : v z = 0) (hg : IsMetricAt ω g z) :
    weyl g z = 0 := by
  have m : IsMetricAt ω model (shift a l z) := by
    rw [fixed a l hz]
    exact metric_model hz
  have d := cd_shift a l (clear_of_zero hz)
  have n : (jacmat (shift a l) z).det ≠ 0 := by simp [fixed_jac a l hz]
  rw [s.same hz (shape_echo _ _ hz) hg (m.pullback (d.of_le le_top) n),
    echo, (m.of_le le_top).weyl_pullback (d.of_le le_top) n,
    fixed a l hz, fixed_jac a l hz, pull4_one, model_flat hz]

end Zenith

variable [EndAPI] [CurvatureAPI] [ConformalAPI]

lemma Folio.High.lit {f : Folio 3} {m : Mantle} (h : f.High m) : f.Lit m where
  toHigh := h
  zero o _ hz := by
    obtain ⟨_, _, s⟩ := Zenith.shape_end h.toFrontispiece o hz
    exact s.flat hz (h.metric o (clear_of_zero hz))
  norm o _ hz := by
    obtain ⟨_, _, s⟩ := Zenith.shape_end h.toFrontispiece o hz
    exact s.normalized hz

lemma Year.good {c : Warp} {f : Hy (Run → Folio 3)} {m : Hy (Run → Mantle)}
    (h : Year c m f) (i) : Ev ((f i).lantern.Good) :=
  (h.high i).mono fun h => h.lit.good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl
