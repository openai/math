module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Rig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import Mathlib.Analysis.Real.Pi.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Faro
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt

/-!
# Rendering the compact chart

Lift with *exact* real matching through the photon band.
After building the chart (including the model) we check the
real properties of the outer solution in this chart: this gives
the `Shed` and `Shed.Exit` of ADS exterior matching. Lastly,
we have the claimed polar transition in the band (`Tack`).

On the real matching: off the axis we work in a stationary,
axisymmetric form of the coordinate change. We interpolate smoothly
near the axis to a generic stationary lift. No equation for that
coordinate change is needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow KArith
open scoped FastInstances
section
namespace ZoomCalc.DrawsAt

open Ultra Set AxK
open scoped ContDiff Topology

variable [Zoom]

private theorem smooth_jet (y : Hy ℝ) :
    AllJetAt wide 1 Real.smoothTransition y := by
  rcases ev_or.mp (show Ev (y < 0 ∨ 0 ≤ y) from .of_forall (lt_or_ge y 0)) with h|h
  · exact AllJetAt.zero.congr (h.mono (fun e => (gt_mem_nhds e).mono (fun _ l =>
      Real.smoothTransition.zero_of_nonpos l.le)))
  rcases ev_or.mp (show Ev (1 < y ∨ y ≤ 1) from .of_forall (lt_or_ge 1 y)) with k|k
  · exact (AllJetAt.const (.const _)).congr (k.mono (fun e => (lt_mem_nhds e).mono (fun _ l =>
      Real.smoothTransition.one_of_one_le l.le)))
  exact AllJetAt.of_compact isCompact_Icc (fun _ _ => Real.smoothTransition.contDiff.contDiffAt)
    (h.and k)

variable {A R : Type} [Prices A] [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R]
  {p : A}
  {f g h k : A → K} {u v w t : Hy (R → ℝ)}

section
variable [Sub A]

theorem ramp (s : DrawsAt f u p) :
    DrawsAt (fun x => K.smoothTransition (f x)) (fun x => Real.smoothTransition (u x)) p :=
  drawsAt_iff.mpr ((drawsAt_iff.mp s).mono (fun _ a _ b =>
    ⟨(a b).1.smoothTransition, (a b).2.comp_left (smooth_jet _)⟩))

theorem cast3 (a : DrawsAt f u p) (b : DrawsAt g v p) (c : DrawsAt h w p) :
    DrawsAt (fun x => vec3 (f x) (g x) (h x)) (fun x => vec3 (u x) (v x) (w x)) p := by
  refine pi (fun i => ?_)
  fin_cases i
  · exact a
  · exact b
  · exact c

theorem cast4 (a : DrawsAt f u p) (b : DrawsAt g v p) (c : DrawsAt h w p)
    (d : DrawsAt k t p) :
    DrawsAt (fun x => vec4 (f x) (g x) (h x) (k x)) (fun x => vec4 (u x) (v x) (w x) (t x)) p := by
  refine pi (fun i => ?_)
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

theorem castTx {n : ℕ} {F : A → KV n} {G : Hy (R → V n)}
    (a : DrawsAt f u p) (b : DrawsAt F G p) :
    DrawsAt (fun x => ktx (f x) (F x)) (fun x => tx (u x) (G x)) p := by
  refine pi (fun i => ?_)
  cases i using Fin.cases with
  | zero => exact a
  | succ j => exact b.apply j

theorem castSp {n : ℕ} {F : A → KV (n+1)} {G : Hy (R → V (n+1))}
    (a : DrawsAt F G p) :
    DrawsAt (fun x => ksp (F x)) (fun x => sp (G x)) p :=
  pi fun i => a.apply i.succ

theorem castUnit (a : DrawsAt f u p) (b : DrawsAt g v p) :
    DrawsAt (fun x => unit (f x) (g x)) (fun x => Ax.unit (u x) (v x)) p :=
  cast3 (b.cos.mul a.cos) (b.cos.mul a.sin) b.sin

theorem castDot {ι : Type} [Fintype ι]
    {F F' : A → ι → K} {G G' : Hy (R → ι → ℝ)}
    (a : DrawsAt F G p) (b : DrawsAt F' G' p) :
    DrawsAt (fun x => F x ⬝ᵥ F' x) (fun x => G x ⬝ᵥ G' x) p :=
  sum fun i _ => (a.apply i).mul (b.apply i)

end

variable {F : A → KV 4} {G : Hy (R → V 4)}

section
variable [Sub A]

theorem castShift (a : DrawsAt f u p) (b : DrawsAt F G p) :
    DrawsAt (fun x => shiftT (f x) (F x)) (fun x => Ax.shiftT (u x) (G x)) p :=
  ((b.apply 0).add a).castTx b.castSp

theorem castRot (a : DrawsAt f u p) (b : DrawsAt F G p) :
    DrawsAt (fun x => rot (f x) (F x)) (fun x => Ax.rot (u x) (G x)) p :=
  cast4 (b.apply 0)
    ((a.cos.mul (b.apply 1)).sub (a.sin.mul (b.apply 2)))
    ((a.sin.mul (b.apply 1)).add (a.cos.mul (b.apply 2)))
    (b.apply 3)

theorem castPolar (a : DrawsAt F G p) :
    DrawsAt (fun x => polar (F x)) (fun x => Ax.polar (G x)) p :=
  (a.apply 0).castTx ((a.apply 2).smul ((a.apply 1).castUnit (a.apply 3)))
end

variable [AddCommGroup A] [Module K A] [Arcs A] [Cart A] [RepsCart A R]

theorem castRadius (a : DrawsAt F G p) (h : 0 < srad (F p)) :
    DrawsAt (fun x => srad (F x)) (fun x => Ax.srad (G x)) p :=
  (a.castSp.castDot a.castSp).sqrt (K.sqrt_pos.mp h)

theorem castDir (a : DrawsAt F G p) (h : 0 < srad (F p)) :
    DrawsAt (fun x => sdir (F x)) (fun x => (Ax.srad (G x))⁻¹ • sp (G x)) p :=
  ((a.castRadius h).inv h.ne').smul a.castSp

theorem castDr (a : DrawsAt F G p) (h : 0 < srad (F p)) :
    DrawsAt (fun x => dr (F x)) (fun x => Ax.dr (G x)) p :=
  castTx zero (a.castDir h)

end ZoomCalc.DrawsAt
end

section
namespace Ext.Harbor.Paint

/-! ## Chart -/

open Ultra ZoomCalc Set Filter
open scoped ContDiff Topology Gear

variable [Request] [Design] [Block] [Morn] [Iris]
open Shoal

/-- Preliminary renders. -/
structure Panel where
  silk : Hy (V 4 → ℝ × ℝ)
  pre : Hy (V 4 → V 4)
  silk_cd [UIdx] : ContDiff ℝ ∞ silk
  pre_cd [UIdx] : ContDiff ℝ ∞ pre
  silk_draw : ∀ x ∈ wide 4.4, DrawsAt Warp.band silk x
  pre_draw : ∀ x, DrawsAt (fun y => ebb y - y) pre x

theorem panel_exists [Gear] [Morn.Ready] [Iris.Glow] : Nonempty Panel := by
  obtain ⟨r, m, t, g⟩ := Warp.band_reg.liftsOn.exists_smooth
    (fun x hx => ⟨wide_cove.thick hx, Warp.band_reg.hol x hx⟩)
  obtain ⟨s, n, u, h⟩ := (ebb_reg.liftsOn.sub LiftsOn.id).exists_smooth
    (fun x _ => ⟨subset_univ _, (ebb_reg.hol x trivial).sub Hol.id⟩)
  exact ⟨{
    silk := r, pre := s
    silk_cd := g.1
    pre_cd := h.1
    silk_draw := fun _ hx => m.drawsAt t (wide_cove.near hx)
    pre_draw := fun _ => n.drawsAt u ⟨0, subset_univ _⟩
  }⟩

/-! Real chart. -/

variable (P : Panel)

section Real
open Ax

def slab (x : V 4) := tx 0 (sp x)
def axisCut (x : V 4) := Real.smoothTransition (1000 * cylrad x - 1)
def pin (x : V 4) := vec4 (0 : ℝ) (cylrad x) 0 (x 3)
def rim (x : V 4) := Real.smoothTransition ((4.30 - srad x)*20)
def edge (x : V 4) := Real.smoothTransition ((3.85 - srad x)*10)
def front (x : V 4) := Real.smoothTransition ((3.5 - srad x)*10)

def mark (q : ℝ × ℝ) := vec4 (0:ℝ) 0 q.1 q.2

variable [UIdx]

def reed (q : ℝ × ℝ) := P.silk (polar (mark q))

/-- Pin longitude off axis. -/
def flag (x : V 4) : ℝ × ℝ :=
  (1 - axisCut x) • P.silk (slab x) + axisCut x • P.silk (pin x)

def ribbon (x : V 4) := rim x • flag P x

def glide (x : V 4) := rot (ribbon P x).2 (shiftT (ribbon P x).1 x)

def riseR (x : V 4) := Morn.heightR ((srad x)⁻¹ • sp x)

/-- Through the band, use the exact rounding. -/
def retreat (x : V 4) :=
  x - front x • (riseR x • dr x) +
    (1 - front x) • (edge x • P.pre (slab x))

def slip (x : V 4) := retreat P (glide P x)

end Real

section Real
open SmoothBranching.Extensions
open Ax

section
omit [Request] [Design] [Block] [Morn] [Iris]

theorem slab_cd : ContDiff ℝ ∞ slab := contDiff_const.tx contDiff_sp

variable {x : V 4}

theorem axisCut_low (h : cylrad x < 0.001) : axisCut x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by karith [h])

def dir (x : V 4) := (srad x)⁻¹ • sp x

theorem dir_unit (h : 0 < srad x) : dir x ⬝ᵥ dir x = 1 := by
  have e : srad x * srad x = sp x ⬝ᵥ sp x :=
    Real.mul_self_sqrt ((Real.sqrt_pos.mp h).le)
  rw [dir, smul_dotProduct, dotProduct_smul, ← e, smul_eq_mul, smul_eq_mul,
    inv_mul_cancel_left₀ h.ne', inv_mul_cancel₀ h.ne']

private theorem radial_cd (a b : ℝ) (h : 0 < srad x) :
    ContDiffAt ℝ ∞ (fun y => Real.smoothTransition ((a - srad y)*b)) x :=
  Real.smoothTransition.contDiff.contDiffAt.comp x
    ((contDiffAt_const.sub (contDiffAt_srad h)).mul contDiffAt_const)
end

variable [UIdx] {x : V 4}

theorem reed_cd : ContDiff ℝ ∞ (reed P) :=
  P.silk_cd.comp (contDiff_polar.comp (contDiff_vec4 contDiff_const contDiff_const
    contDiff_fst contDiff_snd))

theorem flag_low (h : cylrad x < 0.001) : flag P x = P.silk (slab x) := by
  rw [flag, axisCut_low h, zero_smul, sub_zero, one_smul, add_zero]

theorem flag_cd : ContDiffAt ℝ ∞ (flag P) x := by
  have a := (P.silk_cd.comp slab_cd).contDiffAt (x := x)
  by_cases h : cylrad x < 0.001
  · exact a.congr_of_eventuallyEq
      ((continuous_cylrad.continuousAt.eventually (gt_mem_nhds h)).mono (fun _ => flag_low P))
  have r := contDiffAt_cylrad (k := ∞) (p := x) (by karith [le_of_not_gt h])
  have c : ContDiffAt ℝ ∞ axisCut x :=
    Real.smoothTransition.contDiff.contDiffAt.comp x
      ((contDiffAt_const.mul r).sub contDiffAt_const)
  have p : ContDiffAt ℝ ∞ pin x := contDiffAt_vec4 contDiffAt_const r contDiffAt_const
    (contDiff_apply ℝ ℝ _).contDiffAt
  exact ((contDiffAt_const.sub c).smul a).add
    (c.smul (P.silk_cd.contDiffAt.comp x p))

theorem ribbon_cd (h : 0 < srad x) : ContDiffAt ℝ ∞ (ribbon P) x :=
  (radial_cd _ _ h).smul (flag_cd P)

theorem glide_cd (h : 0 < srad x) : ContDiffAt ℝ ∞ (glide P) x := by
  have c := ribbon_cd P h
  have d : ContDiffAt ℝ ∞ (fun y => shiftT (ribbon P y).1 y) x :=
    ((contDiff_apply ℝ ℝ _).contDiffAt.add c.fst).tx contDiff_sp.contDiffAt
  have t := (contDiff_rot contDiff_fst contDiff_snd).contDiffAt.comp x (c.snd.prodMk d)
  exact t

theorem glide_radius (x : V 4) : srad (glide P x) = srad x := by
  rw [glide, srad_rot, shiftT, srad, sp_tx]

/-- Raw regularity and symmetry of screen shape. -/
structure Finish : Prop where
  cd : ∀ n, n ⬝ᵥ n = 1 → ContDiffAt ℝ ∞ Morn.heightR n
  axial : ∀ n, n ⬝ᵥ n = 1 → ∀ z, Morn.heightR (sp (rot z (tx 0 n))) = Morn.heightR n

omit [UIdx] [Iris] in
theorem finish [Morn.Ready] : Ev Finish :=
  Morn.Ready.height_ok.real.mono fun h =>
    ⟨fun n hn => (h n (by rw [hn, sub_self, abs_zero]; karith)).1,
     fun n hn => (h n (by rw [hn, sub_self, abs_zero]; karith)).2.1⟩

theorem retreat_cd (f : Finish) (h : 0 < srad x) : ContDiffAt ℝ ∞ (retreat P) x := by
  have a : ContDiffAt ℝ ∞ riseR x :=
    (f.cd _ (dir_unit h)).comp x
      (((contDiffAt_srad h).inv h.ne').smul contDiff_sp.contDiffAt)
  have b : ContDiffAt ℝ ∞ front x := radial_cd _ _ h
  exact (contDiffAt_id.sub (b.smul (a.smul (contDiffAt_dr h)))).add
    ((contDiffAt_const.sub b).smul
      ((radial_cd _ _ h).smul (P.pre_cd.comp slab_cd).contDiffAt))

theorem slip_cd (f : Finish) (h : 0 < srad x) : ContDiffAt ℝ ∞ (slip P) x := by
  have t := (retreat_cd P f (by rwa [glide_radius])).comp x (glide_cd P h)
  exact t

theorem ribbon_time (t : ℝ) (x : V 4) : ribbon P (shiftT t x) = ribbon P x := by
  simp only [ribbon, rim, flag, slab, axisCut, pin, srad_shiftT, cylrad_shiftT]
  simp only [shiftT, sp_tx]
  rfl

theorem glide_time (t : ℝ) (x : V 4) :
    glide P (shiftT t x) = shiftT t (glide P x) := by
  rw [glide, ribbon_time, ← shiftT_add, add_comm, shiftT_add, rot_shiftT]
  rfl

theorem retreat_time (t : ℝ) (x : V 4) :
    retreat P (shiftT t x) = shiftT t (retreat P x) := by
  have e : sp (shiftT t x) = sp x := sp_tx ..
  simp only [retreat, riseR, dr, front, edge, slab, e, srad_shiftT]
  rw [shiftT_eq_add_smul, shiftT_eq_add_smul, add_sub_right_comm, add_right_comm]

theorem slip_time (t : ℝ) (x : V 4) :
    slip P (shiftT t x) = shiftT t (slip P x) := by
  rw [slip, glide_time, retreat_time]
  rfl

theorem slip_exit (h : 4.3 ≤ srad x) : slip P x = x := by
  have a : rim x = 0 := Real.smoothTransition.zero_of_nonpos (by karith [h])
  have b : front x = 0 := Real.smoothTransition.zero_of_nonpos (by karith [h])
  have c : edge x = 0 := Real.smoothTransition.zero_of_nonpos (by karith [h])
  simp only [slip, glide, ribbon, a, zero_smul, Prod.fst_zero, Prod.snd_zero, shiftT_zero, rot_zero,
    retreat, b, c, smul_zero, add_zero, sub_zero]

def window : Set (V 4) := {x | |x 3| < 1.555 ∧ x 2 ∈ Ioo 2.9 3.3}

section
omit [Request] [Design] [Block] [UIdx] [Morn] [Iris]

private theorem dom (hx : x ∈ window) : x ∈ polarDom :=
  ⟨by karith [hx.2.1], by karith [hx.1, Real.pi_gt_d2]⟩

private theorem pinned (hx : x ∈ window) :
    pin (polar x) = polar (mark (x 2, x 3)) := by
  rw [pin, cylrad_polar (dom hx)]
  simp only [polar_eq, mark, vec4_0, vec4_1, vec4_2, vec4_3,
    Real.cos_zero, Real.sin_zero, mul_zero, mul_one]

theorem unit_norm (z y : ℝ) : unit z y ⬝ᵥ unit z y = 1 :=
  calc
    _ = (rad (unit z y))^2 := by
      rw [rad]
      exact (Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))).symm
    _ = _ := by rw [rad_unit, one_pow]

private theorem unit_spin (z y : ℝ) :
    unit z y = sp (rot z (tx 0 (unit 0 y))) := by
  have h := polar_shiftZ z (vec4 0 0 1 y)
  simp only [polar, Ax.shiftZ, vec4_0, vec4_1, vec4_2, vec4_3, zero_add, one_smul] at h
  rw [← h, sp_tx]

private theorem dir_polar (hx : x ∈ window) :
    dir (polar x) = unit (x 1) (x 3) := by
  rw [dir, srad_polar (dom hx), polar, sp_tx, inv_smul_smul₀ (dom hx).1.ne']

end

def boost (y : ℝ) := Morn.heightR (unit 0 y)

omit [Iris] in
theorem boost_cd (f : Finish) : ContDiff ℝ ∞ boost :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    (f.cd _ (unit_norm 0 _)).comp _ (contDiff_unit contDiff_const contDiff_id).contDiffAt

theorem ribbon_polar (hx : x ∈ window) :
    ribbon P (polar x) = reed P (x 2, x 3) := by
  have a : rim (polar x) = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [srad_polar (dom hx)]; karith [hx.2.2])
  have c : 0.004 ≤ Real.cos (x 3) := cos_bound_raw (by karith [hx.1])
  have b : axisCut (polar x) = 1 :=
    Real.smoothTransition.one_of_one_le (by
      rw [cylrad_polar (dom hx)]
      karith [mul_le_mul hx.2.1.le c (by karith) (dom hx).1.le])
  rw [ribbon, flag, a, b, pinned hx, sub_self, zero_smul, zero_add, one_smul, one_smul]
  rfl

theorem retreat_polar (f : Finish) (hx : x ∈ window) :
    retreat P (polar x) = polar (vec4 (x 0) (x 1) (x 2 - boost (x 3)) (x 3)) := by
  have a : front (polar x) = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [srad_polar (dom hx)]; karith [hx.2.2])
  have d := dir_polar hx
  unfold dir at d
  have b : riseR (polar x) = boost (x 3) := by
    rw [riseR, d, unit_spin]
    exact f.axial _ (unit_norm ..) _
  rw [retreat, a, b, dr, d, one_smul, sub_self, zero_smul, add_zero]
  simp only [polar, vec4_0, vec4_1, vec4_2, vec4_3]
  rw [← tx_smul, mul_zero, ← tx_sub, sub_zero, sub_smul]

def cross (x : V 4) : V 4 :=
  let r := reed P (x 2, x 3)
  vec4 (x 0 + r.1) (x 1 + r.2) (x 2 - boost (x 3)) (x 3)

theorem slip_polar (f : Finish) (hx : x ∈ window) :
    slip P (polar x) = polar (cross P x) := by
  rw [slip, glide, ribbon_polar P hx, ← polar_shiftT, ← polar_shiftZ,
    retreat_polar P f (by exact hx)]
  rfl

end Real

open AxK

def slice (x : KV 4) := ktx 0 (ksp x)
def stripe (x : KV 4) := K.smoothTransition (1000 * cylrad x - 1)
def peg (x : KV 4) := vec4 (0:K) (cylrad x) 0 (x 3)

variable {x : KV 4}

section
omit [Morn] [Iris]

theorem slice_eq (x : KV 4) : slice x = shiftT (-x 0) x := by
  rw [shiftT, add_neg_cancel]
  rfl

theorem slice_draw : DrawsAt slice slab x :=
  DrawsAt.zero.castTx DrawsAt.id.castSp

private theorem cyl_draw (h : 0 < cylrad x) : DrawsAt cylrad Ax.cylrad x := by
  have a := (DrawsAt.id (a := x))
  have t := ((a.apply 1).pow 2).add ((a.apply 2).pow 2)
  have k := t.sqrt (K.sqrt_pos.mp h)
  exact k

theorem stripe_draw (h : 0 < cylrad x) : DrawsAt stripe axisCut x :=
  (((DrawsAt.const (.ofNat 1000)).mul (cyl_draw h)).sub DrawsAt.one).ramp

theorem peg_draw (h : 0 < cylrad x) : DrawsAt peg pin x :=
  DrawsAt.cast4 DrawsAt.zero (cyl_draw h) DrawsAt.zero (DrawsAt.id.apply 3)

private theorem peg_turn [Gear] (h : 0 < cylrad x) : ∃ z, peg x = rot z (slice x) := by
  obtain ⟨q, hq, rfl⟩ := exists_polar h
  refine ⟨-q 1, ?_⟩
  rw [slice_eq, polar_zero, ← polar_shiftT, ← polar_shiftZ, peg, cylrad_polar hq]
  rw [show AxK.shiftZ (-q 1) (shiftT (-q 0) q) = vec4 0 0 (q 2) (q 3)
    from ext4 (add_neg_cancel _) (add_neg_cancel _) rfl rfl]
  simp only [polar_eq, vec4_0, vec4_1, vec4_2, vec4_3, K.cos_zero, K.sin_zero, mul_zero, mul_one]

variable [Gear]

theorem peg_mem (hx : x ∈ wide 4.4) (h : 0 < cylrad x) : peg x ∈ wide 4.4 := by
  obtain ⟨_, e⟩ := peg_turn h
  rw [e, slice_eq]
  exact wide_cove.axial _ (wide_cove.time _ hx)

private theorem cyl_near (h : 0 < cylrad x) :
    ∀ᶠ y in nhdsZ x, 0 < cylrad y := by
  obtain ⟨p, l⟩ := exists_low h.ne'
  refine mem_nhdsZ.mpr ⟨p, fun y hy => ?_⟩
  obtain ⟨_, d, e⟩ := mem_disc.mp hy
  have t := l.add ⟨_, d, price_cylrad_sub e⟩
  rw [add_sub_cancel] at t
  exact (cylrad_nonneg _).lt_of_ne t.ne_zero.symm
end

variable [Gear] [Morn.Ready] [Iris.Glow]

private theorem via_slice (hx : x ∈ wide 4.4) :
    DrawsAt Warp.band (fun x => P.silk (slab x)) x := by
  have t := (P.silk_draw (slice x) (by rw [slice_eq]; exact wide_cove.time _ hx)).comp slice_draw
  refine t.congr ((wide_cove.eventually hx).mono (fun y hy => ?_))
  change Warp.band y = Warp.band (slice y)
  rw [slice_eq, Warp.band_sym.time _ hy]

private theorem via_pin (hx : x ∈ wide 4.4) (h : 0 < cylrad x) :
    DrawsAt Warp.band (fun x => P.silk (pin x)) x := by
  have t := (P.silk_draw (peg x) (peg_mem hx h)).comp (peg_draw h)
  apply t.congr
  filter_upwards [wide_cove.eventually hx, cyl_near h] with y hy hc
  obtain ⟨_, e⟩ := peg_turn hc
  rw [e, slice_eq, Warp.band_sym.axial _ (wide_cove.time _ hy), Warp.band_sym.time _ hy]

theorem flag_draw (hx : x ∈ wide 4.4) : DrawsAt Warp.band (flag P) x := by
  have a := via_slice P hx
  rcases lt_or_ge 0 (cylrad x) with h|h
  · have s := stripe_draw h
    have t := ((DrawsAt.one.sub s).smul a).add (s.smul (via_pin P hx h))
    exact t.congr (.of_forall (fun _ => by beta_reduce; rw [← add_smul, sub_add_cancel, one_smul]))
  · have l : cylrad x < 0.001 := by karith [h]
    exact a.congr_raw (fun _ hy =>
      ((model_cylrad trivial hy).ev_lt (readsScientific ..) l).mono (flag_low P))

theorem ribbon_draw (hx : x ∈ wide 4.4) : DrawsAt Warp.ribbon (ribbon P) x :=
  let r := DrawsAt.id.castRadius (positive (wide_low hx))
  (((DrawsAt.const (readsScientific ..)).sub r).mul
    (DrawsAt.const (.ofNat 20))).ramp.smul (flag_draw P hx)

theorem glide_draw (hx : x ∈ wide 4.4) :
    DrawsAt (slide Warp.ribbon) (glide P) x :=
  let r := ribbon_draw P hx
  r.snd.castRot (r.fst.castShift DrawsAt.id)

omit [Gear] [Morn.Ready] [Iris.Glow] in
theorem reed_draw {q} (h : polar (Warp.mark q) ∈ wide 4.4) :
    DrawsAt Warp.reed (reed P) q := by
  have a : DrawsAt Warp.mark mark q :=
    DrawsAt.cast4 DrawsAt.zero DrawsAt.zero DrawsAt.id.fst DrawsAt.id.snd
  have t := (P.silk_draw _ h).comp (f := fun q => polar (Warp.mark q)) a.castPolar
  exact t

omit [Iris] [Iris.Glow] in
theorem rise_draw (hx : x ∈ wide 4.4) : DrawsAt rise riseR x := by
  have d := drawsAt_iff.mp (DrawsAt.id.castDir (positive (wide_low hx)))
  have m := Morn.Ready.height_ok
  apply drawsAt_iff.mpr
  filter_upwards [d, wide_cove.eventually hx] with y h hy _ hr
  have n := frame (positive (wide_low hy))
  exact ⟨m.models n (h hr).1, (h hr).2.comp_left (m.tame.jet n (h hr).1)⟩

def hem (x : KV 4) := K.smoothTransition ((3.85 - srad x)*10)
def face (x : KV 4) := K.smoothTransition ((3.5 - srad x)*10)

omit [Iris.Glow] in
private theorem on_slab :
    DrawsAt (fun x => ebb x - x) (fun x => P.pre (slab x)) x := by
  have t := (P.pre_draw (slice x)).comp slice_draw
  refine t.congr (.of_forall (fun y => ?_))
  beta_reduce
  rw [slice_eq, ebb, facts.fromRaw.shift, shiftT_eq_add_smul, shiftT_eq_add_smul,
    add_sub_add_right_eq_sub]

omit [Iris] [Iris.Glow] in
private theorem hem_ok (x : KV 4) : hem x • (ebb x - x) = ebb x - x := by
  rcases le_total (srad x) 3.7 with h|h
  · rw [hem, K.smoothTransition.one_of_one_le (by karith [h]), one_smul]
  · rw [ebb, facts.fromRaw.off (fun g => not_lt_of_ge h g.2), sub_self, smul_zero]

omit [Iris.Glow] in
theorem retreat_draw (hx : x ∈ wide 4.4) : DrawsAt ebb (retreat P) x := by
  have r := positive (wide_low hx)
  have rad := DrawsAt.id.castRadius r
  have e : DrawsAt hem edge x :=
    (((DrawsAt.const (readsScientific ..)).sub rad).mul (DrawsAt.const (.ofNat 10))).ramp
  have f : DrawsAt face front x :=
    (((DrawsAt.const (readsScientific ..)).sub rad).mul (DrawsAt.const (.ofNat 10))).ramp
  have t := (DrawsAt.id.sub (f.smul ((rise_draw hx).smul (DrawsAt.id.castDr r)))).add
    ((DrawsAt.one.sub f).smul (e.smul (on_slab P)))
  refine t.congr ((wide_cove.eventually hx).mono (fun y hy => ?_))
  change ebb y = y - face y • (rise y • dr y) +
    (1 - face y) • (hem y • (ebb y - y))
  rw [hem_ok]
  rcases le_total (srad y) 3.5 with h|h
  · rw [ebb, facts.core_inv ⟨by karith [wide_lower hy], by karith [h]⟩,
      sub_sub_cancel_left, smul_neg, rise]
    rw [sub_smul, one_smul]
    abel
  · rw [face, K.smoothTransition.zero_of_nonpos (by karith [h]), zero_smul,
      sub_zero, sub_zero, one_smul, add_sub_cancel]

theorem slip_draw (hx : x ∈ wide 4.4) :
    DrawsAt Warp.slip (slip P) x := by
  have t := (retreat_draw P (wide_cove.slide_mem Warp.ribbon hx)).comp (glide_draw P hx)
  exact t

end Ext.Harbor.Paint
end

section
namespace Ext.Harbor.Paint
open scoped VacuumCollapse.Extensions.Matrix

/-! ## Shed -/

open Ultra ZoomCalc G Ax Coord
open Screen (Beacon)
open Wave (Seat)
open Set Filter
open scoped Gear ContDiff Topology Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix
variable [Request] [Design] [Block]

section
variable [Morn] [Iris] [Gear] [Morn.Ready] [Iris.Glow]

def board : Panel := Classical.choice panel_exists

@[instance_reducible] def tack : Tack := ⟨reed board⟩

variable [Bell] [Outer]

def gate [UIdx] := slip board ∘ watch.unscrew

@[instance_reducible] def shed : Shed where
  g := pullback gate Outer.core
  clock := watch

end

attribute [local instance] tack shed

structure Respond (a : ℝ) (g : V 4 → Mat 4 4) (x : V 4) : Prop where
  metric : IsMetricAt ∞ g x
  lorentz : Lorentz (g x)
  eqn : ricci g x = (-3 * a^2) • g x

section
omit [Request] [Design] [Block]

variable {a : ℝ} {g : V 4 → Mat 4 4} {f : V 4 → V 4} {x : V 4}

theorem Respond.chart [CurvatureAPI] (h : Respond a g (f x))
    (c : ContDiffAt ℝ ∞ f x) (j : (jacmat f x).det ≠ 0) :
    Respond a (pullback f g) x :=
  ⟨h.metric.pullback (c.of_le (by simp)) j, h.lorentz.pull j, by
    rw [(h.metric.of_le (by decide)).ricci_pullback (c.of_le (by decide)) j, pullback, h.eqn,
      pullback, pull, Matrix.mul_smul, Matrix.smul_mul]
    rfl⟩

open Canvas in
theorem respond_phys [Canvas.API] (h : Solution a ∞ g x) (l : a * srad x < Real.pi / 2) :
    Respond a (phys a g) x := by
  obtain ⟨c, k⟩ := Canvas.API.phys_regular h.toBasic l
  exact ⟨⟨c, h.near_sliced.mono (fun _ s => s.isSymm.smul _), k.det_ne⟩, k.toLorentz, h.ricci l⟩

end

section
variable [Outer] [UIdx]

theorem raw_core : Outer.core = Tack.core := by
  funext x
  simp only [Outer.core, Tack.core, Canvas.phys, Canvas.factor, sp_smul, rad_smul,
    abs_of_pos m_pos, one_mul]

theorem core_period (h : ∀ x, Outer.g (x + tx Outer.period 0) = Outer.g x) (x : V 4) :
    Outer.core (shiftT (Outer.period / m) x) = Outer.core x := by
  have e : m • shiftT (Outer.period / m) x = m • x + tx Outer.period 0 := by
    rw [shiftT, ← tx_smul, mul_add, mul_div_cancel₀ _ m_pos.ne']
    conv_rhs => rw [← tx_sp x, ← tx_smul, ← tx_add, add_zero]
  rw [raw_core, Tack.core, srad_shiftT, e, h]
  rfl
end

open Canvas in
theorem respond_core [Keel] [Outer] [Aurora] [Seat] [Beacon] [OuterBeforeAPI] [Canvas.API] :
    Ev (∀ x, srad x ∈ Icc Outer.sill 5 → Respond m Outer.core x) := by
  have small : Ev (m < 0.01) := (T.mon_reads (s 800)).ev_lt (readsScientific ..) (by kgrow [])
  filter_upwards [OuterBeforeAPI.solution, small] with i h s x hx
  have l : m * srad x < Real.pi/2 :=
    (mul_le_mul_of_nonneg_left hx.2 m_pos.le).trans_lt (by karith [s, Real.pi_gt_three])
  have e : rad (sp (m • x)) = m * srad x := by rw [sp_smul, rad_smul, abs_of_pos m_pos]
  have c := API.solution_dilate m_pos (h _ (e.symm ▸ mul_le_mul_of_nonneg_left hx.1 m_pos.le)
    (e.symm ▸ l.le))
  have r := respond_phys c (by rwa [one_mul])
  rw [phys_dilate _ m_pos, one_mul] at r
  exact r

section
omit [Request] [Design] [Block]

private theorem periodic_rot (z : ℝ) (k : ℤ) :
    rot (z - k * (2*Real.pi)) = rot z := by
  funext x
  rw [rot, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  rfl

private theorem unscrew_time {f : HarborClock} {t : ℝ}
    (p : ∃ k : ℤ, f.b * t = k * (2*Real.pi)) (x : V 4) :
    f.unscrew (shiftT t x) = shiftT (t/f.a) (f.unscrew x) := by
  obtain ⟨_, e⟩ := p
  have w : shiftT t x 0 = x 0 + t := rfl
  rw [HarborClock.unscrew, w, add_div, mul_add, e, neg_add, ← sub_eq_add_neg, periodic_rot, rot_shiftT]
  simp only [shiftT, HarborClock.unscrew, sp_tx, tx_zero]

private theorem diff {f : V 4 → V 4} {x : V 4} (h : ContDiffAt ℝ ∞ f x) :
    DifferentiableAt ℝ f x := h.differentiableAt (by simp)

private theorem jac_time {f : V 4 → V 4} {x : V 4} {t u : ℝ}
    (k : ∀ y, f (shiftT t y) = shiftT u (f y))
    (h : ContDiffAt ℝ ∞ f x) (g : ContDiffAt ℝ ∞ f (shiftT t x)) :
    jacmat f (shiftT t x) = jacmat f x := by
  have s := jacmat_comp (diff g) (diff (contDiff_shiftT t).contDiffAt)
  rw [show f ∘ shiftT t = shiftT u ∘ f from funext k,
    jacmat_comp (diff (contDiff_shiftT u).contDiffAt) (diff h),
    jacmat_shiftT, jacmat_shiftT, mul_one, one_mul] at s
  exact s.symm

end

section
variable [Morn] [Iris] [Gear] [Morn.Ready] [Iris.Glow] [Bell] [Outer] [UIdx] {x : V 4}

theorem gate_cd (f : Finish) (l : 0 < srad x) : ContDiffAt ℝ ∞ gate x :=
  (slip_cd board f (by rwa [HarborClock.srad_unscrew])).comp x
    watch.unscrew_cd.contDiffAt

theorem sent (f : Finish) (h : x ∈ window) :
    gate (polar x) = polar (Tack.send watch.a watch.b x) := by
  let y : V 4 := vec4 (x 0 / watch.a) (x 1 - watch.b * x 0) (x 2) (x 3)
  have e : watch.unscrew (polar x) = polar y := by
    rw [HarborClock.unscrew, polar_zero, ← polar_shiftZ, polar, sp_tx]
    simp only [polar, y, Ax.shiftZ, vec4_0, vec4_1, vec4_2, vec4_3, sub_eq_add_neg]
  rw [gate, Function.comp_apply, e, slip_polar _ f (x := y) h]
  rfl

omit [Bell] [Outer] in
theorem send_cd (f : Finish) (a b : ℝ) :
    ContDiff ℝ ∞ (Tack.send a b) := by
  have x (i : Fin 4) : ContDiff ℝ ∞ (fun x : V 4 => x i) := contDiff_apply ..
  have s := (reed_cd board).comp ((x 2).prodMk (x 3))
  have t := contDiff_vec4 (((x 0).div_const a).add s.fst)
    (((x 1).sub ((contDiff_const (c := b)).mul (x 0))).add s.snd)
    ((x 2).sub ((boost_cd f).comp (x 3))) (x 3)
  exact t

theorem shed_eq : Shed.g = pullback gate Outer.core := rfl

theorem polar_shed (f : Finish) (h : x ∈ window) (l : 0 < srad (polar x)) :
    pullback polar Shed.g x =
      pullback (Tack.send watch.a watch.b) (pullback polar Tack.core) x := by
  rw [shed_eq, ← pullback_comp (diff (gate_cd f l)) (diff contDiff_polar.contDiffAt),
      ← pullback_comp (diff contDiff_polar.contDiffAt)
        (diff (send_cd f watch.a watch.b).contDiffAt), raw_core]
  have m : window ∈ 𝓝 x :=
    inter_mem ((continuous_apply _).abs.continuousAt (gt_mem_nhds h.1))
      ((continuous_apply _).continuousAt (isOpen_Ioo.mem_nhds h.2))
  exact (pullback_congr (show _ =ᶠ[𝓝 x] _ from eventually_mem_set.mpr m |>.mono
    fun _ => sent f) _).eq_of_nhds

theorem backs (f : Finish) (a : watch.a ≠ 0) (l : 4.32 ≤ srad x) :
    pullback watch.screw Shed.g x = Tack.core x := by
  rw [shed_eq, ← pullback_comp (diff (gate_cd f (by
      rw [HarborClock.srad_screw]; karith [l])))
    (diff watch.screw_cd.contDiffAt), raw_core]
  have e : gate ∘ watch.screw =ᶠ[𝓝 x] id :=
    (continuous_srad.continuousAt.eventually (lt_mem_nhds (show 4.3 < srad x by
      karith [l]))).mono (fun y h => by
        rw [gate, Function.comp_apply, Function.comp_apply, HarborClock.unscrew_screw y a]
        exact slip_exit board h.le)
  rw [(pullback_congr e Tack.core).eq_of_nhds, pullback_id]

omit [UIdx] in
theorem raw_spec : Ev Tack.RealSpec := by
  filter_upwards [finish,
    show Ev (photonWidth < 0.01) from T.sZ_reads.ev_lt (readsScientific ..) (by kgrow [])]
    with i f l
  refine ⟨fun _ _ => (reed_cd board).contDiffAt, fun q h g => polar_shed f ?_ g.1⟩
  have a := (le_div_iff₀ photonWidth_pos).mp h.2.1
  have b := (div_le_iff₀ photonWidth_pos).mp h.2.2
  exact ⟨by karith [h.1], by karith [a, photonWidth_pos], by karith [b, l]⟩

end

section
open DriftTime
variable [Morn] [Iris] [Gear] [Morn.Ready] [Iris.Glow]
  [Bell] [Outer] [Seat] [Aurora] [Beacon] [Keel] [OuterBeforeAPI] [Tuned] [AlmanacTables] [Rigged]

theorem exit : Shed.Exit where
  mass := .of_forall rfl
  time := DriftTime.wrap.left
  wraps := DriftTime.wrap.right
  overlap := (finish.and watch_bounds).mono fun ⟨f, l⟩ _ h =>
    backs f (ne_of_gt (by karith [l.1.1])) h.1

/-- Even before the radius tests, we have an exact period. -/
theorem raw_period :
    Ev (∀ x, 0 < srad x → Shed.g (shiftT period x) = Shed.g x) := by
  filter_upwards [finish, DriftTime.wrap, watch_bounds, OuterBeforeAPI.period] with i f e a p x l
  have k (y) : gate (shiftT period y) = shiftT (Outer.period / m) (gate y) := by
    have h : period / watch.a = Outer.period / m := by
      rw [← e.1, mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt (by karith [a.1.1]))]
    rw [gate, Function.comp_apply, unscrew_time e.2, h, slip_time]
    rfl
  rw [shed_eq, pullback, k, core_period p, jac_time k (gate_cd f l)
    (gate_cd f (by rwa [srad_shiftT]))]
  rfl
end

section
variable [Morn]

theorem rise_positive [Morn.Ready] :
    Ev (∀ x, 0 < srad x → 0 < riseR x) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun l => ?_
  have u := l.mono dir_unit
  have p : Moderate ‖dir x‖ := (Moderate.const 1).of_bound (.of_le (.of_forall (norm_nonneg _))
    (u.mono fun h => (norm_le_rad _).trans (by rw [rad, h, Real.sqrt_one])))
  obtain ⟨n, r⟩ := p.exists_norm_value (A := KV 3)
  have b := (readsDot r r).eq Reads.one u
  exact Reads.zero.ev_lt (Morn.Ready.height_ok.models (height_unit b) r)
    ((show 0 < 0.06 * T.sZ by kgrow []).trans_le (Morn.Ready.height_ok.size _ b).1)

variable [UIdx] {x : V 4}

theorem rise_time (x : V 4) (t : ℝ) : riseR (shiftT t x) = riseR x := by
  rw [riseR, srad_shiftT, shiftT, sp_tx]
  rfl

theorem bay_shift (h : x ∈ Shed.bay) (t : ℝ) : shiftT t x ∈ Shed.bay := by
  unfold Shed.bay
  rwa [mem_ofPred_eq, srad_shiftT, shiftT, sp_tx]

theorem rise_axial (f : Finish) (l : 0 < srad x) (z : ℝ) :
    riseR (rot z x) = riseR x := by
  let y := shiftT (-x 0) x
  have e : tx 0 (dir x) = (srad x)⁻¹ • y := by
    rw [dir]; unfold y; rw [shiftT, add_neg_cancel, ← tx_smul, mul_zero]
  have t := f.axial _ (dir_unit l) z
  rw [e, ← rotM_mulVec, Matrix.mulVec_smul, rotM_mulVec, sp_smul] at t
  unfold y at t
  rw [rot_shiftT, shiftT, sp_tx] at t
  rw [riseR, srad_rot]
  exact t

theorem rise_unscrew (f : Finish) (l : 0 < srad x) (c : HarborClock) :
    riseR (c.unscrew x) = riseR x := by
  rw [← rise_axial f l (-(c.b * x 0)), riseR, HarborClock.srad_unscrew,
    HarborClock.unscrew, sp_tx, riseR, srad_rot]

theorem bay_unscrew (f : Finish) (h : x ∈ Shed.bay) (c : HarborClock) :
    c.unscrew x ∈ Shed.bay := by
  change 0 < _ ∧ srad (c.unscrew x) ∈ Icc (3 + riseR _ + _) _
  rwa [rise_unscrew f h.1, HarborClock.srad_unscrew]
end

/-! ### Matrix calculus for renders -/

section
omit [Request] [Design] [Block]
open Cal

variable [Zoom] [TransferTheory] [Cal.ZoomTheory]
  {f : KV 4 → KV 4} {g : Hy (V 4 → V 4)}
  {x : KV 4}

theorem drawJac (h : DrawsAt f g x) (c : HolAt f x) :
    DrawsAt (Jac f) (jacmat g) x := by
  refine DrawsAt.matrix (fun i j => ?_)
  have b : DrawsAt (fun _ => (Pi.single j 1 : KV 4)) (fun _ => (Pi.single j 1 : V 4)) x := by
    apply DrawsAt.pi
    intro k
    simp only [Pi.single_apply]
    split
    · exact DrawsAt.one
    · exact DrawsAt.zero
  have t := (h.difZ_apply b).apply i
  exact (t.congr (f' := fun y => Jac f y i j) (c.eventually.mono (fun y hy => by
    beta_reduce
    rw [Jac, Matrix.of_apply, ← (niceV_zoom.mpr hy).difZ_D])))

theorem drawChart (h : DrawsAt f g x) (c : HolAt f x)
    {k : Pot} {l : Hy (V 4 → Mat 4 4)}
    (d : DrawsAt k l (f x)) :
    DrawsAt (chart f k) (pullback g l) x := by
  have j := drawJac h c
  have t := (j.transpose.matrix_mul (d.comp h)).matrix_mul j
  exact t

end

section
open Shoal

variable [Morn] [Morn.Ready]

theorem bay_base : Ev (∀ x ∈ Shed.bay, 3 ≤ srad x) :=
  rise_positive.mono fun h x hx =>
    have h₁ : 0 < d ^ width := Real.rpow_pos_of_pos d_pos width
    le_trans (show 3 ≤ 3 + riseR x + 12 * d ^ width by karith [h x hx.1, h₁]) hx.2.1

variable [Gear] {x : KV 4} {y : Hy (V 4)}

/-! ### At the entrance to the chart -/

theorem bay_reads (r : Reads x y) (h : Ev (y ∈ Shed.bay)) : x ∈ Warp.bank := by
  have u := AxK.model_srad trivial r
  have l : 0 < AxK.srad x :=
    lt_of_lt_of_le (by change 0 < (3:K); karith)
      ((Reads.ofNat 3).le u ((bay_base.and h).mono fun ⟨a, b⟩ => a _ b))
  have b : AxK.srad x ≤ 4.36 := u.le (readsScientific ..) (h.mono fun h => h.2.2)
  have v := Morn.Ready.height_ok.models (frame l) ((DrawsAt.id.castDir l).reads r)
  have g : 3 + rise x + 12 * κ ≤ AxK.srad x :=
    (((Reads.ofNat _).add v).add ((Reads.ofNat _).mul (T.mon_reads _))).le u
      (h.mono fun h => h.2.1)
  exact Warp.bank_intro l (by karith [b]) (by unfold level; karith [g, show 0 < κ from mon_pos _])

variable [Iris] [Iris.Glow]

def Pass [UIdx] (x : V 4) : Prop :=
  srad (slip board x) ∈ Icc Outer.sill 5 ∧ (jacmat (slip board) x).det ≠ 0

theorem passes_reads (r : Reads x y) (h : Ev (y ∈ Shed.bay)) : Ev (Pass y) := by
  have k := bay_reads r h
  have w := Warp.bank_wide k
  have b := Warp.slip_bound k
  have d := slip_draw board w
  have jm := (drawJac d ⟨_, Warp.slip_hol w⟩).det.reads r
  have t := AxK.model_srad trivial (d.reads r)
  have s : Reads (3 + 11 * κ) Outer.sill := .add (.ofNat _) (.mul (.ofNat _) (T.mon_reads _))
  filter_upwards [Reads.zero.ev_lt jm.abs (abs_pos.mpr (Warp.slip_jac w).2.ne_zero),
    s.ev_lt t (by karith [b.1, show 0 < κ from mon_pos _]),
    t.ev_lt (.ofNat 5) (by change _ < (5:K); karith [b.2])] with i a l u
  exact ⟨⟨l.le, u.le⟩, abs_pos.mp a⟩

theorem pass_shift [UIdx] (f : Finish) (z : V 4) (l : 0 < srad z) (t : ℝ) :
    Pass (shiftT t z) = Pass z := by
  rw [Pass, slip_time, srad_shiftT, jac_time (slip_time board t) (slip_cd board f l)
    (slip_cd board f (by rwa [srad_shiftT]))]
  rfl

theorem passes : Ev (∀ y ∈ Shed.bay, Pass y) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun h => ?_
  let z : Hy (V 4) := shiftT (-y 0) y
  have m : Moderate ‖z‖ := by
    refine (Moderate.const 4.36).of_bound (.of_le (.of_forall (norm_nonneg _))
      (h.mono fun hy => ?_))
    unfold z
    rw [shiftT, add_neg_cancel, norm_tx, norm_zero]
    exact max_le (by karith) ((norm_le_rad _).trans hy.2.2)
  obtain ⟨_, r⟩ := m.exists_norm_value (A := KV 4)
  filter_upwards [finish, h, passes_reads r (h.mono fun hy => bay_shift hy _)] with i f hy p
  exact Eq.mp (pass_shift f y hy.1 (-y 0)) p
end

theorem raw [Morn] [Iris] [Gear] [Morn.Ready] [Iris.Glow] [Iris.Mass]
    [Bell] [Outer] [Seat] [Aurora] [Beacon] [Keel] [OuterBeforeAPI] [Tuned]
    [AlmanacTables] [Rigged] [Moored] [CurvatureAPI] [Canvas.API] :
    Ev Shed.RawOK := by
  filter_upwards [finish, passes, DriftTime.watch_good, respond_core, raw_period]
    with i f p w k e
  have q (x : V 4) (h : x ∈ Shed.bay) : Respond m Shed.g x := by
    have b := p _ (bay_unscrew f h watch)
    have u : Respond m Outer.core (gate x) := k _ b.1
    rw [shed_eq]
    refine u.chart (gate_cd f h.1) ?_
    have s := slip_cd board f (show 0 < srad (watch.unscrew x) by
      rw [HarborClock.srad_unscrew]; exact h.1)
    rw [gate, jacmat_comp (diff s) (diff watch.unscrew_cd.contDiffAt), Matrix.det_mul]
    exact mul_ne_zero b.2 (HarborClock.det_unscrew x w.a_pos.ne')
  exact ⟨w, fun x h => (q x h).metric, fun x h => (q x h).lorentz,
    fun x h => (q x h).eqn, fun x h => e x h.1⟩

end Ext.Harbor.Paint
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Harbor.Paint.shed
  SmoothBranching.ADS.Ext.Harbor.Paint.tack
  SmoothBranching.ADS.Ext.Harbor.Paint.exit

section
namespace Ext.Harbor.Fore

/-! ## Tack -/

open Ultra ZoomCalc AxK Shoal Set Filter
open G.Aurora (yard)
open scoped Gear

variable [Request] [Design] [Block] {x : KV 4} {q : K × K}

theorem day_disc (hx : x ∈ Legacy.day) : disc width x ⊆ yard := by
  intro y hy
  have h (i) : Price width (y i - x i) := ((mem_disc.mp hy).apply i).price
  unfold width at h
  have a : |(y 2 - 3) / T.sZ - (x 2 - 3) / T.sZ| ≤ 0.001 := by
    rw [← sub_div, sub_sub_sub_cancel_right]
    kgrow [h 2]
  have b : |y 3 - x 3| ≤ 0.001 := by kgrow [h 3]
  exact ⟨⟨by karith [hx.2.1, (abs_le.mp a).1], by karith [hx.2.2, (abs_le.mp a).2]⟩,
    abs_le.mpr ⟨by karith [(abs_le.mp hx.1).1, (abs_le.mp b).1],
      by karith [(abs_le.mp hx.1).2, (abs_le.mp b).2]⟩⟩

theorem day_yard : Legacy.day ⊆ yard := fun _ h => day_disc h mem_disc_self

theorem mark_band (h : q ∈ standard.band) : Warp.mark q ∈ yard := by
  have k := h.2
  rw [standard_s] at k
  simp only [G.Aurora.yard, Warp.mark, mem_ofPred_eq, vec4_2, vec4_3]
  exact ⟨⟨by karith [k.1], by karith [k.2]⟩, by karith [h.1]⟩

attribute [local instance] Paint.tack Paint.shed Shoal.aurora

variable [Gear] [Morn] [Iris] [Morn.Ready] [Iris.Glow]

theorem line (h : polar (Warp.mark q) ∈ wide 4.4) : standard.wr q = Warp.reed q :=
  ((Paint.reed_draw Paint.board h).reads (Reads.rep q)).ofZ_eq

theorem sends (hx : polar x ∈ wide 4.4) : standard.send 1 0 x = Warp.cross x := by
  have h : polar (Warp.mark (x 2, x 3)) ∈ wide 4.4 := by
    have e : Warp.mark (x 2, x 3) = AxK.shiftZ (-x 1) (shiftT (-x 0) x) :=
      ext4 (add_neg_cancel _).symm (add_neg_cancel _).symm rfl rfl
    rw [e, polar_shiftZ, polar_shiftT]
    exact wide_cove.axial _ (wide_cove.time _ hx)
  simp only [Port.send, line h, Warp.reed_at hx, div_one, zero_mul, sub_zero,
    Port.boost, standard_height (unit_mem ..)]
  rfl

omit [Morn] [Iris] [Morn.Ready] [Iris.Glow] in
private theorem polar_wide (hx : x ∈ yard) {y} (hy : y ∈ disc width x) :
    polar y ∈ wide 4.4 :=
  wide_cove.thick (yard_maps hx) (polar_high (yard_price hx) Crest.width_pos.le hy)

variable [Iris.Mass]

theorem bright_eq (hx : x ∈ yard) :
    bright x = chart polar Warp.wake x := by
  rw [← Warp.round_trip hx]
  have e : standard.send 1 0 =ᶠ[nhdsZ x] Warp.cross :=
    mem_nhdsZ.mpr ⟨width, fun _ h => sends (polar_wide hx h)⟩
  exact chart_congr e rfl

theorem regular : RegularZ width bright Legacy.day := by
  have g := polarChart Crest.width_pos.le Warp.wake_reg yard_maps (fun _ => yard_price)
  have sub : kThick width Legacy.day ⊆ yard := fun _ ⟨_, h, r⟩ => day_disc h r
  exact ⟨(g.liftsOn.mono sub).congr (fun _ h => (bright_eq (sub h)).symm),
    fun _ h => (g.hol _ (day_yard h)).congr (fun _ hy => (bright_eq (day_disc h hy)).symm)⟩

theorem continuity_cost (hx : x ∈ yard) :
    Price (Morn.toll - 10 * width) (bright x - chart polar Morn.early x) := by
  rw [bright_eq hx]
  exact (chart_cost (polar_jac (yard_price hx))
    (Warp.continuity_cost (yard_maps hx) (yard_cyl hx))).mono (by karith [Crest.width_pos])

theorem tied [Bell] [G.Outer] : Tack.Tied where
  raw := Paint.raw_spec
  tame _ h := by
    obtain ⟨_, u, _, t⟩ := Paint.reed_draw Paint.board (yard_maps (mark_band h))
    exact t u.mem
  hol _ h := (Warp.reed_hol (mark_band h)).congr fun _ hy =>
    (line (polar_wide (mark_band h) (Warp.mark_disc _ _ hy))).symm
  small _ h := by
    rw [line (yard_maps (mark_band h))]
    exact Warp.reed_cost (mark_band h)
  baseline _ h := (line (yard_maps (mark_band h))).trans (Warp.baseline (mark_band h))
  height := rfl
  lifts := regular.liftsOn
  clear := regular.hol
  symm _ h := by
    rw [bright_eq (day_yard h)]
    exact chart_symm (Warp.wake_symm (yard_maps (day_yard h)))
  static x h t z := by
    rw [bright_eq (day_yard h), bright_eq (by exact day_yard h)]
    exact polar_indep wide_lagoon (yard_maps (day_yard h)) (fun _ => Warp.wake_toric) ..
  continuation _ h := continuity_cost (day_yard h)

end Ext.Harbor.Fore
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Harbor.Fore.tied

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
