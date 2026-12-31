module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.RoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.OpticsAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart.Chart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Slow clocks at the rear

The stretch maps the test band near .183 to radii .17 + O(l²),
where the spherical solution has a double horizon. Take a fixed slow
radial velocity in the stretched coordinates. Its squared length,
computed in E meter normalization, is negative at order l²:

* value for the time vector at .17 is only order l⁴ (steering);
* to compute the increment (move into band, add radial velocity)
  we may pass to the spherical limit, after dividing that increment
  by l².

Together with the spaciousness API for the same regime this provides
`HasRoom` for the cycles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Optics

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Ultra Cyl Steer World.Signal
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Rear

variable (S : Stage) (g : Fabric) (θ : V 3) (r C v : ℝ)

/- Keep the stage, input fabric and stretched-coordinate radius
fixed, and use `t` as a proxy for amplitude squared *in the
coordinate change only*. Push the position and the velocity (time +
radial) back by the stretch map, and evaluate squared length at
this position, in E meter normalization. At zero proxy, the
degenerate stretch places the calculation at the putative horizon,
on the time vector. -/

def vel (t : ℝ) : V 4 := tx 1 ((C / (35 * S.b) * v * t) • θ)

/-- Normalized squared length when `t = l²`. -/
def size (t : ℝ) : ℝ :=
  bil ((meterE S).G (ge g) θ (-C * (r - 0.17) * t))
    (vel S θ C v t) (vel S θ C v t)

lemma zero :
    size S g θ r C v 0 = 2 * ((meterE S).read (ge g) θ).1 := by
  rw [size, vel, mul_zero, mul_zero, zero_smul, Meter.bil_time]
  simp only [dotProduct_zero, Meter.read, Meter.value, show (meterE S).x0 = 0 from rfl]
  ring

variable {S g θ r C v} {n : ℕ}

/-- In the spherical limit. The vector perturbs radially; only
the cross term contributes since the radial variation of the
time-time component vanishes at the double. -/
lemma deriv_zero (h : S.Valid n) (m : S.m = 0) (ht : rad θ = 1) :
    deriv (size S S.g θ r C v) 0 = -2 * C * v := by
  let a := -C * (r - 0.17)
  let x t := a * t
  let y t := -C * v * t
  let s t := -1 - 0.01 * y t
  have x0 : x 0 = 0 := mul_zero _
  have hx : HasDerivAt x a 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul a
  have f : size S S.g θ r C v =ᶠ[𝓝 0]
      fun t => 2 * S.qE (x t) * s t * s t - s t * y t - y t * s t := by
    filter_upwards [hx.continuousAt.eventually (x0.symm ▸ round_nearE h)] with t rt
    have e : vel S θ C v t = (meterE S).vector θ (x t) (s t) (y t) 0 := by
      simp only [vel, Meter.vector, meterE, s, smul_zero, zero_add]
      rw [show C / (35*S.b)*v*t = (-35*S.b)⁻¹ * y t by dsimp [y]; ring]
      ring_nf
    rw [size, e, rt.formula ht (dotProduct_zero _) (dotProduct_zero _), dotProduct_zero, add_zero]
  rw [f.deriv_eq]
  have dq : HasDerivAt S.qE 0 (x 0) := by
    rw [x0]
    simpa [h.dqE_zero] using
      ((h.qE_cd (edgeE h.toDry)).differentiableAt (by simp)).hasDerivAt
  have dq' := dq.comp (0 : ℝ) hx
  have dy : HasDerivAt y (-C*v) 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul (-C*v)
  have ds := (dy.const_mul 0.01).const_sub (-1)
  refine ((((dq'.const_mul 2).mul ds).mul ds).sub (ds.mul dy) |>.sub (dy.mul ds)).deriv.trans ?_
  simp [y, x0, h.qE_zero, m]; ring

/-- Back to the actual stretch map. -/
lemma timelike {l : ℝ} (css : Render.IsCSS g)
    (hs : ratio C S l ∈ Ioo 0 1)
    (hr : r ∈ Icc 0.15 0.204) (ht : rad θ = 1)
    (neg : size S g θ r C v (l^2) < 0) (u : ℝ) :
    (Cone.ofSlice (ge ((rear C S l).fabric g) (tx u (r • θ)))).time (tx 1 (v • θ)) := by
  let R := rear C S l
  let x := -C * (r - 0.17) * l^2
  have hp : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have rad : SmoothBranching.rad (r • θ) = r := by rw [rad_smul, abs_of_pos hp, ht, mul_one]
  have ne : r • θ ≠ 0 := rad_pos_iff.mp (rad.symm ▸ hp)
  have rv : R.r r = (meterE S).toR x := by
    unfold R rear
    rw [Rechart.neck_r hs hr]
    simp only [Meter.toR, meterE, ratio, x]
    ring
  have dr : deriv R.r r = ratio C S l := by
    unfold R rear
    rw [(Rechart.neck_r_nhds hs hr).deriv_eq]
    simp
  have dv : fderiv ℝ R.onE (tx u (r • θ)) (tx 1 (v • θ)) = vel S θ C v (l^2) := by
    rw [R.fderiv_onE, tx_zero, sp_tx, sp_tx, R.fderiv_space ne, dir_smul hp, dir_eq ht, rad, dr]
    simp [dotProduct_smul, rad_eq_one.mp ht, vel, ratio]
    ring_nf
  have hh : Homogeneous g := fun _ ha => congrFun (css _ ha)
  refine ⟨?_, by rw [tx_zero]; exact zero_lt_one⟩
  rw [R.ge_fabric_apply, bil_pull, jacmat_mulVec, dv, R.onE_tx, R.space_smul_unit hp.le ht, rv,
    ge, steady_back hh .e]
  rw [size, Meter.G, smul_bil] at neg
  exact neg_of_mul_neg_right neg (inv_nonneg.mpr (sq_nonneg _))

end Rear

variable {J n : ℕ} {δ ε a : ℝ}
  (W : Stage.Show δ ε n) {D η g} (h : Meets J (fun z => W.stage z 0) D η g)
include h

namespace Rear
open SmoothBranching.Extensions Ultra.Extensions

lemma smooth {w : V 4} (hw : w ∈ box) (θ : V 3) (r C v : ℝ) :
    ContDiffAt ℝ (1:ℕ) (fun z : (Par × V 3 × ℝ) × ℝ =>
      size (W.stage z.1.1.1 0) (g z.1.1) z.1.2.1 z.1.2.2 C v z.2)
      (((a,w,0),θ,r),0) := by
  let p : (Par × V 3 × ℝ) × ℝ := (((a,w,0),θ,r),0)
  let s (z : (Par × V 3 × ℝ) × ℝ) := W.stage z.1.1.1 0
  have valid := W.valid_zero a
  have soft : Stage.SoftAt (n+2) s p :=
    (W.smooth_zero a).toSoftAt.comp (a := p) (p := fun z => z.1.1.1) contDiffAt_fst.fst.fst
  have ready := (readyE soft valid.toDry).of_le (j := 1) (by omega)
  have cd := chamberAt_back (fun x => ((h.reg a w hw).of_le (show 1 ≤ J+10 by omega)).smooth) .e
  have vel : ContDiffAt ℝ (1:ℕ) (fun z => vel (s z) z.1.2.1 C v z.2) p := by
    have b := soft.b.of_le (Nat.cast_le.mpr (show 1 ≤ n+2 by omega))
    exact contDiffAt_const.tx
      ((((contDiffAt_const.div (contDiffAt_const.mul b)
        (mul_ne_zero (by norm_num) valid.b_pos.ne')).mul contDiffAt_const).mul
          contDiffAt_snd).smul contDiffAt_fst.snd.fst)
  let x (z : (Par × V 3 × ℝ) × ℝ) := -C * (z.1.2.2 - 0.17) * z.2
  have ready' : Meter.ReadyAt 1 (fun z => meterE (s z)) p (x p) := by
    rw [show x p = 0 from mul_zero _]
    exact ready
  have cx : ContDiffAt ℝ (1:ℕ) x p := by unfold x; fun_prop
  have ch : ChamberAt 1 (fun z => ge (g z.1.1)) p :=
    cd.comp (b := p) (a := fun z => z.1.1) contDiffAt_fst.fst
  exact (ready'.G ch contDiffAt_fst.snd.fst cx).bil vel vel

lemma negative {w : V 4} (hw : w ∈ box) {C v : ℝ} (hc : 0 < C) (hv : 0 < v)
    {p : Hy Par} (hn : Near (𝓝 (a,w,0)) p) (hl : Ev (0 < p.2.2))
    {θ : Hy (V 3)} (ht : Ev (rad θ = 1)) {r : Hy ℝ} (hr : Ev (r ∈ Icc 0.15 0.204)) :
    Ev (size (W.stage p.1 0) (g p) θ r C v (p.2.2^2) < 0) := by
  obtain ⟨θ₀, ht₀, ht'⟩ := (isCompact_rad_eq 1).exists_near ht
  obtain ⟨r₀, -, hr'⟩ := isCompact_Icc.exists_near hr
  have tiny : Near (𝓝 0) (p.2.2^2) := by simpa using hn.snd.snd.pow 2
  have reg := smooth W h (a := a) hw θ₀ r₀ C v
  rw [show ((1:ℕ):ℕ∞ω) = ((0:ℕ):ℕ∞ω)+1 by simp] at reg
  have slope : Near (𝓝 (-2*C*v))
      (dslope (size (W.stage p.1 0) (g p) θ r C v) 0 (p.2.2^2)) := by
    rw [← deriv_zero (r := r₀) (W.valid_zero a) (W.m_eq a 0) ht₀]
    have zero : g (a,w,0) = (W.stage a 0).g := (h.seed a w hw).self_of_nhds
    rw [← zero, ← dslope_same]
    exact ((hn.prodMk (ht'.prodMk hr')).prodMk tiny).map (dslope_smooth reg).continuousAt

  -- To recover full size at actual stretch, also take account of
  -- size at proxy zero: twice amplitude^4 times continuous readout.
  -- Divide through by amplitude squared; only secant slope contributes.
  obtain ⟨k, _, R, read⟩ := h.reading
  have readout := (hn.prodMk ht').map (read.smooth a w hw _ ht₀).continuousAt
  have lim := slope.add ((Near.const 2).mul (tiny.mul readout.fst))
  rw [zero_mul, mul_zero, add_zero] at lim
  have neg : -2*C*v < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hc) hv
  filter_upwards [hl, ht, hn.ev (read.exact_read a w hw),
    lim.mem (Iio_mem_nhds neg)] with i pos unit exact_read nf
  have ini := zero (W.stage p.1 0) (g p) θ r C v
  rw [exact_read θ unit, Steer.scale] at ini
  have bound := mul_neg_of_pos_of_neg (sq_pos_of_pos pos) nf
  rw [mul_add, ← smul_eq_mul, smul_dslope, ini] at bound
  simp only at bound
  linear_combination bound

end Rear

/-- The room condition after stretching, given the local geometry
hypotheses (separate optical analysis). -/
public theorem Meets.room [RoomAPI] {C : ℝ} (hc : 0 < C) {w : V 4} (hw : w ∈ box) :
    ∀ᶠ p in 𝓝 (a,w,0), let G := (rear C (W.stage p.1 0) p.2.2).fabric (g p)
      0 < p.2.2 → Base (g p) → Base G → ContDiffOn ℝ 3 G X → HasRoom (ge G) := by
  refine eventually_iff_near.mpr fun p hn =>
    ev_imp.mpr fun hl => ev_imp.mpr fun base => ev_imp.mpr fun base' => ev_imp.mpr fun cd' => ?_
  have v := W.valid_zero a
  have reg := (h.reg a w hw).of_le (show 3 ≤ J + 10 by omega)
  have nearby := hn.ev reg.eventually
  have tiny : Near (𝓝[>] 0) (ratio C (W.stage p.1 0) p.2.2) := by
    have b := hn.fst.map (W.smooth_zero a).b.continuousAt
    have lim := ((hn.snd.snd.pow 2).mul (.const C)).div ((Near.const 35).mul b)
      (mul_ne_zero (by norm_num) v.b_pos.ne')
    rw [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div] at lim
    refine Near.within lim ?_
    filter_upwards [hl] with i pos
    exact div_pos (mul_pos (pow_pos pos _) hc) (mul_pos (by norm_num) (W.valid_zero _).b_pos)
  refine RoomAPI.near_double v (W.m_eq a 0) tiny ?_ (ev_and.mpr ⟨base', cd'⟩) ?_ ?_
  · filter_upwards [base, nearby] with i base reg
    exact ⟨base, reg.css, fun _ hx => (reg.isCd.contDiffAt hx).contDiffWithinAt⟩
  · have zero : g (a,w,0) = (W.stage a 0).g := (h.seed a w hw).self_of_nhds
    rw [← zero]
    exact fun x hx => ((tendsCAt_const hn.tendsto).prodMk tendsCAt_id).post (reg.smooth hx)
  · intro b hb
    obtain ⟨velocity, hv, hspeed⟩ := exists_between (div_pos (by norm_num : (0:ℝ) < 0.0002) hb)
    refine ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
      ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    have band : Ev (rad (sp z) ∈ Icc 0.15 0.204) :=
      hz.mono fun hz => Icc_subset_Icc (by norm_num) (by norm_num) hz.2
    have ht : Ev (rad (dir (sp z)) = 1) :=
      band.mono fun h => rad_dir (rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) h.1))
    filter_upwards [Rear.negative W h hw hc hv hn hl ht band, band, ht, nearby,
      tiny.mem (Ioo_mem_nhdsGT zero_lt_one)] with i neg hr unit reg ratio
    have e := Rear.timelike reg.css ratio hr unit neg (z 0)
    rw [rad_smul_dir, tx_sp] at e
    exact ⟨_, e, by rwa [rad_smul, abs_of_pos hv, unit, mul_one]⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Optics
