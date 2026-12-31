module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DetunedLane.Sweep
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RectificationPlate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate

/-!
# Quadratic rectification of the inner-edge motion (Paper II A15.6)

At the plate scales, we have a traveling pilot h with phase speed 2
and a specified mean drift including the low part of h²/2. The
velocity tracks h and its companions; the allowance outside the
core includes a distant wake. We rectify the wave to obtain precisely
that drift (plus wake and an affordable error).

For a component f of velocity and its pilot h, take that component
of the rectifying shift β to be

`- (∂t + U∂z)⁻¹ hi (f + h²/2)`.

Then ∂z β is approximately h/2, so the high velocity is canceled
and its action on β gives back h²/2.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.DetunedLane

open Analysis.AsymptoticField Packet HamiltonJacobi
open scoped FastPack

variable [Scale]

section
open HarmonicTransfer.Frame

namespace Flight

def corrected (f h : Qpkt) := f + halfQ * (h * h)
def hi (f : Qpkt) := f.part (fun i => ¬Label.low i)

def shift (f h : Qpkt) := -InverseSweeps.op constant (hi (corrected f h))

/-- A narrow good packet on high temporal labels. Such packets vanish outside
the core, and their inverse sweep is cheap (also after one axial derivative). -/
structure High (f : Qpkt) : Prop where
  good : Good .narrow f
  zero : ∀ i, Label.low i → f i = 0

variable {f g : Qpkt}

theorem split (f : Qpkt) : f - hi f = f.part Label.low :=
  sub_eq_iff_eq_add.mpr (Pack.part_add_not ..).symm

theorem high (hf : Good .narrow f) : High (hi f) where
  good := hf.part (by simp [Label.low])
  zero i hi' := by simp [hi, hi']

theorem High.outer (hf : High f) {x} (hx : x ∈ qSlab.dom) (hz : ‖B‖ < ‖z x‖) :
    ev x f = 0 := by
  rw [hf.good.macro.core.ev_far hx hz, hf.zero 0 (by simp [Label.low]), TrigonometricField.zero_apply,
      Pack.single_zero]

theorem High.kill (hf : High f) {a} (hg : Remote g a) : f * g = 0 := by
  refine ext_ev fun x hx => ?_
  rw [RingHom.map_mul, RingHom.map_zero]
  rcases le_or_gt ‖z x‖ ‖B‖ with hz|hz
  · rw [hg.inner x hx hz, mul_zero]
  · rw [hf.outer hx hz, zero_mul]

theorem High.sub (hf : High f) (hg : High g) : High (f - g) :=
  ⟨hf.good.sub hg.good, fun i hi => by simp [hf.zero i hi, hg.zero i hi]⟩

theorem High.ax (hf : High f) : High (dz f) :=
  ⟨hf.good.dz, fun i hi => by simp [hf.zero i hi]⟩

theorem High.time (hf : High f) : High (dt f) :=
  ⟨hf.good.dt, fun i hi => by simp [hf.zero i hi]⟩

theorem High.ang (hf : High f) : High (da f) :=
  ⟨hf.good.da, fun i hi => by simp [hf.zero i hi]⟩

theorem High.add (hf : High f) (hg : High g) : High (f + g) :=
  ⟨hf.good.add hg.good, fun i hi => by simp [hf.zero i hi, hg.zero i hi]⟩

theorem High.multiply (hf : High f) : High (free.1 * f) := by
  rw [show free.1 = U • (1 : Qpkt) by rfl, smul_mul_assoc, one_mul]
  exact ⟨hf.good.smul _, fun i hi => by simp [hf.zero i hi]⟩

local notation "inv" => InverseSweeps.op constant

abbrev amplitude := ‖Ad‖ * ‖kd‖
abbrev fuzz := pilotErr * ‖Ad‖

theorem half_double (f : Qpkt) : halfQ * (f + f) = f := by
  rw [halfQ_mul, ← two_smul 𝓡, inv_smul_smul₀ (by norm_num)]

theorem ok : InverseSweeps.OKLaw constant constant := InverseSweeps.speed_U.static.law

theorem High.cost (hf : High f) : ‖inv f‖ ≤ ‖f‖ :=
  ok.high hf.good.macro hf.good.silent hf.zero

theorem High.cost_z (hf : High f) : ‖dz (inv f)‖ ≤ ‖f‖ :=
  ok.high_dz hf.good.macro hf.good.silent hf.zero

theorem High.back (hf : High f) : High (-inv f) :=
  ⟨(ok.good hf.good).neg, fun i hi => by simp [hf.zero i hi]⟩

theorem High.travel (hf : High f) (hn : ‖f‖ ≤ amplitude)
    (ht : ‖dt f + 2 * dz f‖ ≤ fuzz) : ‖halfQ * f + dz (inv f)‖ ≤ fuzz := by
  have dif : inv (dz f) = dz (inv f) := (InverseSweeps.speed_U.toFlat.law.dz hf.good.silent).symm
  -- Sweep `(∂t + U∂z + 2∂z)f`, small because the pilot travels at speed 2.
  have n := ((hf.time.add hf.ax.multiply).add (hf.ax.add hf.ax)).cost.trans (c := fuzz)
    (by rw [add_right_comm, ← two_mul]; spend2 [ht, norm_free, hn])
  rw [map_add inv, free_axial, ok.left hf.good.silent, map_add inv, dif] at n
  rw [← half_double (dz (inv f)), ← mul_add]
  spend2 [n]

abbrev fee := pilotErr * ‖U‖
abbrev rent := rectErr * ‖emissionTimescale‖⁻¹

/-- Scalar component data: flight wave f and its proxy h,
and the resulting motion j plus distant wake w. -/
structure Piece (f h j w : Qpkt) : Prop where
  sym : Good .narrow f
  size : ‖f‖ ≤ Real.exp (-0.41)
  fast : High h
  travel : ‖dt h + 2 * dz h‖ ≤ fuzz
  amp : ‖h‖ ≤ amplitude
  drift : ‖j‖ ≤ ‖U‖ * ‖kd‖
  wake : DistantWake w
  high : ‖hi f - h‖ ≤ fuzz
  low : ‖(corrected f h).part Label.low - (j + w)‖ ≤ fee

namespace Piece

variable {h j w : Qpkt} (p : Piece f h j w)
include p

theorem signal : High (hi (corrected f h)) :=
  Flight.high (p.sym.add (macro_half.mul_good (p.fast.good.mul p.fast.good)))

theorem close : ‖hi (corrected f h) - h‖ ≤ fuzz := by
  have sq : ‖hi (halfQ * (h * h))‖ ≤ fuzz :=
    (Pack.norm_part_le ..).trans (by spend2 [p.amp])
  have e : hi (corrected f h) = hi f + hi (halfQ * (h * h)) := Pack.part_add ..
  rw [e, add_sub_right_comm]
  spend2 [sq, p.high]

theorem bound : ‖hi (corrected f h)‖ ≤ amplitude :=
  um_transfer p.amp p.close (by tfast)

theorem avg : ‖j + w‖ ≤ 1 := by
  have n : ‖(corrected f h).part Label.low‖ ≤ 1 :=
    (Pack.norm_part_le ..).trans (by unfold corrected; spend2 [p.size, p.amp])
  exact um_transfer n (um_symm p.low) (by tfast)

theorem inner : ‖f - w - h‖ ≤ fuzz := by
  let s := corrected f h
  have e : f - w - h =
      (s.part Label.low - (j + w)) + (hi s - h) + j - halfQ * (h * h) := by
    rw [← split]
    unfold s corrected
    abel
  rw [e]
  spend2 [p.low, p.close, p.drift, p.amp]

theorem remote : Remote w rent where
  nonneg := by tfast
  sym := p.wake.good.macro
  inner x hx hz := Pack.ext fun i => p.wake.sparse i x hx hz
  weight x hx := Pack.norm_le fun i => (p.wake.bound i x hx).trans (by
    rw [div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (by tfast) (zRate_pos ..).le)

theorem curve : High (shift f h) := p.signal.back

theorem cost : ‖shift f h‖ ≤ amplitude :=
  (norm_neg _).trans_le (p.signal.cost.trans p.bound)

theorem angular : ‖da (shift f h)‖ ≤ amplitude :=
  (da_bound _).trans p.cost

theorem axial : ‖dz (shift f h)‖ ≤ amplitude := by
  rw [shift, map_neg, norm_neg]
  exact p.signal.cost_z.trans p.bound

theorem leading : ‖dz (shift f h) - halfQ * h‖ ≤ fuzz := by
  have n := ((p.signal.sub p.fast).cost_z).trans p.close
  simp only [map_sub] at n
  have e : dz (shift f h) = -dz (inv (hi (corrected f h))) :=
    ContinuousLinearMap.map_neg _ _
  rw [e, sub_eq_add_neg, ← neg_add, norm_neg,
      ← sub_add_cancel (dz _) (dz (inv h)), add_assoc, add_comm (dz (inv h))]
  spend2 [n, p.fast.travel p.amp p.travel]

/-- Linear cancellation. The residual `-h²/2` is intentional; see `push`. -/
theorem raw :
    ‖f + halfQ * (h * h) + (dt (shift f h) + dz (shift f h) * free.1) - (j + w)‖ ≤ fee := by
  rw [mul_comm _ free.1, free_axial, shift]
  simp only [map_neg, mul_neg, ← neg_add, ok.right p.signal.good.silent]
  rw [← sub_eq_add_neg, ← corrected, split]
  exact p.low

variable {a l : Qpkt} {d m : Qpkt} {wj wa : Qpkt}

/-- With g and a respectively the axial and angular velocities. -/
theorem push (pg : Piece g l d wj) (pa : Piece a 0 m wa)
    (hh : h = 0 ∨ h = l) :
    ‖f + (dt (shift f h) + dot (grad (shift f h)) (free + (g, a))) - (j + w)‖ ≤ rectErr * ‖U‖ := by
  let z := dz (shift f h)
  let t := da (shift f h)
  -- Wakes don't interact. To leading order, the nonlinear term is
  -- `h l / 2 = h² / 2`.
  have zh : z * g - halfQ * (h * h) = z * (g - wj - l) + (z - halfQ * h) * l := by
    have hl : h * h = h * l := by rcases hh with e|e <;> simp [e]
    rw [mul_sub, mul_sub, p.curve.ax.kill pg.remote, sub_zero, sub_mul, hl,
      ← mul_assoc]
    abel
  have ta : t * a = t * (a - wa - 0) := by
    rw [sub_zero, mul_sub, p.curve.ang.kill pa.remote, sub_zero]
  simp only [dot, grad_fst, grad_snd, Prod.fst_add, Prod.snd_add, show free.2 = 0 by rfl,
    zero_add, mul_add]
  let y := dt (shift f h)
  rw [show f + (y + (z * free.1 + z * g + t * a)) - (j + w) =
    (f + halfQ * (h * h) + (y + z * free.1) - (j + w)) + (z * g - halfQ * (h * h)) + t * a by abel,
    zh, ta]
  spend2 [p.raw, p.axial, pg.inner, p.leading, pg.amp, p.angular, pa.inner]

end Piece

variable {h : Qpkt} {d l : TrigonometricField qSlab}

theorem piece_left (pilot : Pilot d l h) (tracks : Tracks l h f) (sym : Good .narrow f) :
    ∃ w, Piece f h (Pack.single 0 d) w := by
  obtain ⟨w, hw, low⟩ := tracks.low
  refine ⟨w, sym, tracks.bound, ⟨pilot.h_good, ?_⟩, pilot.h_travel, pilot.h_bound,
    ?_, hw, tracks.high, ?_⟩
  · intro i hi
    simpa [hi] using congrArg (· i) pilot.h_low
  · rw [Pack.norm_single]; exact pilot.d_bound
  · -- Put back the low-frequency portion of h²/2, shifting drift l to d.
    simp only [corrected, halfQ_mul, Pack.part_add, Pack.part_smul, pilot.drift]
    rw [two_mul, ← halfQ_mul, half_double,
      add_sub, add_sub_right_comm, add_comm _ w, add_sub_add_right_eq_sub]
    exact low

theorem piece_angle (tracks : Tracks 0 0 f) (sym : Good .narrow f) :
    ∃ w, Piece f 0 0 w := by
  obtain ⟨w, hw, low⟩ := tracks.low
  refine ⟨w, sym, tracks.bound, ⟨.zero, fun _ _ => rfl⟩, ?_, ?_, ?_, hw, tracks.high, ?_⟩
  · spend2
  · spend2
  · spend2
  · simpa [corrected, fee] using low

theorem drift_good (pilot : Pilot d l h) : Good .narrow (Pack.single 0 d) :=
  .single_zero (pilot.d_emissionTimescale.mono (fun _ _ => by tfast) (fun _ _ => by tfast))
    pilot.d_z pilot.d_silent pilot.d_real

theorem drift_cost (pilot : Pilot d l h) : ‖grad (Pack.single 0 d)‖ ≤ rent := by
  rw [Prod.norm_def, grad_fst, grad_snd, da_single, dz, pd_single, Pack.norm_single]
  simp only [map_zero, zero_smul, Pack.single_zero, norm_zero]
  refine max_le (TrigonometricField.norm_le fun x hx => ?_) (by tfast)
  have n := ((pilot.d_zL.rateAt (Panel.rate_z (by tfast)) hx).mono_amp
    (by tfast) pilot.d_bound).pd.val
  exact n.trans (by tfast)

theorem drift_outer (pilot : Pilot d l h) {x} (hx : x ∈ qSlab.dom) (hz : ‖B‖ < ‖z x‖) :
    ev x (Pack.single 0 d) = 0 := by
  simp only [ev_single, pilot.d_far _ hx hz, Pack.single_zero]

theorem wake_cost {w} (hw : Remote w rent) {x}
    (hx : x ∈ qSlab.dom) (hz : ‖B‖ < ‖z x‖) : ‖ev x w‖ < ‖z x‖ / ‖emissionTimescale‖ := by
  have hi := inv_zRate_lt .narrow (lt_trans (by tfast) hz)
  apply (hw.weight _ hx).trans_lt
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm rent]
  exact mul_lt_mul_of_nonneg_of_pos hi (by tfast) (inv_pos.mpr (zRate_pos ..)).le (by tfast)

theorem piece_outer (pilot : Pilot d l h) {w}
    (p : Piece f h (Pack.single 0 d) w)
    {x} (hx : x ∈ qSlab.dom) (hz : ‖B‖ < ‖z x‖) :
    ‖ev x f‖ < ‖z x‖ / ‖emissionTimescale‖ := by
  have low := (norm_ev_le x _).trans p.raw
  simp only [RingHom.map_sub, RingHom.map_add, RingHom.map_mul,
    p.fast.outer hx hz, p.curve.time.outer hx hz,
    p.curve.ax.outer hx hz, drift_outer pilot hx hz, zero_mul, mul_zero, zero_add, add_zero] at low
  refine um_pass_lt (low.trans_lt ?_) (wake_cost p.remote hx hz)
  exact (lt_div_iff₀ (by tfast)).mpr (lt_trans (by tfast) hz)

end Flight

open Flight

/-- The pilot and tracking hypotheses yield the full rectified information
needed by our shadow construction. -/
public theorem pilot_wave {v : V} {d l : TrigonometricField qSlab} {h : Qpkt}
    (pilot : Pilot d l h) (drift : InverseSweeps.Drift d)
    (good : VGood .narrow v)
    (left : Tracks l h v.1) (right : Tracks 0 0 v.2) :
    Wave v := by
  obtain ⟨w, p⟩ := piece_left pilot left good.1
  obtain ⟨u, q⟩ := piece_angle right good.2
  have dg := drift_good pilot
  let j : Qpkt := Pack.single 0 d
  let β := (shift v.1 h, shift v.2 0)
  let m := (j + w, 0 + u)
  refine ⟨max_le p.size q.size, fun _ => piece_outer pilot p, d, β, m,
    drift, dg.rm, ⟨p.curve.good, q.curve.good⟩,
    ⟨dg.add p.wake.good, .add .zero q.wake.good⟩,
    max_le (p.cost.trans (by tfast)) (q.cost.trans (by tfast)), max_le p.avg q.avg,
    ?_, ?_, ?_⟩
  · change ‖(grad (j + w), grad (0 + u))‖ ≤ rent
    rw [map_add, zero_add]
    exact max_le (um_add (drift_cost pilot) p.remote.gradient) q.remote.gradient
  · have e : m - wind d = (w, u) := by simp [m, wind, axial, j]
    rw [e]
    exact .remote p.remote q.remote
  · rw [push_eq, add_assoc, add_sub_cancel_left]
    exact max_le (p.push p q (.inr rfl)) (q.push p q (.inl rfl))

end

/-!
## Lifting pilot and vacuum signals from slab to strip
-/

@[expose] public section

namespace Rise

def base : TrigonometricField slab →L[𝓒] TrigonometricField qSlab :=
  TrigonometricField.fst.comp TrigonometricField.fst

/-- Extend to both strip coordinates, constant in them. -/
def up : Skt →L[𝓒] Qpkt :=
  liftQ.comp liftY

open HarmonicTransfer.Frame

variable {x : ((𝓡 × 𝓡) × 𝓡) × 𝓡}

theorem base_apply (f) (hx : x ∈ qSlab.dom) : base f x = f x.1.1 :=
  (TrigonometricField.fst_apply _ hx).trans (TrigonometricField.fst_apply _ hx.1)

theorem base_bound (f) : ‖base f‖ ≤ ‖f‖ := by
  simp only [base, ContinuousLinearMap.comp_apply, TrigonometricField.norm_fst, le_refl]

theorem pd_base (f v) : TrigonometricField.pd v (base f) = base (TrigonometricField.pd v.1.1 f) := by
  simp only [base, ContinuousLinearMap.comp_apply, TrigonometricField.pd_fst]

theorem up_apply (f i) (hx : x ∈ qSlab.dom) : up f i x = f i x.1.1 :=
  base_apply _ hx

theorem vert : Vert up := vert_liftQ.comp vert_liftY

theorem up_mul (f g) : up (f * g) = up f * up g := by
  simp only [up, ContinuousLinearMap.comp_apply, liftY_mul]
  exact liftQ_mul ..

theorem up_part (f) (p) : up (f.part p) = (up f).part p :=
  Pack.map_part base p f

theorem up_single (f) : up (Pack.single 0 f) = Pack.single 0 (base f) :=
  Pack.map_single base 0 f

variable {d l : TrigonometricField slab} {h v : Skt}

open ContinuousLinearMap renaming map_add → ladd, map_sub → lsub, map_zero → lzero

theorem pilot (p : Pilot d l h) : Pilot (base d) (base l) (up h) where
  d_real := congrArg base p.d_real
  d_emissionTimescale := p.d_emissionTimescale.fst.fst
  d_static x hx ht := by
    rw [pd_base, base_apply _ hx]; exact p.d_static _ hx.1.1 ht
  d_z := p.d_z.fst.fst
  d_zL := p.d_zL.fst.fst
  d_nonneg x hx := by rw [base_apply _ hx]; exact p.d_nonneg _ hx.1.1
  d_silent x hx ht := by rw [base_apply _ hx]; exact p.d_silent _ hx.1.1 ht
  d_far x hx ht := by rw [base_apply _ hx]; exact p.d_far _ hx.1.1 ht
  d_bound := (base_bound d).trans p.d_bound
  h_good := vert.good p.h_good
  h_low := by rw [← up_part, p.h_low, lzero]
  h_bound := (vert.norm h).trans p.h_bound
  h_travel := by
    rw [two_mul, ← vert.dt, ← vert.dz, ← ladd, ← ladd, ← two_mul]
    exact (vert.norm _).trans p.h_travel
  drift := by simp only [← up_mul, ← up_part, p.drift, two_mul, ladd, lsub, up_single]

private theorem small (p : Pilot d l h) (u) (hu : u ∈ qSlab.cap) :
    ‖TrigonometricField.pd u (base d)‖ < (‖emissionTimescale‖ * ‖K‖)⁻¹ := by
  have e : u.1.1 = t u • et + z u • ez := by
    change u.1.1 = u.1.1.1 • (1, 0) + u.1.1.2 • (0, 1)
    simp
  have db : ‖TrigonometricField.pd et d‖ ≤ (‖U‖ * ‖kd‖) * ‖emissionTimescale‖⁻¹ :=
    TrigonometricField.norm_le fun x hx =>
      ((p.d_emissionTimescale.rateAt (Panel.rate_emissionTimescale le_rfl) hx).mono_amp
        (by tfast) p.d_bound).pd.val
  have dz : ‖TrigonometricField.pd ez d‖ ≤ (‖U‖ * ‖kd‖) * ‖L‖⁻¹ :=
    TrigonometricField.norm_le fun x hx =>
      ((p.d_zL.rateAt (Panel.rate_z (by tfast)) hx).mono_amp (by tfast) p.d_bound).pd.val
  rw [pd_base, e, TrigonometricField.pd_add_dir,
    TrigonometricField.pd_smul_dir, TrigonometricField.pd_smul_dir]
  apply (base_bound _).trans_lt
  apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
  rw [norm_smul, norm_smul]
  exact max_lt ((mul_le_mul (Panel.t_cap hu) db (norm_nonneg _) (by tfast)).trans_lt (by tfast))
    ((mul_le_mul (Panel.z_cap hu) dz (norm_nonneg _) (by tfast)).trans_lt (by tfast))

/-- Besides lifting the `Pilot` itself, certify the drift for `InverseSweeps` sweeps
on the strip; in particular, check cap derivatives. -/
theorem drift (p : Pilot d l h) : InverseSweeps.Drift (base d) :=
  have r := pilot p
  ⟨r.d_real, r.d_nonneg, r.d_silent, r.d_bound, r.d_far,
    small p, r.d_emissionTimescale, r.d_zL, r.d_static⟩

theorem wake {w : Skt} (hw : DistantWake w) : DistantWake (up w) where
  good := vert.good hw.good
  sparse i x hx := by rw [up_apply _ _ hx]; exact hw.sparse i _ hx.1.1
  bound i x hx := by rw [up_apply _ _ hx]; exact hw.bound i _ hx.1.1

theorem tracks (hv : Tracks l h v) : Tracks (base l) (up h) (up v) where
  bound := (vert.norm v).trans hv.bound
  high := by
    rw [← up_part, ← lsub]; exact (vert.norm _).trans hv.high
  low := by
    obtain ⟨w, hw, n⟩ := hv.low
    refine ⟨_, wake hw, ?_⟩
    rw [← up_part, ← up_single, ← lsub, ← lsub]
    exact (vert.norm _).trans n

end Rise
end
end HarmonicTransfer.DetunedLane

end

end OAI.MathematicalPhysics.NavierStokes
