module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Symbol
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InverseSweeps.SweepConstruction


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology HarmonicTransfer.Frame
open scoped FastPack

variable [Scale]
open TrigonometricField
attribute [-simp] norm_cpowN

namespace Compact

/-- Retarded integration, inverting travel on fields silent at early times. -/
def ret : Qpkt →L[𝓒] Qpkt := InverseSweeps.op speedFld

namespace Sweep

open InverseSweeps

variable {f g : QFld} {x y : Coord} {w : Width} {i : Label} {M r : ℝ}

abbrev lift : QFld →L[𝓒] QFld := fld speedFld
abbrev stream : QFld →L[𝓒] QFld := adv speedFld

theorem flat : Flat speedFld where
  real := by ext x hx; simp [speedFld_apply hx]
  dt := pd_speed_zero snd_et
  dz := pd_speed_zero snd_ez
  small v hv := by
    rw [pd_speed]
    rw [norm_algebraMap']
    exact lt_of_le_of_lt (show ‖v.2‖ ≤ qBand.radius from hv.2) (by tfast)

theorem speed_unit (hx : x ∈ qSlab.dom) : ‖speedFld x‖ = 1 := by
  simpa [speedFld_apply hx] using norm_q hx

/-- A point y on the ray ending at x. -/
structure Back (x y : Coord) : Prop where
  end_mem : x ∈ qSlab.dom
  mem : y ∈ qSlab.dom
  le : t y ≤ t x
  axial : z y = z x + (t y - t x) * x.2
  speed : y.2 = x.2
  level : y.1.2 = x.1.2

namespace Back

theorem refl (hx : x ∈ qSlab.dom) : Back x x := ⟨hx, hx, le_rfl, by simp, rfl, rfl⟩

theorem of_ray (hx : x ∈ qSlab.dom) {s} (hs : s ∈ timeTile.dom) (hl : s ≤ t x) :
    Back x (ray speedFld x s) := by
  refine ⟨hx, ray_mem _ hx hs, by simpa, by simp [z_ray, speedFld_apply hx], by simp [ray], ?_⟩
  simp [ray, et_prod, ez_prod]

variable (h : Back x y)
include h

theorem earlier : z y ≤ z x := by
  rw [h.axial]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le)
    (qBand.pos h.end_mem.2).le)

theorem length : ‖z y - z x‖ ≤ ‖emissionTimescale‖ := by
  rw [h.axial, add_sub_cancel_left, norm_mul, norm_q h.end_mem, mul_one]
  exact um_sub (Time.norm_le (Panel.t_dom h.mem)) (Time.norm_le (Panel.t_dom h.end_mem))

theorem near (hz : ‖z x‖ ≤ ‖emissionTimescale‖) : ‖z y‖ ≤ ‖emissionTimescale‖ := um_pass h.length hz

theorem same (hz : ‖emissionTimescale‖ < ‖z x‖) : Same x y :=
  ⟨lt_max_of_lt_right (h.length.trans_lt hz), by simp [h.speed]⟩

theorem far (hz : ‖emissionTimescale‖ < ‖z x‖) : ‖emissionTimescale‖ < ‖z y‖ :=
  not_le.mp (fun hy => hz.not_ge (um_pass (um_symm h.length) hy))

theorem env (w) : envRate w y ≤ envRate w x := by
  have e : t y - z y / y.2 = t x - z x / x.2 := by
    rw [h.speed, h.axial, add_div, mul_div_cancel_right₀ _ (q_ne h.end_mem)]
    abel
  rw [envRate, envRate, e]
  apply max_le_max _ le_rfl
  by_cases a : Era (t x)
  · simp [eraRate, a, a.mono h.le]
  · rw [eraRate_of_not w a]
    exact eraRate_le ..

theorem radial (w) : R w y ≤ R w x := by
  rw [R, radialRate]
  split
  · rename_i g
    rw [R, radialRate, ite_eq_left ⟨g.1, g.2.trans_le h.earlier⟩]
    exact max_le_max le_rfl (min_le_min le_rfl (norm_mono g.2.le h.earlier))
  · exact rad_le ..

theorem upstream (w) (hz : ‖z x‖ ≤ ‖emissionTimescale‖) (hu : z x < 0) : χ w y ≤ χ w x := by
  have hy := h.earlier.trans_lt hu
  have le : ‖z x‖ ≤ ‖z y‖ := by
    simpa using norm_mono (neg_nonneg.mpr hu.le) (neg_le_neg h.earlier)
  classical
  rw [χ, xRate, χ, xRate, h.speed]
  apply max_le_max
  · change normalRate _ _ ≤ normalRate _ _
    rw [normal_upstream _ (h.near hz) (by simp [hy.not_gt]),
      normal_upstream _ hz (by simp [hu.not_gt]), phaseRate, phaseRate]
    trop [le]
  · simp [hz, h.near hz]

end Back

/-! Prove symbol preservation with the explicit solver, allowing the shorter
startup as well (for wake waves). -/

theorem solves : Solves speedFld lift := flat.solves

theorem patch (hf : Still f) (hx : x ∈ qSlab.dom)
    (h : ∀ y, Back x y → min ‖emissionTimescale‖ ‖z y‖ * ‖f y‖ ≤ M) :
    ‖lift f x‖ ≤ M := by
  have hp : 0 ≤ M := le_trans (by positivity) (h x (.refl hx))
  refine flat.ray_bound hf hx (speed_unit hx).ge hp fun s hs => h _ (.of_ray hx ?_ hs.2)
  exact Time.ordConnected.out Time.start_mem (Panel.t_dom hx) hs

theorem bound (hf : Still f) (hx : x ∈ qSlab.dom)
    (h : ∀ y, Back x y → ‖f y‖ ≤ M) :
    ‖lift f x‖ ≤ ‖emissionTimescale‖ * M :=
  patch hf hx fun y b => mul_le_mul (min_le_left ..) (h y b) (norm_nonneg _) (norm_nonneg _)

private theorem short (hf : Symbol w i f) (hs : Still f) : ShortIf (w.κ i) (lift f) := by
  intro x hx hz hk
  rw [← norm_le_zero_iff]
  exact patch hs hx (fun _ b => by rw [hf.far _ b.mem (b.far hz) hk]; simp)

private structure Comm (L : QFld → QFld) : Prop where
  silent {g : QFld} : Still g → Still (L g)
  eqn {g : QFld} (h : Still g) : L (lift g) = lift (L g)

namespace Comm

variable {L : QFld → QFld}

private theorem iterate (h : Comm L) (n) : Comm (L^[n]) := by
  induction n with
  | zero => exact ⟨fun g => g, fun _ => rfl⟩
  | succ n ih =>
    exact ⟨fun g => ih.silent (h.silent g), fun g => by
      rw [Function.iterate_succ_apply, h.eqn g, ih.eqn (h.silent g), Function.iterate_succ_apply]⟩

private theorem pass (h : Comm L) (hs : Still f) (hx : x ∈ qSlab.dom)
    (b : ∀ y, Back x y → Test L r f y M) : Test L r (lift f) x (‖emissionTimescale‖ * M) := by
  intro n
  rw [(h.iterate n).eqn hs, mul_assoc]
  exact bound ((h.iterate n).silent hs) hx (fun y hy => b y hy n)

end Comm

private theorem invariant (a : QFld) (ht : pd et a = 0) (hz : pd ez a = 0) : stream a = 0 := by
  rw [stream, adv_eq, dt, dz, ht, hz, mul_zero, add_zero]

private theorem pd_q_speed : pd eQ speedFld = 1 := by simp [pd_speed]

private theorem adv_fc (c) : stream (fconst c) = 0 :=
  invariant _ (pd_fc ..) (pd_fc ..)

private theorem comm_pd (v) (hv : pd v speedFld = 0) (c) (hc : stream c = 0) :
    Comm (fun f => pd v f - c * f) where
  silent h := (h.pd _).sub (h.mul _)
  eqn h := by
    rw [map_sub, solves.mul hc h, solves.pd_comm hv h]

private theorem e_comm (w i) : Comm (E w i) := comm_pd _ flat.dz _ (adv_fc _)

private theorem j_comm (i) : Comm (J i) := by
  unfold J
  simpa only [neg_mul, sub_neg_eq_add] using
    comm_pd _ flat.dt (-fconst (iw i)) (by rw [map_neg, adv_fc, neg_zero])

private theorem x_comm (i) : Comm (X i) :=
  comm_pd _ flat.dz _ (by
    rw [stream, adv_mul, adv_fc, invariant _ (pd_inv_zero snd_et) (pd_inv_zero snd_ez)]
    simp)

private theorem space (hf : Symbol w i f) (hs : Still f) : EA w i (envRate w) (lift f) :=
  ⟨_, fun _ hx => rate_E.mpr ((e_comm w i).pass hs hx
    fun _ b => (hf.E_norm b.mem).mono (env_pos ..).le (b.env w))⟩

private theorem time (hf : Symbol w i f) (hs : Still f) : TSlow w i (lift f) :=
  ⟨_, fun _ hx => rate_J.mpr ((j_comm i).pass hs hx fun _ b =>
    sharp_J hf.t b.mem le_rfl fun _ _ _ => norm_apply_le ..)⟩

theorem stream_terms (i f) (hx : x ∈ qSlab.dom) :
    stream f x = J i f x + x.2 * X i f x := by
  rw [q_mul_X hx, stream, adv_eq, TrigonometricField.add_apply,
    TrigonometricField.mul_apply, speedFld_apply hx]
  change _ = pd et f x + iw i * f x + _
  rw [add_assoc, add_sub_cancel]

/-! ## Free rate -/

private theorem downstream (hf : Symbol w i f) (hs : Still f)
    (hx : x ∈ qSlab.dom) (hz : ‖z x‖ ≤ ‖emissionTimescale‖) (hd : 0 ≤ z x) :
    Test (X i) (χ w x) (lift f) x (‖emissionTimescale‖ * ‖f‖) := by
  intro n
  induction n generalizing x with
  | zero => simpa using bound hs hx fun _ _ => norm_apply_le ..
  | succ n ih =>
    let g := (X i)^[n] f
    have c := (x_comm i).iterate n
    have sg : Still g := c.silent hs
    have hg : Symbol w i g :=
      MapsTo.iterate (s := {h | Symbol w i h}) (fun _ => Symbol.free) n hf
    have v := (sharp_J (time hg sg) hx (x_time w hz hd x.2)
      (M := ‖emissionTimescale‖ * ‖f‖ * χ w x ^ n) fun s _ hy => by
        have e : z (x + s • et) = z x := by simp
        rw [show lift g = _ from (c.eqn hs).symm]
        simpa only [χ, e, show (x + s • et).2 = x.2 by simp] using
          ih hy (by rwa [e]) (by rwa [e])).first
    have a : ‖stream (lift g) x‖ ≤ ‖f‖ * χ w x ^ n := by
      rw [stream, solves.adv_apply sg]
      exact hf.X_norm hx n
    rw [stream_terms i _ hx] at a
    rw [Function.iterate_succ_apply', c.eqn hs, pow_succ]
    trop [v, a, norm_q hx, phase_near hz, phase_le_x w (z x) x.2,
      pow_nonneg (x_pos w (z x) x.2).le n]

private theorem free (hf : Symbol w i f) (hs : Still f) : XA w i (lift f) := by
  refine ⟨‖emissionTimescale‖ * ‖f‖, fun x hx => (rate_X (short hf hs).live).mpr ?_⟩
  rcases le_or_gt ‖z x‖ ‖emissionTimescale‖ with hz | hz
  · rcases le_or_gt 0 (z x) with hd | hd
    · exact downstream hf hs hx hz hd
    · exact (x_comm i).pass hs hx fun _ b =>
        (hf.X_norm b.mem).mono (x_pos ..).le (b.upstream w hz hd)
  · exact (x_comm i).pass hs hx fun _ b =>
      (hf.X_norm b.mem).mono (x_pos ..).le ((b.same hz).xEq w).le

/-! ## Radial rate, through transport distance -/

private theorem pre_Y (h : Still f) : Still (Y 1 f) :=
  ((h.pd _).mul _).add ((h.pd _).mul _)

private theorem stream_Y (f) (hx : x ∈ qSlab.dom) (hz : ‖z x‖ ≤ ‖emissionTimescale‖) :
    stream (Y 1 f) x = Y 1 (stream f) x := by
  have ha : adv speedFld zFld x = speedFld x := by simp [adv_eq, dt, dz, pd_zFld hx hz]
  have q : adv speedFld speedFld = 0 := invariant _ flat.dt flat.dz
  simp only [Y, show rconst 1 = 1 by simp [rconst], one_mul, stream, map_add, adv_mul,
    adv_pd, q, pd_speed_zero snd_ez, pd_q_speed, zero_mul, sub_zero, zero_add,
    TrigonometricField.add_apply, TrigonometricField.mul_apply, TrigonometricField.sub_apply, dz, ha]
  rw [mul_sub, ← add_sub_assoc, add_assoc, add_sub_cancel_left]

private theorem comm_Y (hs : Still f) (hx : x ∈ qSlab.dom) (hz : ‖z x‖ ≤ ‖emissionTimescale‖) :
    Y 1 (lift f) =ᶠ[𝓝 x] lift (Y 1 f) := by
  let g := stream (Y 1 (lift f))
  have h := pre_Y (solves.still hs)
  have eq : lift g = Y 1 (lift f) := solves.adv_left h
  rw [← eq]
  filter_upwards [ev_dom hx, ev_near hz] with y hy hv
  apply sub_eq_zero.mp
  rw [← TrigonometricField.sub_apply, ← map_sub, ← norm_le_zero_iff]
  apply patch ((h.adv speedFld).sub (pre_Y hs)) hy
  intro u b
  rw [TrigonometricField.sub_apply, stream_Y _ b.mem (b.near hv), stream, solves.adv_apply hs]
  simp

private theorem level (hf : Symbol w i f) (hs : Still f)
    (hx : x ∈ qSlab.dom) (hz : ‖z x‖ ≤ ‖emissionTimescale‖) (n)
    (b : ∀ y ∈ qSlab.dom, ‖z y‖ ≤ ‖emissionTimescale‖ → R w y ≤ R w x → ‖f y‖ ≤ M) :
    Level x (R w x) (‖emissionTimescale‖ * M) n (lift f) := by
  induction n generalizing f M with
  | zero => exact .init (bound hs hx fun _ e => b _ e.mem (e.near hz) (e.radial w))
  | succ n ih =>
    apply (ih hf hs b).step hx (rad_one ..).le
    rw [mode_near hz, mul_assoc]
    refine (ih (hf.euler 1) (pre_Y hs) ?_).congr hx (comm_Y hs hx hz)
    intro y hy h r
    have c : LocalBd y f M := fun _ hu s =>
      b _ hu (s.shell.near.mpr h) ((s.rEq w).trans_le r)
    rw [← mode_near h, Y_at hy]
    exact ((hf.rad.of_local hy c).mono (rad_pos ..).le r le_rfl).pd.val

/-! ## Far-field radial (ordinary speed) rate -/

private theorem far_rate (hx : x ∈ qSlab.dom) (hz : ‖emissionTimescale‖ < ‖z x‖) :
    RateAt (radial x) r f x M ↔ RateAt eQ r f x M := by
  rw [radial_eq, arm, ite_eq_right hz.not_ge, zero_smul, zero_add]
  constructor
  · intro h
    simpa only [norm_inv, inv_one, one_mul, inv_smul_smul₀ (q_ne hx), norm_q hx]
      using h.smul_dir x.2⁻¹
  · intro h
    simpa [norm_q hx] using h.smul_dir x.2

private theorem q_comm (f) (n : ℕ) :
    stream (pdn eQ (n + 1) f) =
      pdn eQ (n + 1) (stream f) - (n + 1) • dz (pdn eQ n f) := by
  unfold stream dz
  induction n with
  | zero =>
    simp [pdn_succ', adv_pd, pd_q_speed, dz]
  | succ n ih =>
    simp only [pdn_succ' _ (n + 1), adv_pd, pd_q_speed, one_mul, ih, map_sub, map_nsmul, dz,
      pd_comm eQ ez, sub_sub]
    rw [succ_nsmul _ (n + 1), ← pdn_succ' _ n]

private theorem far_bound (hf : Symbol w i f) (hs : Still f) (ho : Label.ω i = 0)
    (hx : x ∈ qSlab.dom) (hz : ‖emissionTimescale‖ < ‖z x‖) :
    RateAt eQ (R w x) (lift f) x (‖emissionTimescale‖ * ‖f‖) := by
  intro n
  induction n generalizing x with
  | zero => simpa using bound hs hx fun _ _ => norm_apply_le ..
  | succ n ih =>
    have fr : Rate ez (χ w) (lift f) := by simpa [XA, chirp_one ho] using free hf hs
    have rn : Rate ez (χ w) (pdn eQ n (lift f)) := fr.pdn (ok_x w) _ _
    have p := (solves.still hs).pdn eQ (n + 1)
    rw [← solves.adv_left p, mul_assoc]
    apply bound (p.adv _) hx
    intro y b
    have far := b.far hz
    have d : ‖pd ez (pdn eQ n (lift f)) y‖ ≤ ‖emissionTimescale‖ * ‖f‖ * R w y ^ n * χ w y := by
      apply (rn.promote (ok_x w) b.mem _).pd.val
      intro a ha hu
      have s := Same.zStep (phase_le_x ..) ha.le
      rw [← s.rEq w]
      exact ih hu (not_le.mp (s.shell.near.not.mpr far.not_ge))
    rw [χ, x_far _ far] at d
    rw [q_comm, stream, solves.adv_apply hs, TrigonometricField.sub_apply, ← (b.same hz).rEq w]
    refine um_sub ((far_rate b.mem far).mp (hf.rad.at_norm b.mem) (n + 1)) ?_
    rw [← Nat.cast_smul_eq_nsmul 𝓒, TrigonometricField.smul_apply, pow_succ]
    trop [d, normal_far_pay w far.le, normal_pos w (z y), pow_nonneg (rad_pos w (z y)).le n,
      rad_pos w (z y)]

theorem kept (hf : Symbol w i f) (hs : Still f) : Symbol w i (lift f) := by
  refine ⟨time hf hs, space hf hs, short hf hs, free hf hs,
    ‖emissionTimescale‖ * ‖f‖, fun x hx => ?_⟩
  rcases le_or_gt ‖z x‖ ‖emissionTimescale‖ with hz | hz
  · exact fun n => level hf hs hx hz n fun _ _ _ _ => norm_apply_le ..
  by_cases ho : Label.ω i = 0
  · exact (far_rate hx hz).mpr (far_bound hf hs ho hx hz)
  · exact RateAt.congr hx hx ((short hf hs).live.ev hx hz ho)
      (RateAt.zero.mono_amp (rad_pos ..).le (by positivity))

abbrev eY : Coord := ((0, 1), 0)

end Sweep

open Sweep

theorem ret_law : InverseSweeps.FlatLaw speedFld := Sweep.flat.law

theorem ret_bound {f} (hs : Packet.Silent f) {i x} (hx : x ∈ qSlab.dom) {M}
    (h : ∀ x' ∈ qSlab.dom, z x' ≤ z x → x'.2 = x.2 → x'.1.2 = x.1.2 →
      min ‖emissionTimescale‖ ‖z x'‖ * ‖f i x'‖ ≤ M) :
    ‖ret f i x‖ ≤ M :=
  Sweep.patch (hs _).still hx (fun y b => h y b.mem b.earlier b.speed b.level)

theorem star_ret (f) : star (ret f) = ret (star f) := ret_law.star_eq f
theorem ret_right {f} (hs : Packet.Silent f) : travel (ret f) = f := ret_law.right hs
theorem ret_left {f} (hs : Packet.Silent f) : ret (travel f) = f := ret_law.left hs

theorem dy_ret {p : Qpkt} (hs : Packet.Silent p) :
    Packet.pd eY (ret p) = ret (Packet.pd eY p) :=
  Pack.ext fun j => solves.pd_comm (pd_speed_zero rfl) (hs j).still

/-! ## Derivative and detuning estimates -/

variable {w : Width} {p : Qpkt} {i : Label} {x : Coord} {M : ℝ}

theorem travel_coeff (p i) : travel p i = stream (p i) := by
  rw [travel_apply, Pack.add_apply, speed, Pack.single_mul_apply, sub_zero]
  rfl

theorem min_narrow (x) :
    min Width.narrow.zMax (χ .narrow x) ≤ zRate .narrow (z x) := by
  rw [χ, x_narrow, normalRate, phaseRate, zRate]
  trop [Width.narrow.zMax_pos, Width.narrow.le_zNum (z x), Width.narrow.le_zFar]

def SmallShift (w : Width) (x y : Coord) : Prop :=
  ∃ s a : 𝓡, ‖s‖ < w.zMax⁻¹ ∧ ‖a‖ < w.zMax⁻¹ ∧ y = x + s • et + a • ez

theorem gain_near (hp : CompactSym w p) (hx : x ∈ qSlab.dom)
    (hr : w.zMax < ‖detune w i x.2‖)
    (h : ∀ y ∈ qSlab.dom, SmallShift w x y → ‖travel p i y‖ ≤ M) :
    ‖detune w i x.2‖ * ‖p i x‖ ≤ M := by
  have hv := inv_pos_of_pos w.zMax_pos
  have px : SmallShift w x x := ⟨0, 0, by simpa using hv, by simpa using hv, by simp⟩
  rw [mul_comm]
  apply absorb_detune (SmallShift w x) (coarse_E (hp i).z) (ok_coarse w) hx px _ _ hr
    ((norm_nonneg _).trans (h x hx px))
  · intro A ha b y hy py
    have ht := (sharp_J (hp i).t hy (show w.tRate ≤ w.zMax by cases w <;> tfast)
      fun s hs hu => b _ hu (by
        obtain ⟨t, a, ht, ha, rfl⟩ := py
        exact ⟨t + s, a, um_add_lt ht hs, ha, by rw [add_right_comm, add_smul, add_assoc x]⟩)).first
    have k := h y hy py
    rw [travel_coeff, stream_terms i _ hy] at k
    trop [k, ht, norm_q hy]
  · rintro _ _ ⟨_, _, _, _, rfl⟩
    exact ⟨le_rfl, by simp⟩
  · rintro _ _ ⟨t, a, ht, ha, rfl⟩ s hs
    exact ⟨t, a + s, ht, um_add_lt ha hs, by rw [add_smul, add_assoc]⟩

end Compact

open Compact

theorem Packet.Silent.ret {f} (hf : Packet.Silent f) : Packet.Silent (ret f) :=
  ret_law.silent hf

namespace CompactSym

variable {w : Width} {p : Qpkt}

theorem ret (hp : CompactSym w p) (hs : Packet.Silent p) :
    CompactSym w (ret p) := fun i => Sweep.kept (hp i) (hs i).still

theorem dz_est (hp : CompactSym w p) {i x} (hx : x ∈ qSlab.dom) {M}
    (h : ∀ u, ‖u - z x‖ < w.zMax⁻¹ → ‖p i (setZ x u)‖ ≤ M) :
    ‖Packet.dz p i x - cI * w.κ i * p i x‖ ≤ w.zMax * M := by
  rw [mul_comm _ M]
  exact (sharp_E (coarse_E (hp i).z) (ok_coarse w) hx le_rfl fun s hs =>
    by simpa only [setZ, add_sub_cancel_right] using h (s + z x) (by simpa)).first

theorem dz_zero_est (hp : CompactSym .narrow p) {x} (hx : x ∈ qSlab.dom) :
    ‖Packet.dz p 0 x‖ ≤ zRate .narrow (z x) * ‖p‖ := by
  obtain ⟨_, hz, hu, _⟩ := symbol_0_iff.mp (hp 0)
  have ze := (sharpen hz (ok_env _) hx (env_le ..) fun _ _ _ => Packet.norm_at_le ..).pd.val
  have ue := (sharpen hu (ok_x _) hx le_rfl fun _ _ _ => Packet.norm_at_le ..).pd.val
  rw [mul_comm]
  change ‖TrigonometricField.pd ez (p 0) x‖ ≤ _
  rcases min_le_iff.mp (min_narrow x) with h | h
  · exact ze.trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  · exact ue.trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

theorem gain (hp : CompactSym w p) {i x} (hx : x ∈ qSlab.dom)
    (hr : w.zMax < ‖w.κ i * x.2 - Label.ω i‖) {M}
    (h : ∀ s ∈ timeTile.dom, ∀ u, ‖u - z x‖ < w.zMax⁻¹ →
      ‖travel p i (setZ (setT x s) u)‖ ≤ M) :
    ‖w.κ i * x.2 - Label.ω i‖ * ‖p i x‖ ≤ M := by
  apply gain_near hp hx hr
  rintro _ hy ⟨s, a, _, ha, rfl⟩
  have ht : Frame.t x + s ∈ timeTile.dom := by simpa using Panel.t_dom hy
  rw [show x + s • et + a • ez = setZ (setT x (Frame.t x + s)) (z x + a) by simp [setT, setZ]]
  exact h _ ht _ (by simpa)

theorem frozen_gain (hp : CompactSym w p) {i x} (hx : x ∈ qSlab.dom)
    (hr : w.zMax < ‖w.κ i * x.2 - Label.ω i‖) {M}
    (h : ∀ u, ‖u - z x‖ < w.zMax⁻¹ →
      ‖x.2 * Packet.dz p i (setZ x u) - cI * Label.ω i * p i (setZ x u)‖ ≤ M) :
    ‖w.κ i * x.2 - Label.ω i‖ * ‖p i x‖ ≤ M := by
  have hv := inv_pos_of_pos w.zMax_pos
  rw [mul_comm]
  let R (y) := ∃ a : 𝓡, ‖a‖ < w.zMax⁻¹ ∧ y = x + a • ez
  have px : R x := ⟨0, by simpa using hv, by simp⟩
  have speed (y) (e : R y) : y.2 = x.2 := by obtain ⟨_, _, rfl⟩ := e; simp
  apply absorb_detune R (coarse_E (hp i).z) (ok_coarse w) hx px
    (fun _ _ e => ⟨le_rfl, speed _ e⟩) _ hr
    ((norm_nonneg _).trans (h (z x) (by simpa using hv)))
  · intro _ _ _ y hy e
    refine le_max_of_le_left ?_
    suffices v : ‖y.2 * Compact.X i (p i) y‖ ≤ M by trop [v, norm_q hy]
    rw [q_mul_X hy, speed y e]
    obtain ⟨a, ha, rfl⟩ := e
    simpa only [setZ, add_sub_cancel_right] using! h (a + z x) (by simpa)
  · rintro _ _ ⟨a, ha, rfl⟩ s hs
    exact ⟨a + s, um_add_lt ha hs, by rw [add_smul, add_assoc]⟩

end CompactSym
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
