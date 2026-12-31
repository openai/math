module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DampingInCompactSpeedTransport
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CostPatch
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Derivative

/-!
# Issuing bills for compact-speed derivatives

Turn patch value bounds into point derivative bounds, then package in
the weighted costs of the bill. Also: weighted retarded estimates; on
charged waves, use small detuning outside the central strip to compare
the startup clock along the transport ray.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology HarmonicTransfer.Frame Compact
open scoped FastPack

variable [Scale]
attribute [-simp] norm_cpowN

namespace Compact

@[expose] public section

abbrev rightRate (w : Width) (z : 𝓡) : ℝ :=
  if w = .wide then 1 else zGain z

/-- Costs on a patch at axial center `z`. See `Packet.WOver.bill`. -/
structure Bill (w : Width) (f : Qpkt) (u : Coord → Wt) (R : Set Coord)
    (z : 𝓡) (c : Cost) : Prop where
  dt : Packet.WOver (Packet.dt f) u R ((Cost.mk w.tRate ‖kd‖ ‖K‖).had c)
  dz : Packet.WOver (Packet.dz f) u R ((Cost.mk 1 ‖kd‖ ‖K‖).had c)
  travel : Packet.WOver (travel f) u R ((Cost.mk 1 ‖kd‖ ‖K‖).had c)
  Tz : Packet.WOver (Tz f) u R ((Cost.mk 1 ‖kd‖ ‖K‖).had c)
  Ta : Packet.WOver (Ta f) u R c
  Tz_right (hz : ZRight ‖Bw‖ z) : Packet.WOver (Compact.Tz f) u R (rightRate w z • c)
  Ta_right (hz : ZRight ‖Bw‖ z) : Packet.WOver (Compact.Ta f) u R (rightRate w z • c)
  travel_right (hz : ZRight ‖B‖ z) : Packet.WOver (Compact.travel f) u R (rightRate w z • c)
  dz_far (hz : Real.exp (0.95 * Ex.P) < ‖z‖) :
    Packet.WOver (Packet.dz f) u R (Real.exp (-0.9 * Ex.P) • c)

end

namespace Fare

open TrigonometricField

/-!
## Compact-speed derivative bounds on patches: point estimates

Optimize axial derivative by the two gauges. On outgoing beams,
the rapid part is compensated in the conservative derivatives by
speed differentiation of the phase (with pitch matching on narrow
symbols). For the remainder, apply speed interpolation to the
*unchirped flux*.
-/

variable {x y : Coord} {a : 𝓡} {w : Width} {p : Qpkt} {i : Label} {M r : ℝ}

abbrev cut (w : Width) (x : Coord) (i : Label) : ℝ :=
  min (χ w x) (max 1 ‖detune w i x.2‖)

/-- Local information available from patch bounds. -/
structure Ticket (w : Width) (p : Qpkt) (i : Label) (x : Coord) (M : ℝ) : Prop where
  mem : x ∈ qSlab.dom
  sym : Symbol w i (p i)
  value : ‖p i x‖ ≤ M
  time : ‖J i (p i) x‖ ≤ w.tRate * M
  axial : ‖X i (p i) x‖ ≤ M * cut w x i
  speed : ∀ s : 𝓡, ‖s‖ < ‖B‖⁻¹ → x + s • eQ ∈ qSlab.dom → ‖p i (x + s • eQ)‖ ≤ M

/-! ## General charges -/

theorem iw_norm (i) : ‖iw i‖ = ‖Label.ω i‖ := by simp [iw, norm_mul]

theorem iw_zero_out (hx : x ∈ qSlab.dom) (hz : ‖emissionTimescale‖ < ‖z x‖) {f} (hf : Symbol w i f) :
    iw i * f x = 0 := by
  by_cases ho : Label.ω i = 0
  · simp [iw, ho]
  · rw [hf.live _ hx hz ho, mul_zero]

def swift (i : Label) (x : Coord) := iw i * invFld x

theorem norm_swift (i) (hx : x ∈ qSlab.dom) : ‖swift i x‖ = ‖Label.ω i‖ := by
  rw [swift, norm_mul, iw_norm, inv_at hx, norm_algebraMap', norm_inv, norm_q hx, inv_one, mul_one]

theorem axial_eq (p : Qpkt) (i x) : Packet.dz p i x = X i (p i) x + swift i x * p i x := by
  change _ = Packet.dz p i x - _ + _
  exact (sub_add_cancel ..).symm

namespace Ticket

variable (h : Ticket w p i x M)
include h

theorem nn : 0 ≤ M := (norm_nonneg _).trans h.value

theorem x_pay (hc : cut w x i ≤ r) : ‖X i (p i) x‖ ≤ r * M :=
  h.axial.trans ((mul_comm ..).trans_le (mul_le_mul_of_nonneg_right hc h.nn))

theorem dz_pay (hc : cut w x i ≤ r) (ho : ‖Label.ω i‖ ≤ r) :
    ‖Packet.dz p i x‖ ≤ r * M := by
  rw [axial_eq]
  trop [h.x_pay hc, h.value, norm_swift i h.mem, ho, h.nn]

theorem ride (hc : cut w x i ≤ r) (ht : w.tRate ≤ r) :
    ‖travel p i x‖ ≤ r * M := by
  rw [travel_coeff, Sweep.stream_terms i _ h.mem]
  trop [h.x_pay hc, norm_q h.mem, ht, w.tRate_pos, h.time, h.nn]

theorem dz_outer (hz : ‖emissionTimescale‖ < ‖z x‖) (hc : cut w x i ≤ r) :
    ‖Packet.dz p i x‖ ≤ r * M := by
  rw [axial_eq, swift, mul_right_comm, iw_zero_out h.mem hz h.sym, zero_mul, add_zero]
  exact h.x_pay hc

end Ticket

/-! ## Overlap consequences beyond B -/

theorem strong (hz : ‖B‖ < ‖z x‖) {f} (hf : Symbol .narrow i f)
    (hx : x ∈ qSlab.dom) (he : f x ≠ 0) :
    ‖detune .narrow i x.2‖ < 1 :=
  (hf.overlap hx he).trans_lt (max_lt (by tfast) (phase_small hz))

theorem weak_overlap (hz : ‖B‖ < ‖z x‖) {f} (hf : Symbol w i f)
    (hx : x ∈ qSlab.dom) (he : f x ≠ 0) :
    ‖detune .narrow i x.2‖ ≤ 1 := by
  exact um_pass (um_symm (w.detuning_gap i (norm_q hx).le))
    ((hf.overlap hx he).trans (max_le w.zMax_le (phase_small hz).le))

def turn (i : Label) (x : Coord) := pitchFld x * iw i

namespace Ticket

variable (h : Ticket w p i x M)
include h

theorem pitch_match (hw : w = .narrow) (hz : ‖B‖ < ‖z x‖) (he : p i x ≠ 0) :
    turn i x = Label.im i := by
  subst w
  rw [turn, iw, pitchFld, snd_apply _ h.mem, mul_left_comm, Label.im_eq,
    pitchOk.twine i h.mem.2 (strong hz h.sym h.mem he)]

theorem turn_size (hz : ‖B‖ < ‖z x‖) (he : p i x ≠ 0) :
    ‖turn i x‖ ≤ 1 := by
  rw [turn, pitchFld, snd_apply _ h.mem, norm_mul, iw_norm]
  apply pitch_resonant i h.mem.2
  exact um_pass (Width.wide.detuning_gap i (norm_q h.mem).le) (weak_overlap hz h.sym h.mem he)

end Ticket

/-! ## Conservative fluxes -/

def lever (x : Coord) := (z x : 𝓒) * invFld x * dampFld x

theorem norm_lever (hx : x ∈ qSlab.dom) : ‖lever x‖ ≤ 1 := by
  rw [lever, inv_at hx]
  trop [norm_damp_apply hx, norm_q hx]

theorem Ticket.neutralize (h : Ticket w p i x M) (hz : ZRight ‖Bw‖ (z x)) :
    iw i * (1 - lever x) * p i x = 0 := by
  by_cases he : p i x = 0
  · simp [he]
  by_cases hl : i.low
  · simp [iw, hl.ω_eq]
  have ht : ‖z x‖ ≤ ‖emissionTimescale‖ := le_of_not_gt fun hs =>
    he (h.sym.live _ h.mem hs (mt Label.ω_eq_zero.mp hl))
  have hs : 1 < ‖Label.ω i‖ := by
    rw [← Width.norm_κ_wide]
    exact Width.wide.one_lt_norm_κ hl
  have d : ‖Label.k i * x.2 - Label.ω i‖ ≤ 1 :=
    weak_overlap (lt_trans (by tfast) hz.1) h.sym h.mem he
  have hq : x.2 ∈ Icc (9 / 10) (21 / 10) := by
    by_contra hn
    rw [Label.detuned hn i] at d
    exact hs.not_ge ((le_max_right ..).trans d)
  have e : lever x = 1 := by
    rw [lever, inv_at h.mem, damp_eq h.mem hz.2 hz.1 ht hq,
      ← map_mul, ← map_mul, ← div_eq_mul_inv, div_mul_div_cancel₀ (q_ne h.mem),
      div_self hz.2.ne', map_one]
  rw [e, sub_self, mul_zero, zero_mul]

def leak (i : Label) (g : QFld) (x : Coord) :=
  pd eQ g x + iw i * z x * invFld x ^ 2 * g x

theorem leak_cost {g} (hg : Symbol w i g) (hx : x ∈ qSlab.dom)
    (h : ∀ s : 𝓡, ‖s‖ < ‖B‖⁻¹ → x + s • eQ ∈ qSlab.dom → ‖g (x + s • eQ)‖ ≤ M) :
    ‖leak i g x‖ ≤ M * Rq w x := by
  have k := (sharpen hg.unchirp_q (ok_speed w) hx le_rfl
    (fun s hs hy => (norm_unchirp ..).trans_le (h s (hs.trans_le (inv_anti₀ Zone.bp'
      ((rad_le ..).trans (radial_le_q ..)))) hy))).pd.val
  rw [chirp_diff hg.live, fee_speed, norm_unchirp, TrigonometricField.add_apply, mul_apply, mul_apply,
    show fconst (iw i) x = iw i from rfl, mul_apply] at k
  unfold leak
  rw [sq] at *
  rcases le_or_gt ‖z x‖ ‖emissionTimescale‖ with hz | hz
  · rw [zFld_at hx hz, mul_apply, ← mul_assoc (iw i)] at k
    exact k
  · rw [mul_assoc (iw i), mul_right_comm, iw_zero_out hx hz hg]
    rw [mul_right_comm (iw i), iw_zero_out hx hz hg] at k
    simpa using k

def fluxZ (f : QFld) := dampFld * f
def fluxA (f : QFld) := dampFld * speedFld * pitchFld * f

theorem axial_charge (p i x) :
    Tz p i x = X i (p i) x + swift i x * (1 - lever x) * p i x
      + leak i (fluxZ (p i)) x := by
  rw [Tz_apply, Pack.add_apply, TrigonometricField.add_apply, axial_eq]
  change _ + pd eQ ((damp * p) i) x = _
  rw [damp, Pack.single_mul_apply, sub_zero, leak, fluxZ, mul_apply, swift, lever]
  ring

theorem angular_charge (p i x) :
    Ta p i x = (Label.im i - turn i x * lever x) * p i x + leak i (fluxA (p i)) x := by
  rw [Ta_apply, Pack.add_apply, TrigonometricField.add_apply]
  change Label.im i * p i x + pd eQ ((damp * speed * pitch * p) i) x = _
  rw [damp, speed, pitch, Pack.single_mul_single, add_zero, Pack.single_mul_single, add_zero,
    Pack.single_mul_apply, sub_zero, leak, fluxA, mul_apply, mul_apply, mul_apply, turn, lever]
  have e : speedFld x * invFld x = 1 := by rw [← mul_apply, speed_inv, one_apply]
  linear_combination
    -(iw i * z x * invFld x * dampFld x * pitchFld x * p i x) * e

/-! ## Active side (right of B) -/

theorem right_pos (w a) : 0 < rightRate w a := by
  unfold rightRate; split
  · exact zero_lt_one
  · exact zGain_pos a

public theorem right_unit (w a) : rightRate w a ≤ 1 := by
  unfold rightRate; split
  · exact le_rfl
  · exact zGain_le a

theorem right_time (w a) : w.tRate ≤ rightRate w a := by
  cases w
  · exact le_trans (by tfast) (zGain_lower a)
  · change _ ≤ 1
    tfast

theorem right_of_damp (hx : x ∈ qSlab.dom) (hd : dampFld x ≠ 0) :
    ZRight ‖B‖ (z x) := by
  have h := (damp_support hx hd).1
  have hp : 0 < Bw := cpowN_pos _
  exact ⟨lt_of_lt_of_le (by tfast) (norm_mono hp.le h), hp.trans_le h⟩

theorem cut_right (w i) (hz : ZRight ‖B‖ (z x)) : cut w x i ≤ rightRate w (z x) := by
  apply min_le_of_left_le
  have phase : phaseRate (z x) ≤ rightRate w (z x) := by
    unfold rightRate; split
    · exact (phase_small hz.1).le
    · unfold phaseRate zGain zSpan; trop [hz.1]
  have axial : zRate w (z x) ≤ rightRate w (z x) := by
    cases w
    · exact zRate_narrow_le_zGain _
    · exact (zRate_le ..).trans Width.wide.zMax_le
  rw [χ, xRate]
  split <;> trop [phase, axial, right_time w (z x), right_pos w (z x)]

theorem speed_limit (w) (hz : ZRight ‖B‖ (z x)) :
    Rq w x ≤ ‖z x‖ * rightRate w (z x) := by
  rw [Rq, q_downstream w hz.2.le, radialRate]
  cases w
  · rw [ite_eq_right (by simp)]
    change _ ≤ _ * zGain _
    unfold zGain zSpan
    trop [hz.1]
  · rw [ite_eq_left ⟨rfl, hz.2⟩]
    change _ ≤ _ * 1
    trop [hz.1]

theorem damp_pay (w) (hy : y ∈ qSlab.dom) (hz : z y = z x) :
    ‖dampFld y‖ ≤ rightRate w (z x) / Rq w x := by
  have u := right_pos w (z x)
  have v : 0 < Rq w x := q_pos ..
  by_cases h : dampFld y = 0
  · rw [h, norm_zero]
    positivity
  have a := right_of_damp hy h
  have b := norm_damp_apply hy
  rw [hz] at a b
  trop [u, v, a.1, b, speed_limit w a]

theorem pitch_unit : ‖pitchFld‖ ≤ 1 := by
  simpa only [pitch, Pack.norm_single] using norm_pitch

theorem pitch_sym : Symbol w 0 pitchFld := by
  simpa only [pitch, Pack.single_self] using compact_pitch (w := w) 0

namespace Ticket

variable (h : Ticket w p i x M)
include h

theorem leaks :
    ‖leak i (fluxZ (p i)) x‖ ≤ rightRate w (z x) * M ∧
    ‖leak i (fluxA (p i)) x‖ ≤ rightRate w (z x) * M := by
  have hd := Attenuation.sym_d (w := w)
  have pay : rightRate w (z x) / Rq w x * M * Rq w x = rightRate w (z x) * M := by
    rw [mul_right_comm, div_mul_cancel₀ _ (q_pos ..).ne']
  have d {s : 𝓡} := fun hy => damp_pay w (y := x + s • eQ) (x := x) hy
    (by rw [map_add, map_smul, z_eQ, smul_zero, add_zero])
  rw [← pay]
  constructor
  · unfold fluxZ
    refine leak_cost (hd.mul_left h.sym) h.mem ?_
    intro s hs hy
    rw [mul_apply]
    trop [d hy, h.speed s hs hy, h.nn]
  · unfold fluxA
    refine leak_cost (((hd.mul_left .speed).mul_left pitch_sym).mul_left h.sym) h.mem ?_
    intro s hs hy
    rw [mul_apply, mul_apply, mul_apply]
    trop [d hy, h.speed s hs hy, h.nn, Sweep.speed_unit hy,
      (norm_apply_le pitchFld (x + s • eQ)).trans pitch_unit]

theorem tz_pay (hc : cut w x i ≤ r)
    (hr : 1 ≤ r) (ho : ‖Label.ω i‖ ≤ r) : ‖Tz p i x‖ ≤ r * M := by
  rw [axial_charge]
  trop [h.x_pay hc, h.leaks.1, h.nn, right_pos w (z x), right_unit w (z x), hr, ho,
    norm_swift i h.mem, norm_lever h.mem, h.value]

theorem ta_pay : ‖Ta p i x‖ ≤ M := by
  rw [angular_charge]
  have k := h.leaks.2.trans (mul_le_of_le_one_left h.nn (right_unit ..))
  by_cases he : p i x = 0
  · rw [he, mul_zero, zero_add]; exact k
  by_cases hd : dampFld x = 0
  · rw [lever, hd, mul_zero, mul_zero, sub_zero]
    exact um_add ((Label.norm_im_smul_le i (p i x)).trans h.value) k
  have hz := right_of_damp h.mem hd
  trop [k, h.value, Label.norm_im_le i, h.turn_size hz.1 he, norm_lever h.mem]

theorem tz_wake (hz : ZRight ‖Bw‖ (z x)) :
    ‖Tz p i x‖ ≤ rightRate w (z x) * M := by
  rw [axial_charge, swift, mul_right_comm (iw i), mul_right_comm (_ * _),
    h.neutralize hz, zero_mul, add_zero]
  have hz' : ZRight ‖B‖ (z x) := hz.mono (by tfast)
  exact um_add (h.x_pay (cut_right w i hz')) h.leaks.1

theorem ta_wake (hz : ZRight ‖Bw‖ (z x)) :
    ‖Ta p i x‖ ≤ rightRate w (z x) * M := by
  have hz' : ZRight ‖B‖ (z x) := hz.mono (by tfast)
  cases w with
  | wide =>
    change _ ≤ 1 * M
    rw [one_mul]
    exact h.ta_pay
  | narrow =>
    have e : (Label.im i - turn i x * lever x) * p i x = 0 := by
      by_cases he : p i x = 0
      · simp [he]
      · rw [← h.pitch_match rfl hz'.1 he, turn]
        linear_combination pitchFld x * (h.neutralize hz)
    rw [angular_charge, e, zero_add]
    exact h.leaks.2

end Ticket

/-! ## Tickets from patch bounds -/

variable {u : Coord → Wt} {S : Set Coord} {c : Cost}

abbrev Near := ZNear Width.narrow
abbrev costAt (u : Coord → Wt) (c : Cost) (i : Label) (x : Coord) :=
  (u x).eval i * c.eval i

/-- Patch bound, with stability properties of the patch. -/
structure ZonePass (w : Width) (p : Qpkt) (u : Coord → Wt)
    (S : Set Coord) (a : 𝓡) (c : Cost) : Prop where
  sym : CompactSym w p
  bound : Packet.WOver p u S c
  near {x : Coord} : x ∈ S → Near a (z x)
  move {x y : Coord} : x ∈ S → Near (z x) (z y) → QNear x.2 y.2 → y ∈ S

namespace ZonePass

theorem zpass (hp : CompactSym w p) (h : Packet.WOver p u (ZPatch a) c) :
    ZonePass w p u (ZPatch a) a c :=
  ⟨hp, h, fun hx => hx, fun hx hz _ => ZNear.trans hx hz⟩

theorem qpass (hp : CompactSym w p) {q} (h : Packet.WOver p u (QPatch a q) c) :
    ZonePass w p u (QPatch a q) a c :=
  ⟨hp, h, fun hx => hx.1, fun hx hz hq => ⟨ZNear.trans hx.1 hz, QNear.trans hx.2 hq⟩⟩

theorem patch_weight [Weight u] : PatchWeight u := by
  rcases Weight.cases (u := u) with rfl | rfl <;> infer_instance

variable [Weight u] [PatchSet S] (h : ZonePass w p u S a c)
include h

theorem ticket (i) (hx : x ∈ qSlab.dom) (hs : x ∈ S) :
    Ticket w p i x (costAt u c i x) := by
  let M := costAt u c i x
  have localVal {y : Coord} (hy : y ∈ qSlab.dom)
      (hz : Near (z x) (z y)) (hq : QNear x.2 y.2)
      (ht : ‖t y - t x‖ < ‖Time.rise‖) : ‖p i y‖ ≤ M := by
    unfold M costAt
    rw [same_weight u hx hz ht]
    exact h.bound y hy (h.move hs hz hq) i
  have hv : ‖p i x‖ ≤ M := h.bound x hx hs i
  have hp := h.sym i
  have hr := Time.norm_rise_pos
  refine ⟨hx, hp, hv, ?_, ?_, ?_⟩
  · have := patch_weight (u := u)
    exact h.bound.dt_add h.sym.t hx hs i
  · have step (s : 𝓡) (hd : ‖s‖ ≤ (zRate w (z x))⁻¹) : ‖p i (x + s • ez)‖ ≤ M := by
      refine localVal (Panel.step_ez_mem hx s) (ZNear.narrow (w := w) ?_)
        (by simp) (by simpa using hr)
      simpa [ZNear] using hd
    change _ ≤ M * min _ _
    have hm := (norm_nonneg _).trans hv
    rw [mul_min_of_nonneg _ _ hm]
    refine le_min (sharp_X hp.x hp.live hx le_rfl
      (fun s hd => step s (hd.le.trans (inv_anti₀ (zRate_pos ..) (z_le_x ..))))).first ?_
    have e := (sharp_E (coarse_E hp.z) (ok_coarse w) hx le_rfl
      (fun s hd => step s (hd.le.trans (inv_anti₀ (zRate_pos ..) (zRate_le ..))))).first
    trop [EX_norm w i (p i) hx, hm, hv, e, w.zMax_le, w.zMax_pos]
  · intro s hd hy
    apply localVal hy
    · rw [map_add, map_smul, z_eQ, smul_zero, add_zero]
    · simpa [QNear] using hd
    · rwa [map_add, map_smul, t_eQ, smul_zero, add_zero, sub_self, norm_zero]

theorem had {g : Qpkt} {d : Cost}
    (pay : ∀ {x i M}, Ticket w p i x M → Near a (z x) → ‖g i x‖ ≤ d.eval i * M) :
    Packet.WOver g u S (d.had c) := by
  intro x hx hs i
  rw [Cost.eval_had, mul_left_comm]
  exact pay (h.ticket i hx hs) (h.near hs)

theorem scalar {g : Qpkt}
    (pay : ∀ {x i M}, Ticket w p i x M → Near a (z x) → ‖g i x‖ ≤ r * M) :
    Packet.WOver g u S (r • c) := by
  intro x hx hs i
  rw [Cost.eval_smul, mul_left_comm]
  exact pay (h.ticket i hx hs) (h.near hs)

end ZonePass

/-! ## Centered rate comparisons -/

theorem ωband (i) : ‖Label.ω i‖ ≤ zCost.eval i := by
  rw [zCost_eval .wide, Width.norm_κ_wide]
  exact le_max_right ..

theorem band_cut (w i) (hx : x ∈ qSlab.dom) : cut w x i ≤ zCost.eval i := by
  rw [zCost_eval w]
  exact min_le_of_right_le (max_le_max le_rfl (detune_bound w i hx))

theorem right_price (w) (e : Near a (z x)) : rightRate w a = rightRate w (z x) := by
  rw [rightRate, rightRate, e.zGain]

abbrev farSize := Real.exp (0.95 * Ex.P)
abbrev deepRate := Real.exp (-0.9 * Ex.P)

theorem cut_deep (w i) (hz : farSize < ‖z x‖) :
    cut w x i ≤ deepRate := by
  have hf : ‖emissionTimescale‖ < ‖z x‖ := lt_trans (by tfast) hz
  unfold cut χ
  rw [x_far w hf, far_zRate w hf.le]
  apply min_le_of_left_le
  unfold zRate
  apply min_le_of_right_le
  trop [hz, w.le_zFar, w.zNum_le (z x), w.zNum_pos (z x)]

theorem large_here (hz : r < ‖a‖) (hr : ‖B‖ ≤ r) (e : Near a (z x)) :
    r < ‖z x‖ := by
  rw [e.norm ((Width.narrow.inv_zMax_lt.trans_le hr).trans hz)]
  exact hz

theorem ahead (hz : ZRight ‖Bw‖ a) (e : Near a (z x)) : ZRight ‖Bw‖ (z x) :=
  hz.near (by tfast) e

/-! ## The bill -/

theorem issue [Weight u] [PatchSet S] (h : ZonePass w p u S a c) : Bill w p u S a c where
  dt := by
    have := ZonePass.patch_weight (u := u)
    exact h.bound.dt h.sym.t
  dz := h.had fun k _ => k.dz_pay (band_cut _ _ k.mem) (ωband _)
  travel := h.had fun k _ => k.ride (band_cut _ _ k.mem)
    (w.tRate_lt_one.le.trans (one_le_zCost_eval _))
  Tz := h.had fun k _ => k.tz_pay (band_cut _ _ k.mem)
    (one_le_zCost_eval _) (ωband _)
  Ta _ hx hs i := (h.ticket i hx hs).ta_pay
  Tz_right hz := h.scalar fun k e => by rw [right_price w e]; exact k.tz_wake (ahead hz e)
  Ta_right hz := h.scalar fun k e => by rw [right_price w e]; exact k.ta_wake (ahead hz e)
  travel_right hz := h.scalar fun k e => by
    rw [right_price w e]
    exact k.ride (cut_right _ _ (hz.near (by tfast) e)) (right_time ..)
  dz_far hz := h.scalar fun k e => by
    have hf := large_here hz (by tfast) e
    exact k.dz_outer (lt_trans (by tfast) hf) (cut_deep _ _ hf)

theorem tuned_rate (w i) (hx : x ∈ qSlab.dom)
    (hq : ‖x.2 - 1‖ ≤ ‖D‖ ^ 2 / ‖K‖) : max (cut w x i) w.tRate ≤
      (Cost.mk 1 ‖kd‖ (‖D‖ ^ 2)).eval i := by
  have b := max_le (band_cut w i hx) (w.tRate_lt_one.le.trans (one_le_zCost_eval i))
  rcases Label.cases i with hi | hi | hi
  · rw [Cost.eval_k _ hi]
    change _ ≤ ‖D‖ ^ 2
    refine max_le (min_le_of_right_le (max_le (by tfast) ?_))
      (w.tRate_lt_one.le.trans (by tfast))
    rw [detune, show w.κ i * x.2 - Label.ω i = w.κ i * (x.2 - 1) + (w.κ i - Label.ω i) by ring]
    trop [hq, w.norm_κ_le i, w.norm_κ_sub_ω i]
  · rw [Cost.eval_d _ hi] at b ⊢
    exact b
  · rw [Cost.eval_low _ hi] at b ⊢
    exact b

/-! ## Weights on rays -/

theorem along (u : Coord → Wt) [Weight u] (hp : CompactSym w p)
    (b : Sweep.Back x y) (he : p i y ≠ 0) :
    (u y).eval i ≤ (u x).eval i := by
  rcases Weight.cases (u := u) with rfl | rfl
  case inr => exact le_rfl
  by_cases hi : i.isK
  case neg => rw [Wt.neutral _ (Label.charge_eq_zero hi), Wt.neutral _ (Label.charge_eq_zero hi)]
  apply Wt.eval_mono
  let d := t x - t y
  have ht : t y = t x - d := (sub_sub_cancel ..).symm
  have hz : z y = z x - d * y.2 := by
    rw [b.axial, b.speed]; unfold d; ring
  rw [pWeight, ht, hz]
  have hd : ‖d‖ ≤ ‖emissionTimescale‖ :=
    um_sub (Time.norm_le (Panel.t_dom b.end_mem)) (Time.norm_le (Panel.t_dom b.mem))
  apply beamWeight_ret (sub_nonneg.mpr b.le) hd (qBand.pos b.mem.2).le
  rw [← hz]
  rcases le_or_gt ‖z y‖ ‖B‖ with h | h
  · exact .inr h
  · left
    have k := weak_overlap h (hp i) b.mem he
    exact (Width.closeK (w := .narrow) hi (k.trans (by tfast))).trans_lt (by tfast)

theorem ray [Weight u] (hp : CompactSym w p)
    (h : ∀ y ∈ qSlab.dom, z y ≤ z x → y.2 = x.2 → y.1.2 = x.1.2 →
      min ‖emissionTimescale‖ ‖z y‖ * ‖p i y‖ ≤ (u y).eval i * M)
    (y) (b : Sweep.Back x y) :
    min ‖emissionTimescale‖ ‖z y‖ * ‖p i y‖ ≤ (u x).eval i * M := by
  have hx : 0 ≤ (u x).eval i * M :=
    le_trans (by positivity) (h x b.end_mem le_rfl rfl rfl)
  by_cases he : p i y = 0
  · simpa [he]
  apply (h y b.mem b.earlier b.speed b.level).trans
  rcases le_total 0 M with hm | hm
  · exact mul_le_mul_of_nonneg_right (along u hp b he) hm
  · exact (mul_nonpos_of_nonneg_of_nonpos ((u y).nonneg_eval i) hm).trans hx

end Fare

open Fare TrigonometricField

public section

/-! ## Coefficients -/

theorem over_speed (u S) : Packet.WOver speed u S 1 :=
  .embed fun _ hx _ => (Sweep.speed_unit hx).le

theorem over_pitch (u S) : Packet.WOver pitch u S 1 :=
  .embed fun _ _ _ => (norm_apply_le ..).trans pitch_unit

theorem over_damp (u a) :
    Packet.WOver damp u (ZPatch a) (.onlyLow (max ‖B‖ ‖a‖)⁻¹) := by
  apply Packet.WOver.embed
  intro x hx e
  apply (norm_damp_apply hx).trans (inv_anti₀ (lt_max_of_lt_left Zone.bp') _)
  rcases le_or_gt ‖a‖ ‖B‖ with hz | hz
  · exact (max_eq_left hz).trans_le (le_max_left ..)
  · rw [(mem_zPatch.mp e).norm (Width.narrow.inv_zMax_lt.trans hz)]

end
end Compact

public section

open Compact.Fare

theorem Packet.WOver.bill {w f u z q c} [Weight u]
    (ho : Packet.WOver f u (QPatch z q) c) (hf : CompactSym w f) :
    Bill w f u (QPatch z q) z c :=
  issue (ZonePass.qpass hf ho)

theorem Packet.WOver.zbill {w f u z c} [Weight u]
    (ho : Packet.WOver f u (ZPatch z) c) (hf : CompactSym w f) :
    Bill w f u (ZPatch z) z c :=
  issue (ZonePass.zpass hf ho)

theorem Packet.WOver.travel_tuned {w p u a c} [Weight u] {q}
    (ho : Packet.WOver p u (QPatch a q) c) (hp : CompactSym w p)
    (hq : ‖q - 1‖ ≤ ‖D‖ ^ 2 / ‖K‖) :
    Packet.WOver (travel p) u (QPatch a q) ((Cost.mk 1 ‖kd‖ (‖D‖ ^ 2)).had c) := by
  intro x hx hs i
  rw [Cost.eval_had, mul_left_comm]
  obtain ⟨k, t⟩ := max_le_iff.mp (tuned_rate w i hx (QNear.shift hs.2 (by tfast) hq))
  exact ((ZonePass.qpass hp ho).ticket i hx hs).ride k t

theorem CompactSym.ret_weight {w f u} [Weight u] (hf : CompactSym w f) (hs : Packet.Silent f)
    {i x} (hx : x ∈ qSlab.dom) {M}
    (h : ∀ y ∈ qSlab.dom, z y ≤ z x → y.2 = x.2 → y.1.2 = x.1.2 →
      min ‖emissionTimescale‖ ‖z y‖ * ‖f i y‖ ≤ (u y).eval i * M) :
    ‖Compact.ret f i x‖ ≤ (u x).eval i * M :=
  Sweep.patch (hs _).still hx (ray hf h)

theorem CompactSym.dret_weight {w f u} [Weight u] (hf : CompactSym w f) (hs : Packet.Silent f)
    {i x} (hx : x ∈ qSlab.dom) {M}
    (h : ∀ y ∈ qSlab.dom, z y ≤ z x → y.2 = x.2 → y.1.2 = x.1.2 →
      min ‖emissionTimescale‖ ‖z y‖ * ‖f i y‖ ≤ (u y).eval i * M) :
    ‖Compact.dret f i x‖ ≤ (u x).eval i * M :=
  patch_dret hs hx (ray hf h)

theorem CompactSym.gain_weight {w p u} [Weight u] (hp : CompactSym w p)
    {i x} (hx : x ∈ qSlab.dom) (hr : w.zMax < ‖w.κ i * x.2 - Label.ω i‖)
    {M} (h : ∀ y ∈ qSlab.dom, ‖z y - z x‖ < w.zMax⁻¹ →
      y.2 = x.2 → y.1.2 = x.1.2 → ‖Compact.travel p i y‖ ≤ (u y).eval i * M) :
    ‖w.κ i * x.2 - Label.ω i‖ * ‖p i x‖ ≤ (u x).eval i * M := by
  apply gain_near hp hx hr
  intro y hy g
  have dz : ‖z y - z x‖ < w.zMax⁻¹ := by
    obtain ⟨_, _, _, _, rfl⟩ := g; simpa
  have dt : ‖Frame.t y - Frame.t x‖ < ‖Time.rise‖ := by
    refine lt_trans (b := w.zMax⁻¹) ?_ (by cases w <;> tfast)
    obtain ⟨_, _, _, _, rfl⟩ := g; simpa
  rw [same_weight u hx (ZNear.of_small dz.le) dt]
  obtain ⟨s, l, _, _, rfl⟩ := g
  apply h _ hy dz
  · simp
  · change x.1.2 + s • 0 + l • 0 = _
    simp

end
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
