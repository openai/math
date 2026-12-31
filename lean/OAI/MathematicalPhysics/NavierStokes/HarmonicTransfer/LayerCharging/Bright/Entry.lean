module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Bright.PhaseEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Bright.Kick
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.EstimatesAndLaws
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.TwoSizeChargesForCharging
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.LayerCharging

open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale]

namespace Bright
open Skyline

section

variable {A : Type} [NormedRing A] [NormedAlgebra 𝓡 A]

private theorem disc_vel {h : 𝓡 → Co A} {f : 𝓡 → A} (dh : Disc h) (df : Disc f) :
    Disc (fun z => (h z).vel (f z)) :=
  (((Disc.const _).add dh.fst).mul df).add dh.snd.fst

private theorem disc_flux {h : 𝓡 → Co A} {f : 𝓡 → A} (dh : Disc h) (df : Disc f) :
    Disc (fun z => (h z).flux (f z)) :=
  (((Disc.const _).smul (((Disc.const _).add dh.fst).mul (df.pow 2))).add
    (dh.snd.fst.mul df)).add dh.snd.snd

end

-- Keep the strip-solver context fixed throughout the construction.
variable [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
  [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [Choir] [Choir.Law]
  [ChargingGeometry.Ray] [Mallet]

variable [MalletLaw]
open ChargingGeometry
variable {b : Block} {s : Strip}
local notation "d" => dial b s
open Shell

variable {slow red : Bool}

/-!
## Play solver data and price-of-entry
-/

/-- Solver inputs on one strip only; the global load influences this solution
via those inputs.
See `Chart.out` for the formula we implement (including both kicks),
`Entry` for when our conclusions hold. -/
structure Chart (b : Block) (s : Strip) where
  h : Coeff
  c : 𝓡
  M : Echo

namespace Chart

variable (p : Chart b s)

-- Base solver on angular averages; v is the resulting base velocity.
def m := avgCo b s p.h
def z := tap b s p.c p.m
def v := p.m.vel p.z.ub

-- Momentum from a correction, flux residual, solution e.
def U (x : Echo) := call p.z.ub + x
def F (x : Echo) := p.h.flux (p.U x) - call (p.m.flux p.z.ub) - call p.v * x
def e := kick b s p.z.k p.v p.F

-- Velocity correction and leading excess density.
def δ := p.h.vel (p.U p.e) - call p.v
def L := p.c ^ 2 • (call p.z.k * p.M)

-- Width from a correction, flux to absorb, solution r.
def D (x : Echo) := call p.z.low + p.L + x
def G (x : Echo) := p.δ * p.D x
def r := kick b s p.z.k p.v p.G

def out : Note where
  toBlank := p.z
  phase := phase b s p.v p.z.k
  u := p.U p.e
  D := p.D p.r

end Chart

structure Entry (slow red : Bool) (p : Chart b s) : Prop where
  prof : Profile slow red b s p.M
  cal : ‖p.c - 1‖ ≤ ceiling
  draft : Draft slow d p.h

def speedCap (b s q) := max 1 ‖lab b s q‖

omit [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Selected]
  [Skyline] [SkylineLaw] [Choir] [Choir.Law] [Ray] [Mallet] [MalletLaw] in
theorem speed_ge (b s q) : 1 ≤ speedCap b s q := le_max_left ..

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
  [Choir] [Choir.Law] [Ray] [Mallet] [MalletLaw] in
theorem speed_le (b s) {q} (hq : q ∈ qBand.dom) : speedCap b s q ≤ vmax :=
  max_le (by trop []) ((SkylineLaw.lab_norm_le b s hq).trans (by trop []))

namespace Entry
variable {p : Chart b s} (ok : Entry slow red p)
include ok

omit [MovingLoop.Wind] [MovingLoop.Room] [Selected] [Skyline]
  [SkylineLaw] [Choir.Law] [Ray] [Mallet] [MalletLaw] in
theorem norm_c : ‖p.c‖ = 1 := by trop [ok.cal]

omit [Selected] [Skyline] [SkylineLaw] [Choir.Law] [Ray] [Mallet] [MalletLaw] in
theorem fed : Blank.Fed slow (d).qRate p.c p.m where
  rate_one := (d).one_le_qRate
  rate_le := (d).qRate_le
  clear := ⟨ok.draft.voice.1.avg, ok.draft.voice.2.1.avg, ok.draft.voice.2.2.avg⟩
  cal := ok.cal.trans (by trop [])
  norm := by
    apply le_trans _ (show ceiling ≤ scalePowerNorm (-0.84) by trop [])
    exact max_le (TrigonometricField.norm_le (fun _ hx => (ok.draft.cost _ hx).1.avg)) (max_le
      (TrigonometricField.norm_le (fun _ hx => (ok.draft.cost _ hx).2.1.avg))
      (TrigonometricField.norm_le (fun _ hx => (ok.draft.cost _ hx).2.2.avg)))

omit [SkylineLaw] [Choir.Law] in
theorem result : Blank.Result slow (d).qRate b s p.c p.m p.z :=
  MalletLaw.result _ _ ok.fed

theorem sync : Sync b s p.out.phase p.v p.z.k :=
  phase_sync ok.result

theorem base : Base slow b s p.z.k p.v where
  ck := ok.result.k_clear
  one := ok.result.k_bound
  err := (pp_clear _ _ _).sub (vel_clear ok.result)
  cost {x} hx ha := by
    have hd := day_open (ang_gate ha)
    rw [TrigonometricField.sub_apply, MalletLaw.pp_eq hx hd, Chart.v, norm_sub_rev]
    have h : ‖p.z.ub x‖ ≤ boost b s x := ok.result.ub_dilute hx
    have hl : 1 ≤ boost b s x := le_max_left ..
    trop [h, hl, ok.result.ub_close hx (.inl hd), ok.result.vel_close hx (.inl hd)]

section

omit [MovingLoop.Wind] [MovingLoop.Room] [Selected] [Skyline] [SkylineLaw] [Choir.Law] [Ray] [Mallet] [MalletLaw]

theorem vol_M : Voice slow d p.M := ⟨ok.prof.clear, ok.prof.mute⟩

theorem glow_M : Glow slow d p.M :=
  ⟨ok.prof.clear, fun hx ha α => Pack.ext fun i => ok.prof.off hx ha i α⟩

theorem pay {x} (hx : x ∈ plain.dom) :
    Token d x p.M (gain b) (scalePowerNorm (-2.9999)) := by
  unfold gain
  split
  next hb => exact ⟨by trop [],
    ((d).avg p.M |>.norm_apply_le x).trans (ok.prof.mean hb),
    (ok.prof.front hb hx).osc.mono (by trop [])⟩
  next hb =>
    have h : (d).At p.M x (purse red / speedCap b s x.2 ^ 2) :=
      ok.prof.tail_cap (le_of_not_gt hb) hx
    apply Token.of_at h (by trop []) <;>
      unfold purse <;> split <;> trop [speed_ge b s x.2]

end

omit [Selected] [Skyline] [SkylineLaw] [Choir.Law] [Ray] [Mallet] [MalletLaw] in
theorem sparks : Co.All (fun f => Spark slow d ((d).osc f) sticker) p.h := by
  have h {f} (hf : Voice slow d f) (hc : ∀ x ∈ plain.dom, Token d x f sticker ceiling) :
      Spark slow d ((d).osc f) sticker :=
    ⟨⟨hf.toClearEcho.osc, fun hx ha α => by
      rw [hf.toClearEcho.osc.off hx ha α, Dial.avg_osc, TrigonometricField.zero_apply, map_zero]⟩,
      fun hx => (hc _ hx).osc.mono (by trop [])⟩
  exact ⟨h ok.draft.voice.1 (fun _ hx => (ok.draft.cost _ hx).1),
    h ok.draft.voice.2.1 (fun _ hx => (ok.draft.cost _ hx).2.1),
    h ok.draft.voice.2.2 (fun _ hx => (ok.draft.cost _ hx).2.2)⟩

end Entry

/-!
## Apply the correction iteration, first to momentum then to width
-/

namespace Chart
variable (p : Chart b s)

def coeff := call (1 + p.m.a)

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Layout]
  [Selected] [Skyline] [SkylineLaw] [Choir.Law] [Ray] [MalletLaw] in
theorem expand_F (x) :
    p.F x = (1 / 2 : 𝓡) • ((d).osc p.h.a * p.U x * p.U x + x * p.coeff * x) +
      (d).osc p.h.b * p.U x + (d).osc p.h.i := by
  simp only [F, U, Co.flux, v, Co.vel, coeff, Dial.osc_apply, map_add,
    ContinuousLinearMap.map_smul_of_tower, call_one,
    call_mul, pow_two, m, avgCo, Co.map, Co.a, Co.b, Co.i]
  simp only [Algebra.smul_def]
  -- Only the velocity × correction cancellation uses the value 1/2.
  have eq : (algebraMap 𝓡 Echo) (1 / 2) * 2 = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (algebraMap 𝓡 Echo) (show 1 / 2 * 2 = 1 by norm_num)
  linear_combination ((1 + call ((d).avg p.h.1)) * call p.z.ub * x) * eq

omit [MovingLoop.Wind] [MovingLoop.Room] [Choir.Law] [MalletLaw] in
theorem expand_δ :
    p.δ = (d).osc p.h.a * p.U p.e + p.e * p.coeff + (d).osc p.h.b := by
  simp only [δ, U, v, Co.vel, coeff, Dial.osc_apply, map_add, call_one, call_mul,
    m, avgCo, Co.map, Co.a, Co.b]
  ring

end Chart

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Layout] [Selected]
  [Skyline] [SkylineLaw] [Choir] [Choir.Law] [Ray] [Mallet] [MalletLaw] in
private theorem dc {p} (dp : Disc p) : Disc (fun z => call (p z)) :=
  dp.map (call.restrictScalars 𝓡)

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Layout]
  [Selected] [Skyline] [SkylineLaw] [Choir.Law] [Ray] [MalletLaw] in
private theorem disc_F {p : 𝓡 → Chart b s} (dh : Disc (fun z => (p z).h))
    (dm : Disc (fun z => (p z).m)) (du : Disc (fun z => (p z).z.ub))
    (f) (df : Disc f) : Disc (fun z => (p z).F (f z)) :=
  ((disc_flux dh ((dc du).add df)).sub (dc (disc_flux dm du))).sub
    ((dc (disc_vel dm du)).mul df)

abbrev pCost := scalePowerNorm (-90000)
abbrev rCost := scalePowerNorm (-65000)

namespace Entry
variable {p : Chart b s} (ok : Entry slow red p)
include ok

omit [SkylineLaw] [Choir.Law] in
private theorem U_clear {f} (hf : Spark slow d f pCost) : ClearEcho slow d (p.U f) :=
  ok.result.ub_clear.call.add hf.toClearEcho

omit [Choir.Law] in
private theorem U_at {f} (hf : Spark slow d f pCost) :
    ∀ x ∈ plain.dom, (d).At (p.U f) x vmax :=
  fun _ hx => (Dial.At.call hx ((ok.result.ub_bound hx).trans
    (speed_le _ _ hx.2))).add ((hf.cost hx).mono (by trop []))

omit [Selected] [Skyline] [SkylineLaw] [Choir.Law] [Ray] [Mallet] [MalletLaw] in
private theorem coeff_clear : ClearEcho slow d p.coeff :=
  ((Clear.one (d).one_le_qRate).add ok.fed.clear.1).call

omit [MovingLoop.Wind] [MovingLoop.Room] [Selected] [Skyline]
  [SkylineLaw] [Choir.Law] [Ray] [Mallet] [MalletLaw] in
private theorem coeff_at (x) (hx : x ∈ plain.dom) : (d).At p.coeff x 1 :=
  Dial.At.call hx (by
    rw [TrigonometricField.add_apply, TrigonometricField.one_apply]
    trop [show ‖p.m.a x‖ ≤ ceiling from (ok.draft.cost _ hx).1.avg])

theorem tension_F : Tension slow b s p.z.k p.v p.F pCost where
  toBase := ok.base
  nn := by trop []
  rig := fun f df _ => disc_F (p := fun _ => p) (.const _) (.const _) (.const _) f df
  send {f} hf := by
    rw [p.expand_F]
    obtain ⟨a, r, i⟩ := ok.sparks
    have c := ok.U_clear hf
    have n := ok.U_at hf
    exact ((((((a.mul c n).mul c n).add
      ((hf.mul ok.coeff_clear ok.coeff_at).mul hf.toClearEcho
        (fun _ hx => hf.cost hx))).smul _).add (r.mul c n)).add i).mono (by trop [])

theorem impulse : Spark slow d p.e pCost := ok.tension_F.spark

theorem velocity : Spark slow d p.δ (scalePowerNorm (-89000)) := by
  rw [p.expand_δ]
  obtain ⟨a, r, -⟩ := ok.sparks
  exact (((a.mul (ok.U_clear ok.impulse) (ok.U_at ok.impulse)).add
    (ok.impulse.mul ok.coeff_clear ok.coeff_at)).add r).mono (by trop [])

section

omit [SkylineLaw] [Choir.Law]

theorem voice_L : Voice slow d p.L :=
  ((Voice.call ok.result.k_clear).mul ok.vol_M).smul _

theorem glow_L : Glow slow d p.L := by
  rw [Chart.L, mul_comm (call _)]
  exact (ok.glow_M.mul ok.result.k_clear.call).smul _

theorem low {x} (hx : x ∈ plain.dom) : (d).At (call p.z.low) x (scalePowerNorm (-19990)) :=
  Dial.At.call hx ((p.z.low.norm_apply_le x).trans ok.result.low_bound)

private theorem D_clear {f} (hf : Spark slow d f rCost) : ClearEcho slow d (p.D f) :=
  (ok.result.low_clear.call.add ok.voice_L.toClearEcho).add hf.toClearEcho

private theorem D_at {f} (hf : Spark slow d f rCost) (x) (hx : x ∈ plain.dom) :
    (d).At (p.D f) x (scalePowerNorm 22000) := by
  have m := (ok.pay hx).at_le (N := scalePowerNorm 22000)
    (by trop []) (by unfold gain; split <;> trop [])
  have k := Dial.At.call («d» := dial b s) hx (k_le ok.result x)
  exact (((ok.low hx).add_max ((k.mul m).smul (p.c ^ 2))).add_max
    (hf.cost hx)).mono (by trop [ok.norm_c])

end

theorem tension_G : Tension slow b s p.z.k p.v p.G rCost where
  toBase := ok.base
  nn := by trop []
  rig := fun _ df _ => (Disc.const _).mul ((Disc.const _).add df)
  send hf := (ok.velocity.mul (ok.D_clear hf) (ok.D_at hf)).mono (by trop [])

theorem remainder : Spark slow d p.r rCost := ok.tension_G.spark

omit [MovingLoop.Wind] [MovingLoop.Room] [Choir.Law] [MalletLaw] in
theorem mute (hs : slow = true) : p.e = 0 ∧ p.r = 0 := by
  obtain ⟨a, r, i⟩ := ok.draft.voice
  have he : p.e = 0 := kick_zero (by simp [p.expand_F, a.simple hs, r.simple hs, i.simple hs])
  exact ⟨he, kick_zero (by simp [Chart.G, p.expand_δ, a.simple hs, r.simple hs, he])⟩

theorem voice_u : Voice slow d p.out.u :=
  (Voice.call ok.result.ub_clear).add ⟨ok.impulse.toClearEcho,
    fun hs => by rw [(ok.mute hs).1, map_zero]⟩

theorem voice_D : Voice slow d p.out.D :=
  ((Voice.call ok.result.low_clear).add ok.voice_L).add ⟨ok.remainder.toClearEcho,
    fun hs => by rw [(ok.mute hs).2, map_zero]⟩

end Entry

theorem out_disc {p : 𝓡 → Chart b s}
    (dh : Disc (fun z => (p z).h)) (dc₁ : Disc (fun z => (p z).c))
    (dM : Disc (fun z => (p z).M))
    (ok : ∀ z, ‖z‖ < 1 → Entry slow red (p z)) :
    Note.Disc (fun z => (p z).out) := by
  let A := (d).avg.restrictScalars 𝓡
  have dm : Disc (fun z => (p z).m) :=
    (dh.fst.map A).prodMk ((dh.snd.fst.map A).prodMk (dh.snd.snd.map A))
  have dz := MalletLaw.disc b s dc₁ dm (fun z hz => (ok z hz).fed)
  have dv := disc_vel dm dz.ub
  have de := kick_disc (fun z hz => (ok z hz).tension_F) dz.k dv (disc_F dh dm dz.ub)
  have du := (dc dz.ub).add de
  have dδ := (disc_vel dh du).sub (dc dv)
  have ds := (dc dz.low).add ((dc₁.pow 2).smul ((dc dz.k).mul dM))
  have dr := kick_disc (fun z hz => (ok z hz).tension_G) dz.k dv
    (fun _ df => dδ.mul (ds.add df))
  exact ⟨dz, phase_disc b s dv dz.k, du, ds.add dr⟩

/-!
## Width costs including quiet comparison
-/

namespace Entry
variable {p : Chart b s} (ok : Entry slow red p)
include ok
variable {x : PlainPt}

omit [SkylineLaw] [Choir.Law] in
private theorem weight (hx : x ∈ plain.dom) :
    ‖p.z.k x‖ ≤ MovingLoop.weight (point x) * scalePowerNorm 1e-5 := by
  unfold MovingLoop.weight
  split
  next h =>
    have e := ok.result.k_dilute hx h
    rw [ChargingGeometry.diskCost] at e
    trop [e, MovingLoop.one_le_g (point x)]
  · trop [k_le ok.result x]

private theorem cost (hx : x ∈ plain.dom) {a m v : ℝ}
    (t : Token d x p.M (gain b) a) (hm : scalePowerNorm (-10010) ≤ m)
      (ha : scalePowerNorm 1e-5 * a ≤ m)
    (hv : speedCap b s x.2 ≤ v) :
    NoteCost b s p.out x m v where
  u := by
    have h := (speed_ge _ _ _).trans hv
    exact (Token.call hx (by trop []) ((ok.result.ub_bound hx).trans hv)).add
      (Token.of_at (ok.impulse.cost hx) (by trop []) (by trop [h]) (by trop [h]))
  D := by
    have w := ok.weight hx
    have n : scalePowerNorm (-10) ≤ MovingLoop.weight (point x) := by trop [w, ok.result.k_lower hx]
    have g : 1 ≤ gain b := by unfold gain; split <;> trop []
    exact ((Token.of_at (ok.low hx) (by trop [g]) (by trop [n, hm]) (by trop [n, hm, g])).add
      (((t.call_mul w).smul (p.c ^ 2)).mono (by trop [n, ha, t.nonneg', ok.norm_c]))).add
        (Token.of_at (ok.remainder.cost hx) (by trop [g]) (by trop [n, hm]) (by trop [n, hm, g]))

theorem price [Riff] [Accept] : Price slow red b s p.out where
  u := ok.voice_u
  D := ok.voice_D
  cost _ hx := ok.cost hx (ok.pay hx) (by trop []) (by trop []) (speed_le _ _ hx.2)
  tail hb q hq := by
    refine ⟨_, speed_ge b s q, speed_le _ _ hq, ?_⟩
    rintro x hx rfl
    have e : (d).At p.M x (purse red / speedCap b s x.2 ^ 2) :=
      ok.prof.tail_cap (le_of_not_gt hb) hx
    have t := Token.of_at e (a := gain b) (by unfold gain; split <;> trop []) le_rfl
      (by rw [gain, ite_eq_right hb, one_mul])
    apply ok.cost hx t _ _ le_rfl <;> unfold purse <;> split <;>
      trop [speed_ge b s x.2, speed_le b s hq]
  k := ok.result.k_clear
  k_le := ok.result.k_bound
  k_eq _ hx ha := (ok.sync.slope hx (ang_gate ha)).symm
  phase := ok.sync.clear
  phase_le := ok.sync.norm
  tuned := Accept.tuned ok.sync.toSteep

omit [SkylineLaw] [Choir.Law] in
private theorem width (hx : x ∈ plain.dom) (ht : 2 / 3 ≤ Frame.t x) :
    ‖(p.c ^ 2 • p.z.k - 1 : Plain) x‖ ≤ scalePowerNorm (-0.82) :=
  (width_quiet ok.result hx ht).trans (by trop [])

theorem quiet_D (ht : 2 / 3 ≤ Frame.t x) {A} (h : (d).At p.M x A) :
    (d).At (p.out.D - p.M) x (max (scalePowerNorm (-0.82) * A) (scalePowerNorm (-19990))) := by
  have hx := h.mem
  rw [show p.out.D - p.M =
      call p.z.low + call (p.c ^ 2 • p.z.k - 1) * p.M + p.r by
    change p.D p.r - _ = _
    rw [Chart.D, Chart.L, map_sub, call.map_smul_of_tower, call_one, sub_mul,
      smul_mul_assoc, one_mul]
    abel]
  exact (((ok.low hx).add_max ((Dial.At.call hx (ok.width hx ht)).mul h)).add_max
    (ok.remainder.cost hx)).mono (by trop [h.nonneg])

theorem quiet_vel (hx : x ∈ plain.dom) (ht : 2 / 3 ≤ Frame.t x) :
    (d).At (p.h.vel p.out.u - lab b s x.2 • 1) x
      (scalePowerNorm (-0.82) * max 1 ‖lab b s x.2‖) := by
  rw [show p.h.vel p.out.u - lab b s x.2 • 1 =
    p.δ + call (p.v - lab b s x.2 • 1) by
      change p.h.vel (p.U p.e) - _ = _
      rw [Chart.δ, map_sub, call.map_smul_of_tower, call_one]; abel]
  have h : ‖(p.v - lab b s x.2 • 1 : Plain) x‖ ≤ scalePowerNorm (-0.84) * max 1 ‖lab b s x.2‖ := by
    rw [TrigonometricField.sub_apply, TrigonometricField.smul_apply,
      TrigonometricField.one_apply, Algebra.smul_def, mul_one]
    exact vel_quiet ok.result hx ht
  exact ((ok.velocity.cost hx).add_max (Dial.At.call hx h)).mono (by trop [])

end Entry

/-!
## Width positivity: baseline times pedestal, plus a tiny error
-/

namespace Entry
variable {p : Chart b s} (ok : Entry slow red p)
include ok

theorem u_off : Aside d p.out.u p.z.ub := by
  intro x hx ha α
  change Packet.ev _ (p.U _) = _
  simp only [Chart.U, map_add, call_apply _ (echo_mem hx α), ok.impulse.off hx ha, add_zero]

theorem D_off : Aside d p.out.D p.z.low := by
  intro x hx ha α
  change Packet.ev _ (p.D _) = _
  simp only [Chart.D, map_add, call_apply _ (echo_mem hx α),
    ok.glow_L.off hx ha, ok.remainder.off hx ha, add_zero]

local notation "floorN" => ns (-20000)
def unit (p : Chart b s) (x : EchoPt) := cre (p.z.low x.1) / floorN

omit ok [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Layout]
  [Selected] [Skyline] [SkylineLaw] [Choir] [Choir.Law] [Ray] [Mallet] [MalletLaw] in
private theorem npos : 0 < floorN := cpowN_pos _

omit [SkylineLaw] [Choir.Law] in
private theorem unit_low (x : EchoPt) :
    p.z.low x.1 = cOfReal (unit p x * floorN) := by
  rw [unit, div_mul_cancel₀ _ npos.ne', ok.result.low_clear.ofReal]

variable {x : EchoPt}

private theorem lead (hx : x ∈ drum.dom) (i) :
    p.L i x = unit p x • p.M i x := by
  simp only [Chart.L, Pack.smul_apply, call_def,
    Pack.single_mul_apply, sub_zero, TrigonometricField.smul_apply,
    TrigonometricField.mul_apply, TrigonometricField.fst_apply _ hx]
  by_cases ha : x.1.2 ∈ (d).ang
  · have e := (ok.result.low_day hx.1 (SkylineLaw.gate_day (ang_gate ha))).symm.trans
      (ok.unit_low x)
    rw [mul_comm _ floorN, mul_smul, mul_comm _ floorN, map_mul, cOfReal_apply,
      ← Algebra.smul_def] at e
    rw [← smul_mul_assoc, smul_right_inj npos.ne' |>.mp e, cOfReal_apply, ← Algebra.smul_def]
  · rw [show p.M i x = 0 from ok.prof.off hx.1 ha i x.2, mul_zero, smul_zero, smul_zero]

private theorem main (hx : x ∈ drum.dom) :
    p.out.D 0 x = unit p x • pedestal p.M x + p.r 0 x := by
  have e : call p.z.low 0 x = p.z.low x.1 := call_zero_apply _ hx.1 x.2
  simp only [Chart.out, Chart.D, Pack.add_apply, TrigonometricField.add_apply, e]
  rw [ok.unit_low x, map_mul, ok.lead hx, pedestal, smul_add, add_comm (cOfReal _ * _),
    cOfReal_apply, cOfReal_apply, ← Algebra.smul_def]

private theorem err (hx : x ∈ drum.dom) (i) : ‖p.r i x‖ ≤ rCost :=
  (ok.remainder.cost hx.1).val i x.2

omit [SkylineLaw] [Choir.Law] in
private theorem size (x : EchoPt) :
    ‖unit p x‖ = ‖p.z.low x.1‖ / ‖floorN‖ := by
  rw [ok.unit_low x, cOfReal_apply, norm_algebraMap', norm_mul,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr npos.ne')]

variable (hv : Blank.Verified slow (dial b s).qRate b s p.m p.z)
  (hf : Firm (dial b s) p.M)
include hv hf

omit [SkylineLaw] [Choir.Law] in
private theorem re_lead (hx : x ∈ drum.dom) :
    scalePowerNorm (-20010) ≤ ‖unit p x‖ * ‖cre (pedestal p.M x)‖ := by
  rw [ok.size]
  trop [hv.low_lower hx.1, norm_mono npos.le (hf.lower hx)]

omit [SkylineLaw] [Choir.Law] in
private theorem big (hx : x ∈ drum.dom) :
    scalePowerNorm (-20010) ≤ ‖unit p x‖ * ‖pedestal p.M x‖ :=
  (ok.re_lead hv hf hx).trans (mul_le_mul_of_nonneg_left (norm_cre_le _) (norm_nonneg _))

private theorem norm_main (hx : x ∈ drum.dom) :
    ‖p.out.D 0 x‖ = ‖unit p x‖ * ‖pedestal p.M x‖ := by
  rw [ok.main hx]
  trop [ok.big hv hf hx, ok.err hx 0]

theorem positive : Positive d p.out.D where
  lower hx := (ok.big hv hf hx).trans_eq (ok.norm_main hv hf hx).symm
  stable hx hy hn := by
    rw [ok.norm_main hv hf hx, ok.norm_main hv hf hy, ok.size, ok.size, hf.stable hx hy hn,
      (hn.1.strengthen hx.1).stable hx.1 hy.1 (fun _ => hv.low_jet)]
  lt {x i} hx hi := by
    rw [ok.norm_main hv hf hx]
    simp only [Chart.out, Chart.D, Pack.add_apply,
      call_ne_zero _ hi, zero_add, TrigonometricField.add_apply, ok.lead hx]
    trop [hf.lt hx hi, ok.big hv hf hx, ok.err hx i]
  pos {x} hx := by
    rw [ok.main hx, map_add, map_smul, smul_eq_mul, ← neg_lt_iff_pos_add]
    exact col_lt
      (mul_nonneg (div_pos (hv.low_pos hx.1) npos).le (npos.le.trans (hf.lower hx)))
      (by trop [norm_cre_le (p.r 0 x), ok.re_lead hv hf hx, ok.err hx 0])

end Entry

end HarmonicTransfer.LayerCharging.Bright

end

end OAI.MathematicalPhysics.NavierStokes
