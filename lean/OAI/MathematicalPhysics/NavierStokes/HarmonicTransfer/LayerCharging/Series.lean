module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slice
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.RiffLaw
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.EchoLaw
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Report
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldDisc
public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
public import OAI.Analysis.AsymptoticField.DirectionalJets


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.LayerCharging

open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

namespace Bright

variable [Scale] [Params] [FarApart] [MovingLoop] [Choir] [Layout] [Skyline]

/-- Internal connection between the solvers. The through primitive
accepts any steep phase. Its predicate `Tuned` lets clients use this
primitive without depending on the layout that goes into `Steep`. -/
class Accept [Riff] : Prop where
  tuned {b s h} : Steep b s h → Tuned b s h

end Bright

/-!
## Angular through primitive under uniform shear
(Paper II A6.2)

On a region where phase shear exceeds the transverse symbol rate, we
can primitive the oscillatory part by a convergent series. One step is
to integrate in angle instead, dividing by the shear; the error then
has a transverse derivative, but on an angular primitive this costs
only the transverse rate. The same estimates apply with or without
label weights.
-/

-- Common contexts within each part. We enlarge them along the way,
-- e.g., for application to actual shear where we need layout laws.

section

variable [Scale] [Params] [FarApart]

section
variable {d : Dial} {x : PlainPt} {f : Echo}

/-- Ignoring label weights, e.g., for convergence of series in the norm. -/
def Dial.erase (d : Dial) : Dial := { d with
  weight := fun _ => ⟨fun _ => 1, by simp, by simp, rfl, by simp, by simp⟩
  weight_le := fun _ _ => le_rfl
}

namespace Dial

theorem erase_listener (b) : d.erase.listener b = d.listener b := by
  refine ContinuousLinearMap.ext fun u => TrigonometricField.ext ?_
  rintro ⟨x, α⟩ hx
  rw [listener_apply _ _ _ hx.1, listener_apply _ _ _ hx.1]
  rfl

theorem erase_tuned (b) : d.erase.tuned b = d.tuned b := by
  simp only [tuned, erase_listener]
  rfl

theorem erase_avg : d.erase.avg = d.avg := by simp only [avg, erase_tuned]

theorem erase_hum : d.erase.hum = d.hum := by simp only [hum, osc, erase_avg, erase_tuned]

end Dial

theorem Dial.At.erase {A} (ha : d.At f x A) : d.erase.At f x A :=
  ⟨ha.mem, fun i α => (mul_one A).symm ▸ ha.val i α⟩

theorem Dial.erase_at_norm (d : Dial) (f : Echo) (hx : x ∈ plain.dom) :
    d.erase.At f x ‖f‖ :=
  ⟨hx, fun _ _ => (TrigonometricField.norm_apply_le ..).trans
    ((Pack.norm_apply_le ..).trans_eq (mul_one _).symm)⟩

theorem ClearEcho.erase [MovingLoop] {slow} (hf : ClearEcho slow d f) :
    ClearEcho slow d.erase f where
  tone i := {hf.tone i with}
  real := hf.real
  flat := hf.flat

theorem Dial.At.ev_zero (ha : d.At f x 0) (α) : Packet.ev (x, α) f = 0 :=
  norm_le_zero_iff.mp (ha.ev α)

theorem Dial.at_of_ev_zero (hx : x ∈ plain.dom)
    (h : ∀ α, Packet.ev (x, α) f = 0) : d.At f x 0 where
  mem := hx
  bound i α := by rw [← Packet.ev_apply, h]; simp

end

namespace Bright

/-- A region stable at q-rate. -/
def Patch (d : Dial) (S : Set PlainPt) : Prop :=
  ∀ ⦃x⦄, x ∈ S → x ∈ plain.dom → ∀ {q}, q ∈ qBand.dom →
    ‖q - x.2‖ < d.qRate⁻¹ → (x.1, q) ∈ S

variable {d : Dial} {S U : Set PlainPt} {f g : Echo} {h r : Plain} {A H : ℝ}

theorem Patch.compl (hp : Patch d S) : Patch d Sᶜ := by
  intro x hx hm q hq hlt he
  exact hx (hp he ⟨hm.1, hq⟩ hm.2 (by rwa [norm_sub_rev]))

/-- Bound across some region. -/
def Tube (d : Dial) (U : Set PlainPt) (f : Echo) (A : ℝ) :=
  ∀ ⦃x⦄, x ∈ U → x ∈ plain.dom → d.At f x A

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]

/-- Uniform high-shear regime, with inverse to shear where angular data lives. -/
structure High (d : Dial) (h r : Plain) (S : Set PlainPt) (H : ℝ) : Prop where
  patch : Patch d S
  clear : Clear false d.qRate r
  lt : d.qRate < H
  inverse {x} : x ∈ S → x ∈ plain.dom → x.2 ∈ d.ang →
    ‖r x‖ ≤ H⁻¹ ∧ dqP h x * r x = 1

/-- Oscillatory, supported in the given region. -/
structure Pure (d : Dial) (S : Set PlainPt) (f : Echo) : Prop where
  clear : ClearEcho false d f
  mean : d.avg f = 0
  vanish : Tube d Sᶜ f 0

/-- Error inverting the angular through derivative by an angular primitive. -/
def slip (d : Dial) (r : Plain) : Echo →L[𝓒] Echo :=
  -(d.turn.comp (d.hum.comp (call r • .id 𝓒 Echo)))

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] in
theorem slip_apply (d : Dial) (r : Plain) (f : Echo) :
    slip d r f = -d.turn (d.hum (call r * f)) := rfl

def climbs (d : Dial) (r : Plain) (f : Echo) : Echo :=
  sealImpl (∑' n, (slip d r)^[n] f)

/-- Primitive in uniform high shear. -/
def summit (d : Dial) (r : Plain) (f : Echo) : Echo :=
  d.hum (call r * climbs d r f)

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] in
theorem erase_slip : slip d.erase r = slip d r := by
  simp only [slip, Dial.erase_hum]
  rfl

theorem Pure.off (hf : Pure d S f) {x} (hx : x ∈ plain.dom) (ha : x.2 ∉ d.ang) :
    d.At f x 0 :=
  Dial.at_of_ev_zero hx fun α => by rw [hf.clear.off hx ha, hf.mean]; simp

theorem Pure.out (hf : Pure d S f) {x} (hx : x ∈ plain.dom) (hn : ¬ (x ∈ S ∧ x.2 ∈ d.ang)) :
    d.At f x 0 := by
  by_cases hs : x ∈ S
  · exact hf.off hx (fun ha => hn ⟨hs, ha⟩)
  · exact hf.vanish hs hx

section

omit [MovingLoop.Wind] [MovingLoop.Room]

theorem Pure.osc (hf : Pure d S f) : d.osc f = f := by
  rw [Dial.osc_apply, hf.mean, map_zero, sub_zero]

theorem Pure.erase (hf : Pure d S f) : Pure d.erase S f :=
  ⟨hf.clear.erase, by rw [Dial.erase_avg, hf.mean], fun _ hx hm => (hf.vanish hx hm).erase⟩

theorem High.erase (hi : High d h r S H) : High d.erase h r S H :=
  ⟨hi.patch, hi.clear, hi.lt, hi.inverse⟩

end

namespace High
variable (hi : High d h r S H)
include hi

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem one_lt : 1 < H := d.one_le_qRate.trans_lt hi.lt
omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem pos : 0 < H := zero_lt_one.trans hi.one_lt

theorem mul_tube (hf : Pure d S f) (ha : Tube d U f A) :
    Tube d U (call r * f) (H⁻¹ * A) := by
  intro x hx hm
  by_cases both : x ∈ S ∧ x.2 ∈ d.ang
  · exact (Dial.At.call hm (hi.inverse both.1 hm both.2).1).mul (ha hx hm)
  exact ((Dial.At.call hm (le_refl ‖r x‖)).mul (hf.out hm both)).mono (by
    rw [mul_zero]
    exact mul_nonneg (inv_pos.mpr hi.pos).le (ha hx hm).nonneg)

theorem slip_tube (hp : Patch d U) (hf : Pure d S f) (ha : Tube d U f A) :
    Tube d U (slip d r f) (A * (d.qRate / H)) := by
  intro x hx hm
  rw [show A * (d.qRate / H) = (H⁻¹ * A) * d.qRate by ring]
  exact ((hi.clear.call.mul hf.clear).turn_hum_at hm (fun _ hq hlt =>
    hi.mul_tube hf ha (hp hx hm hq hlt) ⟨hm.1, hq⟩)).neg

theorem slip_pure (hf : Pure d S f) : Pure d S (slip d r f) :=
  let hh := (hi.clear.call.mul hf.clear).hum
  ⟨hh.turn.neg, by rw [slip_apply, map_neg, hh.avg_turn, Dial.avg_hum, map_zero, neg_zero], by
    simpa using hi.slip_tube hi.patch.compl hf hf.vanish⟩

theorem iter (hf : Pure d S f) (n) : Pure d S ((slip d r)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact hi.slip_pure ih

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem ratio_pos : 0 < d.qRate / H :=
  div_pos (zero_lt_one.trans_le d.one_le_qRate) hi.pos

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem ratio_lt : d.qRate / H < 1 := (div_lt_one hi.pos).mpr hi.lt

theorem iter_tube (hp : Patch d U) (hf : Pure d S f) (ha : Tube d U f A) (n : ℕ) :
    Tube d U ((slip d r)^[n] f) (A * (d.qRate / H) ^ n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
    exact hi.slip_tube hp (hi.iter hf n) ih

theorem summable (hf : Pure d S f) : Summable (fun n => (slip d r)^[n] f) := by
  have hp : Patch d.erase univ := fun _ _ _ _ _ _ => trivial
  refine ((summable_geometric_of_lt_one hi.ratio_pos.le hi.ratio_lt).mul_left ‖f‖).of_norm_bounded
    fun n => d.erase.norm_le fun x hx => ?_
  rw [← erase_slip]
  exact hi.erase.iter_tube hp hf.erase (fun _ _ hm => d.erase_at_norm f hm) n trivial hx

theorem climbs_tube (hp : Patch d U) (hf : Pure d S f) (ha : Tube d U f A) :
    Tube d U (climbs d r f) A := by
  intro x hx hm
  rw [climbs, sealImpl_eq]
  have hA := (ha hx hm).nonneg
  let s : AddSubmonoid Echo :=
    ⟨⟨{g | d.At g x A}, Dial.At.add⟩, (Dial.At.zero hm).mono hA⟩
  exact tsum_mem (s := s) (d.isClosed_at x A) fun n =>
    (hi.iter_tube hp hf ha n hx hm).mono
      (mul_le_of_le_one_right hA (pow_le_one₀ hi.ratio_pos.le hi.ratio_lt.le))

theorem climbs_pure (hf : Pure d S f) : Pure d S (climbs d r f) where
  clear := by
    rw [climbs, sealImpl_eq]
    let s : AddSubmonoid Echo :=
      ⟨⟨{g | ClearEcho false d g}, ClearEcho.add⟩, ClearEcho.zero⟩
    exact tsum_mem (s := s) isClosed_clearEcho fun n => (hi.iter hf n).clear
  mean := by
    rw [climbs, sealImpl_eq, d.avg.map_tsum (hi.summable hf)]
    simp_rw [fun n => (hi.iter hf n).mean, tsum_zero]
  vanish := hi.climbs_tube hi.patch.compl hf hf.vanish

theorem climbs_eq (hf : Pure d S f) :
    climbs d r f = f + slip d r (climbs d r f) := by
  have hs := hi.summable hf
  rw [climbs, sealImpl_eq, (slip d r).map_tsum hs]
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using hs.tsum_eq_zero_add

theorem summit_tube (hp : Patch d U) (hf : Pure d S f) (ha : Tube d U f A) :
    Tube d U (summit d r f) A :=
  fun _ hx hm => ((hi.clear.call.mul (hi.climbs_pure hf).clear).hum_at
    (hi.mul_tube (hi.climbs_pure hf) (hi.climbs_tube hp hf ha) hx hm)).mono
    (mul_le_of_le_one_left (ha hx hm).nonneg (inv_le_one_of_one_le₀ hi.one_lt.le))

theorem summit_pure (hf : Pure d S f) : Pure d S (summit d r f) :=
  ⟨(hi.clear.call.mul (hi.climbs_pure hf).clear).hum, d.avg_hum _,
    hi.summit_tube hi.patch.compl hf hf.vanish⟩

theorem summit_norm (hf : Pure d S f) : ‖summit d r f‖ ≤ ‖f‖ := by
  have e : summit d.erase r f = summit d r f := by
    simp only [summit, climbs, Dial.erase_hum, erase_slip]
  rw [← e]
  exact d.erase.norm_le fun _ hm =>
    hi.erase.summit_tube (U := univ) (fun _ _ _ _ _ _ => trivial)
      hf.erase (fun _ _ => d.erase_at_norm f) trivial hm

theorem invert (hf : Pure d S f) : call (dqP h * r) * f = f := by
  apply Packet.ext_ev
  rintro ⟨x, α⟩ hx
  rw [map_mul]
  by_cases both : x ∈ S ∧ x.2 ∈ d.ang
  · rw [call_apply _ hx, TrigonometricField.mul_apply,
      (hi.inverse both.1 hx.1 both.2).2, map_one, one_mul]
  rw [(hf.out hx.1 both).ev_zero, mul_zero]

theorem pass (hf : Pure d S f) : d.pass h (summit d r f) = f := by
  have hc := hi.climbs_pure hf
  rw [Dial.pass, summit, (hi.clear.call.mul hc.clear).rot_hum,
    d.osc_call_mul, hc.osc, ← mul_assoc, ← call_mul, hi.invert hc]
  exact add_eq_of_eq_neg_add ((hi.climbs_eq hf).trans (add_comm ..))

theorem summit_sub (hf : Pure d S f) (hg : Pure d S g) :
    summit d r f - summit d r g = summit d r (f - g) := by
  rw [summit, summit, summit, ← map_sub, ← mul_sub]
  suffices climbs d r f - climbs d r g = climbs d r (f - g) by rw [this]
  simp only [climbs, sealImpl_eq]
  rw [← (hi.summable hf).tsum_sub (hi.summable hg)]
  exact tsum_congr fun n => (iterate_map_sub _ n f g).symm

end High

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem Pure.sub (hf : Pure d S f) (hg : Pure d S g) : Pure d S (f - g) :=
  ⟨hf.clear.sub hg.clear, by rw [map_sub, hf.mean, hg.mean, sub_zero],
    fun _ hx hm => (hf.vanish hx hm).sub (hg.vanish hx hm)⟩

theorem summit_disc {h r : 𝓡 → Plain} {f : 𝓡 → Echo} (hr : Disc r) (hf : Disc f)
    (hi : ∀ z, ‖z‖ < 1 → High d (h z) (r z) S H)
    (hp : ∀ z, ‖z‖ < 1 → Pure d S (f z)) :
    Disc (fun z => summit d (r z) (f z)) := by
  have dh {g : 𝓡 → Echo} (hg : Disc g) : Disc (fun z => d.hum (call (r z) * g z)) :=
    ((hr.map (call.restrictScalars 𝓡)).mul hg).map (d.hum.restrictScalars 𝓡)
  apply dh
  simp only [climbs, sealImpl_eq]
  refine Disc.tsum (fun n => ?_) (fun z hz => (hi z hz).summable (hp z hz))
  induction n with
  | zero => exact hf
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ((dh ih).map (d.turn.restrictScalars 𝓡)).neg

end Bright

end

/-!
## Inverting phase shear where large

The shear is a stable scale; on an open margin of angular supports,
it controls phase, and is attained by the phase derivative when
larger than one. Regularize only at size one.
-/

section

variable [Scale]

namespace Bright

theorem disc_real {f : 𝓡 → 𝓡} (hf : Disc f) : Disc (fun z => cOfReal (f z)) :=
  hf.map (algebraMapCLM 𝓡 𝓒)

private theorem jet_cinv (x : 𝓡) :
    JetBound {v | ‖v‖ ≤ max 1 ‖x‖} (cinv 1) x (max 1 ‖x‖)⁻¹ := by
  rw [max_comm]
  simpa only [norm_one] using cjet_cinv zero_lt_one x

private theorem disc_inv {f} {A} (hf : Disc f) (h : ∀ z, ‖z‖ < 1 → max 1 ‖f z‖ = A) :
    Disc (fun z => cinv 1 (f z)) := by
  have he := h 0 (by simp)
  have ha := he ▸ le_max_left _ _
  have hb z hz := (le_max_right ..).trans_eq (h z hz)
  refine hf.compose_cjet (zero_lt_one.trans_le ha) (fun z hz =>
    um_sub (hb z hz) (hb 0 (by simp))) (regular_cinv zero_lt_one).onSet (A := 1) ?_
  intro y hy
  have hj : A ≤ max 1 ‖y‖ := by
    by_contra! hlt
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
    obtain ⟨h1, h2⟩ := max_lt_iff.mp hlt
    exact he.ge.not_gt (max_lt h1 (by
      rw [← sub_add_cancel (f 0) y]
      exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hy h2)))
  exact ((jet_cinv y).mono_set fun _ hv => le_trans hv hj).mono
    (inv_le_one_of_one_le₀ (le_max_left ..))

end Bright

variable [Params] [FarApart] [MovingLoop]
variable {b : Block} {s : Strip} {h : Plain} {x : PlainPt}

theorem Clear.ofReal {r slow} (hh : Clear slow r h) (x) : cOfReal (cre (h x)) = h x :=
  TrigonometricField.ofReal_cre_apply hh.real x

namespace Bright

theorem q_cjet {r slow} (hr : 1 ≤ r) (hx : x ∈ plain.dom) :
    JetBound (plainCap slow r x) Prod.snd x 1 :=
  (plainCap_q_map hr).cjet (qBand.norm_le hx.2)

end Bright

variable [MovingLoop.Wind] [MovingLoop.Room]
variable [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [Choir]

open Skyline

omit [MovingLoop.Wind] [MovingLoop.Room] [Choir] in
theorem shear_near (b s) {r} (hr : 1 ≤ r) {x y}
    (hx : x ∈ plain.dom) (hy : y ∈ plain.dom) (hn : plainNear false r x y) :
    shear b s y = shear b s x := by
  have et := tempo_eq hn.1.1.1
  simp [tempo] at et
  rw [shear, shear, SkylineLaw.lab_norm_eq b s hy.2 hx.2
    (hn.2.trans_le (inv_le_one_of_one_le₀ hr)), et]

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem shear_patch (b s) (H) : Bright.Patch (dial b s) {x | H ≤ shear b s x} := by
  intro x hx hm q hq hn
  have self := plainNear_self (slow := false) hm (dial b s).one_le_qRate
  exact le_trans hx (shear_near b s (dial b s).one_le_qRate (y := (x.1, q)) hm ⟨hm.1, hq⟩
    ⟨self.1, hn⟩).symm.le

omit [FarApart] [MovingLoop.Wind] [MovingLoop.Room] [Choir] in
theorem gate_near {r} (hr : 1 ≤ r) {slow y} (hg : gate b s x.2 ≠ 0)
    (hn : plainNear slow r x y) : gate b s y.2 ≠ 0 :=
  ((SkylineLaw.gate_mask b s).zero_iff (hn.2.trans_le
    (inv_le_one_of_one_le₀ hr))).not.mpr hg

theorem Steep.jet (ht : Steep b s h) (hx : x ∈ plain.dom) (hg : gate b s x.2 ≠ 0) :
    JetBound (plainCap false (dial b s).qRate x) h x (shear b s x) :=
  have hr := (dial b s).one_le_qRate
  ht.clear.jet hr hx fun _ hy hn =>
    (ht.bound hy (gate_near hr hg hn)).trans_eq (shear_near b s hr hx hy hn)

namespace Bright

def recipRaw (b : Block) (s : Strip) (h : Plain) (x : PlainPt) : 𝓡 :=
  gate b s x.2 * cinv 1 (cre (dqP h x))

def recip (b : Block) (s : Strip) (h : Plain) : Plain :=
  sealImpl (TrigonometricField.build plain (fun x => recipRaw b s h x))

variable (ht : Steep b s h)
include ht

omit [ChargingGeometry.Selected] [SkylineLaw] in
private theorem shear_cre (hx : x ∈ plain.dom) (hg : gate b s x.2 ≠ 0) :
    max 1 ‖cre (dqP h x)‖ = shear b s x := by
  rw [← norm_algebraMap' 𝓒, ← cOfReal_apply, (ht.clear.dqP (dial b s).one_le_qRate).ofReal]
  exact ht.dq hx hg

private theorem recip_jet (hx : x ∈ plain.dom) :
    JetBound (plainCap false (dial b s).qRate x) (recipRaw b s h) x 1 := by
  have hm := SkylineLaw.gate_mask b s
  by_cases hg : gate b s x.2 = 0
  · apply (JetBound.zero zero_le_one).congr
    filter_upwards [continuous_snd.continuousAt.eventually (Metric.ball_mem_nhds _ zero_lt_one)]
      with y hy
    rw [dist_eq_norm] at hy
    rw [recipRaw, (hm.zero_iff hy).mpr hg, zero_mul]
  have hr := (dial b s).one_le_qRate
  have hj : JetBound (plainCap false (dial b s).qRate x) (fun y => cre (dqP h y)) x
      (max 1 ‖cre (dqP h x)‖) := by
    rw [shear_cre ht hx hg]
    exact ((ht.clear.dqP hr).jet hr hx (fun _ hy hn =>
      (le_max_right ..).trans_eq ((ht.dq hy (gate_near hr hg hn)).trans
        (shear_near b s hr hx hy hn)))).cre
  exact (((hm.cjet _).comp_ball (q_cjet hr hx)).mul
    ((jet_cinv _).comp_ball hj)).mono
      (ProductBound.le_one (hm.norm_le _) (by positivity)
        (inv_le_one_of_one_le₀ (le_max_left ..)))

private theorem recip_data :
    plain.Fits (fun y => recipRaw b s h y) ∧ Clear false (dial b s).qRate (recip b s h) := by
  rw [recip, sealImpl_eq]
  refine build_plain
    (((SkylineLaw.gate_mask b s).reg.after RegularOn.id.snd).mul
      ((regular_cinv zero_lt_one).after (dqP h).reg.cre))
    ?_ (fun _ hx => recip_jet ht hx)
    (dial b s).one_le_qRate (dial b s).qRate_le
  intro x _
  rw [recipRaw, recipRaw, (ht.clear.dqP (dial b s).one_le_qRate).period]
  simp [Frame.ez_prod]

private theorem recip_apply (hx : x ∈ plain.dom) :
    recip b s h x = recipRaw b s h x := by
  rw [recip, sealImpl_eq, TrigonometricField.build_apply (recip_data ht).1 hx]

theorem high [Choir.Law] {H} (hl : (dial b s).qRate < H) :
    High (dial b s) h (recip b s h) {x | H ≤ shear b s x} H where
  patch := shear_patch b s H
  clear := (recip_data ht).2
  lt := hl
  inverse {x} hs hx ha := by
    have hr := (dial b s).one_le_qRate
    have hg := dial_gate (q := x.2) ha
    have ht' := hr.trans_lt hl
    have hn : H ≤ ‖cre (dqP h x)‖ := (le_max_iff.mp
      (hs.trans_eq (shear_cre ht hx (by rw [hg]; exact one_ne_zero)).symm)).resolve_left
        ht'.not_ge
    rw [recip_apply ht hx, recipRaw, hg, one_mul, cinv_eq_of_lt zero_lt_one]
    · rw [map_inv₀, (ht.clear.dqP hr).ofReal]
      rw [← norm_algebraMap' 𝓒, ← cOfReal_apply, (ht.clear.dqP hr).ofReal] at hn
      have hp := zero_lt_one.trans ht'
      exact ⟨norm_inv _ |>.trans_le (inv_anti₀ hp hn),
        mul_inv_cancel₀ (norm_pos_iff.mp (hp.trans_le hn))⟩
    · rw [norm_one]
      exact ht'.trans_le hn

omit ht

theorem recip_disc {g : 𝓡 → Plain} (hd : Disc g) (h : ∀ z, ‖z‖ < 1 → Steep b s (g z)) :
    Disc (fun z => recip b s (g z)) := by
  rw [TrigonometricField.disc_iff]
  intro x hx
  refine Disc.congr (f := fun z => cOfReal (recipRaw b s (g z) x)) ?_
    (fun z hz => (recip_apply (h z hz) hx).symm)
  apply disc_real
  by_cases hg : gate b s x.2 = 0
  · simp [recipRaw, hg, Disc.const]
  exact (Disc.const _).mul (disc_inv
    ((TrigonometricField.disc_iff.mp (hd.map (dqP.restrictScalars 𝓡)) _ hx).map cre)
    (fun z hz => shear_cre (h z hz) hx hg))

end Bright

end

/-!
## Local angular through primitive

Apply the uniform-shear solution on the reserves after localization.
We use a time mask selecting at least the shear of a point, and a
fixed-shaped q cutoff (to be used as a kernel) which is compatible
with the angular support. Show agreement for nearby choices.
-/

variable [Scale]

namespace Bright
open Skyline SkylineLaw

variable [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
variable {b : Block} {s : Strip} {h : Plain} {x : PlainPt}
variable {f : Echo}

/-- An oscillatory input. -/
abbrev Solo (d : Dial) (f : Echo) := Pure d univ f

theorem osc_solo {d : Dial} (hf : ClearEcho false d f) : Solo d (d.osc f) :=
  ⟨hf.osc, d.avg_osc _, fun _ hx => (hx trivial).elim⟩

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] in
theorem patch_slice (d : Dial) (x : PlainPt) :
    Patch d {z | z.1 = x.1 ∧ ‖z.2 - x.2‖ < 1} :=
  fun {z} hz _ {q} _ hn => ⟨hz.1, (um_triangle q z.2 _).trans_lt
    (max_lt (hn.trans_le (inv_le_one_of_one_le₀ d.one_le_qRate)) hz.2)⟩

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem eventually_near {slow r} (hx : x ∈ plain.dom) (hr : 1 ≤ r) :
    ∀ᶠ y in 𝓝 x, plainNear slow r x y := by
  have hop : IsOpen {y | plainNear slow r x y} := by
    simp only [plainNear, horizNear, point, ofPred_and]
    refine (((isOpen_lt ?_ continuous_const).inter
      (isOpen_lt ?_ continuous_const)).inter (isOpen_lt ?_ continuous_const)).inter
      (isOpen_lt ?_ continuous_const)
    all_goals fun_prop
  exact hop.mem_nhds (plainNear_self hx hr)

def earlier (t u : 𝓡) : 𝓡 := 1 - ccut ((1 - t) / 2) (1 - u)

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] in
private theorem earlier_high {t u} (ht : t ∈ hours.dom) (h : earlier t u ≠ 0) :
    ‖1 - t‖ ≤ ‖1 - u‖ := by
  by_contra! hlt
  exact h (sub_eq_zero.mpr (ccut_eq_one_of_lt (half_pos (one_sub_pos ht))
    (by simpa [norm_div] using hlt)).symm)

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] in
theorem earlier_one {t u} (ht : t ∈ hours.dom) (hu : ‖u - t‖ < ‖1 - t‖) : earlier t u = 1 := by
  rw [earlier, ccut_eq_zero (half_pos (one_sub_pos ht)), sub_zero]
  refine le_trans ?_ (le_abs_self _)
  have : u - t < (1 - t) / 2 :=
    col_lt (half_pos (one_sub_pos ht)).le (by simpa [norm_div] using hu)
  linarith only [this]

variable [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw]

/-- Kernel window on differences. -/
def window (t : 𝓡) : 𝓡 := ccut reach t

omit [Params] [FarApart] [MovingLoop] [MovingLoop.Wind]
  [MovingLoop.Room] [Layout] [ChargingGeometry.Selected] [SkylineLaw] in
theorem window_regular : Regular window := regular_ccut _

section

omit [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]

theorem window_cjet (t) : JetBound {v | ‖v‖ ≤ 1} window t 1 :=
  (cjet_ccut reach_pos _).mono_set fun _ hv =>
    le_trans hv (reach_norm.ge.trans (le_max_right ..))

theorem window_one {t} (h : ‖t‖ < 1) : window t = 1 :=
  ccut_eq_one_of_lt reach_pos (by rwa [reach_norm])

theorem window_small {t} (h : window t ≠ 0) : |t| < reach :=
  lt_of_not_ge fun hn => h (ccut_eq_zero reach_pos hn)

theorem window_reach {q w} (h : window (q - w) ≠ 0) : |q - w| ≤ 2 * reach :=
  (window_small h).le.trans (le_mul_of_one_le_left reach_pos.le one_le_two)

end

variable [Choir] [Choir.Law]

def shroud (x y : PlainPt) : 𝓡 :=
  earlier (Frame.t x) (Frame.t y) * window (x.2 - y.2)

def curtain (x : PlainPt) : Plain := TrigonometricField.build plain (fun y => shroud x y)

/-- Localized source. -/
def loc (x : PlainPt) (f : Echo) : Echo := call (curtain x) * f

/-- Uniform solution for the localized source. -/
def topAt (b : Block) (s : Strip) (h : Plain) (f : Echo) (x : PlainPt) :=
  summit (dial b s) (recip b s h) (loc x f)

variable {y : PlainPt} (hx : x ∈ plain.dom)
include hx

omit [Choir] [Choir.Law] [MovingLoop.Wind] [MovingLoop.Room] in
private theorem shroud_jet {r} (hr : 1 ≤ r) (hy : y ∈ plain.dom) :
    JetBound (plainCap false r y) (shroud x) y 1 := by
  have ht := half_pos (one_sub_pos (Screen.point_mem hx).1)
  have time : JetBound (plainCap false r y)
      (fun z => ccut ((1 - Frame.t x) / 2) (1 - Frame.t z)) y 1 :=
    (cjet_ccut ht _).comp_affine 1 (-Frame.t) (by
      intro v hv
      simp only [mem_ofPred_eq]
      refine le_trans ?_ (le_max_left ..)
      simpa [tempo, sub_eq_add_neg] using!
        (hv.1.1.1 : ‖Frame.t v‖ ≤ (tempo false (Frame.t y))⁻¹))
  exact ((JetBound.const_of norm_one.le).sub_same time).mul_one_left ((window_cjet _).comp_ball
    ((JetBound.const_of (qBand.norm_le hx.2)).sub_same (q_cjet hr hy)))

omit [Choir] [Choir.Law] in
private theorem curtain_data (d : Dial) :
    plain.Fits (fun y => shroud x y) ∧ Clear false d.qRate (curtain x) :=
  build_plain (((RegularOn.const _).sub ((regular_ccut _).after
    ((RegularOn.const _).sub (RegularOn.id.clm Frame.t)))).mul
    (window_regular.after ((RegularOn.const _).sub RegularOn.id.snd)))
    (by intros; simp only [shroud, map_add, Frame.t_ez]; simp [Frame.ez_prod])
    (fun _ hy => shroud_jet hx d.one_le_qRate hy)
    d.one_le_qRate d.qRate_le

section

omit [Choir.Law]

theorem curtain_apply (hy : y ∈ plain.dom) : curtain x y = shroud x y :=
  TrigonometricField.build_apply (curtain_data hx (dial .reserve .ld)).1 hy

private theorem loc_norm (f : Echo) : ‖loc x f‖ ≤ ‖f‖ := by
  have hc : ‖curtain x‖ ≤ 1 := by
    refine TrigonometricField.norm_le (fun y hy => ?_)
    rw [curtain_apply hx hy, cOfReal_apply, norm_algebraMap']
    exact (shroud_jet hx le_rfl hy).norm
  exact um_mul_left ((norm_call _).trans_le hc) le_rfl

theorem loc_ev (hy : y ∈ plain.dom)
    (ht : ‖Frame.t y - Frame.t x‖ < ‖1 - Frame.t x‖)
    (hq : ‖y.2 - x.2‖ < 1) (α) :
    Packet.ev (y, α) (loc x f) = Packet.ev (y, α) f := by
  rw [loc, map_mul, call_apply _ ⟨hy, trivial⟩, curtain_apply hx hy, shroud,
    earlier_one (Screen.point_mem hx).1 ht, window_one (by rwa [norm_sub_rev]),
    one_mul, map_one, map_one, one_mul]

end

variable {H : ℝ} (hs : H ≤ shear b s x) (hf : Solo (dial b s) f)

include hs hf

private theorem loc_pure : Pure (dial b s) {y | H ≤ shear b s y} (loc x f) where
  clear := (curtain_data hx _).2.call.mul hf.clear
  mean := by rw [loc, Dial.avg_call_mul, hf.mean, mul_zero]
  vanish := by
    intro y hn hy
    apply Dial.at_of_ev_zero hy
    intro α
    rw [loc, map_mul]
    by_cases ha : y.2 ∈ (dial b s).ang
    · rw [Choir.Law.ang] at ha
      have hz : shroud x y = 0 := by
        by_contra h
        obtain ⟨ht, hw⟩ := mul_ne_zero_iff.mp h
        apply hn
        exact hs.trans (max_le_max le_rfl (mul_le_mul
          (reach_lab ha (window_reach hw)).le
          (earlier_high (Screen.point_mem hx).1 ht) (norm_nonneg _) (norm_nonneg _)))
      rw [call_apply _ ⟨hy, trivial⟩, curtain_apply hx hy, hz, map_zero, map_zero, zero_mul]
    · rw [(hf.off hy ha).ev_zero, mul_zero]

variable (ht : Steep b s h) (hl : (dial b s).qRate < H)

include ht hl

theorem topAt_pure : Pure (dial b s) {y | H ≤ shear b s y} (topAt b s h f x) :=
  (high ht hl).summit_pure (loc_pure hx hs hf)

theorem topAt_norm : ‖topAt b s h f x‖ ≤ ‖f‖ :=
  ((high ht hl).summit_norm (loc_pure hx hs hf)).trans (loc_norm hx _)

theorem topAt_pass : (dial b s).pass h (topAt b s h f x) = loc x f :=
  (high ht hl).pass (loc_pure hx hs hf)

theorem topAt_near (hy : y ∈ plain.dom) (hn : plainNear false 1 x y) (α) :
    Packet.ev (y, α) (topAt b s h f x) = Packet.ev (y, α) (topAt b s h f y) := by
  have px := loc_pure hx hs hf
  have py := loc_pure hy (hs.trans_eq (shear_near b s le_rfl hx hy hn).symm) hf
  have hi := high ht hl
  rw [← sub_eq_zero, ← map_sub, topAt, topAt, hi.summit_sub px py]
  refine (hi.summit_tube (patch_slice _ y) (px.sub py) (A := 0) ?_
    ⟨rfl, by simp⟩ hy).ev_zero α
  intro z hz hm
  refine Dial.at_of_ev_zero hm (fun β => ?_)
  have he : Frame.t z = Frame.t y := congrArg (fun p => p.1.1) hz.1
  have hzq : ‖z.2 - x.2‖ < 1 :=
    (um_triangle _ _ _).trans_lt (max_lt hz.2 (by simpa using hn.2))
  rw [map_sub, loc_ev hx hm _ hzq, loc_ev hy hm _ hz.2, sub_self]
  · rw [he, sub_self, norm_zero]
    exact norm_pos_iff.mpr (one_sub_pos (Screen.point_mem hy).1).ne'
  · rw [he]
    simpa [tempo] using! hn.1.1.1

omit ht hf

theorem topAt_disc {h : 𝓡 → Plain} {g : 𝓡 → Echo} (dh : Disc h) (dg : Disc g)
    (ht : ∀ z, ‖z‖ < 1 → Steep b s (h z))
    (hg : ∀ z, ‖z‖ < 1 → Solo (dial b s) (g z)) :
    Disc (fun z => topAt b s (h z) (g z) x) :=
  summit_disc (recip_disc dh ht) ((Disc.const _).mul dg)
    (fun z hz => high (ht z hz) hl)
    (fun z hz => loc_pure hx hs (hg z hz))

end Bright
end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes
