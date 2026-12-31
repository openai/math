module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Bright.ReserveKernel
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
open Skyline SkylineLaw

variable [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
variable [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [Choir] [Choir.Law]

-- Stay in the solution context throughout the assembly.

variable {b : Block} {s : Strip} {h : Plain} {x : PlainPt}
variable {f : Echo}

/-!
## The reserve kernel as a lifted packet

Its derivative error vanishes at high shear. We project to mean zero
rather than also proving the unprojected kernel has mean zero.
-/

section

variable {p : EchoPt} {A : ℝ}

/-- Proposed primitive, on reserves. -/
def answer (b : Block) (s : Strip) (h : Plain) (f : Echo) :=
  (dial b s).osc (voice (chord b s h f))

def error (b : Block) (s : Strip) (h : Plain) (f : Echo) :=
  f - (dial b s).pass h (answer b s h f)

omit [MovingLoop.Wind] [MovingLoop.Room] [Layout]
  [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [Choir] [Choir.Law] in
private theorem keep {d : Dial} {g : Echo} (hb : d.Bare)
    (hf : ClearEcho false d f) (hg : ClearEcho false d g)
    (ho : d.osc g = g) (hx : x ∈ plain.dom)
    (he : ∀ α, ear f (x, α) = ear g (x, α)) (α) :
    ear (d.osc f) (x, α) = ear g (x, α) := by
  have eq β : Packet.ev (x, β) f = Packet.ev (x, β) g := by
    rw [ev_ear hf hb, ev_ear hg hb, he]
  have ha : d.At (f - g) x 0 := Dial.at_of_ev_zero hx fun β => by rw [map_sub, eq, sub_self]
  apply ear_congr
  have e := ha.osc.ev_zero α
  rwa [map_sub, ho, map_sub, sub_eq_zero] at e

variable (hb : (dial b s).Bare)
include hb
section
variable (ht : Steep b s h)
  (hf : Solo (dial b s) f)

include ht hf

private theorem kernel :
    ClearEcho false (dial b s) (voice (chord b s h f)) ∧
    EqOn (ear (voice (chord b s h f))) (chord b s h f) drum.dom := by
  refine sing (A := ‖f‖) (chord_reg b s h f)
    (fun p _ => chord_period hf ht p)
    (fun p _ => chord_cycle hf _ p)
    (fun _ => chord_off hf) (fun p hp => ?_)
  rcases le_or_gt (shear b s p.1) 1 with hl | hl
  · exact chord_low hb ht hf hp hl
  · obtain ⟨g, hg, _, hn, _, he⟩ := chord_high_near hb ht hf hp.1 hl
    exact ((ear_jet hg hp).mono hn).congr
      ((continuous_fst.continuousAt.eventually he).mono fun _ h => h _)

theorem answer_solo : Solo (dial b s) (answer b s h f) :=
  osc_solo (kernel hb ht hf).1

theorem error_solo : Solo (dial b s) (error b s h f) := by
  have hg := answer_solo hb ht hf
  apply hf.sub
  refine ⟨hg.clear.turn.add
    ((ht.clear.dqP (dial b s).one_le_qRate).call.mul hg.clear.rot), ?_,
    fun _ hx => (hx trivial).elim⟩
  rw [Dial.pass, map_add, hg.clear.avg_turn, hg.mean, Dial.avg_call_mul, hg.clear.avg_rot,
    mul_zero, map_zero, add_zero]

theorem answer_bound (hx : x ∈ plain.dom)
    (ha : ∀ q ∈ qBand.dom, (dial b s).At f (x.1, q) A) :
    (dial b s).At (answer b s h f) x A :=
  (at_ear (kernel hb ht hf).1 hb hx fun α => by
    rw [(kernel hb ht hf).2 (show (x, α) ∈ drum.dom from ⟨hx, trivial⟩)]
    exact chord_bound ⟨hx, trivial⟩ ha).osc

theorem error_high (hx : x ∈ plain.dom) (hl : 1 < shear b s x) :
    (dial b s).At (error b s h f) x 0 := by
  obtain ⟨g, hg, ho, _, hd, he⟩ := chord_high_near hb ht hf hx hl
  apply at_ear (error_solo hb ht hf).clear hb hx
  intro α
  have near : ear (answer b s h f) =ᶠ[𝓝 (x, α)] ear g := by
    filter_upwards [continuous_fst.continuousAt.eventually he,
      continuous_fst.continuousAt.eventually (plain.isOpen.mem_nhds hx)] with p e hm
    exact keep hb (kernel hb ht hf).1 hg ho hm
      (fun β => ((kernel hb ht hf).2 (show (p.1, β) ∈ drum.dom from ⟨hm, trivial⟩)).trans (e β))
      p.2
  rw [error, ear_sub, path_local hb ht ⟨hx, trivial⟩ near, hd, sub_self, norm_zero]

theorem error_bound (hx : x ∈ plain.dom)
    (ha : ∀ q ∈ qBand.dom, (dial b s).At f (x.1, q) A) :
    (dial b s).At (error b s h f) x A := by
  have hn := (ha x.2 hx.2).nonneg
  rcases lt_or_ge 1 (shear b s x) with hl | hl
  · exact (error_high hb ht hf hx hl).mono hn
  by_cases hna : x.2 ∉ (dial b s).ang
  · exact ((error_solo hb ht hf).off hx hna).mono hn
  have hg := ang_gate (not_not.mp hna)
  have cd := (answer_solo hb ht hf).clear
  rw [error, Dial.pass, hb.turn_apply]
  apply (ha x.2 hx.2).sub
  apply Dial.At.add
  · simpa [hb.qRate_one] using cd.q_at hx
      (fun q hq _ => answer_bound hb ht hf (x := (x.1, q)) ⟨hx.1, hq⟩ ha)
  · exact ((Dial.At.call hx
      ((le_max_right ..).trans ((ht.dq hx hg).le.trans hl))).mul
      (cd.rot_at_bare hb (answer_bound hb ht hf hx ha))).mono (one_mul _).le

end
section
variable {h : 𝓡 → Plain} {f : 𝓡 → Echo} (dh : Disc h) (df : Disc f)
  (ht : ∀ z, ‖z‖ < 1 → Steep b s (h z))
  (hf : ∀ z, ‖z‖ < 1 → Solo (dial b s) (f z))
include dh df ht hf

theorem answer_disc : Disc (fun z => answer b s (h z) (f z)) := by
  have hk z hz := kernel hb (ht z hz) (hf z hz)
  refine (disc_ear hb (fun z hz => (hk z hz).1) ?_).map ((dial b s).osc.restrictScalars 𝓡)
  intro p hp
  refine Disc.congr ?_ (fun z hz => ((hk z hz).2 hp).symm)
  rcases le_or_gt (shear b s p.1) 1 with hl | hl
  · exact chord_low_disc hb dh df ht hf hp hl
  · exact chord_high_disc hb dh df ht hf hp hl

theorem error_disc : Disc (fun z => error b s (h z) (f z)) :=
  have ha := answer_disc hb dh df ht hf
  df.sub ((ha.map ((dial b s).turn.restrictScalars 𝓡)).add
    ((dh.map ((call.comp dqP).restrictScalars 𝓡)).mul
      (ha.map ((dial b s).rot.restrictScalars 𝓡))))

end

end

/-!
## Sampling the kernel error term

This term can occur only for reserves with phase shear trivial
in the valuation scale. Sampling there preserves bounds.
-/

section

def loose (b : Block) (s : Strip) (h : Plain) (f : Echo) (x : PlainPt) : 𝓡 :=
  ear (error b s h f) (x, (dial b s).phase h x)

/-- New plain source correction, on reserves. -/
def slack (b : Block) (s : Strip) (h : Plain) (f : Echo) : Plain :=
  sealImpl (TrigonometricField.build plain (fun x => loose b s h f x))

variable (hb : (dial b s).Bare)
include hb

private def traceable (b : Block) (s : Strip) (x : PlainPt) : Prop :=
  gate b s x.2 ≠ 0 ∧ shear b s x ≤ 1

section
variable (ht : Steep b s h) (hf : Solo (dial b s) f)
include ht

omit [Choir.Law] in
private theorem phase_map (hx : x ∈ plain.dom) (htx : traceable b s x) :
    PositiveOrderJetBound (plainCap false (dial b s).qRate x) (fun x => (x, (dial b s).phase h x)) x
      ((dial b s).cap false (x, (dial b s).phase h x)) := by
  rw [hb.qRate_one, bare_cap hb]
  have i := PositiveOrderJetBound.refl x (zero_mem_plainCap (slow := false) (x := x) le_rfl)
  have j : PositiveOrderJetBound (plainCap false 1 x) (fun y => (dial b s).period * Frame.z y) x
      {v | ‖v‖ ≤ 1} :=
    i.fst.fst.snd.const_smul _ fun _ hv => um_smul_left (Dial.norm_period _).le
      (le_trans hv (inv_le_one_of_one_le₀ (MovingLoop.one_le_g _)))
  exact i.prod (j.add (h_low hb ht hx htx.1 htx.2).map fun _ hu _ hv => um_add hu hv)

include hf

private theorem loose_zero (hx : x ∈ plain.dom) (hn : ¬ traceable b s x) :
    loose b s h f x = 0 := by
  rcases lt_or_ge 1 (shear b s x) with hl | hl
  · exact ear_zero (error_high hb ht hf hx hl) _
  · exact ear_zero ((error_solo hb ht hf).off hx fun ha =>
      hn ⟨ang_gate ha, hl⟩) _

private theorem loose_jet (hx : x ∈ plain.dom) :
    JetBound (plainCap false (dial b s).qRate x) (loose b s h f) x ‖error b s h f‖ := by
  by_cases ha : traceable b s x
  · exact (ear_jet (error_solo hb ht hf).clear
      (p := (x, (dial b s).phase h x)) ⟨hx, trivial⟩).comp
      (f := fun x => (x, (dial b s).phase h x)) (phase_map hb ht hx ha)
  · apply (JetBound.zero (norm_nonneg _)).congr
    filter_upwards [plain.isOpen.mem_nhds hx, eventually_near (slow := false) hx le_rfl]
      with y hy hn
    exact loose_zero hb ht hf hy fun hty => ha ⟨gate_near le_rfl hty.1 (hn.symm hx),
      (shear_near b s le_rfl hx hy hn).symm.trans_le hty.2⟩

theorem slack_data : Clear false (dial b s).qRate (slack b s h f) ∧
    ∀ x ∈ plain.dom, slack b s h f x = loose b s h f x := by
  have hz := (error_solo hb ht hf).clear
  have per : Function.Periodic (ear (error b s h f)) (Frame.ez, (dial b s).period) := by
    simpa only [Frame.ez_prod, Prod.mk_add_mk, add_zero, zero_add] using!
      (ear_period hz).add_period (ear_cycle hz)
  have hp : Function.Periodic (loose b s h f) Frame.ez := by
    intro x
    rw [loose, loose, ← per (x, _), Dial.phase, Dial.phase, map_add, Frame.z_ez,
      mul_add, mul_one, ht.clear.period, add_right_comm]
    rfl
  have hr : RegularOn (loose b s h f) plain.dom :=
    (ear_reg _).comp
      (RegularOn.id.prod (((RegularOn.const _).mul (RegularOn.id.clm Frame.z)).add h.reg.cre))
      (fun _ hx => ⟨hx, trivial⟩)
  obtain ⟨fit, clear⟩ := build_plain hr (fun x _ => hp x) (fun _ => loose_jet hb ht hf)
    (dial b s).one_le_qRate (dial b s).qRate_le
  rw [slack, sealImpl_eq]
  exact ⟨clear, fun _ hx => TrigonometricField.build_apply fit hx⟩

theorem slack_bound {A} (hx : x ∈ plain.dom)
    (ha : ∀ q ∈ qBand.dom, (dial b s).At f (x.1, q) A) :
    ‖slack b s h f x‖ ≤ A := by
  rw [(slack_data hb ht hf).2 _ hx, cOfReal_apply, norm_algebraMap']
  exact (norm_cre_le _).trans ((error_bound hb ht hf hx ha).val 0 _)

theorem slack_eq (hx : x ∈ plain.dom) :
    let d := dial b s
    Packet.ev (x, d.alpha x.2 (d.phase h x)) (f - d.pass h (answer b s h f)) =
      Pack.embed (slack b s h f x) := by
  have e : (dial b s).alpha x.2 = id := by
    have he : (dial b s).chi x.2 = id := by funext; simp [Dial.chi, hb.identity]
    rw [Dial.alpha, he]
    exact funext (Function.leftInverse_invFun Function.injective_id)
  dsimp only
  rw [(slack_data hb ht hf).2 _ hx, e]
  exact ev_ear (error_solo hb ht hf).clear hb _

end

theorem slack_disc {h : 𝓡 → Plain} {f : 𝓡 → Echo}
    (dh : Disc h) (df : Disc f)
    (ht : ∀ z, ‖z‖ < 1 → Steep b s (h z))
    (hf : ∀ z, ‖z‖ < 1 → Solo (dial b s) (f z)) :
    Disc (fun z => slack b s (h z) (f z)) := by
  rw [TrigonometricField.disc_iff]
  intro x hx
  refine Disc.congr ?_ (fun z hz => ((slack_data hb (ht z hz) (hf z hz)).2 x hx).symm)
  apply disc_real
  by_cases ha : traceable b s x
  · refine ear_move hb hx (error_disc hb dh df ht hf)
      (fun z hz => (error_solo hb (ht z hz) (hf z hz)).clear)
      ((Disc.const _).add ((TrigonometricField.disc_iff.mp dh x hx).map cre)) ?_
    have hs z hz := (norm_cre_le _).trans (((ht z hz).bound hx ha.1).trans ha.2)
    intro z hz
    rw [Dial.phase, Dial.phase, add_sub_add_left_eq_sub]
    exact um_sub (hs z hz) (hs 0 (by simp))
  · exact (Disc.const _).congr fun z hz => (loose_zero hb (ht z hz) (hf z hz) hx ha).symm

end

/-!
## Putting together the through primitive on lifted fields

Given phase h and lifted source f:
* On ordinary strips use the uniform series. There's no error.
* On reserves use the integral operator, sampling the error.
* Thus in both cases the **only** remaining term on integrating through
  is a plain source. On ordinary strips it is exactly the mean.
-/

def solo (b : Block) (s : Strip) (h : Plain) (f : Echo) : Echo × Plain :=
  if b < .reserve then (summit (dial b s) (recip b s h) f, 0)
  else (answer b s h f, slack b s h f)

structure Part (b : Block) (s : Strip) (h : Plain) (f : Echo) (p : Echo × Plain) : Prop where
  clear : ClearEcho false (dial b s) p.1
  plain : Clear false (dial b s).qRate p.2
  mean : (dial b s).avg p.1 = 0
  bound {x : PlainPt} {A} : x ∈ LayerCharging.plain.dom →
    (∀ q ∈ qBand.dom, (dial b s).At f (x.1, q) A) →
    (dial b s).At p.1 x A ∧ ‖p.2 x‖ ≤ A
  front : b < .reserve → p.2 = 0
  pass {x : PlainPt} : x ∈ LayerCharging.plain.dom →
    let d := dial b s
    Packet.ev (x, d.alpha x.2 (d.phase h x)) (f - d.pass h p.1) = Pack.embed (p.2 x)

omit [FarApart] [MovingLoop.Wind] [MovingLoop.Room]
  [Layout] [ChargingGeometry.Selected] [SkylineLaw] in
private theorem rate_small (b s) : (dial b s).qRate < ‖Slot.Bg‖ :=
  (pitch b s).qRate_le.trans_lt (by trop [])

omit [MovingLoop.Wind] [MovingLoop.Room] in
private theorem ordinary (hb : b < .reserve) (hx : x ∈ plain.dom)
    (ha : x.2 ∈ (dial b s).ang) :
    ‖Slot.Bg‖ ≤ shear b s x := by
  have hv : ‖Slot.vStar‖ ≤ ‖lab b s x.2‖ := by
    cases h : channel b s with
    | plain => rw [Choir.Law.ang, ang_plain h] at ha; exact ha.elim
    | refill => exact (hb.ne (channel_refill_iff.mp h).1).elim
    | main => exact (lab_main h hx.2).ge
    | fast => rw [lab_fast h hx.2]; trop []
  apply le_max_of_le_right
  exact le_trans (by trop [])
    (mul_le_mul hv (hours_left (Screen.point_mem hx).1) (norm_nonneg _) (norm_nonneg _))

private theorem ordinary_pure (hb : b < .reserve) (hf : Solo (dial b s) f) :
    Pure (dial b s) {x | ‖Slot.Bg‖ ≤ shear b s x} f :=
  ⟨hf.clear, hf.mean, fun _ hn hx => hf.off hx (fun ha => hn (ordinary hb hx ha))⟩

theorem part (ht : Steep b s h) (hf : Solo (dial b s) f) :
    Part b s h f (solo b s h f) := by
  rw [solo]
  split
  next hb =>
    have hi := high ht (rate_small b s)
    have hf := ordinary_pure hb hf
    have hp := hi.summit_pure hf
    refine ⟨hp.clear, Clear.zero, hp.mean, fun {x A} hx ha => ⟨?_, ?_⟩, fun _ => rfl,
      fun hx => ?_⟩
    · exact hi.summit_tube (patch_slice _ x) hf
        (fun y he hm => by rw [← Prod.eta y, he.1]; exact ha _ hm.2)
        ⟨rfl, by simp⟩ hx
    · simpa using (ha x.2 hx.2).nonneg
    · simp [hi.pass hf]
  next hn =>
    have hb := (pitch b s).tail (le_of_not_gt hn)
    have ha := answer_solo hb ht hf
    exact ⟨ha.clear, (slack_data hb ht hf).1, ha.mean,
      fun hx hm => ⟨answer_bound hb ht hf hx hm, slack_bound hb ht hf hx hm⟩,
      fun h => (hn h).elim, fun hx => slack_eq hb ht hf hx⟩

theorem solo_disc {h : 𝓡 → Plain} {f : 𝓡 → Echo} (dh : Disc h) (df : Disc f)
    (ht : ∀ z, ‖z‖ < 1 → Steep b s (h z))
    (hf : ∀ z, ‖z‖ < 1 → Solo (dial b s) (f z)) :
    Disc (fun z => solo b s (h z) (f z)) := by
  by_cases hb : b < .reserve
  · simp only [solo, ite_eq_left hb]
    exact (summit_disc (recip_disc dh ht) df
      (fun z hz => high (ht z hz) (rate_small b s))
      (fun z hz => ordinary_pure hb (hf z hz))).prodMk (Disc.const _)
  · simp only [solo, ite_eq_right hb]
    have hd := (pitch b s).tail (le_of_not_gt hb)
    exact (answer_disc hd dh df ht hf).prodMk (slack_disc hd dh df ht hf)

variable {slow : Bool}

omit [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [Choir.Law] in
theorem finish_part (hf : ClearEcho slow (dial b s) f)
    (hs : slow = true → (dial b s).osc f = 0)
    {p} (hp : Part b s h ((dial b s).osc f) p) :
    Refrain slow b s h f (p.1, (dial b s).avg f + p.2) := by
  have zero (ho : (dial b s).osc f = 0) : p.1 = 0 ∧ p.2 = 0 := by
    have hb x (hx : x ∈ plain.dom) := hp.bound hx (fun q hq => by
      rw [ho]
      exact Dial.At.zero ⟨hx.1, hq⟩)
    refine ⟨norm_le_zero_iff.mp ((dial b s).norm_le (fun _ hx => (hb _ hx).1)),
      norm_le_zero_iff.mp (TrigonometricField.norm_le fun _ hx => (hb _ hx).2)⟩
  have clear : ClearEcho slow (dial b s) p.1 ∧ Clear slow (dial b s).qRate p.2 := by
    cases slow
    · exact ⟨hp.clear, hp.plain⟩
    · rw [(zero (hs rfl)).1, (zero (hs rfl)).2]
      exact ⟨.zero, .zero⟩
  refine ⟨clear.1, hf.avg.add clear.2, hp.mean, ?_, fun hb => by simp [hp.front hb],
    fun ho => by rw [(zero ho).1, (zero ho).2, add_zero],
    fun hx ha => (hp.bound hx ha).1, ?_⟩
  · intro x A hx ha
    have hb := hp.bound hx (fun q hq => (ha q hq).osc)
    exact ⟨hb.1, um_add ((ha x.2 hx.2).avg) hb.2⟩
  · intro x hx
    dsimp only
    rw [map_add, ← sub_sub, ← Dial.osc_apply, map_sub,
      call_apply _ ⟨hx, trivial⟩, ← hp.pass hx, map_sub, sub_sub_cancel]

abbrev solution : Riff where
  Tuned := Steep
  riff b s h f :=
    let p := solo b s h ((dial b s).osc f)
    (p.1, (dial b s).avg f + p.2)

theorem solution_law : letI := solution; RiffLaw := by
  let := solution
  refine ⟨fun ht => Steep.clear ht, fun ht => Steep.norm ht,
    fun ht hf hs => finish_part hf hs (part ht (osc_solo hf.relax)), ?_⟩
  intro b s h f dh df ht hf
  have d := solo_disc dh (df.map ((dial b s).osc.restrictScalars 𝓡)) ht
    (fun z hz => osc_solo (hf z hz))
  exact d.fst.prodMk ((df.map ((dial b s).avg.restrictScalars 𝓡)).add d.snd)

end HarmonicTransfer.LayerCharging.Bright

namespace HarmonicTransfer.LayerCharging.Bright
open Analysis.AsymptoticField

theorem riffStep :
    WStep (FarApart MovingLoop.Room Choir.Law SkylineLaw) (Riff RiffLaw : Accept) := by
  filter_upwards
  intros
  let := solution
  exact ⟨solution, solution_law, ⟨fun ht => ht⟩⟩

end HarmonicTransfer.LayerCharging.Bright

end

end OAI.MathematicalPhysics.NavierStokes
