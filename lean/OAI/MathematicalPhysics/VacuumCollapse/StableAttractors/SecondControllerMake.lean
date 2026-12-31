module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondMount
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Catch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Device
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelRank
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Install -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondKernelRecovery -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Transmit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Solve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondConicVoiceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Gain -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Eval -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveClip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelSystem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondKernelEmission

-- internal

/-!
# Controller Theorem

Synthesis and realization of controller nodes ([V] I5–6, K). This
supplies the stabilizing *linear* local feedback law, on the macroscopic
equation. For implementation of the law with waves see `Second.Focus.Training`.

Here we put together

* scalar synthesis (`Transmit`),
* installation on an actual venue, including Chip kernels (`Install`),
* the device laws (`Quartic.Gain`),
* existence of a solution on the Chip with estimates (`Solve`),
* return to the real macro problem (`Kernel.Recovery`).

The Chip uses smooth kernels on entire label spaces; the real problem
uses labels in beams, and emissions realized by profiles. Rather than
any global operator equivalence (e.g. identifying the emission up to
some whole test space), we check the equations match for the evaluations
we actually need.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

-- begin internal

noncomputable section

namespace Switchboard

open scoped Accelerate FastAdditive
open Set Filter Topology
open Focus Focus.Control Kernel

variable {c : Source.Config}
variable {R : ℝ} {j : Job c}

/-! ### Interface with actual devices and emissions -/

/-- From ambient chip inputs to actual signals. -/
def signal (j : Job c) (y : Playback j.Id) : Signal j :=
  fun i n => if n < 0 then 0 else y n.toNat i ∘ addr

def agrees (w : Playback j.Id) (o : Signal j) : Prop :=
  ∀ n i, ∀ z ∈ patch j i, w n i (addr z) = o i n z

variable {b : Chip j.root.U j.Id} (hb : Fit j b)
variable {v : j.Venue} (hg : Ground j) (hv : v.Central R)

/-- Program matches device action on smooth inputs and tests. -/
def Matches (v : j.Venue) (u : Harp j) (L : Program j.Id) : Prop :=
  (∀ i t, v.T ≤ |t - j.tv i| → L i t = 0) ∧
  ∀ i t (f g : Label → ℝ), COn ⊤ f univ → COn ⊤ g univ →
    L i t (slice f t) (slice g t) =
      Quartic.device (j.base.pull ((j.beam i).a.pos t))
        (v.tip u i 1 ∘ X.cons t) (fun d => f (t, d)) (fun d => g (t, d))

section
open Quartic

def pick (k : ℤ) : (Fin 2 → ℂ) →L[ℝ] Fin 2 → ℂ :=
  if k = 1 then .id ℝ _
  else if k = -1 then (starL' ℝ).toContinuousLinearMap
  else 0

lemma pick_neg (k : ℤ) (x : Fin 2 → ℂ) : pick (-k) x = star (pick k x) := by
  simp only [pick, neg_eq_iff_eq_neg, neg_neg]
  by_cases h : k = 1
  · subst k; norm_num
  · rw [ite_eq_right h]
    split <;> simp

include hb hv in
lemma tune (voice : v.Voice) (K : Scale) (i : j.Id) :
    ∃ (δ : ℋ ℝ) (u : ℋ Profile) (L : ℋ (Forms Test)),
      Quartic.Tuned K (j.base.pull ∘ (j.beam i).a.pos) (b.time i) (b.detector i)
        (v.basis i) eval (-b.strength i) δ u L := by
  rw [hb.time]
  apply Quartic.tune K _ (hb.good i) _ _
    (eval_reg _ (shell_inside (hb.good i).d)) (neg_pos.mpr (hb.sign i))
  · have axis := (hv.beam i).axis (j.tv i) (by
      simpa [Job.tv] using (mul_pos (by norm_num : (0:ℝ) < 32) hv.pos).le)
    filter_upwards [axis.near] with t ht
    refine ⟨ht.at_pos.eventually_temporal.self_of_nhds, ?_⟩
    simpa only [Job.G, ER.tensor, ER.pack_unpack] using! (ht.at_pos.smooth.chain ht.pos_reg).pack
  · rw [hb.aim, Job.tv, X.cons_tail]
    filter_upwards [Metric.closedBall_mem_nhds (j.beam i).o
      (mul_pos (by norm_num : (0:ℝ) < 8) hv.pos)] with x hx hl
    exact ⟨voice.smooth i x hl, voice.stereo i x ⟨hl, hx⟩⟩

include hb hv in
/-- Get wave amplitudes and Program matching one another (device tests);
the Program approximates our prescribed detectors as required. -/
theorem devices (voice : v.Voice) (K : Scale) :
    ∃ (δ : ℋ (j.Id → ℝ)) (L : ℋ (Program j.Id)) (u : ℋ (Harp j)),
      b.Plays K δ L ∧ Ev (Matches v u L) ∧
      Harp.OK j K 0 u ∧
      Ev (∀ i (x : X 4), Veil.Label x → |x 0 - j.tv i| < v.T →
        Quartic.Circular (j.base.pull ((j.beam i).a.pos (x 0))) (X.tail x)
          (v.tip u i 1 x)) := by
  choose δ u L h using tune hb hv voice K
  refine ⟨fun i => δ i, fun i => L i, fun i k x => pick k (u i x), ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i => (h i).positive, fun i => (h i).short, fun i =>
      (h i).pulse.mono fun p => p.duration, fun i =>
      ⟨(h i).pulse.mono fun p => p.smooth, (h i).forms⟩, fun i t ε he => ?_⟩
    exact ((h i).close ε he).mono fun hc => by
      erw [sub_eq_add_neg (δ i • L i t),
        ← neg_smul (b.strength i * _) ((b.sensor i).smulRight (b.sensor i)), ← neg_mul]
      exact hc t
  · refine Ev.and (Ev.forall_finite.mpr fun i => ?_) (Ev.forall_finite.mpr fun i => ?_)
    · have ht : 0 < v.T := by linarith only [hv.narrow, hv.pos]
      evt [(h i).pulse, (h i).short v.T ht] with p hd
      intro t h
      apply p.duration
      rw [hb.time]
      exact hd.trans_le h
    · evt [(h i).pulse] with p
      intro t f g hf hg
      rw [p.tested]
      exact device_congr _ (fun _ _ => rfl)
        (fun _ hd _ => eval_slice hf t (shell_inside hd))
        (fun _ hd _ => eval_slice hg t (shell_inside hd))
  · refine ⟨?_, fun i k => Ev.all (fun _ _ => pick_neg _ _),
      fun _ => Ev.all (fun _ _ => rfl), ?_, fun i k x _ => ((h i).profile x).clm (pick k)⟩
    · intro i k
      evt [(h i).pulse] with p
      exact fun x _ => (pick k).contDiff.contDiffAt.comp x (p.profile x trivial)
    · intro i k e he
      evt [(h i).pulse, (h i).short e he] with p hd
      intro x _ hx
      obtain ⟨h₁, h₂⟩ := p.loc x (fun hn => hx (by rw [hn, map_zero]))
      rw [← hb.time, ← hb.aim]
      exact ⟨h₁.trans hd.le, h₂.trans hd.le⟩
  · refine Ev.forall_finite.mpr fun i => ?_
    evt [(h i).pulse] with p
    intro x hl _
    simpa only [incident, X.cons_tail] using! p.circular (x 0) _ hl

end

variable {K : Scale}

open Veil in
/-- Extend real offsets to ambient chip labels. -/
theorem offsets {o : ℋ (Signal j)} (ho : Fine K o)
    {dx : ℋ (ℕ → j.root.U)} (hd : ∀ n : ℋ ℕ, K.Bd 0 (dx n)) :
    ∃ w : ℋ (Playback j.Id), Chip.Clean K dx w ∧ Ev (agrees w o) := by
  let A := addr '' ⋃ i, patch j i
  let B := {z : Switchboard.Label | 0 < radius (addr.symm z)}
  have ac : IsCompact A := (isCompact_iUnion fun i => labels_compact _ _).image addr.continuous
  have bo : IsOpen B := isOpen_lt continuous_const (radius_continuous.comp addr.symm.continuous)
  have sub : A ⊆ B := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, hz⟩ := mem_iUnion.mp hz
    simpa [B] using hz.1.radius_pos'
  obtain ⟨a, ra, ca, ab, one⟩ := Wave.clip_cutoff ac bo sub
  let p := reel ∘ addr.symm
  have rp z (hz : z ∈ tsupport a) : CAt ⊤ p z :=
    (reel_reg (ab hz)).chain addr.symm.contDiff.contDiffAt
  refine ⟨fun n i z => a z • o i n (p z), ⟨hd, fun n i => ?_⟩, ?_⟩
  · apply smooth_cut ra ca
    · evt [ho.smooth] with h
      exact fun z hz => (h i n (p z) (label_reel (ab hz))).chain (rp z hz)
    · intro x hx z hz cx
      exact (ho.sym i n (p z) (hz.mono fun h => label_reel (ab h))).comp
        (CvJet.fixed (rp x hx) cx).sym.of_ordinary.drift.fits_one
  · evt []
    intro n i z hz
    have e : a (addr z) = 1 := (one.trans interior_subset) ⟨z, mem_iUnion.mpr ⟨i, hz⟩, rfl⟩
    simp [p, e, hz.1.reel_eq]

theorem adapter {x : ℋ (ℕ → j.root.U)} {y : ℋ (Playback j.Id)}
    (hy : Chip.Clean K x y) :
    Fine K (signal j y) ∧ Ev (∀ n i, COn ⊤ (y n i) univ) := by
  have reg : Ev (∀ n i, COn ⊤ (y n i) univ) :=
    Ev.forall_iff.mpr fun n => Ev.forall_finite.mpr fun i => (hy.2 n i).reg
  refine ⟨⟨Ev.all (fun i n h => ite_eq_left h), ?_, ?_⟩, reg⟩
  · evt [reg]
    intro i n z _
    unfold signal
    split
    · exact contDiffAt_const
    · exact (reg _ i _ trivial).chain addr.contDiff.contDiffAt
  · intro i n z _
    by_cases hn : Ev (n < 0)
    · apply Gauge.Sym.zero.congr
      evt [hn]
      rw [signal, ite_eq_left hn]
      rfl
    · have ha : K.g.Drift ⊤ addr z 1 1 :=
        Gauge.Drift.id.clm addr.toContinuousLinearEquiv.toContinuousLinearMap
      apply (((hy.2 n.toNat i).sym (addr z)).comp ha.fits_one).congr
      evt [Ev.not_iff.mpr hn] with h
      rw [signal, ite_eq_right h]

/-! ### Testing emissions -/

section
open MeasureTheory

lemma signal_nat (y : Playback j.Id) (i : j.Id) (n : ℕ) :
    signal j y i n = y n i ∘ addr := by simp [signal]

variable {i : j.Id} {x : X 4}
include hv

lemma close_time (hx : x ∈ patch j i) : |x 0 - j.tv i| < v.T :=
  (Veil.labels_time hx).trans_lt (by linarith only [hv.narrow, hv.pos])

lemma window (hx : x ∈ patch j i) : x 0 ∈ Ioo 0 j.root.L := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp (close_time hv hx)
  constructor
  · linarith [hv.inside i]
  · linarith [hv.end_hi i, hv.hi i]

variable {u : Harp j} {L : Program j.Id} (hm : Matches v u L)
variable {y : Playback j.Id} (hy : ∀ n i, COn ⊤ (y n i) univ)
variable {Z : Signal j} {h : j.Id → ℤ → ER.TenF} {f f' : ER.TenF}
variable (he : Emits v u (signal j y) Z h f f')
include he

lemma mem_patch {m} (hx : Veil.Label x) (hz : Z i m x ≠ 0) : x ∈ patch j i :=
  ⟨hx, (he.support _ _ _ hx hz).trans (by linarith only [hv.pos])⟩

variable (n : ℕ)

include hm hy in
lemma paid (i : j.Id) (t : ℝ) {g : Label → ℝ} (hg : COn ⊤ g univ) :
    L i t (slice (y n i) t) (slice g t) =
      ∫ d, Z i n (X.cons t d) • g (addr (X.cons t d)) ∂area 3 := by
  rcases lt_or_ge |t - j.tv i| v.T with h | h
  · have r := he.tested i n t (Int.natCast_nonneg _) h (fun d => g (t, d)) fun d _ =>
      (hg _ trivial).chain (contDiffAt_const.prodMk contDiffAt_id)
    rw [show signal j y i n ∘ X.cons t = fun d => y n i (t, d) from
      funext fun d => by simp [signal_nat]] at r
    rw [hm.2 _ _ _ _ (hy n i) hg, ← r]
    simp only [addr_cons, smul_eq_mul, mul_comm]
  · rw [hm.1 _ _ h]
    symm
    change _ = 0
    apply integral_eq_zero_of_ae
    filter_upwards [ae_area 3] with d hd
    have : Z i n (X.cons t d) = 0 := by
      by_contra ne
      apply h.not_gt
      exact close_time hv (mem_patch hv he (cons_mem_shellT.mpr hd) ne)
    rw [this, zero_smul, Pi.zero_apply]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma payoff (P : Kernel.Port → E) (g : j.Id → Label → E) (q : ℝ)
    (before : ∀ i x, x ∈ patch j i → x 0 < q → g i (addr x) = P (.onAxis (j.beam i).a x))
    (after : ∀ i x, x ∈ patch j i → q < x 0 → P (.onAxis (j.beam i).a x) = 0) :
    pay Z n P =
      ∑ i, ∫ t in Ioo 0 q, ∫ d, Z i n (X.cons t d) • g i (addr (X.cons t d)) ∂area 3 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := Ioc 0 q),
    integral_Ioc_eq_integral_Ioo]
  · refine setIntegral_congr_fun measurableSet_Ioo fun t ht => integral_congr_ae ?_
    filter_upwards [ae_area 3] with d hd
    by_cases h : Z i n (X.cons t d) = 0
    · rw [h, zero_smul, zero_smul]
    · rw [before i _ (mem_patch hv he (cons_mem_shellT.mpr hd) h) ht.2]
  · refine Eventually.of_forall fun t ht => integral_eq_zero_of_ae ?_
    filter_upwards [ae_area 3] with d hd
    rw [Pi.zero_apply]
    by_cases h : Z i n (X.cons t d) = 0
    · rw [h, zero_smul]
    · have hx := mem_patch hv he (cons_mem_shellT.mpr hd) h
      have hq : q < t := lt_of_not_ge fun hn => ht ⟨(window hv hx).1, hn⟩
      rw [after i _ hx hq, smul_zero]

lemma chip_integrable (i : j.Id) {g : Label → E} (hg : COn ⊤ g univ) :
    Integrable (fun x : Label =>
      Z i n (X.cons x.1 x.2) • g (addr (X.cons x.1 x.2))) (volume.prod (area 3)) := by
  suffices Integrable (fun x => Z i n x • g (addr x)) (areaT 3) from
    ((areaT_cons 3).integrable_comp_emb (measurableEmbedding_cons 3)).mpr this
  refine integrable_areaT (fun x hx =>
    ((he.profile i n x hx).continuousAt.smul
      ((hg _ trivial).continuousAt.comp addr.continuous.continuousAt)).continuousWithinAt)
    j.root.L fun x hx ht => ?_
  have : Z i n x = 0 := by
    by_contra ne
    have hw := window hv (mem_patch hv he hx ne)
    rw [abs_of_pos hw.1] at ht
    exact hw.2.not_gt ht
  rw [this, zero_smul]

include hm hy in
/-- Testing emission integrals via device laws. The kernel may have a
time cutoff in addition to its smooth part (for direct reception). -/
lemma test_payoff [CompleteSpace E] (P : Kernel.Port → E) (g : j.Id → Label → E)
    (q : ℝ) (e : E →L[ℝ] ℝ) (hq : 0 ≤ q)
    (reg : ∀ i, COn ⊤ (g i) univ)
    (before : ∀ i x, x ∈ patch j i → x 0 < q → g i (addr x) = P (.onAxis (j.beam i).a x))
    (after : ∀ i x, x ∈ patch j i → q < x 0 → P (.onAxis (j.beam i).a x) = 0) :
    ∑ i, tally L y n i q (e ∘ g i) = e (pay Z n P) := by
  rw [payoff hv he n P g q before after, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := chip_integrable hv he n i (reg i)
  rw [tally, intervalIntegral.integral_of_le hq, integral_Ioc_eq_integral_Ioo,
    ← e.integral_comp_comm hi.integral_prod_left.restrict]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hi.prod_right_ae] with t ht
  rw [paid hv hm hy he n i t (fun x hx => e.contDiff.contDiffAt.comp x (reg i x hx)),
    ← e.integral_comp_comm ht]
  simp only [map_smul, Function.comp_apply]

end

variable [c.Ready]

include hb hg hv in
/-- A response on the chip solves the real kernel system, given
emissions with the correct device tests. -/
theorem hookUp {u : Harp j} {L : Program j.Id} (hm : Matches v u L)
    {w y : Playback j.Id} {o : Signal j} {dx x : ℕ → j.root.U}
    (ho : agrees w o) (hy : ∀ n i, COn ⊤ (y n i) univ)
    (hr : b.Response L dx w x y)
    {Z h f f'} (he : Emits v u (signal j y) Z h f f') :
    Solved o dx (signal j y) Z x := by
  refine ⟨hr.start, fun n => ?_, ?_⟩
  · obtain ⟨a, step, ha⟩ := hr.step n
    rw [hb.clock] at step
    refine step.trans (congrArg (fun a => j.root.orbit.act (x n + a) + dx n) ?_)
    have := hb.finite
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun e => (ha e).trans ?_
    exact test_payoff hv hm hy he n _ b.send _ e hb.period_pos.le
      (fun i => Ev.const_iff.mp (hb.send i).reg) (fun i z hz _ => hb.send_fit _ _ hz)
      (fun _ _ hz h => False.elim ((window hv hz).2.not_gt (hb.period ▸ h)))
  · have ord i x (hx : x ∈ patch j i) : j.root.Ordinary R (.onAxis (j.beam i).a x) :=
      hv.ordinary i x (Veil.labels_mono (by linarith only [hv.pos]) hx)
    intro n i z hz
    rw [signal_nat, Function.comp_apply, hr.reading, hb.hear_fit _ _ hz, ho n i z hz, output]
    obtain ⟨_, _, d⟩ := hb.decay
    let g lag k (y : Label) := b.impulse lag i k (addr z, y)
    have reg lag k : COn ⊤ (g lag k) univ := fun _ _ =>
      (Ev.const_iff.mp (d lag i k).reg _ trivial).chain
        (contDiffAt_const.prodMk contDiffAt_id)
    refine congrArg (· + _) (congrArg₂ (· + ·) (congrArg (_ + ·) ?_) ?_)
    · refine test_payoff hv hm hy he n (fun p => j.root.K p (.onAxis (j.beam i).a z)) (g 0)
        (z 0) (.id ℝ ℝ) (window hv hz).1.le (reg _) (fun k x hx h =>
          hb.impulse_fit _ _ _ _ hz _ hx (fun _ => h)) ?_
      intro k x hx h
      apply (hg.deck.good.system hv.lobby).K_causal (ord _ _ hx).2 (ord _ _ hz).1
      exact h
    · refine Finset.sum_congr rfl fun m hmn => ?_
      have hlt := Finset.mem_range.mp hmn
      refine test_payoff hv hm hy he m
        (fun p => j.root.diffuse p ((Kernel.Port.onAxis (j.beam i).a z).shift (((n:ℝ)-m)*j.root.L)))
        (g (n-m)) _ (.id ℝ ℝ) hb.period_pos.le (reg _) ?_
        (fun _ _ hx h => False.elim ((window hv hx).2.not_gt (hb.period ▸ h)))
      intro k x hx _
      have hl := (Nat.sub_pos_of_lt hlt).ne'
      rw [← Nat.cast_sub hlt.le]
      unfold g
      rw [hb.impulse_fit _ _ _ _ hz _ hx (fun he => (hl he).elim), message, ite_eq_right hl]

/-! ### Putting it together -/

include hb hg hv in
theorem control (K : Scale) : ∃ u : ℋ (Harp j), Controller v K u := by
  obtain ⟨δ, L, u, hL, hm, hu, hc⟩ := devices hb hv (hv.toSound.voice hg.deck) K
  refine ⟨u, hu, hc, ?_⟩
  intro f hf input hi
  obtain ⟨o, dx, ho, hd, finish⟩ := hg.recover hv K f hf input hi
  obtain ⟨w, hw, ha⟩ := offsets ho hd
  obtain ⟨x, y, hxy, hr⟩ := solve hb.toSafe hL hw
  obtain ⟨hq, hy⟩ := adapter hxy
  refine ⟨signal j y, hq, ?_⟩
  intro f' hf' Z h he
  apply finish _ hq f' hf' Z h u he x _ hxy.1
  evt [hm, ha, hy, hr, he]
  exact hookUp hb hg hv hm ha hy hr he

end Switchboard
end

-- end internal

namespace Station

open Set Focus

variable {c : Source.Config} [c.Ready] {s : Station c} {R : ℝ}

/-- Tile the station, choose drum, central venue and devices;
obtain a controller certificate as in `Focus.Device`. -/
public theorem Good.make_controller (h : s.Good) (hen : s.Enhanced) (hc : s.Controlled)
    (hl : s.Lobby R) (hp : s.PBH R) (K : Scale) :
    ∃ (j : Job c) (v : j.Venue) (u : ℋ (Harp j)),
      j.root.v = s.v ∧ j.root.Enhanced ∧ j.root.Controlled ∧
      j.order = 1 ∧ Ground j ∧
      (∃ F, j.root.Home F j.box ∧ ∃ δ ∈ Ioo 0 F.top, j.D = F.drum F.upper δ) ∧
      v.Central R ∧ j.root.Catch j.box ∧ Controller v K u := /-impl-/ by
  obtain ⟨t, ht, eq, n, p, h, g, hp, hn⟩ := Switchboard.synthesize ⟨h, hen, hc, hl⟩ hp
  obtain ⟨j, v, rfl, one, hg, hF, hv, hc, b, hb⟩ := Switchboard.install ht hp hn
  obtain ⟨u, hu⟩ := Switchboard.control hb hg hv K
  exact ⟨j, v, u, eq, ht.enhanced, ht.controlled, one, hg, hF, hv, hc, hu⟩

end Station

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
